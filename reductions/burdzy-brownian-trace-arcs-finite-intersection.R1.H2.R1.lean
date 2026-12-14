import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1

-- Reduction burdzy-brownian-trace-arcs-finite-intersection.R1.H2.R1 of step burdzy-brownian-trace-arcs-finite-intersection.R1.H2
-- Credit: @Eloitor

/-!
# Finite Gaussian graphs and contacts of Brownian complementary domains

The two inputs separate plane topology from probability. H1 is the
null family theorem for a Peano continuum. H2 concerns finite graphs
whose blocked vertices are determined by finite Gaussian vectors.

First fix the jump budget and length. As the time mesh goes to zero,
uniform continuity makes every graph route a route around the actual
trace with the same jumps. Then let the jump length go to zero. A
minimal budget forces the first landing domain to be macroscopic or
final, so H1 allows us to keep this domain fixed along a subsequence.
Compactness gives a point of contact and induction gives the chain.

Both limit passages use upper bounds on the outer measures of failure
events. No measurability of complementary domains is required.
-/

namespace OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1

open OMA.S_burdzy_brownian_trace_arcs_finite_intersection
open Set Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal ENNReal Topology

/-- The null family property for complementary domains of a plane curve.
At any positive scale only finitely many domains span that scale. -/
def H1 : Prop :=
  ∀ (γ : ℝ≥0 → Plane), Continuous γ → ∀ a : ℝ, 0 < a →
    let U := (γ '' Icc 0 1)ᶜ
    {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
      ∃ u ∈ C, ∃ v ∈ C, a ≤ dist u v}.Finite

/-- Tightness of the number of short jumps in a finite random graph.

For each jump length δ choose a finite set of vertices and a mesh ρ.
Block vertices within 2ρ of any sampled position. Among the remaining
vertices, moves of length at most ρ are free. Each step allows one jump
of length at most δ starting in the box of radius m. Zero jumps in place
are allowed. Only pairs further than δ from every sample are tested.

The same budget m must work at all jump scales. At each scale the same
graph geometry must work for arbitrarily fine time nets. All randomness
is a pair of finite Gaussian vectors with covariance min(s,t). -/
def H2 : Prop :=
  ∀ q r : ℚ × ℚ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ m : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ F : Finset Plane, ∀ η : ℝ, 0 < η → ∃ s : Finset ℝ≥0,
      (∀ t ∈ s, t ∈ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ≥0) 1, ∃ i : s, dist t i.val < η) ∧
      ((projectiveFamily s).prod (projectiveFamily s))
        {z | let x : Plane := Prod.map (↑) (↑) q
             let y : Plane := Prod.map (↑) (↑) r
             let safe := fun p : Plane => p ∈ F ∧ ∀ i : s, 2 * ρ < dist p (z.1 i, z.2 i)
             let walk := fun p q => safe p ∧
               Relation.ReflTransGen (fun a b => safe b ∧ dist a b ≤ ρ) p q
             let step := fun A : Set Plane => {p | ∃ u v, walk p u ∧
               u ∈ Metric.closedBall (0 : Plane) m ∧ dist u v ≤ δ ∧ v ∈ A}
             (∀ i : s, δ < dist x (z.1 i, z.2 i) ∧ δ < dist y (z.1 i, z.2 i)) ∧
               x ∉ step^[m] {v | walk y v}} ≤ ε

/- R U δ n x expresses reachability of y from x using n jumps.
We work with its two recursion rules so that the same argument applies
to the sampled obstacles and to the limiting trace. -/
section Jumps

variable {y : Plane} {B : Set Plane}
  {R : Set Plane → ℝ → ℕ → Plane → Prop}
  (zero : ∀ U δ x, R U δ 0 x ↔ JoinedIn U y x)
  (succ : ∀ U δ n x, R U δ (n+1) x ↔
    ∃ u v, JoinedIn U x u ∧ u ∈ B ∧ dist u v ≤ δ ∧ R U δ n v)

include zero succ in
lemma enlarge {U V : Set Plane} (h : U ⊆ V) {a b : ℝ} (hab : a ≤ b)
    {n : ℕ} {x : Plane} (p : R U a n x) : R V b n x := by
  induction n generalizing x with
  | zero => exact (zero _ _ _).2 (((zero _ _ _).1 p).mono h)
  | succ n ih =>
    obtain ⟨u, v, hu, hb, hd, hv⟩ := (succ _ _ _ _).1 p
    exact (succ _ _ _ _).2 ⟨u, v, hu.mono h, hb, hd.trans hab, ih hv⟩

include zero succ in
lemma start_mem {U : Set Plane} {a : ℝ} {n : ℕ} {x : Plane}
    (p : R U a n x) : x ∈ U := by
  cases n with
  | zero => exact ((zero _ _ _).1 p).target_mem
  | succ n =>
    obtain ⟨u, v, hu, _⟩ := (succ _ _ _ _).1 p
    exact hu.source_mem

include zero succ in
lemma shift_start {U : Set Plane} {a : ℝ} {n : ℕ} {x z : Plane}
    (h : JoinedIn U x z) (p : R U a n z) : R U a n x := by
  cases n with
  | zero => exact (zero _ _ _).2 (((zero _ _ _).1 p).trans h.symm)
  | succ n =>
    obtain ⟨u, v, hu, rest⟩ := (succ _ _ _ _).1 p
    exact (succ _ _ _ _).2 ⟨u, v, h.trans hu, rest⟩

/- When a shorter route at scale a is impossible, the first landing
domain either contains the destination or spans a distance of a/2.
Otherwise two jumps could be replaced by one. -/
include zero succ in
lemma first_landing {U : Set Plane} {a δ : ℝ} {n : ℕ} {x u v : Plane}
    (small : δ < a / 4) (no : ¬ R U a n x)
    (hu : JoinedIn U x u) (hb : u ∈ B) (hd : dist u v ≤ δ) (hv : R U δ n v) :
    pathComponentIn U v = pathComponentIn U y ∨
    ∃ p ∈ pathComponentIn U v, ∃ q ∈ pathComponentIn U v, a / 2 ≤ dist p q := by
  cases n with
  | zero => exact Or.inl (pathComponentIn_congr ((zero _ _ _).1 hv))
  | succ n =>
    obtain ⟨w, z, hw, _, hwz, hz⟩ := (succ _ _ _ _).1 hv
    right
    refine ⟨v, mem_pathComponentIn_self hw.source_mem, w, hw, ?_⟩
    by_contra! h
    apply no
    apply (succ _ _ _ _).2
    have hδ : δ ≤ a := by linarith [dist_nonneg (x := u) (y := v)]
    exact ⟨u, z, hu, hb, by linarith [dist_triangle u v w, dist_triangle u w z],
      enlarge zero succ (Subset.refl U) hδ hz⟩

lemma contact {C D : Set Plane} (hc : IsCompact B)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ u ∈ C, u ∈ B ∧ ∃ v ∈ D, dist u v ≤ δ) :
    (closure C ∩ closure D).Nonempty := by
  by_contra no
  have sub : B ∩ closure C ⊆ (closure D)ᶜ := fun z hz hz' => no ⟨z, hz.2, hz'⟩
  obtain ⟨a, ha, hs⟩ := (hc.inter_right isClosed_closure).exists_thickening_subset_open
    isClosed_closure.isOpen_compl sub
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < a :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
  obtain ⟨δ, ⟨u, hu, hb, v, hv, hd⟩, hδ⟩ := (h.and_eventually he).exists
  exact hs (Metric.mem_thickening_iff.mpr
    ⟨u, ⟨hb, subset_closure hu⟩, by rw [dist_comm]; exact hd.trans_lt hδ⟩) (subset_closure hv)

/- Compactness for bounded jump counts. Only the jump origins are
restricted to the compact set B. -/
include zero succ in
lemma close_gaps {U : Set Plane} (hc : IsCompact B)
    (large : ∀ a : ℝ, 0 < a →
      {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
        ∃ u ∈ C, ∃ v ∈ C, a ≤ dist u v}.Finite)
    (hy : y ∈ U) (n : ℕ) (x : Plane) (hx : x ∈ U)
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ), R U δ n x) :
    Relation.ReflTransGen (fun a b : {z : Plane // z ∈ U} =>
      (closure (pathComponentIn U a.val) ∩ closure (pathComponentIn U b.val)).Nonempty)
        ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction n generalizing x with
  | zero =>
    obtain ⟨δ, hp⟩ := h.exists
    exact Relation.ReflTransGen.single
      ⟨x, subset_closure (mem_pathComponentIn_self hx), subset_closure ((zero _ _ _).1 hp)⟩
  | succ n ih =>
    by_cases shorter : ∃ᶠ δ in 𝓝[>] (0 : ℝ), R U δ n x
    · exact ih x hx shorter
    obtain ⟨a, ha, no⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
      (not_frequently.mp shorter)).exists
    let F := insert (pathComponentIn U y)
      {C : Set Plane | (∃ x ∈ U, C = pathComponentIn U x) ∧
        ∃ u ∈ C, ∃ v ∈ C, a / 2 ≤ dist u v}
    have hf : F.Finite := (large (a/2) (by positivity)).insert _
    have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < a/4 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    have recur : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C ∈ F,
        ∃ u ∈ pathComponentIn U x, u ∈ B ∧ ∃ v ∈ C, dist u v ≤ δ ∧ R U δ n v := by
      apply (h.and_eventually he).mono
      rintro δ ⟨hp, hs⟩
      obtain ⟨u, v, hu, hb, hd, hv⟩ := (succ _ _ _ _).1 hp
      have hvm := start_mem zero succ hv
      refine ⟨pathComponentIn U v, ?_, u, hu, hb, v, mem_pathComponentIn_self hvm, hd, hv⟩
      rcases first_landing zero succ hs no hu hb hd hv with hsame | hbig
      · exact Or.inl hsame
      · exact Or.inr ⟨⟨v, hvm, rfl⟩, hbig⟩
    obtain ⟨C, hC, hfreq⟩ := hf.frequently_exists.mp recur
    have rep : ∃ z ∈ U, C = pathComponentIn U z := by
      rcases hC with hC | hC
      · exact ⟨y, hy, hC⟩
      · exact hC.1
    obtain ⟨z, hz, rfl⟩ := rep
    have tail : ∃ᶠ δ in 𝓝[>] (0 : ℝ), R U δ n z := by
      apply hfreq.mono
      rintro δ ⟨_, _, _, v, hv, _, hp⟩
      exact shift_start zero succ hv hp
    refine Relation.ReflTransGen.head ?_ (ih z hz tail)
    apply contact hc
    apply hfreq.mono
    rintro δ ⟨u, hu, hb, v, hv, hd, _⟩
    exact ⟨u, hu, hb, v, hv, hd⟩

end Jumps

/-- An outer-measure form of Fatou's inequality for events. The events
need not be measurable. This lets us use existential path witnesses. -/
lemma eventual_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Set Ω} {ε : ℝ≥0∞} (F : ℕ → Set Ω) (bd : ∀ i, P (F i) ≤ ε)
    (h : ∀ᵐ ω ∂P, ω ∈ E → ∀ᶠ i in atTop, ω ∈ F i) : P E ≤ ε := by
  let G := fun n : ℕ => {ω | ∀ k ≥ n, ω ∈ F k}
  have mono : Monotone G := fun _ _ hnm _ hω k hk => hω k (hnm.trans hk)
  have incl : E ≤ᵐ[P] ⋃ n, G n := by
    filter_upwards [h] with ω hω hE
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hω hE)
    exact mem_iUnion.mpr ⟨n, hn⟩
  apply (measure_mono_ae incl).trans
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show G n ⊆ F n from fun _ hω => hω n le_rfl)).trans (bd n)

lemma sample_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hx : IsBrownianReal X P) (hy : IsBrownianReal Y P)
    (hi : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) (s : Finset ℝ≥0) :
    HasLaw (fun ω => (s.restrict (X · ω), s.restrict (Y · ω)))
      ((projectiveFamily s).prod (projectiveFamily s)) P := by
  exact (hi.comp s.measurable_restrict s.measurable_restrict).hasLaw_prod
    (hx.hasLaw s) (hy.hasLaw s)

/-- At fixed jump scale we can pass from sampled obstacles to the
entire trace without a quantitative modulus of continuity. -/
lemma sample_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hx : IsBrownianReal X P) (hy : IsBrownianReal Y P)
    (hi : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {x y : Plane} {ε : ℝ≥0∞} {δ ρ : ℝ} (hρ : 0 < ρ)
    (Q : Set Plane → Prop) (mono : ∀ U V, U ⊆ V → Q U → Q V)
    (samples : ∀ η : ℝ, 0 < η → ∃ s : Finset ℝ≥0,
      (∀ t ∈ s, t ∈ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ≥0) 1, ∃ i : s, dist t i.val < η) ∧
      ((projectiveFamily s).prod (projectiveFamily s))
        {z | (∀ i : s, δ < dist x (z.1 i, z.2 i) ∧ δ < dist y (z.1 i, z.2 i)) ∧
          ¬ Q {p | ∀ i : s, ρ < dist p (z.1 i, z.2 i)}} ≤ ε) :
    P {ω | (∀ p ∈ Trace X Y ω, δ < dist x p ∧ δ < dist y p) ∧
      ¬ Q (Trace X Y ω)ᶜ} ≤ ε := by
  let scale := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs net bound using fun n : ℕ => samples (scale n) (by unfold scale; positivity)
  let bad := fun n : ℕ => {z : ((s n) → ℝ) × ((s n) → ℝ) |
    (∀ i : s n, δ < dist x (z.1 i, z.2 i) ∧ δ < dist y (z.1 i, z.2 i)) ∧
      ¬ Q {p | ∀ i : s n, ρ < dist p (z.1 i, z.2 i)}}
  let obs := fun (n : ℕ) (ω : Ω) => ((s n).restrict (X · ω), (s n).restrict (Y · ω))
  apply eventual_bound (fun n => obs n ⁻¹' bad n)
  · intro n
    have law := sample_law hx hy hi (s n)
    exact (Measure.le_map_apply law.aemeasurable (bad n)).trans
      ((congrArg (fun μ => μ (bad n)) law.map_eq).le.trans (bound n))
  filter_upwards [hx.cont, hy.cont] with ω hX hY
  rintro ⟨away, fail⟩
  let γ := fun t => (X t ω, Y t ω)
  have hc : Continuous γ := hX.prodMk hY
  obtain ⟨a, ha, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hc.continuousOn : ContinuousOn γ (Icc 0 1))) ρ hρ
  filter_upwards [ht.eventually (eventually_lt_nhds ha)] with n hn
  refine ⟨fun i => away (γ i.val) ⟨i.val, hs n _ i.property, rfl⟩, ?_⟩
  intro good
  apply fail
  refine mono _ _ ?_ good
  rintro _ hp ⟨t, htm, rfl⟩
  obtain ⟨i, hi⟩ := net n t htm
  exact (not_lt_of_ge (hp i).le) (hu t htm i.val (hs n _ i.property) (hi.trans hn))

/-- Free moves in the graph yield actual paths at half the clearance.
In the maximum metric the balls used below are squares. -/
lemma free_walk {s : Finset ℝ≥0} {F : Finset Plane} {ρ : ℝ}
    (z : (s → ℝ) × (s → ℝ)) {p q : Plane}
    (h : let safe := fun v : Plane => v ∈ F ∧ ∀ i : s, 2 * ρ < dist v (z.1 i, z.2 i)
         safe p ∧ Relation.ReflTransGen (fun a b => safe b ∧ dist a b ≤ ρ) p q)
    (hρ : 0 < ρ) :
    JoinedIn {v : Plane | ∀ i : s, ρ < dist v (z.1 i, z.2 i)} p q := by
  obtain ⟨hp, hw⟩ := h
  induction hw with
  | refl =>
    exact JoinedIn.refl (fun i => lt_trans (by linarith : ρ < 2 * ρ) (hp.2 i))
  | @tail a b _ hab ih =>
    apply ih.trans
    have ha : a ∈ Metric.closedBall b ρ := hab.2
    have hb : b ∈ Metric.closedBall b ρ := Metric.mem_closedBall_self hρ.le
    have sub : Metric.closedBall b ρ ⊆ {v : Plane | ∀ i : s, ρ < dist v (z.1 i, z.2 i)} := by
      intro v hv i
      have hdist : dist b v ≤ ρ := by rw [dist_comm]; exact hv
      linarith [hab.1.2 i, dist_triangle b v (z.1 i, z.2 i)]
    exact ((convex_closedBall b ρ).isPathConnected ⟨b, hb⟩).subset_pathComponentIn ha sub hb

/-- Comparison of all iterates of the jump operator under inclusion
of the relation for free moves. -/
lemma walk_mono {A D : Plane → Plane → Prop} (h : ∀ p q, A p q → D p q)
    (B : Set Plane) (δ : ℝ) (y : Plane) (n : ℕ) :
    let reach := fun (W : Plane → Plane → Prop) (k : ℕ) =>
      (fun S : Set Plane => {p | ∃ u v, W p u ∧ u ∈ B ∧ dist u v ≤ δ ∧ v ∈ S})^[k]
        {v | W y v}
    reach A n ⊆ reach D n := by
  intro reach
  induction n with
  | zero => exact fun v hv => h y v hv
  | succ n ih =>
    unfold reach
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rintro p ⟨u, v, hu, hb, hd, hv⟩
    exact ⟨u, v, h p u hu, hb, hd, ih hv⟩

lemma clearance {K : Set Plane} (hc : IsClosed K) {x : Plane} (hx : x ∉ K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ K, δ < dist x p := by
  obtain ⟨a, ha, sub⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hx
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [eventually_lt_nhds ha] with δ hd p hp
  exact hd.trans_le (le_of_not_gt fun h => sub (Metric.mem_ball.mpr (dist_comm x p ▸ h)) hp)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H2 := by
  intro finiteDomains estimate Ω _ P _ X Y hx hy hi q r
  let x : Plane := Prod.map (↑) (↑) q
  let y : Plane := Prod.map (↑) (↑) r
  rw [ae_iff]
  by_contra hpos
  obtain ⟨ε, hε, lt⟩ := exists_between (pos_iff_ne_zero.mpr hpos)
  apply (not_le_of_gt lt)
  obtain ⟨m, hm⟩ := estimate q r ε hε
  let B := Metric.closedBall (0 : Plane) m
  let step := fun (U : Set Plane) (δ : ℝ) (A : Set Plane) =>
    {p | ∃ u v, JoinedIn U p u ∧ u ∈ B ∧ dist u v ≤ δ ∧ v ∈ A}
  let R := fun (U : Set Plane) (δ : ℝ) (n : ℕ) (p : Plane) =>
    p ∈ (step U δ)^[n] (pathComponentIn U y)
  have hz : ∀ U δ p, R U δ 0 p ↔ JoinedIn U y p := fun _ _ _ => Iff.rfl
  have hs : ∀ U δ n p, R U δ (n+1) p ↔
      ∃ u v, JoinedIn U p u ∧ u ∈ B ∧ dist u v ≤ δ ∧ R U δ n v := by
    intro U δ n p
    unfold R
    rw [Function.iterate_succ_apply']
    rfl
  let scale := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Tendsto scale atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => show 0 < scale n by unfold scale; positivity
  apply eventual_bound (fun n => {ω |
    (∀ p ∈ Trace X Y ω, scale n < dist x p ∧ scale n < dist y p) ∧
      ¬ R (Trace X Y ω)ᶜ (scale n) m x})
  · intro n
    obtain ⟨ρ, hρ, F, samples⟩ := hm (scale n) (by unfold scale; positivity)
    refine sample_bound hx hy hi hρ (fun U => R U (scale n) m x)
      (fun _ _ h hp => enlarge hz hs h le_rfl hp) ?_
    intro η hη
    obtain ⟨s, hsamp, hnet, hb⟩ := samples η hη
    refine ⟨s, hsamp, hnet, (measure_mono ?_).trans hb⟩
    rintro z ⟨away, no⟩
    refine ⟨away, fun route => no ?_⟩
    let safe := fun p : Plane => p ∈ F ∧ ∀ i : s, 2 * ρ < dist p (z.1 i, z.2 i)
    let walk := fun p q => safe p ∧
      Relation.ReflTransGen (fun a b => safe b ∧ dist a b ≤ ρ) p q
    let U := {p : Plane | ∀ i : s, ρ < dist p (z.1 i, z.2 i)}
    have embed : ∀ a b, walk a b → JoinedIn U a b :=
      fun _ _ h => free_walk (F := F) z h hρ
    exact walk_mono embed B (scale n) y m route
  filter_upwards [hx.cont, hy.cont] with ω hX hY
  intro fail
  let K := Trace X Y ω
  let γ := fun t => (X t ω, Y t ω)
  have hc : Continuous γ := hX.prodMk hY
  have closed : IsClosed K := (isCompact_Icc.image hc).isClosed
  have hbad : x ∉ K ∧ y ∉ K := by
    by_contra h
    exact fail fun hq hr => (h ⟨hq, hr⟩).elim
  have gap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ¬ R Kᶜ δ m x := by
    apply not_frequently.mp
    intro h
    exact fail fun _ _ => close_gaps hz hs (isCompact_closedBall _ _)
      (finiteDomains γ hc) hbad.2 m x hbad.1 h
  filter_upwards [ht.eventually (clearance closed hbad.1),
    ht.eventually (clearance closed hbad.2), ht.eventually gap] with n hq hr hg
  exact ⟨fun p hp => ⟨hq p hp, hr p hp⟩, hg⟩

end OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R1
