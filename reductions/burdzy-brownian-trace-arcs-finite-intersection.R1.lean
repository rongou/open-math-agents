import OMAStatements.S_burdzy_brownian_trace_arcs_finite_intersection

/-!
# Complementary components of the planar Brownian trace

Two complementary domains are adjacent if their closures meet. The probabilistic
hypothesis is that this graph is connected for almost every Brownian trace.
Two deterministic planar results suffice to turn a chain in the graph into
a Jordan arc meeting the trace in finitely many points.
-/

namespace OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1

open OMA.S_burdzy_brownian_trace_arcs_finite_intersection
open Set MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

private theorem finite_hit_trans {K : Set Plane} {x y z : Plane}
    (p : Path x y) (q : Path y z)
    (hp : (range p ∩ K).Finite) (hq : (range q ∩ K).Finite) :
    (range (p.trans q) ∩ K).Finite := by
  rw [Path.trans_range, union_inter_distrib_right]
  exact hp.union hq

private theorem finite_hit_access {K : Set Plane} {x z : Plane}
    (p : Path x z) (hp : ∀ t : I, t ≠ 1 → p t ∉ K) :
    (range p ∩ K).Finite := by
  refine (finite_singleton z).subset ?_
  rintro w ⟨⟨t, rfl⟩, ht⟩
  have heq : t = 1 := by
    by_contra hne
    exact hp t hne ht
  simp [heq]

private theorem rational_representative {K : Set Plane} (hK : IsClosed K)
    (x : Plane) (hx : x ∉ K) :
    ∃ q : ℚ × ℚ, (Prod.map (↑) (↑) q : Plane) ∉ K ∧
      pathComponentIn Kᶜ (Prod.map (↑) (↑) q : Plane) = pathComponentIn Kᶜ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hx
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hd.inter_nhds_nonempty (Metric.ball_mem_nhds x hε)
  have hxball : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
  have hc := (convex_ball x ε).isPathConnected ⟨x, hxball⟩
  exact ⟨q, hball hq, pathComponentIn_congr (hc.subset_pathComponentIn hxball hball hq)⟩

/-- Accessibility of a complementary domain from a point on its closure.
A planar trace is a Peano continuum. Torhorst's theorem and the continuous
extension in Carathéodory's theorem give the required access path. -/
def H1 : Prop :=
  ∀ K : Set Plane,
    (∃ γ : I → Plane, Continuous γ ∧ range γ = K) →
    ∀ x ∉ K, ∀ z ∈ closure (pathComponentIn Kᶜ x),
      ∃ p : Path x z, ∀ t : I, t ≠ 1 → p t ∉ K

/-- The closures of complementary domains connect by finite chains.
It suffices to check one fixed rational pair at a time. This is the
crossing-equivalence conjecture in Christopher Bishop's research account
(Conjecture 16), stated on a countable dense set of representatives. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ q r : ℚ × ℚ, ∀ᵐ ω ∂P,
      ∀ (hq : (Prod.map (↑) (↑) q : Plane) ∉ Trace X Y ω)
        (hr : (Prod.map (↑) (↑) r : Plane) ∉ Trace X Y ω),
        Relation.ReflTransGen
          (fun a b : {x : Plane // x ∉ Trace X Y ω} =>
            (closure (pathComponentIn (Trace X Y ω)ᶜ a.1) ∩
             closure (pathComponentIn (Trace X Y ω)ᶜ b.1)).Nonempty) ⟨_, hq⟩ ⟨_, hr⟩

/-- Arc extraction, the classical fact that a path in a Hausdorff space
contains an arc with the same distinct endpoints. -/
def H3 : Prop :=
  ∀ x y : Plane, x ≠ y → ∀ p : Path x y,
    ∃ γ : Path x y, Function.Injective γ ∧ range γ ⊆ range p

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_burdzy_brownian_trace_arcs_finite_intersection.main := by
  intro haccess hconn harc Ω _ P _ X Y hx hy hxy
  have hcountable := hconn Ω P X Y hx hy hxy
  simp_rw [← ae_all_iff] at hcountable
  filter_upwards [hx.cont, hy.cont, hcountable] with ω hxω hyω hω
  let K := Trace X Y ω
  have htrace : ∃ γ : I → Plane, Continuous γ ∧ range γ = K := by
    let tNN : I → ℝ≥0 := fun t => ⟨t.1, t.2.1⟩
    have htNN : Continuous tNN := continuous_subtype_val.subtype_mk _
    refine ⟨fun t => (X (tNN t) ω, Y (tNN t) ω),
      (hxω.comp htNN).prodMk (hyω.comp htNN), ?_⟩
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨tNN t, ⟨zero_le, t.2.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t.1, t.2, ht.2⟩, rfl⟩
  have hK : IsClosed K := by
    obtain ⟨γ, hγ, e⟩ := htrace
    rw [← e]
    exact (isCompact_range hγ).isClosed
  have hpath : ∀ a b : {x : Plane // x ∉ K}, ∃ p : Path a.1 b.1, (range p ∩ K).Finite := by
    intro a b
    obtain ⟨q, hq, heq⟩ := rational_representative hK a.1 a.2
    obtain ⟨r, hr, her⟩ := rational_representative hK b.1 b.2
    let Adj := fun a b : {x : Plane // x ∉ K} =>
      (closure (pathComponentIn Kᶜ a.1) ∩ closure (pathComponentIn Kᶜ b.1)).Nonempty
    have hfirst : Adj a ⟨_, hq⟩ := by
      change (closure (pathComponentIn Kᶜ a.1) ∩ closure (pathComponentIn Kᶜ _)).Nonempty
      rw [heq]
      exact ⟨a.1, subset_closure (mem_pathComponentIn_self a.2),
        subset_closure (mem_pathComponentIn_self a.2)⟩
    have hlast : Adj ⟨_, hr⟩ b := by
      change (closure (pathComponentIn Kᶜ _) ∩ closure (pathComponentIn Kᶜ b.1)).Nonempty
      rw [her]
      exact ⟨b.1, subset_closure (mem_pathComponentIn_self b.2),
        subset_closure (mem_pathComponentIn_self b.2)⟩
    have hchain : Relation.ReflTransGen Adj a b :=
      ((Relation.ReflTransGen.single hfirst).trans (hω q r hq hr)).tail hlast
    clear hlast her hr r hfirst heq hq q
    induction hchain with
    | refl =>
      refine ⟨Path.refl a.1, ?_⟩
      rw [Path.refl_range]
      exact (finite_singleton a.1).subset inter_subset_left
    | @tail b c _ hbc ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨z, hb, hc⟩ := hbc
      obtain ⟨q, hq⟩ := haccess K htrace b.1 b.2 z hb
      obtain ⟨r, hr⟩ := haccess K htrace c.1 c.2 z hc
      have hr' : (range r.symm ∩ K).Finite := by
        rw [Path.symm_range]
        exact finite_hit_access r hr
      exact ⟨(p.trans q).trans r.symm,
        finite_hit_trans _ _ (finite_hit_trans _ _ hp (finite_hit_access q hq)) hr'⟩
  intro x hxK y hyK
  by_cases hxy : x = y
  · subst y
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxK
    let δ : ℝ := ε / 2
    let γ : I → Plane := fun t => (x.1 + δ * t.1, x.2)
    have hγ : Continuous γ := by fun_prop
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hi : Function.Injective γ := by
      intro s t h
      apply Subtype.ext
      have e := congrArg Prod.fst h
      change x.1 + δ * s.1 = x.1 + δ * t.1 at e
      exact (mul_right_inj' hδ.ne').mp (add_left_cancel e)
    have hsub : range γ ⊆ Kᶜ := by
      rintro w ⟨t, rfl⟩
      apply hball
      change dist (x.1 + δ * t.1, x.2) x < ε
      rw [Prod.dist_eq, Real.dist_eq, dist_self, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg hδ.le t.2.1)]
      have hmul : δ * t.1 ≤ δ := mul_le_of_le_one_right hδ.le t.2.2
      exact max_lt (lt_of_le_of_lt hmul (by dsimp [δ]; linarith)) hε
    refine ⟨γ, hγ, hi, ⟨0, by simp [γ]⟩, ⟨0, by simp [γ]⟩, ?_⟩
    exact (finite_empty : (∅ : Set Plane).Finite).subset
      (fun w hw => (hsub hw.1 hw.2).elim)
  · obtain ⟨p, hp⟩ := hpath ⟨x, hxK⟩ ⟨y, hyK⟩
    obtain ⟨γ, hi, hsub⟩ := harc x y hxy p
    exact ⟨γ, γ.continuous, hi, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
      hp.subset (inter_subset_inter_left _ hsub)⟩

end OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1
