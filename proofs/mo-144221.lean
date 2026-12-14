import OMAStatements.S_mo_144221

/-!
# A counterexample to MathOverflow question 144221

Both spaces contain a square with intervals attached at a countable dense set.
The full space branches densely along every attached interval. In the pruned
space, terminal intervals are dense. Each space embeds as a retract of the other.

The comparison uses centered balls directly. Each retract complement is a
countable union of pieces in individual fibers with linear covering bounds.
Finiteness of the covering energy on the square forces an arbitrarily small
gauge-to-radius ratio, so those pieces can be covered for arbitrarily small
additional cost with a single compatible extension metric.
-/

open Set
open scoped Classical
open scoped BigOperators ENNReal NNReal

namespace OMA.Mo144221.MetricComparison
open OMA.S_mo_144221

noncomputable def cost {X : Type} (h : ℝ → ℝ) (s : Finset (X × ℝ)) : ℝ≥0∞ :=
  ∑ p ∈ s, ENNReal.ofReal (h p.2)

private theorem cost_image_le {X Y : Type} (h : ℝ → ℝ) (f : X → Y)
    (s : Finset (X × ℝ)) :
    cost h (s.image fun p => (f p.1, p.2)) ≤ cost h s := by
  classical
  unfold cost
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.image_insert, Finset.sum_insert hp]
    by_cases hm : (f p.1, p.2) ∈ s.image (fun p => (f p.1, p.2))
    · rw [Finset.insert_eq_of_mem hm]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    · rw [Finset.sum_insert hm]
      exact add_le_add_right ih _

private theorem cost_union_le {X : Type} (h : ℝ → ℝ) (s t : Finset (X × ℝ)) :
    cost h (s ∪ t) ≤ cost h s + cost h t := by
  classical
  unfold cost
  have he := Finset.sum_union_inter
    (s₁ := s) (s₂ := t) (f := fun p => ENNReal.ofReal (h p.2))
  exact (le_add_of_nonneg_right (by positivity)).trans_eq he

private theorem open_metric_ball {Y : Type} [TopologicalSpace Y] {e : Y → Y → ℝ}
    (he : IsMetric e) (ht : InducesTopology e) (p : Y × ℝ) :
    IsOpen {y | e y p.1 < p.2} := by
  apply (ht _).2
  intro x hx
  change e x p.1 < p.2 at hx
  refine ⟨p.2 - e x p.1, sub_pos.mpr hx, ?_⟩
  intro y hy
  change e x y < p.2 - e x p.1 at hy
  change e y p.1 < p.2
  have h := he.2.2.2 y x p.1
  rw [he.2.2.1 y x] at h
  linarith

theorem coveringEnergy_le_of_surjective {X Y : Type} {d : X → X → ℝ}
    {e : Y → Y → ℝ} (r : Y → X) (hr : Function.Surjective r)
    (hle : ∀ y z, d (r y) (r z) ≤ e y z) (h : ℝ → ℝ) (ε : ℝ) :
    coveringEnergy d h ε ≤ coveringEnergy e h ε := by
  classical
  apply le_sInf
  rintro a ⟨s, hs, hsc, rfl⟩
  let t := s.image fun p => (r p.1, p.2)
  have ht : ∀ p ∈ t, 0 ≤ p.2 ∧ p.2 < ε := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hs q hq
  have htc : ∀ x : X, ∃ p ∈ t, d x p.1 < p.2 := by
    intro x
    obtain ⟨y, rfl⟩ := hr x
    obtain ⟨p, hp, hpy⟩ := hsc y
    exact ⟨(r p.1, p.2), Finset.mem_image_of_mem _ hp, (hle y p.1).trans_lt hpy⟩
  have hb : coveringEnergy d h ε ≤ cost h t := sInf_le ⟨t, ht, htc, rfl⟩
  exact hb.trans (cost_image_le h r s)

theorem L_eq_of_null_complement {X Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {d : X → X → ℝ} {e : Y → Y → ℝ}
    (he : IsMetric e) (ht : InducesTopology e)
    (i : X → Y) (r : Y → X) (hri : Function.LeftInverse r i)
    (hi : ∀ x z, e (i x) (i z) ≤ d x z)
    (hr : ∀ y z, d (r y) (r z) ≤ e y z) (h : ℝ → ℝ)
    (hnull : L d h < ∞ → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0, 0 < η →
      ∃ c : Set (Y × ℝ),
        (∀ p ∈ c, 0 ≤ p.2 ∧ p.2 < ε) ∧
        (∀ y ∉ Set.range i, ∃ p ∈ c, e y p.1 < p.2) ∧
        (∀ t : Finset (Y × ℝ), (↑t : Set (Y × ℝ)) ⊆ c → cost h t ≤ η)) :
    L d h = L e h := by
  classical
  unfold L
  apply le_antisymm
  · exact iSup_mono fun n => coveringEnergy_le_of_surjective r hri.surjective hr h _
  · apply iSup_le
    intro n
    let ε := ((n + 1 : ℝ)⁻¹)
    have hε : 0 < ε := by dsimp [ε]; positivity
    change coveringEnergy e h ε ≤ L d h
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη hfinite
    obtain ⟨c, hc, hcc, hcost⟩ := hnull hfinite ε hε η hη
    have hstep : coveringEnergy e h ε ≤ coveringEnergy d h ε + η := by
      have hinf : coveringEnergy e h ε - η ≤ coveringEnergy d h ε := by
        apply le_sInf
        rintro a ⟨s, hs, hsc, rfl⟩
        apply tsub_le_iff_right.mpr
        let a := s.image fun p => (i p.1, p.2)
        let U (p : Y × ℝ) : Set Y := {y | e y p.1 < p.2}
        let K : Set Y := (⋃ p ∈ a, U p)ᶜ
        have hK : IsCompact K :=
          (isOpen_biUnion fun p _ => open_metric_ball he ht p).isClosed_compl.isCompact
        have hKi : K ⊆ ⋃ p : c, U p := by
          intro y hy
          have hyi : y ∉ Set.range i := by
            rintro ⟨x, rfl⟩
            obtain ⟨p, hp, hx⟩ := hsc x
            have hp' : (i p.1, p.2) ∈ a := Finset.mem_image_of_mem _ hp
            apply hy
            exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hp', (hi x p.1).trans_lt hx⟩⟩
          obtain ⟨p, hp, hpy⟩ := hcc y hyi
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpy⟩
        obtain ⟨v, hv⟩ := hK.elim_finite_subcover (fun p : c => U p)
          (fun p => open_metric_ball he ht p) hKi
        let t := v.image Subtype.val
        have htc : (↑t : Set (Y × ℝ)) ⊆ c := by
          intro p hp
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
          exact q.property
        have hrad : ∀ p ∈ a ∪ t, 0 ≤ p.2 ∧ p.2 < ε := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
            exact hs q hq
          · exact hc p (htc hp)
        have hcover : ∀ y : Y, ∃ p ∈ a ∪ t, e y p.1 < p.2 := by
          intro y
          by_cases hy : y ∈ K
          · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hv hy)
            obtain ⟨hm, hpy⟩ := Set.mem_iUnion.mp hp
            exact ⟨p, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm), hpy⟩
          · have hy' : y ∈ ⋃ p ∈ a, U p := by simpa [K] using hy
            obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hy'
            obtain ⟨hm, hpy⟩ := Set.mem_iUnion.mp hp
            exact ⟨p, Finset.mem_union_left _ hm, hpy⟩
        have hb : coveringEnergy e h ε ≤ cost h (a ∪ t) :=
          sInf_le ⟨a ∪ t, hrad, hcover, rfl⟩
        exact hb.trans
          ((cost_union_le h a t).trans (add_le_add (cost_image_le h i s) (hcost t htc)))
      exact tsub_le_iff_right.mp hinf
    exact hstep.trans (add_le_add_left (le_iSup
      (fun k : ℕ => coveringEnergy d h ((k + 1 : ℝ)⁻¹)) n) _)

/-- Extend a compatible metric across a continuous retraction, preserving the old
ambient metric on every individual fiber. -/
theorem extend_metric_of_retraction {X Y : Type} [TopologicalSpace X]
    [MetricSpace Y] [CompactSpace Y] {d : X → X → ℝ}
    (hd : IsMetric d) (ht : InducesTopology d)
    (i : X → Y) (r : Y → X) (hri : Function.LeftInverse r i)
    (hic : Continuous i) (hrc : Continuous r) :
    ∃ e : Y → Y → ℝ, IsMetric e ∧ InducesTopology e ∧
      (∀ x z, e (i x) (i z) = d x z) ∧
      (∀ y z, d (r y) (r z) ≤ e y z) ∧
      (∀ y z, r y = r z → e y z = dist y z) := by
  let : MetricSpace X := MetricSpace.ofDistTopology d hd.1 hd.2.2.1 hd.2.2.2
    (fun s => ht s) hd.2.1
  let k := kuratowskiEmbedding Y
  have hk : Isometry k := kuratowskiEmbedding.isometry Y
  let g := fun y : Y => k y - k (i (r y))
  let F := fun y : Y => (r y, g y)
  have hF : Continuous F :=
    hrc.prodMk (hk.continuous.sub (hk.continuous.comp (hic.comp hrc)))
  have hF_inj : Function.Injective F := by
    intro y z hyz
    have h1 : r y = r z := congrArg Prod.fst hyz
    have h2 : k y - k (i (r y)) = k z - k (i (r z)) := congrArg Prod.snd hyz
    rw [h1] at h2
    exact hk.injective (sub_left_injective h2)
  let e := fun y z : Y => dist (F y) (F z)
  have he : IsMetric e :=
    ⟨fun _ => dist_self _, fun _ _ h => hF_inj (dist_eq_zero.mp h),
      fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩
  refine ⟨e, he, ?_, ?_, ?_, ?_⟩
  · intro s
    have hem := (hF.isClosedEmbedding hF_inj).isEmbedding.isInducing
    constructor
    · intro hs y hy
      obtain ⟨t, ht, rfl⟩ := hem.isOpen_iff.mp hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht (F y) hy
      refine ⟨ε, hε, fun z hz => hball ?_⟩
      exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt hz)
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro y hy
      obtain ⟨ε, hε, hball⟩ := hs y hy
      have hb : IsOpen (F ⁻¹' Metric.ball (F y) ε) := Metric.isOpen_ball.preimage hF
      have hyb : y ∈ F ⁻¹' Metric.ball (F y) ε := Metric.mem_ball_self hε
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hb y hyb
      refine ⟨δ, hδ, fun z hz => hball ?_⟩
      have hz' : F z ∈ Metric.ball (F y) ε := hsub hz
      exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hz')
  · intro x z
    have hg (x : X) : g (i x) = 0 := by simp [g, hri x]
    change max (dist (r (i x)) (r (i z))) (dist (g (i x)) (g (i z))) =
      dist x z
    simp [hri x, hri z, hg]
  · intro y z
    exact le_max_left _ _
  · intro y z hyz
    change max (dist (r y) (r z)) (dist (g y) (g z)) = dist y z
    rw [show dist (r y) (r z) = 0 by rw [hyz, dist_self], max_eq_right dist_nonneg]
    change dist (k y - k (i (r y))) (k z - k (i (r z))) = dist y z
    rw [hyz, dist_sub_right, hk.dist_eq]

/-- Countably many subsets with arbitrarily cheap finite covers admit a
single family of balls whose finite subfamilies all satisfy the cost budget. -/
theorem combine_cheap_covers {Y : Type} (e : Y → Y → ℝ) (h : ℝ → ℝ)
    (A : Set Y) (P : ℕ → Set Y) (hP : A ⊆ ⋃ j, P j) (ε : ℝ)
    (hcheap : ∀ j, ∀ a : ℝ≥0∞, 0 < a → ∃ t : Finset (Y × ℝ),
      (∀ p ∈ t, 0 ≤ p.2 ∧ p.2 < ε) ∧
      (∀ y ∈ P j, ∃ p ∈ t, e y p.1 < p.2) ∧ cost h t ≤ a)
    (η : ℝ≥0) (hη : 0 < η) :
    ∃ c : Set (Y × ℝ),
      (∀ p ∈ c, 0 ≤ p.2 ∧ p.2 < ε) ∧
      (∀ y ∈ A, ∃ p ∈ c, e y p.1 < p.2) ∧
      (∀ t : Finset (Y × ℝ), (↑t : Set (Y × ℝ)) ⊆ c → cost h t ≤ η) := by
  classical
  let w := fun j : ℕ => (η : ℝ≥0∞) * 2 ^ (-1 - (j : ℤ))
  have hwpos (j : ℕ) : 0 < w j := by
    unfold w
    exact ENNReal.mul_pos (by exact_mod_cast hη.ne') (ENNReal.zpow_pos (a := (2 : ℝ≥0∞)) (by norm_num) (by simp) _).ne'
  have hw : (∑' j, w j) = η := by
    simp [w, ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one]
  choose s hs hsc hsw using fun j => hcheap j (w j) (hwpos j)
  let c : Set (Y × ℝ) := ⋃ j, (s j : Set (Y × ℝ))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact hs j p hj
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP hy)
    obtain ⟨p, hp, hpy⟩ := hsc j y hj
    exact ⟨p, Set.mem_iUnion.mpr ⟨j, hp⟩, hpy⟩
  · intro t ht
    let f := fun p : Y × ℝ => ENNReal.ofReal (h p.2)
    calc
      cost h t = ∑' p : (↑t : Set (Y × ℝ)), f p := (Finset.tsum_subtype t f).symm
      _ ≤ ∑' p : c, f p := ENNReal.tsum_mono_subtype f ht
      _ ≤ ∑' j, ∑' p : (↑(s j) : Set (Y × ℝ)), f p := ENNReal.tsum_iUnion_le_tsum f _
      _ = ∑' j, cost h (s j) := by
        exact tsum_congr fun j => Finset.tsum_subtype (s j) f
      _ ≤ ∑' j, w j := ENNReal.tsum_le_tsum hsw
      _ = η := hw

/-- A linear bound on the number of radius-r balls yields arbitrarily cheap
finite covers if the gauge has arbitrarily small values of h(r)/r. -/
theorem cheap_cover_of_linear_bound {Y : Type} (e : Y → Y → ℝ) (h : ℝ → ℝ)
    (A : Set Y) (C : ℝ) (hC : 0 < C)
    (hcount : ∀ r : ℝ, 0 < r → r < 1 → ∃ t : Finset Y,
      (∀ y ∈ A, ∃ z ∈ t, e y z < r) ∧ (t.card : ℝ) * r ≤ C)
    (hsmall : ∀ ε a : ℝ, 0 < ε → 0 < a → ∃ r : ℝ, 0 < r ∧ r < ε ∧ h r ≤ a * r)
    (ε : ℝ) (hε : 0 < ε) (a : ℝ≥0∞) (ha : 0 < a) :
    ∃ t : Finset (Y × ℝ), (∀ p ∈ t, 0 ≤ p.2 ∧ p.2 < ε) ∧
      (∀ y ∈ A, ∃ p ∈ t, e y p.1 < p.2) ∧ cost h t ≤ a := by
  classical
  obtain ⟨b, hb, hba⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨r, hr, hrlt, hhr⟩ := hsmall (min ε 1) (b / C) (lt_min hε zero_lt_one)
    (div_pos hb' hC)
  obtain ⟨t, htc, hcountt⟩ := hcount r hr (lt_min_iff.mp hrlt).2
  let s := t.image fun y => (y, r)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hr.le, (lt_min_iff.mp hrlt).1⟩
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := htc y hy
    exact ⟨(z, r), Finset.mem_image_of_mem _ hz, hyz⟩
  · have hbound : (t.card : ℝ) * h r ≤ b := by
      calc
        (t.card : ℝ) * h r ≤ (t.card : ℝ) * (b / C * r) :=
          mul_le_mul_of_nonneg_left hhr (by positivity)
        _ = b / C * ((t.card : ℝ) * r) := by ring
        _ ≤ b / C * C := mul_le_mul_of_nonneg_left hcountt (by positivity)
        _ = b := div_mul_cancel₀ _ hC.ne'
    have hf : Function.Injective (fun y : Y => (y, r)) := fun _ _ h => congrArg Prod.fst h
    have hs : cost h s = ENNReal.ofReal ((t.card : ℝ) * h r) := by
      unfold cost
      rw [Finset.sum_image (f := fun p : Y × ℝ => ENNReal.ofReal (h p.2))
        (fun _ _ _ _ heq => hf heq)]
      simp [ENNReal.ofReal_mul, Finset.sum_const, nsmul_eq_mul]
    rw [hs]
    exact (ENNReal.ofReal_le_ofReal hbound).trans (by simpa using hba.le)

/-- A criterion for one direction of the profile equality in the exact problem. -/
theorem matching_metric_of_retraction {X Y : Type} [TopologicalSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (i : X → Y) (r : Y → X) (hri : Function.LeftInverse r i)
    (hic : Continuous i) (hrc : Continuous r)
    (P : ℕ → Set Y) (hP : (Set.range i)ᶜ ⊆ ⋃ j, P j)
    (hcount : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q < 1 → ∃ t : Finset Y,
      (∀ y ∈ P j, ∃ z ∈ t, r y = r z ∧ dist y z < q) ∧ (t.card : ℝ) * q ≤ C)
    (d : X → X → ℝ) (hd : IsMetric d) (ht : InducesTopology d)
    (hsmall : ∀ h : ℝ → ℝ, h 0 = 0 → L d h < ∞ →
      ∀ ε a : ℝ, 0 < ε → 0 < a → ∃ q : ℝ, 0 < q ∧ q < ε ∧ h q ≤ a * q) :
    ∃ e : Y → Y → ℝ, IsMetric e ∧ InducesTopology e ∧
      ∀ h : ℝ → ℝ, h 0 = 0 → L d h = L e h := by
  obtain ⟨e, he, hte, hie, hre, hsame⟩ := extend_metric_of_retraction hd ht i r hri hic hrc
  refine ⟨e, he, hte, fun h hzero => ?_⟩
  apply L_eq_of_null_complement he hte i r hri (fun x z => (hie x z).le) hre h
  intro hfin ε hε a ha
  apply combine_cheap_covers e h (Set.range i)ᶜ P hP ε _ a ha
  intro j b hb
  obtain ⟨C, hC, hcnt⟩ := hcount j
  refine cheap_cover_of_linear_bound e h (P j) C hC ?_
    (hsmall h hzero hfin) ε hε b hb
  intro q hq hql
  obtain ⟨t, ht, hbnd⟩ := hcnt q hq hql
  refine ⟨t, ?_, hbnd⟩
  intro y hy
  obtain ⟨z, hz, hrz, hyz⟩ := ht y hy
  exact ⟨z, hz, (hsame y z hrz).trans_lt hyz⟩

end OMA.Mo144221.MetricComparison

namespace OMA.Mo144221.Square
open scoped Topology

open OMA.S_mo_144221 OMA.Mo144221.MetricComparison MeasureTheory Filter

private theorem exists_positive_separation {X : Type} [MetricSpace X] {A B : Set X}
    (hA : IsCompact A) (hB : IsCompact B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hAB : Disjoint A B) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ A, ∀ y ∈ B, m ≤ dist x y := by
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (hA.prod hB).exists_isMinOn (hneA.prod hneB)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨dist x y, dist_pos.mpr ?_, fun u hu v hv => hmin (show (u, v) ∈ A ×ˢ B from ⟨hu, hv⟩)⟩
  intro he
  exact Set.disjoint_left.mp hAB hxy.1 (he.symm ▸ hxy.2)

private theorem radius_sum_ge_of_preconnected {X : Type} [MetricSpace X] {A : Set X}
    (hA : IsPreconnected A) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    {m : ℝ} (hxy : m ≤ dist x y)
    (s : Finset (X × ℝ)) (hrad : ∀ p ∈ s, 0 ≤ p.2)
    (hcover : ∀ z ∈ A, ∃ p ∈ s, dist z p.1 < p.2) :
    m ≤ 2 * ∑ p ∈ s, p.2 := by
  let f : X → ℝ := fun z => dist x z
  let I : X × ℝ → Set ℝ := fun p => Icc (dist x p.1 - p.2) (dist x p.1 + p.2)
  have himage : Icc 0 m ⊆ f '' A := by
    refine Set.Subset.trans (Icc_subset_Icc le_rfl hxy) ?_
    apply (hA.image f (continuous_const.dist continuous_id).continuousOn).ordConnected.out
    · exact ⟨x, hx, dist_self x⟩
    · exact ⟨y, hy, rfl⟩
  have hsub : f '' A ⊆ ⋃ p ∈ s, I p := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, hzp⟩ := hcover z hz
    apply mem_iUnion₂.mpr
    refine ⟨p, hp, ?_⟩
    have h1 := dist_triangle x z p.1
    have h2 := dist_triangle x p.1 z
    rw [dist_comm p.1 z] at h2
    exact ⟨by dsimp [I, f]; linarith, by dsimp [I, f]; linarith⟩
  have hvol : (volume : Measure ℝ) (Icc 0 m) ≤ ∑ p ∈ s, (volume : Measure ℝ) (I p) :=
    (measure_mono (himage.trans hsub)).trans (measure_biUnion_finset_le s I)
  have hlength (p : X × ℝ) : (volume : Measure ℝ) (I p) = ENNReal.ofReal (2 * p.2) := by
    rw [show I p = Icc (dist x p.1 - p.2) (dist x p.1 + p.2) from rfl, Real.volume_Icc]
    congr 1
    ring
  simp only [Real.volume_Icc, sub_zero, hlength] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p hp => mul_nonneg (by norm_num) (hrad p hp)),
    ← Finset.mul_sum] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (Finset.sum_nonneg hrad))).mp hvol

private theorem cost_ge_of_separated_rows {X : Type} [MetricSpace X]
    {N : ℕ} (A : Fin N → Set X) (hA : ∀ j, IsPreconnected (A j))
    (x y : Fin N → X) (hx : ∀ j, x j ∈ A j) (hy : ∀ j, y j ∈ A j)
    {m : ℝ} (hm : 0 < m) (hxy : ∀ j, m ≤ dist (x j) (y j))
    {ε a : ℝ} (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, 2 * ε ≤ dist u v)
    (h : ℝ → ℝ) (hh : ∀ t, 0 ≤ t → t < ε → a * t ≤ h t) :
    ENNReal.ofReal ((N : ℝ) * (a * m / 2)) ≤ coveringEnergy (dist : X → X → ℝ) h ε := by
  classical
  apply le_sInf
  rintro _ ⟨s, hs, hsc, rfl⟩
  let t (j : Fin N) : Finset (X × ℝ) :=
    s.filter (fun p => ∃ z ∈ A j, dist z p.1 < p.2)
  have ht (j : Fin N) : t j ⊆ s := Finset.filter_subset _ _
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) t := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hpi hpj
    obtain ⟨u, hu, hup⟩ := (Finset.mem_filter.mp hpi).2
    obtain ⟨v, hv, hvp⟩ := (Finset.mem_filter.mp hpj).2
    have hdist := dist_triangle u p.1 v
    rw [dist_comm p.1 v] at hdist
    have hfar := hsep i j hij u hu v hv
    have hp := (hs p (ht i hpi)).2
    linarith
  have hrow (j : Fin N) : ENNReal.ofReal (a * m / 2) ≤ cost h (t j) := by
    have hc : ∀ z ∈ A j, ∃ p ∈ t j, dist z p.1 < p.2 := by
      intro z hz
      obtain ⟨p, hp, hzp⟩ := hsc z
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, z, hz, hzp⟩, hzp⟩
    have hrt : ∀ p ∈ t j, 0 ≤ p.2 := fun p hp => (hs p (ht j hp)).1
    have hlow := radius_sum_ge_of_preconnected (hA j) (hx j) (hy j) (hxy j) (t j) hrt hc
    calc
      ENNReal.ofReal (a * m / 2) ≤ ENNReal.ofReal (∑ p ∈ t j, a * p.2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        nlinarith only [mul_le_mul_of_nonneg_left hlow ha.le]
      _ = ∑ p ∈ t j, ENNReal.ofReal (a * p.2) :=
        ENNReal.ofReal_sum_of_nonneg (fun p hp => mul_nonneg ha.le (hrt p hp))
      _ ≤ cost h (t j) := Finset.sum_le_sum fun p hp =>
        ENNReal.ofReal_le_ofReal (hh p.2 (hrt p hp) (hs p (ht j hp)).2)
  calc
    ENNReal.ofReal ((N : ℝ) * (a * m / 2)) =
        ∑ _j : Fin N, ENNReal.ofReal (a * m / 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [nsmul_eq_mul]
    _ ≤ ∑ j : Fin N, cost h (t j) := Finset.sum_le_sum fun j _ => hrow j
    _ = cost h (Finset.univ.biUnion t) := (Finset.sum_biUnion hpair).symm
    _ ≤ cost h s := Finset.sum_le_sum_of_subset fun p hp =>
      let ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
      ht j hj

/-- Arbitrarily many disjoint compact connected sets of uniformly positive extent
force every finite-energy gauge to be arbitrarily small relative to the radius. -/
theorem small_ratio_of_rows {X : Type} [MetricSpace X]
    (A : ℕ → Set X) (hac : ∀ j, IsCompact (A j)) (hap : ∀ j, IsPreconnected (A j))
    (had : Pairwise fun i j => Disjoint (A i) (A j))
    (x y : ℕ → X) (hx : ∀ j, x j ∈ A j) (hy : ∀ j, y j ∈ A j)
    {m : ℝ} (hm : 0 < m) (hxy : ∀ j, m ≤ dist (x j) (y j))
    (h : ℝ → ℝ) (hzero : h 0 = 0) (hfin : L (dist : X → X → ℝ) h < ∞)
    (b a : ℝ) (hb : 0 < b) (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ q < b ∧ h q ≤ a * q := by
  by_contra! H
  obtain ⟨N, hN⟩ := exists_nat_gt ((L (dist : X → X → ℝ) h).toReal / (a * m / 2))
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hε : Tendsto ε atTop (𝓝 0) :=
    by simpa [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hevent : ∀ᶠ n in atTop, ∀ i j : Fin N, i ≠ j →
      ∀ u ∈ A i, ∀ v ∈ A j, 2 * ε n ≤ dist u v := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun he => hij (Fin.ext he)
    obtain ⟨δ, hδ, hsep⟩ := exists_positive_separation (hac i) (hac j)
      ⟨x i, hx i⟩ ⟨x j, hx j⟩ (had hij')
    filter_upwards [hε.eventually_lt_const (show 0 < δ / 2 by positivity)] with n hn _ u hu v hv
    exact (show 2 * ε n ≤ δ by linarith).trans (hsep u hu v hv)
  have hboth := (hε.eventually_lt_const hb).and hevent
  obtain ⟨n, hn, hsep⟩ := hboth.exists
  have hh : ∀ t, 0 ≤ t → t < ε n → a * t ≤ h t := by
    intro t ht htn
    rcases ht.eq_or_lt with he | hp
    · simp [← he, hzero]
    · exact (H t hp (htn.trans hn)).le
  have hlower := cost_ge_of_separated_rows (fun j : Fin N => A j)
    (fun j => hap j) (fun j => x j) (fun j => y j) (fun j => hx j) (fun j => hy j)
    hm (fun j => hxy j) ha hsep h hh
  have hle : ENNReal.ofReal ((N : ℝ) * (a * m / 2)) ≤ L (dist : X → X → ℝ) h :=
    hlower.trans (le_iSup (fun k : ℕ => coveringEnergy (dist : X → X → ℝ) h (ε k)) n)
  have ht := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  exact (not_lt_of_ge ht) ((div_lt_iff₀ (by positivity)).mp hN)

/-- An embedded unit square supplies separated compact rows in any compatible
metric, with a uniform lower bound on their endpoint distances. -/
theorem small_ratio_of_square {X : Type} [TopologicalSpace X]
    (f : unitInterval × unitInterval → X) (hf : Continuous f) (hfi : Function.Injective f)
    (d : X → X → ℝ) (hd : IsMetric d) (ht : InducesTopology d)
    (h : ℝ → ℝ) (hzero : h 0 = 0) (hfin : L d h < ∞)
    (b a : ℝ) (hb : 0 < b) (ha : 0 < a) :
    ∃ q : ℝ, 0 < q ∧ q < b ∧ h q ≤ a * q := by
  let : MetricSpace X := MetricSpace.ofDistTopology d hd.1 hd.2.2.1 hd.2.2.2
    (fun s => ht s) hd.2.1
  let edge (c : unitInterval) (t : unitInterval) := f (c, t)
  have hec (c : unitInterval) : Continuous (edge c) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hedis : Disjoint (range (edge 0)) (range (edge 1)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact zero_ne_one (congrArg Prod.fst (hfi hv.symm))
  obtain ⟨m, hm, hsep⟩ := exists_positive_separation
    (isCompact_range (hec 0)) (isCompact_range (hec 1))
    (range_nonempty _) (range_nonempty _) hedis
  let level (j : ℕ) : unitInterval :=
    ⟨(j + 1 : ℝ)⁻¹, by
      constructor
      · positivity
      · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  have hlev : Function.Injective level := by
    intro i j hij
    have hh := inv_injective (congrArg Subtype.val hij)
    exact_mod_cast add_right_cancel hh
  let row (j : ℕ) (t : unitInterval) := f (t, level j)
  have hrow (j : ℕ) : Continuous (row j) :=
    hf.comp (continuous_id.prodMk continuous_const)
  refine small_ratio_of_rows (fun j => range (row j)) (fun j => isCompact_range (hrow j))
    (fun j => isPreconnected_range (hrow j)) ?_ (fun j => row j 0) (fun j => row j 1)
    (fun j => mem_range_self _) (fun j => mem_range_self _) hm ?_ h hzero hfin b a hb ha
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (hlev (congrArg Prod.snd (hfi hv.symm)))
  · intro j
    exact hsep (edge 0 (level j)) (mem_range_self _) (edge 1 (level j)) (mem_range_self _)

end OMA.Mo144221.Square

open Set Topology
open scoped Classical Topology

namespace OMA.Mo144221.Forest

/-- A rooted forest described by its strict ancestor relation. Coordinates on
an edge record distance from its lower endpoint. -/
structure GraftSpec (B ι : Type) [PartialOrder ι] where
  root : ι → B
  weight : ι → ℝ
  attach : ι → ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  attach_pos : ∀ {j i}, j < i → 0 < attach j i
  attach_lt : ∀ {j i}, j < i → attach j i < weight j
  root_eq : ∀ {j i}, j < i → root j = root i
  attach_eq : ∀ {k j i}, k < j → j < i → attach k j = attach k i
  ancestors_chain : ∀ {j k i : ι}, j < i → k < i → j ≤ k ∨ k ≤ j

namespace GraftSpec

variable {B ι : Type} [PartialOrder ι] (F : GraftSpec B ι)

/-- A point has positive coordinates only on one branch. Positive coordinates
force the base position and all strict ancestor coordinates. -/
def Valid (x : B × (ι → ℝ)) : Prop :=
  (∀ j, x.2 j ∈ Icc 0 (F.weight j)) ∧
  ∀ i, x.2 i ≠ 0 → x.1 = F.root i ∧
    (∀ j < i, x.2 j = F.attach j i) ∧
    (∀ j, ¬ (j ≤ i ∨ i ≤ j) → x.2 j = 0)

abbrev Space := {x : B × (ι → ℝ) // F.Valid x}

theorem isClosed_valid [TopologicalSpace B] [T1Space B] : IsClosed {x | F.Valid x} := by
  have hc (i : ι) : Continuous fun x : B × (ι → ℝ) => x.2 i :=
    (continuous_apply i).comp continuous_snd
  have he (i : ι) (t : ℝ) : IsClosed {x : B × (ι → ℝ) | x.2 i = t} :=
    isClosed_eq (hc i) continuous_const
  have hbounds : IsClosed {x : B × (ι → ℝ) | ∀ j, x.2 j ∈ Icc 0 (F.weight j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (hc j)
  have hpos (i : ι) : IsClosed {x : B × (ι → ℝ) | x.1 = F.root i ∧
      (∀ j < i, x.2 j = F.attach j i) ∧ (∀ j, ¬ (j ≤ i ∨ i ≤ j) → x.2 j = 0)} := by
    simp only [ofPred_and, ofPred_forall]
    exact ((isClosed_singleton (x := F.root i)).preimage continuous_fst).inter
      ((isClosed_iInter fun j => isClosed_iInter fun _ => he j (F.attach j i)).inter
        (isClosed_iInter fun j => isClosed_iInter fun _ => he j 0))
  have hcond (i : ι) : IsClosed {x : B × (ι → ℝ) | x.2 i ≠ 0 → x.1 = F.root i ∧
      (∀ j < i, x.2 j = F.attach j i) ∧ (∀ j, ¬ (j ≤ i ∨ i ≤ j) → x.2 j = 0)} := by
    convert (he i 0).union (hpos i) using 1
    ext x
    simp only [mem_ofPred_eq, mem_union]
    tauto
  simpa only [Valid, ofPred_and, ofPred_forall] using hbounds.inter (isClosed_iInter hcond)

instance [TopologicalSpace B] [T1Space B] [CompactSpace B] : CompactSpace F.Space := by
  apply isCompact_iff_compactSpace.mp
  have hbox : IsCompact ((Set.univ : Set B).prod (Set.pi univ fun j => Icc 0 (F.weight j))) :=
    isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  exact hbox.of_isClosed_subset F.isClosed_valid fun x hx =>
    ⟨mem_univ _, fun j _ => hx.1 j⟩

def base (b : B) : F.Space :=
  ⟨(b, fun _ => 0), fun _ => ⟨le_rfl, (F.weight_pos _).le⟩, fun _ hi => (hi rfl).elim⟩

theorem continuous_base [TopologicalSpace B] : Continuous F.base :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem base_injective : Function.Injective F.base := fun _ _ h =>
  congrArg (fun x : F.Space => x.val.1) h

/-- Deletion of coordinates off a downward-closed forest is a retraction. -/
noncomputable def project (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M)
    (x : F.Space) : F.Space := by
  refine ⟨(x.val.1, fun i => if i ∈ M then x.val.2 i else 0), ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact x.property.1 i
    · exact ⟨le_rfl, (F.weight_pos _).le⟩
  · intro i hi
    change (if i ∈ M then x.val.2 i else 0) ≠ 0 at hi
    have hiM : i ∈ M := by
      by_contra hn
      exact hi (if_neg hn)
    obtain ⟨hr, ha, hz⟩ := x.property.2 i (by simpa only [if_pos hiM] using hi)
    refine ⟨hr, fun j hj => ?_, fun j hj => ?_⟩
    · simpa only [if_pos (hM hj.le hiM)] using ha j hj
    · simp [hz j hj]

theorem continuous_project [TopologicalSpace B] (M : Set ι)
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) : Continuous (F.project M hM) := by
  apply Continuous.subtype_mk
  refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun j => ?_)
  by_cases hj : j ∈ M
  · simp only [if_pos hj]
    exact (continuous_apply j).comp
      (continuous_snd.comp (continuous_subtype_val : Continuous (Subtype.val : F.Space → _)))
  · simpa only [if_neg hj] using (continuous_const : Continuous fun _ : F.Space => (0 : ℝ))

/-- A deleted coordinate determines the entire projected point on its positive sector. -/
theorem project_eq_of_deleted (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M)
    {i : ι} (hi : i ∉ M) {x y : F.Space} (hx : x.val.2 i ≠ 0) (hy : y.val.2 i ≠ 0) :
    F.project M hM x = F.project M hM y := by
  obtain ⟨hxr, hxa, hxz⟩ := x.property.2 i hx
  obtain ⟨hyr, hya, hyz⟩ := y.property.2 i hy
  apply Subtype.ext
  exact Prod.ext (hxr.trans hyr.symm) (funext fun j => by
    change (if j ∈ M then x.val.2 j else 0) = (if j ∈ M then y.val.2 j else 0)
    by_cases hj : j ∈ M
    · rw [if_pos hj, if_pos hj]
      have hn : ¬ i ≤ j := fun hij => hi (hM hij hj)
      by_cases hji : j ≤ i
      · have hlt : j < i := lt_of_le_not_ge hji hn
        exact (hxa j hlt).trans (hya j hlt).symm
      · have hinc : ¬ (j ≤ i ∨ i ≤ j) := fun h => h.elim hji hn
        exact (hxz j hinc).trans (hyz j hinc).symm
    · simp [hj])

/-- A point on an edge, including its lower and upper endpoints. -/
noncomputable def edge (i : ι) (t : Icc 0 (F.weight i)) : F.Space := by
  refine ⟨(F.root i, fun j => if j = i then t.val else if j < i then F.attach j i else 0), ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with hji hj
    · subst j
      exact t.property
    · exact ⟨(F.attach_pos hj).le, (F.attach_lt hj).le⟩
    · exact ⟨le_rfl, (F.weight_pos j).le⟩
  · intro j hj
    dsimp only at hj
    by_cases hji : j = i
    · subst j
      refine ⟨rfl, fun k hk => ?_, fun k hk => ?_⟩
      · simp [hk, hk.ne]
      · have hn : ¬ k ≤ i := fun h => hk (Or.inl h)
        simp [show k ≠ i from fun h => hn h.le, show ¬ k < i from fun h => hn h.le]
    · have hlt : j < i := by
        by_contra hn
        exact hj ((if_neg hji).trans (if_neg hn))
      refine ⟨(F.root_eq hlt).symm, fun k hk => ?_, fun k hk => ?_⟩
      · have hki := hk.trans hlt
        simp [hki, hki.ne, F.attach_eq hk hlt]
      · have hne : k ≠ i := fun h => hk (Or.inr (h ▸ hlt.le))
        have hn : ¬ k < i := fun h => hk (F.ancestors_chain h hlt)
        simp [hne, hn]

theorem continuous_edge [TopologicalSpace B] (i : ι) : Continuous (F.edge i) := by
  apply Continuous.subtype_mk
  refine continuous_const.prodMk (continuous_pi fun j => ?_)
  by_cases hj : j = i
  · simpa only [if_pos hj] using
      (continuous_subtype_val : Continuous (Subtype.val : Icc 0 (F.weight i) → ℝ))
  · simp only [if_neg hj]
    exact continuous_const

theorem continuous_coord [TopologicalSpace B] (i : ι) :
    Continuous fun x : F.Space => x.val.2 i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

theorem edge_injective (i : ι) : Function.Injective (F.edge i) := by
  intro u v h
  apply Subtype.ext
  simpa [edge] using congrArg (fun x : F.Space => x.val.2 i) h

theorem eq_edge_of_no_above {x : F.Space} {i : ι} (hi : x.val.2 i ≠ 0)
    (hmax : ∀ j, i < j → x.val.2 j = 0) :
    x = F.edge i ⟨x.val.2 i, x.property.1 i⟩ := by
  obtain ⟨hr, ha, hz⟩ := x.property.2 i hi
  apply Subtype.ext
  refine Prod.ext hr (funext fun j => ?_)
  change x.val.2 j = if j = i then x.val.2 i else if j < i then F.attach j i else 0
  rcases eq_or_ne j i with rfl | hji
  · simp
  by_cases hj : j < i
  · simpa only [if_neg hji, if_pos hj] using ha j hj
  rw [if_neg hji, if_neg hj]
  by_cases hij : i < j
  · exact hmax j hij
  exact hz j (fun h => h.elim (fun h => hj (lt_of_le_of_ne h hji))
    (fun h => hij (lt_of_le_of_ne h hji.symm)))

/-- Along a branch, an edge starts after all edges preceding it. -/
structure Heights where
  start : ι → ℝ
  total : ℝ
  start_nonneg : ∀ i, 0 ≤ start i
  weight_le : ∀ i, start i + F.weight i ≤ total
  before : ∀ {j i : ι}, j < i → start j + F.attach j i ≤ start i

open scoped BigOperators

noncomputable def heightsOfAncestors (A : ι → Finset ι)
    (hA : ∀ {j i : ι}, j ∈ A i ↔ j < i) (hs : Summable F.weight) : F.Heights where
  start i := ∑ j ∈ A i, F.attach j i
  total := ∑' i : ι, F.weight i
  start_nonneg i := by
    apply Finset.sum_nonneg
    intro j hj
    exact (F.attach_pos (hA.mp hj)).le
  weight_le i := by
    change (∑ j ∈ A i, F.attach j i) + F.weight i ≤ ∑' j : ι, F.weight j
    have hi : i ∉ A i := fun h => (lt_irrefl i) (hA.mp h)
    have hsum : ∑ j ∈ A i, F.attach j i ≤ ∑ j ∈ A i, F.weight j :=
      Finset.sum_le_sum fun j hj => (F.attach_lt (hA.mp hj)).le
    calc
      (∑ j ∈ A i, F.attach j i) + F.weight i ≤
          (∑ j ∈ A i, F.weight j) + F.weight i := add_le_add hsum le_rfl
      _ = ∑ j ∈ insert i (A i), F.weight j := by rw [Finset.sum_insert hi, add_comm]
      _ ≤ ∑' j : ι, F.weight j :=
        hs.sum_le_tsum _ (fun j _ => (F.weight_pos j).le)
  before := by
    intro j i hji
    change (∑ a ∈ A j, F.attach a j) + F.attach j i ≤
      ∑ a ∈ A i, F.attach a i
    have hj : j ∉ A j := fun h => (lt_irrefl j) (hA.mp h)
    have hsub : insert j (A j) ⊆ A i := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hA.mpr hji
      · exact hA.mpr ((hA.mp ha).trans hji)
    calc
      (∑ a ∈ A j, F.attach a j) + F.attach j i =
          ∑ a ∈ insert j (A j), F.attach a i := by
        rw [Finset.sum_insert hj, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun a ha => F.attach_eq (hA.mp ha) hji
      _ ≤ ∑ a ∈ A i, F.attach a i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => (F.attach_pos (hA.mp ha)).le

def followCoord (H : F.Heights) (x z : F.Space) (t : unitInterval) (i : ι) : ℝ :=
  max (z.val.2 i) (min (x.val.2 i) (max 0 ((t : ℝ) * H.total - H.start i)))

/-- Follow the branch from a coordinatewise lower point z to x. The variable
coordinates increase in the order in which their edges are traversed. -/
def follow (H : F.Heights) (x z : F.Space)
    (hle : ∀ i, z.val.2 i ≤ x.val.2 i) (t : unitInterval) : F.Space := by
  have hupper (i : ι) : F.followCoord H x z t i ≤ x.val.2 i :=
    max_le (hle i) (min_le_left ..)
  have hlower (i : ι) : z.val.2 i ≤ F.followCoord H x z t i := le_max_left ..
  refine ⟨(x.val.1, F.followCoord H x z t), ?_, ?_⟩
  · intro i
    exact ⟨(z.property.1 i).1.trans (hlower i), (hupper i).trans (x.property.1 i).2⟩
  · intro i hi
    change F.followCoord H x z t i ≠ 0 at hi
    have hpos : 0 < F.followCoord H x z t i :=
      lt_of_le_of_ne ((z.property.1 i).1.trans (hlower i)) (Ne.symm hi)
    have hxi : x.val.2 i ≠ 0 := (hpos.trans_le (hupper i)).ne'
    obtain ⟨hr, ha, hxz⟩ := x.property.2 i hxi
    refine ⟨hr, fun j hj => ?_, fun j hj => ?_⟩
    · change F.followCoord H x z t j = F.attach j i
      apply le_antisymm ((hupper j).trans_eq (ha j hj))
      have hip : 0 < z.val.2 i ∨ 0 < (t : ℝ) * H.total - H.start i := by
        simp only [followCoord, lt_max_iff, lt_min_iff, lt_self_iff_false, false_or] at hpos
        exact hpos.imp_right And.right
      rcases hip with hzi | ht
      · exact ((z.property.2 i hzi.ne').2.1 j hj).ge.trans (hlower j)
      · apply le_trans _ (le_max_right _ _)
        apply le_min (ha j hj).ge
        apply le_trans _ (le_max_right _ _)
        linarith [H.before hj]
    · exact le_antisymm ((hupper j).trans_eq (hxz j hj))
        ((z.property.1 j).1.trans (hlower j))

theorem continuous_follow [TopologicalSpace B] (H : F.Heights) (x z : F.Space)
    (hle : ∀ i, z.val.2 i ≤ x.val.2 i) : Continuous (F.follow H x z hle) := by
  apply Continuous.subtype_mk
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  exact continuous_const.max (continuous_const.min (continuous_const.max
    ((continuous_subtype_val.mul continuous_const).sub continuous_const)))

theorem follow_zero (H : F.Heights) (x z : F.Space) (hz : z.val.1 = x.val.1)
    (hle : ∀ i, z.val.2 i ≤ x.val.2 i) : F.follow H x z hle 0 = z := by
  apply Subtype.ext
  refine Prod.ext hz.symm (funext fun i => ?_)
  change F.followCoord H x z 0 i = z.val.2 i
  have hzero : ((0 : unitInterval) : ℝ) = 0 := rfl
  simp only [followCoord, hzero, zero_mul, zero_sub]
  rw [max_eq_left (neg_nonpos.mpr (H.start_nonneg i)), min_eq_right (x.property.1 i).1,
    max_eq_left (z.property.1 i).1]

theorem follow_one (H : F.Heights) (x z : F.Space)
    (hle : ∀ i, z.val.2 i ≤ x.val.2 i) : F.follow H x z hle 1 = x := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change F.followCoord H x z 1 i = x.val.2 i
  have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
  simp only [followCoord, hone, one_mul]
  have h : x.val.2 i ≤ H.total - H.start i := by
    linarith [H.weight_le i, (x.property.1 i).2]
  rw [min_eq_left (h.trans (le_max_right _ _)), max_eq_right (hle i)]

/-- The coordinatewise minimum of two points in the same space. -/
def meet (x y : F.Space) : F.Space := by
  refine ⟨(x.val.1, fun i => min (x.val.2 i) (y.val.2 i)), ?_, ?_⟩
  · intro i
    exact ⟨le_min (x.property.1 i).1 (y.property.1 i).1,
      (min_le_left ..).trans (x.property.1 i).2⟩
  · intro i hi
    change min (x.val.2 i) (y.val.2 i) ≠ 0 at hi
    have hpos := lt_of_le_of_ne (le_min (x.property.1 i).1 (y.property.1 i).1) hi.symm
    obtain ⟨hx, hy⟩ := lt_min_iff.mp hpos
    obtain ⟨hr, ha, hz⟩ := x.property.2 i hx.ne'
    obtain ⟨_, hya, hyz⟩ := y.property.2 i hy.ne'
    refine ⟨hr, fun j hj => ?_, fun j hj => ?_⟩
    · change min (x.val.2 j) (y.val.2 j) = F.attach j i
      rw [ha j hj, hya j hj, min_self]
    · change min (x.val.2 j) (y.val.2 j) = 0
      rw [hz j hj, hyz j hj, min_self]

def box (S : Set B) (J : ι → Set ℝ) : Set F.Space :=
  {x | x.val.1 ∈ S ∧ ∀ i, x.val.2 i ∈ J i}

theorem isPreconnected_box [TopologicalSpace B] (H : F.Heights) (S : Set B)
    (J : ι → Set ℝ) (hS : IsPreconnected S) (hJ : ∀ i, (J i).OrdConnected) :
    IsPreconnected (F.box S J) := by
  have path (x z : F.Space) (hx : x ∈ F.box S J) (hz : z ∈ F.box S J)
      (hbase : z.val.1 = x.val.1) (hle : ∀ i, z.val.2 i ≤ x.val.2 i) :
      ∃ T ⊆ F.box S J, x ∈ T ∧ z ∈ T ∧ IsPreconnected T := by
    let f := F.follow H x z hle
    refine ⟨range f, ?_, ⟨1, F.follow_one H x z hle⟩, ⟨0, F.follow_zero H x z hbase hle⟩,
      isPreconnected_range (F.continuous_follow H x z hle)⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨hx.1, fun i => (hJ i).out (hz.2 i) (hx.2 i)
      ⟨le_max_left .., max_le (hle i) (min_le_left ..)⟩⟩
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  by_cases hxy : x.val.1 = y.val.1
  · let z := F.meet x y
    have hz : z ∈ F.box S J := ⟨hx.1, fun i => by
      change min (x.val.2 i) (y.val.2 i) ∈ J i
      rcases le_total (x.val.2 i) (y.val.2 i) with hi | hi
      · simpa only [min_eq_left hi] using hx.2 i
      · simpa only [min_eq_right hi] using hy.2 i⟩
    obtain ⟨A, hA, hxA, hzA, hAc⟩ := path x z hx hz rfl (fun _ => min_le_left ..)
    obtain ⟨D, hD, hyD, hzD, hDc⟩ := path y z hy hz hxy (fun _ => min_le_right ..)
    exact ⟨A ∪ D, union_subset hA hD, Or.inl hxA, Or.inr hyD, hAc.union' ⟨z, hzA, hzD⟩ hDc⟩
  · have hz (i : ι) : (0 : ℝ) ∈ J i := by
      by_cases hxi : x.val.2 i = 0
      · simpa only [hxi] using hx.2 i
      have hyi : y.val.2 i = 0 := by
        by_contra hn
        exact hxy ((x.property.2 i hxi).1.trans (y.property.2 i hn).1.symm)
      simpa only [hyi] using hy.2 i
    have hsub : F.base '' S ⊆ F.box S J := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨hb, hz⟩
    have hb : IsPreconnected (F.base '' S) := hS.image _ F.continuous_base.continuousOn
    obtain ⟨A, hA, hxA, hx0, hAc⟩ := path x (F.base x.val.1) hx ⟨hx.1, hz⟩ rfl
      (fun i => (x.property.1 i).1)
    obtain ⟨D, hD, hyD, hy0, hDc⟩ := path y (F.base y.val.1) hy ⟨hy.1, hz⟩ rfl
      (fun i => (y.property.1 i).1)
    refine ⟨(A ∪ F.base '' S) ∪ D, union_subset (union_subset hA hsub) hD,
      Or.inl (Or.inl hxA), Or.inr hyD, ?_⟩
    have hAc' := hAc.union' ⟨F.base x.val.1, hx0, mem_image_of_mem _ hx.1⟩ hb
    exact hAc'.union' ⟨F.base y.val.1, Or.inr (mem_image_of_mem _ hy.1), hy0⟩ hDc

theorem connectedSpace [TopologicalSpace B] [ConnectedSpace B] (H : F.Heights) :
    ConnectedSpace F.Space := by
  have h : F.box univ (fun _ => univ) = univ := by ext; simp [box]
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨F.base (Classical.arbitrary B), mem_univ _⟩, ?_⟩
  rw [← h]
  exact F.isPreconnected_box H univ (fun _ => univ) isPreconnected_univ (by infer_instance)

theorem locallyConnectedSpace [TopologicalSpace B] [LocallyConnectedSpace B] (H : F.Heights) :
    LocallyConnectedSpace F.Space := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  rcases x with ⟨x, hx⟩
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp (show W ∈ 𝓝 (x.1, x.2) by
    cases x
    exact hW)
  have hbase := (LocallyConnectedSpace.open_connected_basis x.1).mem_iff.mp hS
  obtain ⟨S', ⟨hSo, hxS, hSc⟩, hSS⟩ := hbase
  rw [nhds_pi] at hT
  obtain ⟨⟨I, r⟩, ⟨hI, hr⟩, hrT⟩ :=
    (Filter.hasBasis_pi (fun j => Metric.nhds_basis_ball (x := x.2 j))).mem_iff.mp hT
  let J (j : ι) := if j ∈ I then Metric.ball (x.2 j) (r j) else univ
  have hJ (j : ι) : (J j).OrdConnected := by
    unfold J
    by_cases hj : j ∈ I
    · rw [if_pos hj, Real.ball_eq_Ioo]
      infer_instance
    · rw [if_neg hj]
      infer_instance
  have hpre : F.box S' J = Subtype.val ⁻¹' (S'.prod (I.pi fun j => Metric.ball (x.2 j) (r j))) := by
    ext z
    change (z.val.1 ∈ S' ∧ ∀ j, z.val.2 j ∈ J j) ↔
      z.val.1 ∈ S' ∧ ∀ j ∈ I, z.val.2 j ∈ Metric.ball (x.2 j) (r j)
    simp only [J, and_congr_right_iff]
    intro _
    constructor
    · intro h j hj
      simpa only [if_pos hj] using h j
    · intro h j
      by_cases hj : j ∈ I
      · simpa only [if_pos hj] using h j hj
      · simp [hj]
  have hxbox : (⟨x, hx⟩ : F.Space) ∈ F.box S' J := by
    rw [hpre]
    exact ⟨hxS, fun j hj => Metric.mem_ball_self (hr j hj)⟩
  refine ⟨F.box S' J, ?_, ?_, hxbox, ⟨⟨⟨x, hx⟩, hxbox⟩,
    F.isPreconnected_box H S' J hSc.2 hJ⟩⟩
  · rw [hpre]
    exact fun z hz => hWU (hST ⟨hSS hz.1, hrT hz.2⟩)
  · rw [hpre]
    exact (hSo.prod (isOpen_set_pi hI fun _ _ => Metric.isOpen_ball)).preimage continuous_subtype_val

/-- The subspace with all coordinates outside a prescribed forest set to zero. -/
abbrev Pruned (M : Set ι) := {x : F.Space // ∀ i ∉ M, x.val.2 i = 0}

noncomputable def prune (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M)
    (x : F.Space) : F.Pruned M :=
  ⟨F.project M hM x, fun _ hi => if_neg hi⟩

theorem continuous_prune [TopologicalSpace B] (M : Set ι)
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) : Continuous (F.prune M hM) :=
  (F.continuous_project M hM).subtype_mk _

theorem prune_leftInverse (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) :
    Function.LeftInverse (F.prune M hM) (Subtype.val : F.Pruned M → F.Space) := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change (if j ∈ M then x.val.val.2 j else 0) = x.val.val.2 j
  by_cases hj : j ∈ M
  · rw [if_pos hj]
  · rw [if_neg hj, x.property j hj]

theorem prune_eq_of_deleted (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M)
    {i : ι} (hi : i ∉ M) {x y : F.Space} (hx : x.val.2 i ≠ 0) (hy : y.val.2 i ≠ 0) :
    F.prune M hM x = F.prune M hM y :=
  Subtype.ext (F.project_eq_of_deleted M hM hi hx hy)

theorem complement_pruned (M : Set ι) :
    (range (Subtype.val : F.Pruned M → F.Space))ᶜ =
      ⋃ i ∉ M, {x : F.Space | x.val.2 i ≠ 0} := by
  ext x
  simp only [mem_compl_iff, Subtype.range_coe_subtype, mem_ofPred_eq, mem_iUnion]
  push Not
  simp only [exists_prop]

theorem quotient_prune [TopologicalSpace B] (M : Set ι)
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) : IsQuotientMap (F.prune M hM) := by
  have hl := F.prune_leftInverse M hM
  refine ⟨⟨?_⟩, hl.rightInverse.surjective⟩
  apply TopologicalSpace.ext
  funext S
  apply propext
  change IsOpen S ↔ IsOpen ((F.prune M hM) ⁻¹' S)
  constructor
  · exact fun h => h.preimage (F.continuous_prune M hM)
  · intro h
    convert h.preimage (continuous_subtype_val : Continuous (Subtype.val : F.Pruned M → F.Space)) using 1
    ext x
    exact iff_of_eq (congrArg (fun y => y ∈ S) (hl x).symm)

theorem compactSpace_pruned [TopologicalSpace B] [T1Space B] [CompactSpace B] (M : Set ι)
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) : CompactSpace (F.Pruned M) := by
  refine ⟨?_⟩
  simpa only [Function.Surjective.range_eq (F.prune_leftInverse M hM).rightInverse.surjective] using
    isCompact_range (F.continuous_prune M hM)

theorem connectedSpace_pruned [TopologicalSpace B] [ConnectedSpace B] (H : F.Heights)
    (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) : ConnectedSpace (F.Pruned M) := by
  have := F.connectedSpace H
  apply connectedSpace_iff_univ.mpr
  simpa only [Function.Surjective.range_eq (F.prune_leftInverse M hM).rightInverse.surjective] using
    isConnected_range (F.continuous_prune M hM)

theorem locallyConnectedSpace_pruned [TopologicalSpace B] [LocallyConnectedSpace B] (H : F.Heights)
    (M : Set ι) (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) :
    LocallyConnectedSpace (F.Pruned M) := by
  have := F.locallyConnectedSpace H
  exact (F.quotient_prune M hM).isCoinducing.locallyConnectedSpace

/-- To preserve finitely many coordinates it suffices to keep the deepest
positive coordinate among them, or the point on the base if there is none. -/
theorem exists_edge_agrees (x : F.Space) (K : Set ι) (hK : K.Finite) :
    ∃ y : F.Space, y.val.1 = x.val.1 ∧ (∀ j ∈ K, y.val.2 j = x.val.2 j) ∧
      (y = F.base x.val.1 ∨ ∃ i ∈ K, ∃ t, y = F.edge i t) := by
  let T := K ∩ {j | x.val.2 j ≠ 0}
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi⟩ := (hK.inter_of_left _).exists_maximal hT
    have hiK : i ∈ K := hi.1.1
    have hix : x.val.2 i ≠ 0 := hi.1.2
    obtain ⟨hr, ha, hz⟩ := x.property.2 i hix
    let t : Icc 0 (F.weight i) := ⟨x.val.2 i, x.property.1 i⟩
    refine ⟨F.edge i t, hr.symm, fun j hj => ?_, Or.inr ⟨i, hiK, t, rfl⟩⟩
    change (if j = i then x.val.2 i else if j < i then F.attach j i else 0) = x.val.2 j
    rcases eq_or_ne j i with rfl | hji
    · simp
    by_cases hlt : j < i
    · simpa only [if_neg hji, if_pos hlt] using (ha j hlt).symm
    rw [if_neg hji, if_neg hlt]
    by_contra hn
    have hjT : j ∈ T := ⟨hj, Ne.symm hn⟩
    have hcomp : j ≤ i ∨ i ≤ j := by
      by_contra hnc
      exact hn (hz j hnc).symm
    have hjle := hcomp.elim id (fun h => hi.2 hjT h)
    exact hlt (lt_of_le_of_ne hjle hji)
  · refine ⟨F.base x.val.1, rfl, fun j hj => ?_, Or.inl rfl⟩
    change 0 = x.val.2 j
    by_contra hn
    exact hT ⟨j, hj, Ne.symm hn⟩

end GraftSpec

/-- The first entry indexes the root in the base. The address then records
attachment positions and copy numbers, from the root towards the edge. -/
structure Address where
  graft : ℕ
  steps : List (ℕ × ℕ)
  deriving DecidableEq, Encodable

namespace Address

theorem ext {a b : Address} (hg : a.graft = b.graft) (hs : a.steps = b.steps) : a = b := by
  cases a
  cases b
  cases hg
  cases hs
  rfl

instance : PartialOrder Address where
  le a b := a.graft = b.graft ∧ a.steps <+: b.steps
  le_refl a := ⟨rfl, ⟨[], by simp⟩⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := by
    have hlength := le_antisymm hab.2.length_le hba.2.length_le
    have hs : a.steps = b.steps := by
      rw [List.prefix_iff_eq_take.mp hab.2, hlength, List.take_length]
    cases a
    cases b
    congr 1
    exact hab.1

theorem le_iff (a b : Address) : a ≤ b ↔ a.graft = b.graft ∧ a.steps <+: b.steps := Iff.rfl

theorem lt_length {a b : Address} (h : a < b) : a.steps.length < b.steps.length := by
  have hle := (le_iff _ _).mp h.le
  apply lt_of_le_of_ne hle.2.length_le
  intro he
  have hs : a.steps = b.steps := by
    rw [List.prefix_iff_eq_take.mp hle.2, he, List.take_length]
  exact h.not_ge ((le_iff _ _).mpr ⟨hle.1.symm, hs ▸ ⟨[], by simp⟩⟩)

theorem ancestors_chain {a b c : Address} (ha : a < c) (hb : b < c) : a ≤ b ∨ b ≤ a := by
  have ha' := (le_iff _ _).mp ha.le
  have hb' := (le_iff _ _).mp hb.le
  have hat := List.prefix_iff_eq_take.mp ha'.2
  have hbt := List.prefix_iff_eq_take.mp hb'.2
  rcases le_total a.steps.length b.steps.length with h | h
  · refine Or.inl ((le_iff _ _).mpr ⟨ha'.1.trans hb'.1.symm, List.prefix_iff_eq_take.mpr ?_⟩)
    calc
      a.steps = c.steps.take a.steps.length := hat
      _ = (c.steps.take b.steps.length).take a.steps.length := by rw [List.take_take, min_eq_left h]
      _ = b.steps.take a.steps.length := congrArg (List.take a.steps.length) hbt.symm
  · refine Or.inr ((le_iff _ _).mpr ⟨hb'.1.trans ha'.1.symm, List.prefix_iff_eq_take.mpr ?_⟩)
    calc
      b.steps = c.steps.take b.steps.length := hbt
      _ = (c.steps.take a.steps.length).take b.steps.length := by rw [List.take_take, min_eq_left h]
      _ = a.steps.take b.steps.length := congrArg (List.take b.steps.length) hat.symm

def child (a : Address) (pos copy : ℕ) : Address := ⟨a.graft, a.steps ++ [(pos, copy)]⟩

theorem lt_child (a : Address) (pos copy : ℕ) : a < a.child pos copy := by
  apply lt_of_le_not_ge ((le_iff a (a.child pos copy)).mpr ⟨rfl, ⟨[(pos, copy)], rfl⟩⟩)
  intro h
  have hl := ((le_iff _ _).mp h).2.length_le
  simp [child] at hl

noncomputable def weight (a : Address) : ℝ := (2⁻¹ : ℝ) ^ Encodable.encode a

theorem weight_pos (a : Address) : 0 < a.weight := by unfold weight; positivity

noncomputable def attach (p : ℕ → Set.Ioo (0 : ℝ) 1) (a b : Address) : ℝ :=
  a.weight * (p (b.steps[a.steps.length]?.getD (0, 0)).1).val

theorem attach_eq (p : ℕ → Set.Ioo (0 : ℝ) 1) {a b c : Address} (ha : a < b) (hb : b < c) :
    attach p a b = attach p a c := by
  unfold attach
  rw [List.getElem?_eq_getElem (lt_length ha), List.getElem?_eq_getElem ((lt_length ha).trans (lt_length hb))]
  rw [((le_iff _ _).mp hb.le).2.getElem (lt_length ha)]

noncomputable def forest {B : Type} (roots : ℕ → B) (p : ℕ → Set.Ioo (0 : ℝ) 1) :
    GraftSpec B Address where
  root a := roots a.graft
  weight := weight
  attach := attach p
  weight_pos := weight_pos
  attach_pos := by
    intro a b _
    exact mul_pos a.weight_pos (p _).property.1
  attach_lt := by
    intro a b _
    exact mul_lt_of_lt_one_right a.weight_pos (p _).property.2
  root_eq h := congrArg roots ((le_iff _ _).mp h.le).1
  attach_eq := attach_eq p
  ancestors_chain := ancestors_chain

def ancestors (a : Address) : Finset Address :=
  (Finset.range a.steps.length).image fun n => ⟨a.graft, a.steps.take n⟩

theorem mem_ancestors {a b : Address} : a ∈ b.ancestors ↔ a < b := by
  simp only [ancestors, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    apply lt_of_le_not_ge ((le_iff ⟨b.graft, b.steps.take n⟩ b).mpr ⟨rfl, List.take_prefix _ _⟩)
    intro h
    have hlen := ((le_iff _ _).mp h).2.length_le
    simp only [List.length_take, min_eq_left hn.le] at hlen
    exact hn.not_ge hlen
  · intro h
    have hp := (le_iff _ _).mp h.le
    refine ⟨a.steps.length, lt_length h, ?_⟩
    exact Address.ext hp.1.symm (List.prefix_iff_eq_take.mp hp.2).symm

noncomputable def heights {B : Type} (roots : ℕ → B) (p : ℕ → Set.Ioo (0 : ℝ) 1) :
    (forest roots p).Heights :=
  (forest roots p).heightsOfAncestors ancestors (fun {j i} => @mem_ancestors j i)
    (by
      change Summable weight
      unfold weight
      simpa only [one_div] using (summable_geometric_two_encode (ι := Address)))

theorem lt_child_iff {a b : Address} {pos copy : ℕ} :
    b < a.child pos copy ↔ b ≤ a := by
  constructor
  · intro h
    rcases ancestors_chain h (lt_child a pos copy) with hba | hab
    · exact hba
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    have h₁ := lt_length hlt
    have h₂ := lt_length h
    simp [child] at h₂
    omega
  · intro h
    exact h.trans_lt (lt_child a pos copy)

theorem attach_child (p : ℕ → Set.Ioo (0 : ℝ) 1) (a : Address) (pos copy : ℕ) :
    attach p a (a.child pos copy) = a.weight * (p pos).val := by
  simp [attach, child]

theorem edge_child_start {B : Type} (roots : ℕ → B) (p : ℕ → Set.Ioo (0 : ℝ) 1)
    (a : Address) (pos copy : ℕ) :
    (forest roots p).edge (a.child pos copy) ⟨0, ⟨le_rfl, (weight_pos _).le⟩⟩ =
      (forest roots p).edge a ⟨attach p a (a.child pos copy),
        ⟨(mul_pos a.weight_pos (p _).property.1).le,
          (mul_lt_of_lt_one_right a.weight_pos (p _).property.2).le⟩⟩ := by
  have hab : a < a.child pos copy := a.lt_child pos copy
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [GraftSpec.edge, forest]
  rcases eq_or_ne j (a.child pos copy) with rfl | hjb
  · simp [hab.ne', hab.not_gt]
  rw [if_neg hjb]
  rcases eq_or_ne j a with rfl | hja
  · simp [hab]
  rw [if_neg hja]
  by_cases hlt : j < a
  · rw [if_pos (hlt.trans hab), if_pos hlt, attach_eq p hlt hab]
  · rw [if_neg hlt, if_neg (fun h => hlt (lt_of_le_of_ne (lt_child_iff.mp h) hja))]

end Address

namespace Example

abbrev Square := unitInterval × unitInterval

local instance : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩

local instance : LocallyPathConnectedSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

noncomputable def locations : ℕ → Ioo (0 : ℝ) 1 := TopologicalSpace.denseSeq _

theorem dense_locations : DenseRange locations := by
  unfold locations
  exact TopologicalSpace.denseRange_denseSeq _

noncomputable abbrev spec : GraftSpec Square Address := Address.forest (TopologicalSpace.denseSeq Square) locations

noncomputable abbrev treeHeights : spec.Heights :=
  Address.heights (TopologicalSpace.denseSeq Square) locations

def evenPaths : Set Address := {a | ∀ s ∈ a.steps, Even s.2}

def terminalPaths : Set Address :=
  {a | ∀ s ∈ a.steps.take (a.steps.length - 1), Even s.2}

theorem evenPaths_subset : evenPaths ⊆ terminalPaths :=
  fun _ ha s hs => ha s (List.mem_of_mem_take hs)

theorem evenPaths_downward {a b : Address} (h : a ≤ b) (hb : b ∈ evenPaths) :
    a ∈ evenPaths :=
  fun s hs => hb s (((Address.le_iff _ _).mp h).2.sublist.subset hs)

theorem terminalPaths_downward {a b : Address} (h : a ≤ b) (hb : b ∈ terminalPaths) :
    a ∈ terminalPaths := by
  rcases h.eq_or_lt with rfl | hab
  · exact hb
  · have hp := (Address.le_iff _ _).mp h
    have ha := Address.lt_length hab
    have hpre : a.steps <+: b.steps.take (b.steps.length - 1) := by
      apply List.prefix_iff_eq_take.mpr
      rw [List.take_take, min_eq_left (by omega)]
      exact List.prefix_iff_eq_take.mp hp.2
    exact evenPaths_subset fun s hs => hb s (hpre.sublist.subset hs)

def doubleCopy (s : ℕ × ℕ) : ℕ × ℕ := (s.1, 2 * s.2)

theorem doubleCopy_injective : Function.Injective doubleCopy := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change 2 * x.2 = 2 * y.2 at h₂
  exact Prod.ext h₁ (by omega)

def shift (a : Address) : Address := ⟨a.graft, a.steps.map doubleCopy⟩

def shiftOrder : Address ↪o Address where
  toFun := shift
  inj' := by
    intro a b h
    have hg := congrArg Address.graft h
    have hs := congrArg Address.steps h
    change a.graft = b.graft at hg
    change a.steps.map doubleCopy = b.steps.map doubleCopy at hs
    exact Address.ext hg ((List.map_inj_right doubleCopy_injective).mp hs)
  map_rel_iff' := by
    intro a b
    exact and_congr_right fun _ => List.prefix_map_iff_of_injective doubleCopy_injective

theorem shift_range : range shift = evenPaths := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩ s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨t.2, by simp [doubleCopy, two_mul]⟩
  · intro ha
    let half : ℕ × ℕ → ℕ × ℕ := fun s => (s.1, s.2 / 2)
    refine ⟨⟨a.graft, a.steps.map half⟩, Address.ext rfl ?_⟩
    change (a.steps.map half).map doubleCopy = a.steps
    rw [List.map_map]
    have hmap : a.steps.map (doubleCopy ∘ half) = a.steps.map id := by
      apply List.map_inj_left.mpr
      intro s hs
      obtain ⟨k, hk⟩ := ha s hs
      refine Prod.ext ?_ ?_
      · rfl
      · change 2 * (s.2 / 2) = s.2
        omega
    simpa only [List.map_id] using hmap

theorem shift_attach_normalized {a b : Address} (h : a < b) :
    Address.attach locations (shift a) (shift b) / (shift a).weight =
      Address.attach locations a b / a.weight := by
  have hm : (shift a).steps.length = a.steps.length := by simp [shift]
  unfold Address.attach
  rw [hm]
  have hs : (shift b).steps[a.steps.length]?.getD (0, 0) =
      doubleCopy (b.steps[a.steps.length]?.getD (0, 0)) := by
    change (b.steps.map doubleCopy)[a.steps.length]?.getD (0, 0) = _
    rw [List.getElem?_eq_getElem (by simpa using Address.lt_length h),
      List.getElem?_eq_getElem (Address.lt_length h), List.getElem_map]
    rfl
  rw [hs]
  simp [doubleCopy, (Address.weight_pos (shift a)).ne', (Address.weight_pos a).ne']

abbrev Y := spec.Space
abbrev X := spec.Pruned terminalPaths

noncomputable instance : MetricSpace (Address → ℝ) := PiCountable.metricSpace

theorem coord_dist_le_weight (x y : Y) (i : Address) :
    dist (x.val.2 i) (y.val.2 i) ≤ i.weight := by
  have hx : x.val.2 i ∈ Icc 0 i.weight := x.property.1 i
  have hy : y.val.2 i ∈ Icc 0 i.weight := y.property.1 i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem distance_fiber (x y : Y) (h : x.val.1 = y.val.1) :
    dist x y = ∑' i : Address, dist (x.val.2 i) (y.val.2 i) := by
  change max (dist x.val.1 y.val.1) (dist x.val.2 y.val.2) = _
  rw [h, dist_self, max_eq_right dist_nonneg]
  rw [PiCountable.dist_eq_tsum]
  exact tsum_congr fun i => min_eq_right (coord_dist_le_weight x y i)

theorem distance_le_of_agree (x y : Y) (h : x.val.1 = y.val.1) (N : ℕ)
    (ha : ∀ i, Encodable.encode i < N → x.val.2 i = y.val.2 i) :
    dist x y ≤ 2 * (2⁻¹ : ℝ) ^ N := by
  rw [distance_fiber x y h]
  let T := {i : Address | N ≤ Encodable.encode i}
  let e (i : T) : ℕ := Encodable.encode (i : Address) - N
  let w (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ N * (2⁻¹ : ℝ) ^ n
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    apply Encodable.encode_injective
    have hi := i.property
    have hj := j.property
    change N ≤ Encodable.encode i.val at hi
    change N ≤ Encodable.encode j.val at hj
    change Encodable.encode i.val - N = Encodable.encode j.val - N at hij
    omega
  have hw : Summable w := by
    have hs : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ n := by
      simpa only [one_div] using summable_geometric_two
    exact hs.mul_left _
  have hsum : (∑' n, w n) = 2 * (2⁻¹ : ℝ) ^ N := by
    unfold w
    rw [tsum_mul_left, show (∑' n : ℕ, (2⁻¹ : ℝ) ^ n) = 2 by
      simpa only [one_div] using tsum_geometric_two, mul_comm]
  have hcomp (i : T) : (i : Address).weight = w (e i) := by
    unfold w e Address.weight
    rw [← pow_add, Nat.add_sub_of_le i.property]
  have ht : (∑' i : T, (i : Address).weight) ≤ ∑' n, w n := by
    simp_rw [hcomp]
    exact (hw.comp_injective he).tsum_le_tsum_of_inj e he
      (fun n _ => by unfold w; positivity) (fun _ => le_rfl) hw
  rw [← hsum]
  apply le_trans _ ht
  rw [tsum_subtype]
  have hmajor : Summable (T.indicator Address.weight) := by
    have hweights : Summable Address.weight := by
      unfold Address.weight
      simpa only [one_div] using (summable_geometric_two_encode (ι := Address))
    exact hweights.indicator _
  have hle (i : Address) : dist (x.val.2 i) (y.val.2 i) ≤ T.indicator Address.weight i := by
    by_cases hi : i ∈ T
    · rw [indicator_of_mem hi]
      exact coord_dist_le_weight x y i
    · have hn : Encodable.encode i < N := Nat.lt_of_not_ge hi
      rw [ha i hn, dist_self, indicator_of_notMem hi]
  exact (Summable.of_nonneg_of_le (fun _ => dist_nonneg) hle hmajor).tsum_le_tsum hle hmajor

theorem edge_isometry (i : Address) : Isometry (spec.edge i) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [distance_fiber (spec.edge i u) (spec.edge i v) rfl]
  refine tsum_eq_single i (fun j hj => ?_) |>.trans ?_
  · simp [GraftSpec.edge, hj]
  · simp only [GraftSpec.edge]
    rfl

theorem compactY : CompactSpace Y := inferInstance

theorem compactX : CompactSpace X := spec.compactSpace_pruned terminalPaths (fun ⦃i j⦄ h hb => @terminalPaths_downward j i h hb)

theorem connectedY : ConnectedSpace Y := spec.connectedSpace treeHeights

theorem connectedX : ConnectedSpace X := spec.connectedSpace_pruned treeHeights terminalPaths (fun ⦃i j⦄ h hb => @terminalPaths_downward j i h hb)

theorem locallyConnectedY : LocallyConnectedSpace Y := spec.locallyConnectedSpace treeHeights

theorem locallyConnectedX : LocallyConnectedSpace X :=
  spec.locallyConnectedSpace_pruned treeHeights terminalPaths (fun ⦃i j⦄ h hb => @terminalPaths_downward j i h hb)

end Example

/-- Three arcs with a common initial point and pairwise disjoint interiors
cannot all lie in a space admitting a continuous injection into the line. -/
theorem no_real_injection_of_tripod {Z : Type} [TopologicalSpace Z]
    (f : Fin 3 → unitInterval → Z) (hc : ∀ i, Continuous (f i))
    (hi : ∀ i, Function.Injective (f i)) (hstart : ∀ i, f i 0 = f 0 0)
    (hsep : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃s t⦄, s ≠ 0 → t ≠ 0 → f i s ≠ f j t)
    (g : Z → ℝ) (hg : Continuous g) (hgi : Function.Injective g) : False := by
  let c := g (f 0 0)
  let d (i : Fin 3) := g (f i 1)
  have hstart' (i : Fin 3) : g (f i 0) = c := congrArg g (hstart i)
  have hne (i : Fin 3) : d i ≠ c := by
    intro h
    apply one_ne_zero (α := unitInterval)
    exact hi i (hgi (h.trans (hstart' i).symm))
  have clash (i j : Fin 3) (hij : i ≠ j) (v : ℝ) (hv : v ≠ c)
      (ha : v ∈ range (g ∘ f i)) (hb : v ∈ range (g ∘ f j)) : False := by
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    have hs0 : s ≠ 0 := fun h => hv (hs.symm.trans (h ▸ hstart' i))
    have ht0 : t ≠ 0 := fun h => hv (ht.symm.trans (h ▸ hstart' j))
    exact hsep hij hs0 ht0 (hgi (hs.trans ht.symm))
  have above (i j : Fin 3) (hij : i ≠ j) (ha : c < d i) (hb : c < d j) : False := by
    let v := min (d i) (d j)
    have hv : c < v := lt_min ha hb
    refine clash i j hij v hv.ne' ?_ ?_
    · apply intermediate_value_univ 0 1 (hg.comp (hc i))
      exact ⟨(hstart' i).trans_le hv.le, min_le_left ..⟩
    · apply intermediate_value_univ 0 1 (hg.comp (hc j))
      exact ⟨(hstart' j).trans_le hv.le, min_le_right ..⟩
  have below (i j : Fin 3) (hij : i ≠ j) (ha : d i < c) (hb : d j < c) : False := by
    let v := max (d i) (d j)
    have hv : v < c := max_lt ha hb
    refine clash i j hij v hv.ne ?_ ?_
    · apply intermediate_value_univ 1 0 (hg.comp (hc i))
      exact ⟨le_max_left .., hv.le.trans_eq (hstart' i).symm⟩
    · apply intermediate_value_univ 1 0 (hg.comp (hc j))
      exact ⟨le_max_right .., hv.le.trans_eq (hstart' j).symm⟩
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · exact below 0 1 (by decide) h0 h1
    · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · exact below 0 2 (by decide) h0 h2
      · exact above 1 2 (by decide) h1 h2
  · rcases lt_or_gt_of_ne (hne 1) with h1 | h1
    · rcases lt_or_gt_of_ne (hne 2) with h2 | h2
      · exact below 1 2 (by decide) h1 h2
      · exact above 0 2 (by decide) h0 h2
    · exact above 0 1 (by decide) h0 h1

end OMA.Mo144221.Forest

open Set
open scoped Classical

namespace OMA.Mo144221.Forest.Example

private theorem shift_lt_iff {a b : Address} : shift a < shift b ↔ a < b :=
  shiftOrder.lt_iff_lt

private theorem shift_le_iff {a b : Address} : shift a ≤ shift b ↔ a ≤ b :=
  shiftOrder.le_iff_le

private noncomputable def unshift (j : Address) (hj : j ∈ evenPaths) : Address :=
  Classical.choose (show j ∈ range shift by rwa [shift_range])

private theorem shift_unshift (j : Address) (hj : j ∈ evenPaths) :
    shift (unshift j hj) = j :=
  Classical.choose_spec (show j ∈ range shift by rwa [shift_range])

private theorem shift_mem (i : Address) : shift i ∈ evenPaths := by
  rw [← shift_range]
  exact mem_range_self i

private theorem unshift_shift (i : Address) :
    unshift (shift i) (shift_mem i) = i :=
  shiftOrder.injective (shift_unshift _ _)

private theorem scale_mem {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Icc 0 a) : x / a * b ∈ Icc 0 b := by
  exact ⟨mul_nonneg (div_nonneg hx.1 ha.le) hb.le,
    mul_le_of_le_one_left hb.le ((div_le_one ha).mpr hx.2)⟩

private theorem scale_nonzero {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x / a * b ≠ 0 ↔ x ≠ 0 := by simp [ha.ne', hb.ne']

private theorem scale_back {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    x / a * b / b * a = x := by
  rw [mul_div_cancel_right₀ _ hb.ne', div_mul_cancel₀ _ ha.ne']

private noncomputable def embedCoord (y : Y) (j : Address) : ℝ :=
  if hj : j ∈ evenPaths then
    let i := unshift j hj
    y.val.2 i / i.weight * j.weight
  else 0

private theorem embedCoord_shift (y : Y) (i : Address) :
    embedCoord y (shift i) = y.val.2 i / i.weight * (shift i).weight := by
  simp [embedCoord, shift_mem, unshift_shift]

/-- Rescale the coordinates of a point into the subtree of even addresses. -/
noncomputable def intoEven (y : Y) : spec.Pruned evenPaths := by
  classical
  refine ⟨⟨(y.val.1, embedCoord y), ?_⟩, ?_⟩
  · refine ⟨fun j => ?_, fun j hj => ?_⟩
    · change embedCoord y j ∈ Icc 0 j.weight
      by_cases hj : j ∈ evenPaths
      · rw [embedCoord, dif_pos hj]
        exact scale_mem (unshift j hj).weight_pos j.weight_pos (y.property.1 _)
      · simpa only [embedCoord, dif_neg hj] using
          (show (0 : ℝ) ∈ Icc 0 j.weight from ⟨le_rfl, j.weight_pos.le⟩)
    · change embedCoord y j ≠ 0 at hj
      have hjE : j ∈ evenPaths := by
        by_contra h
        exact hj (dif_neg h)
      obtain ⟨i, rfl⟩ : j ∈ range shift := by rwa [shift_range]
      rw [embedCoord_shift] at hj
      obtain ⟨hr, ha, hz⟩ :=
        y.property.2 i ((scale_nonzero i.weight_pos (shift i).weight_pos).mp hj)
      refine ⟨hr, fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨l, rfl⟩ : k ∈ range shift := by
          rw [shift_range]
          exact evenPaths_downward hk.le (shift_mem i)
        change embedCoord y (shift l) = Address.attach locations (shift l) (shift i)
        have h := ha l (shift_lt_iff.mp hk)
        change y.val.2 l = Address.attach locations l i at h
        rw [embedCoord_shift, h, ← shift_attach_normalized (shift_lt_iff.mp hk)]
        exact div_mul_cancel₀ _ (shift l).weight_pos.ne'
      · by_cases hkE : k ∈ evenPaths
        · obtain ⟨l, rfl⟩ : k ∈ range shift := by rwa [shift_range]
          change embedCoord y (shift l) = 0
          rw [embedCoord_shift, hz l (by simpa only [shift_le_iff] using hk)]
          simp
        · exact dif_neg hkE
  · exact fun i hi => dif_neg hi

/-- Read the even subtree in the original coordinate system. -/
noncomputable def fromEven (z : spec.Pruned evenPaths) : Y := by
  refine ⟨(z.val.val.1, fun i => z.val.val.2 (shift i) / (shift i).weight * i.weight), ?_⟩
  refine ⟨fun i => scale_mem (shift i).weight_pos i.weight_pos (z.val.property.1 _),
    fun i hi => ?_⟩
  obtain ⟨hr, ha, hz⟩ := z.val.property.2 (shift i)
    ((scale_nonzero (shift i).weight_pos i.weight_pos).mp hi)
  refine ⟨hr, fun j hj => ?_, fun j hj => ?_⟩
  · change z.val.val.2 (shift j) / (shift j).weight * j.weight =
      Address.attach locations j i
    have h := ha (shift j) (shift_lt_iff.mpr hj)
    change z.val.val.2 (shift j) = Address.attach locations (shift j) (shift i) at h
    rw [h, shift_attach_normalized hj]
    exact div_mul_cancel₀ _ j.weight_pos.ne'
  · change z.val.val.2 (shift j) / (shift j).weight * j.weight = 0
    rw [hz (shift j) (by simpa only [shift_le_iff] using hj)]
    simp

theorem continuous_intoEven : Continuous intoEven := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  refine (continuous_fst.comp continuous_subtype_val).prodMk (continuous_pi fun j => ?_)
  change Continuous (fun y : Y => embedCoord y j)
  by_cases hj : j ∈ evenPaths
  · simpa only [embedCoord, dif_pos hj] using
      (((spec.continuous_coord (unshift j hj)).div_const _).mul_const j.weight)
  · simpa only [embedCoord, dif_neg hj] using
      (continuous_const : Continuous fun _ : Y => (0 : ℝ))

theorem continuous_fromEven : Continuous fromEven := by
  apply Continuous.subtype_mk
  refine ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).prodMk
    (continuous_pi fun j => ?_)
  exact ((((spec.continuous_coord (shift j)).comp continuous_subtype_val).div_const _).mul_const j.weight)

theorem fromEven_intoEven (y : Y) : fromEven (intoEven y) = y := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change embedCoord y (shift i) / (shift i).weight * i.weight = y.val.2 i
  rw [embedCoord_shift, scale_back i.weight_pos (shift i).weight_pos]

theorem intoEven_fromEven (z : spec.Pruned evenPaths) : intoEven (fromEven z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  change embedCoord (fromEven z) j = z.val.val.2 j
  by_cases hj : j ∈ evenPaths
  · obtain ⟨i, rfl⟩ : j ∈ range shift := by rwa [shift_range]
    rw [embedCoord_shift]
    exact scale_back (shift i).weight_pos i.weight_pos
  · rw [show embedCoord (fromEven z) j = 0 from dif_neg hj, z.property j hj]

noncomputable def embedYX (y : Y) : X :=
  ⟨(intoEven y).val, fun j hj => (intoEven y).property j (fun h => hj (evenPaths_subset h))⟩

noncomputable def retractYX (x : X) : Y :=
  fromEven (spec.prune evenPaths (fun _ _ h => evenPaths_downward h) x.val)

theorem continuous_embedYX : Continuous embedYX :=
  (continuous_subtype_val.comp continuous_intoEven).subtype_mk _

theorem continuous_retractYX : Continuous retractYX :=
  continuous_fromEven.comp
    ((spec.continuous_prune evenPaths _).comp continuous_subtype_val)

theorem retractYX_embedYX : Function.LeftInverse retractYX embedYX := by
  intro y
  change fromEven (spec.prune evenPaths _ (intoEven y).val) = y
  rw [spec.prune_leftInverse]
  exact fromEven_intoEven y

theorem retractYX_eq_of_deleted {j : Address} (hj : j ∉ evenPaths) {x y : X}
    (hx : x.val.val.2 j ≠ 0) (hy : y.val.val.2 j ≠ 0) :
    retractYX x = retractYX y := by
  apply congrArg fromEven
  apply Subtype.ext
  exact spec.project_eq_of_deleted evenPaths (fun _ _ h => evenPaths_downward h) hj hx hy

theorem not_mem_range_embedYX_iff (x : X) :
    x ∉ range embedYX ↔ ∃ j ∉ evenPaths, x.val.val.2 j ≠ 0 := by
  constructor
  · intro hx
    by_contra! h
    let z : spec.Pruned evenPaths := ⟨x.val, h⟩
    apply hx
    refine ⟨fromEven z, Subtype.ext ?_⟩
    change (intoEven (fromEven z)).val = z.val
    rw [intoEven_fromEven]
  · rintro ⟨j, hj, hx⟩ ⟨y, rfl⟩
    exact hx ((intoEven y).property j hj)

end OMA.Mo144221.Forest.Example

open Set
open scoped Classical BigOperators

namespace OMA.Mo144221.Forest.Example

private theorem edge_net (i : Address) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset Y, (∀ v, ∃ z ∈ t, dist (spec.edge i v) z < r) ∧
      (t.card : ℝ) * r ≤ i.weight + r := by
  let N : ℕ := ⌊i.weight / r⌋₊
  have hgrid (k : Fin (N + 1)) : (k.val : ℝ) * r ∈ Icc 0 i.weight := by
    refine ⟨by positivity, (le_div_iff₀ hr).mp ?_⟩
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans (Nat.floor_le (div_nonneg i.weight_pos.le hr.le))
  let center (k : Fin (N + 1)) : Y := spec.edge i ⟨k.val * r, hgrid k⟩
  let t : Finset Y := Finset.univ.image center
  refine ⟨t, ?_, ?_⟩
  · intro v
    let k := ⌊(v.val : ℝ) / r⌋₊
    have hk : k ≤ N := Nat.floor_le_floor (div_le_div_of_nonneg_right v.property.2 hr.le)
    let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    refine ⟨center j, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    change dist (spec.edge i v) (spec.edge i _) < r
    rw [edge_isometry i |>.dist_eq, Subtype.dist_eq, Real.dist_eq]
    change |v.val - (k : ℝ) * r| < r
    have hl : (k : ℝ) * r ≤ v.val := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg v.property.1 hr.le))
    have hu : v.val < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · have ht : t.card ≤ N + 1 := Finset.card_image_le.trans (by simp)
    have ht' : (t.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast ht
    have hN : (N : ℝ) * r ≤ i.weight := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg i.weight_pos.le hr.le))
    calc
      (t.card : ℝ) * r ≤ ((N : ℝ) + 1) * r := mul_le_mul_of_nonneg_right ht' hr.le
      _ ≤ i.weight + r := by linarith

private theorem sum_weights_le_two (s : Finset Address) : ∑ i ∈ s, i.weight ≤ 2 := by
  let w (n : ℕ) := (2⁻¹ : ℝ) ^ n
  have hw : Summable w := by simpa only [w, one_div] using summable_geometric_two
  have ht : ∑' n, w n = 2 := by simpa only [w, one_div] using tsum_geometric_two
  calc
    ∑ i ∈ s, i.weight = ∑ n ∈ s.image Encodable.encode, w n := by
      rw [Finset.sum_image (fun _ _ _ _ h => Encodable.encode_injective h)]
      rfl
    _ ≤ 2 := ht ▸ hw.sum_le_tsum _ (fun _ _ => by unfold w; positivity)

theorem tail_small (q : ℝ) (hq : 0 < q) (N : ℕ)
    (hN : 16 / q ≤ (N : ℝ)) : 2 * (2⁻¹ : ℝ) ^ N < q / 8 := by
  have pow_bound (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
  have h : 16 / q < (2 : ℝ) ^ N := lt_of_lt_of_le (by linarith) (pow_bound N)
  have h' : 16 < (2 : ℝ) ^ N * q := (div_lt_iff₀ hq).mp h
  rw [inv_pow]
  have hp : 0 < (2 : ℝ) ^ N := by positivity
  rw [← div_eq_mul_inv, div_lt_iff₀ hp]
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  nlinarith only [h']

/-- Every subset of a graft fiber has small-radius nets with centers in that subset. -/
theorem fiber_linear_net (P : Set Y) (b : Square) (hP : ∀ y ∈ P, y.val.1 = b)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ t : Finset Y, (↑t : Set Y) ⊆ P ∧
      (∀ y ∈ P, ∃ z ∈ t, dist y z < q) ∧ (t.card : ℝ) * q ≤ 28 := by
  let r := q / 4
  have hr : 0 < r := by positivity
  let N : ℕ := ⌈16 / q⌉₊
  have hN : 16 / q ≤ (N : ℝ) := Nat.le_ceil _
  have hNupper : (N : ℝ) < 16 / q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNq : (N : ℝ) * q < 16 + q := by
    have h := (lt_div_iff₀ hq).mp
      (show (N : ℝ) - 1 < 16 / q by linarith)
    linarith
  let K : Finset Address := (Finset.range N).preimage Encodable.encode
    Encodable.encode_injective.injOn
  have hK (i : Address) : i ∈ K ↔ Encodable.encode i < N :=
    Finset.mem_preimage.trans Finset.mem_range
  have hKcard : K.card ≤ N := by
    rw [Finset.card_preimage]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
  choose nets covers bounds using fun i => edge_net i hr
  let s : Finset Y := insert (spec.base b) (K.biUnion nets)
  have hs : ∀ y ∈ P, ∃ z ∈ s, dist y z < q / 2 := by
    intro y hy
    obtain ⟨z, hzy, hagree, hz⟩ := spec.exists_edge_agrees y (↑K : Set Address) K.finite_toSet
    have hd : dist y z < q / 8 :=
      (distance_le_of_agree y z hzy.symm N (fun i hi => (hagree i ((hK i).mpr hi)).symm)).trans_lt
        (tail_small q hq N hN)
    rcases hz with he | ⟨i, hi, v, rfl⟩
    · rw [he, hP y hy] at hd
      exact ⟨_, Finset.mem_insert_self _ _, by linarith⟩
    · obtain ⟨w, hw, hdist⟩ := covers i v
      exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi, hw⟩),
        (dist_triangle y (spec.edge i v) w).trans_lt (by dsimp only [r] at hdist; linarith)⟩
  let occupied := s.filter fun z => ∃ y ∈ P, dist y z < q / 2
  have hOcc (z : occupied) : ∃ y ∈ P, dist y z.val < q / 2 :=
    (Finset.mem_filter.mp z.property).2
  let chooseCenter (z : occupied) : Y := (hOcc z).choose
  let t := occupied.attach.image chooseCenter
  refine ⟨t, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hOcc w).choose_spec.1
  · intro y hy
    obtain ⟨z, hz, hd⟩ := hs y hy
    let v : occupied := ⟨z, Finset.mem_filter.mpr ⟨hz, y, hy, hd⟩⟩
    have hv : dist (chooseCenter v) z < q / 2 := (hOcc v).choose_spec.2
    refine ⟨chooseCenter v, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    have ht := dist_triangle_right y (chooseCenter v) z
    linarith
  · have ht : t.card ≤ s.card := by
      calc
        t.card ≤ occupied.attach.card := Finset.card_image_le
        _ = occupied.card := Finset.card_attach
        _ ≤ s.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : t.card ≤ 1 + ∑ i ∈ K, (nets i).card := by
      calc
        t.card ≤ s.card := ht
        _ ≤ (K.biUnion nets).card + 1 := Finset.card_insert_le _ _
        _ ≤ 1 + ∑ i ∈ K, (nets i).card := by
          rw [add_comm 1]
          exact Nat.add_le_add_right Finset.card_biUnion_le 1
    have hc : (t.card : ℝ) ≤ 1 + ∑ i ∈ K, ((nets i).card : ℝ) := by exact_mod_cast hcard
    have hk : (K.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKcard
    have htotal : (t.card : ℝ) * r ≤ r + (2 + (K.card : ℝ) * r) := calc
      (t.card : ℝ) * r ≤ (1 + ∑ i ∈ K, ((nets i).card : ℝ)) * r :=
        mul_le_mul_of_nonneg_right hc hr.le
      _ = r + ∑ i ∈ K, ((nets i).card : ℝ) * r := by
        rw [add_mul, one_mul, Finset.sum_mul]
      _ ≤ r + ∑ i ∈ K, (i.weight + r) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ => bounds i)
      _ ≤ r + (2 + (K.card : ℝ) * r) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (add_le_add (sum_weights_le_two K) le_rfl)
    have hkq := mul_le_mul_of_nonneg_right hk hq.le
    dsimp only [r] at htotal
    linarith

end OMA.Mo144221.Forest.Example

open Set OMA.S_mo_144221
open scoped Classical

namespace OMA.Mo144221.Forest.Example

noncomputable def YSquare : Square → Y := spec.base

noncomputable def XSquare (b : Square) : X := ⟨spec.base b, fun _ _ => rfl⟩

noncomputable def retractXY : Y → X :=
  spec.prune terminalPaths (fun _ _ h => terminalPaths_downward h)

private def sectors (M : Set Address) (n : ℕ) : Set Y :=
  {y | ∃ i ∉ M, Encodable.encode i = n ∧ y.val.2 i ≠ 0}

private theorem exists_sector {M : Set Address} {y : Y} {n : ℕ} (hy : y ∈ sectors M n) :
    ∃ i ∉ M, y.val.2 i ≠ 0 ∧ ∀ z ∈ sectors M n, z.val.2 i ≠ 0 := by
  obtain ⟨i, hi, henc, hiy⟩ := hy
  refine ⟨i, hi, hiy, ?_⟩
  rintro z ⟨j, _, hej, hjz⟩
  have h : j = i := Encodable.encode_injective (hej.trans henc.symm)
  simpa only [h] using hjz

private theorem sector_net {M : Set Address} {n : ℕ} (P : Set Y) (hsub : P ⊆ sectors M n)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ t : Finset Y, (↑t : Set Y) ⊆ P ∧
      (∀ y ∈ P, ∃ z ∈ t, dist y z < q) ∧ (t.card : ℝ) * q ≤ 28 := by
  rcases P.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · subst P
    exact ⟨∅, by simp, by simp, by norm_num⟩
  · obtain ⟨i, _, _, hall⟩ := exists_sector (hsub hy)
    exact fiber_linear_net P (spec.root i) (fun z hz => (z.property.2 i (hall z (hsub hz))).1) hq hq1

private theorem centered_net_subtype {p : Y → Prop} (P : Set {y // p y}) {q C : ℝ}
    (h : ∃ t : Finset Y, (↑t : Set Y) ⊆ Subtype.val '' P ∧
      (∀ y ∈ Subtype.val '' P, ∃ z ∈ t, dist y z < q) ∧ (t.card : ℝ) * q ≤ C) (hq : 0 < q) :
    ∃ s : Finset {y // p y}, (↑s : Set {y // p y}) ⊆ P ∧
      (∀ y ∈ P, ∃ z ∈ s, dist y z < q) ∧ (s.card : ℝ) * q ≤ C := by
  obtain ⟨t, ht, hcover, hcard⟩ := h
  have he (z : t) : ∃ y ∈ P, y.val = z.val := ht z.property
  let lift (z : t) := (he z).choose
  let s := t.attach.image lift
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact (he u).choose_spec.1
  · intro y hy
    obtain ⟨z, hz, hd⟩ := hcover y.val (mem_image_of_mem _ hy)
    let u : t := ⟨z, hz⟩
    refine ⟨lift u, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    change dist y.val (lift u).val < q
    rw [(he u).choose_spec.2]
    exact hd
  · have hs : s.card ≤ t.card := Finset.card_image_le.trans_eq Finset.card_attach
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hq.le).trans hcard

theorem matchXY (d : X → X → ℝ) (hd : IsMetric d) (ht : InducesTopology d) :
    ∃ e : Y → Y → ℝ, IsMetric e ∧ InducesTopology e ∧
      ∀ h : ℝ → ℝ, h 0 = 0 → L d h = L e h := by
  refine OMA.Mo144221.MetricComparison.matching_metric_of_retraction
    (Subtype.val : X → Y) retractXY (spec.prune_leftInverse _ _)
    continuous_subtype_val (spec.continuous_prune _ _) (sectors terminalPaths) ?_ ?_ d hd ht ?_
  · intro y hy
    rw [spec.complement_pruned] at hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨hM, hiy⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨Encodable.encode i, i, hM, rfl, hiy⟩
  · intro n
    refine ⟨28, by norm_num, fun q hq hq1 => ?_⟩
    obtain ⟨s, hs, hcover, hcard⟩ := sector_net (sectors terminalPaths n) Subset.rfl hq hq1
    refine ⟨s, fun y hy => ?_, hcard⟩
    obtain ⟨z, hz, hd⟩ := hcover y hy
    obtain ⟨i, hi, hiy, hall⟩ := exists_sector hy
    exact ⟨z, hz, spec.prune_eq_of_deleted _ _ hi hiy (hall z (hs hz)), hd⟩
  · intro h hzero hfin
    exact OMA.Mo144221.Square.small_ratio_of_square XSquare
      (spec.continuous_base.subtype_mk _) (fun _ _ hb => spec.base_injective (congrArg Subtype.val hb))
      d hd ht h hzero hfin

theorem matchYX (d : Y → Y → ℝ) (hd : IsMetric d) (ht : InducesTopology d) :
    ∃ e : X → X → ℝ, IsMetric e ∧ InducesTopology e ∧
      ∀ h : ℝ → ℝ, h 0 = 0 → L d h = L e h := by
  have : CompactSpace X := compactX
  let P (n : ℕ) : Set X := Subtype.val ⁻¹' sectors evenPaths n
  refine OMA.Mo144221.MetricComparison.matching_metric_of_retraction embedYX retractYX retractYX_embedYX
    continuous_embedYX continuous_retractYX P ?_ ?_ d hd ht ?_
  · intro x hx
    obtain ⟨i, hi, hix⟩ := (not_mem_range_embedYX_iff x).mp hx
    exact mem_iUnion.mpr ⟨Encodable.encode i, i, hi, rfl, hix⟩
  · intro n
    refine ⟨28, by norm_num, fun q hq hq1 => ?_⟩
    have hsub : Subtype.val '' P n ⊆ sectors evenPaths n := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    obtain ⟨s, hs, hcover, hcard⟩ := centered_net_subtype (P n)
      (sector_net (Subtype.val '' P n) hsub hq hq1) hq
    refine ⟨s, fun y hy => ?_, hcard⟩
    obtain ⟨z, hz, hd⟩ := hcover y hy
    have hy' : y.val ∈ sectors evenPaths n := hy
    obtain ⟨j, hj, hjy, hall⟩ := exists_sector hy'
    exact ⟨z, hz, retractYX_eq_of_deleted hj hjy (hall _ (hs hz)), hd⟩
  · intro h hzero hfin
    exact OMA.Mo144221.Square.small_ratio_of_square YSquare spec.continuous_base spec.base_injective
      d hd ht h hzero hfin

end OMA.Mo144221.Forest.Example

open Set
open scoped Classical

namespace OMA.Mo144221.Forest.Example

private theorem edge_coord (i : Address) (t : Icc 0 i.weight) :
    (spec.edge i t).val.2 i = t.val := by simp [GraftSpec.edge]

private theorem base_mem_pruned (M : Set Address) (b : Square) :
    ∀ j ∉ M, (spec.base b).val.2 j = 0 := fun _ _ => rfl

private theorem edge_mem_pruned {M : Set Address}
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M)
    {i : Address} (hi : i ∈ M) (t : Icc 0 i.weight) :
    ∀ j ∉ M, (spec.edge i t).val.2 j = 0 := by
  intro j hj
  have hji : ¬ j ≤ i := fun h => hj (hM h hi)
  simp [GraftSpec.edge, show j ≠ i from fun h => hji h.le,
    show ¬ j < i from fun h => hji h.le]

private theorem root_start (n : ℕ) :
    spec.edge ⟨n, []⟩ ⟨0, ⟨le_rfl, (Address.weight_pos _).le⟩⟩ =
      spec.base (TopologicalSpace.denseSeq Square n) := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j => ?_)
  have hn : ¬ j < (⟨n, []⟩ : Address) := by
    intro h
    have hh := Address.lt_length h
    simp at hh
  by_cases h : j = (⟨n, []⟩ : Address) <;> simp [GraftSpec.edge, GraftSpec.base, h, hn]

private theorem interior_edge_mem {U : Set Y} (hU : IsOpen U) (i : Address)
    (t : Icc 0 i.weight) (ht : spec.edge i t ∈ U) :
    ∃ u : Icc 0 i.weight, u.val ∈ Ioo 0 i.weight ∧ spec.edge i u ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ ht
  have htcl : t.val ∈ closure (Ioo 0 i.weight) := by
    rw [closure_Ioo i.weight_pos.ne]
    exact t.property
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp htcl ε hε
  let v : Icc 0 i.weight := ⟨u, Ioo_subset_Icc_self hu⟩
  refine ⟨v, hu, hball ?_⟩
  change dist (spec.edge i v) (spec.edge i t) < ε
  calc
    dist (spec.edge i v) (spec.edge i t) = dist v t := (edge_isometry i).dist_eq v t
    _ = dist t.val u := dist_comm _ _
    _ < ε := hd

private theorem exists_open_edge {M : Set Address}
    (hM : ∀ ⦃i j⦄, j ≤ i → i ∈ M → j ∈ M) (hroot : ∀ n, (⟨n, []⟩ : Address) ∈ M)
    {U : Set Y} (hU : IsOpen U) {x : Y} (hx : x ∈ U) (hxM : ∀ j ∉ M, x.val.2 j = 0) :
    ∃ i ∈ M, ∃ t : Icc 0 i.weight, t.val ∈ Ioo 0 i.weight ∧ spec.edge i t ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hx
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / ε)
  let K := {i : Address | Encodable.encode i < N}
  have hK : K.Finite := by
    have he : K = Encodable.encode ⁻¹' (↑(Finset.range N) : Set ℕ) := by
      ext i
      exact Finset.mem_range.symm
    rw [he]
    exact (Finset.range N).finite_toSet.preimage Encodable.encode_injective.injOn
  obtain ⟨y, hbase, hagree, hy⟩ := spec.exists_edge_agrees x (K ∩ M) (hK.inter_of_left _)
  have hyM : ∀ j ∉ M, y.val.2 j = 0 := by
    rcases hy with rfl | ⟨i, hi, t, rfl⟩
    · exact base_mem_pruned _ _
    · exact edge_mem_pruned hM hi.2 t
  have hmatching (i : Address) (hi : Encodable.encode i < N) : x.val.2 i = y.val.2 i := by
    by_cases h : i ∈ M
    · exact (hagree i ⟨hi, h⟩).symm
    · rw [hxM i h, hyM i h]
  have hyU : y ∈ U := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact (distance_le_of_agree x y hbase.symm N hmatching).trans_lt
      ((tail_small ε hε N hN.le).trans (by linarith)))
  rcases hy with rfl | ⟨i, hi, t, rfl⟩
  · have hopen : IsOpen (spec.base ⁻¹' U) := hU.preimage spec.continuous_base
    obtain ⟨_, hb, n, rfl⟩ := dense_iff_inter_open.mp
      (TopologicalSpace.denseRange_denseSeq Square) _ hopen ⟨x.val.1, hyU⟩
    have hstart : spec.edge ⟨n, []⟩ ⟨0, ⟨le_rfl, (Address.weight_pos _).le⟩⟩ ∈ U := by
      rwa [root_start]
    obtain ⟨v, hv, hvU⟩ := interior_edge_mem hU ⟨n, []⟩ _ hstart
    exact ⟨_, hroot n, v, hv, hvU⟩
  · obtain ⟨v, hv, hvU⟩ := interior_edge_mem hU i t hyU
    exact ⟨i, hi.2, v, hv, hvU⟩

private noncomputable def attachParam (i : Address) (t : Ioo (0 : ℝ) 1) : Icc 0 i.weight :=
  ⟨i.weight * t.val, ⟨mul_nonneg i.weight_pos.le t.property.1.le,
    mul_le_of_le_one_right i.weight_pos.le t.property.2.le⟩⟩

private theorem child_start (i : Address) (n k : ℕ) :
    spec.edge (i.child n k) ⟨0, ⟨le_rfl, (Address.weight_pos _).le⟩⟩ =
      spec.edge i (attachParam i (locations n)) := by
  refine (Address.edge_child_start (TopologicalSpace.denseSeq Square) locations i n k).trans ?_
  exact congrArg (spec.edge i) (Subtype.ext (Address.attach_child locations i n k))

private theorem find_child_start {U : Set Y} (hU : IsOpen U) (i : Address)
    (t : Icc 0 i.weight) (ht : t.val ∈ Ioo 0 i.weight) (htU : spec.edge i t ∈ U) :
    ∃ n, ∀ k, spec.edge (i.child n k) ⟨0, ⟨le_rfl, (Address.weight_pos _).le⟩⟩ ∈ U := by
  let f := spec.edge i ∘ attachParam i
  have hf : Continuous f := (spec.continuous_edge i).comp
    ((continuous_const.mul continuous_subtype_val).subtype_mk _)
  have hUo : IsOpen (f ⁻¹' U) := hU.preimage hf
  let s : Ioo (0 : ℝ) 1 := ⟨t.val / i.weight,
    ⟨div_pos ht.1 i.weight_pos, (div_lt_one i.weight_pos).mpr ht.2⟩⟩
  have hst : attachParam i s = t :=
    Subtype.ext (by dsimp [attachParam, s]; rw [mul_comm, div_mul_cancel₀ _ i.weight_pos.ne'])
  have hs : s ∈ f ⁻¹' U := by
    change spec.edge i (attachParam i s) ∈ U
    rwa [hst]
  obtain ⟨_, hn, n, rfl⟩ := dense_iff_inter_open.mp dense_locations _ hUo ⟨s, hs⟩
  exact ⟨n, fun k => (child_start i n k).symm ▸ hn⟩

private theorem terminal_of_not_even {i : Address} (hi : i ∉ evenPaths) :
    ∀ j, i < j → j ∉ terminalPaths := by
  intro j hij hj
  have hlen := Address.lt_length hij
  have hpre : i.steps <+: j.steps.take (j.steps.length - 1) := by
    apply List.prefix_iff_eq_take.mpr
    rw [List.take_take, min_eq_left (by omega)]
    exact List.prefix_iff_eq_take.mp ((Address.le_iff _ _).mp hij.le).2
  exact hi (fun s hs => hj s (hpre.sublist.subset hs))

private theorem terminal_child_mem {i : Address} (hi : i ∈ evenPaths) (n : ℕ) :
    i.child n 1 ∈ terminalPaths := by
  intro s hs
  change s ∈ (i.steps ++ [(n, 1)]).take ((i.steps ++ [(n, 1)]).length - 1) at hs
  simpa using hi s (by simpa [List.take_append] using hs)

private theorem terminal_child_not_even (i : Address) (n : ℕ) :
    i.child n 1 ∉ evenPaths := by
  intro h
  have he : Even (1 : ℕ) := h (n, 1) (by simp [Address.child])
  norm_num at he

/-- Each nonempty open set of the pruned forest contains an open set that
embeds continuously into the line. -/
theorem open_lineX (U : Set X) (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∃ g : W → ℝ, Continuous g ∧ Function.Injective g := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨i, hi, t, ht, hit⟩ := exists_open_edge
    (fun _ _ h => terminalPaths_downward h) (fun n => by simp [terminalPaths])
    hV hx x.property
  have terminal : ∃ j ∈ terminalPaths, j ∉ evenPaths ∧
      ∃ u : Icc 0 j.weight, u.val ∈ Ioo 0 j.weight ∧ spec.edge j u ∈ V := by
    by_cases he : i ∈ evenPaths
    · obtain ⟨n, hn⟩ := find_child_start hV i t ht hit
      obtain ⟨v, hv, hvV⟩ := interior_edge_mem hV (i.child n 1) _ (hn 1)
      exact ⟨_, terminal_child_mem he n, terminal_child_not_even i n, v, hv, hvV⟩
    · exact ⟨i, hi, he, t, ht, hit⟩
  obtain ⟨j, hj, hje, u, hu, huV⟩ := terminal
  let W := (Subtype.val : X → Y) ⁻¹' V ∩ {y | y.val.val.2 j ≠ 0}
  have hW : IsOpen W := (hV.preimage continuous_subtype_val).inter
    (isClosed_singleton.isOpen_compl.preimage ((spec.continuous_coord j).comp continuous_subtype_val))
  let p : X := ⟨spec.edge j u, edge_mem_pruned (fun _ _ h => terminalPaths_downward h) hj u⟩
  have hpW : p ∈ W := ⟨huV, by change (spec.edge j u).val.2 j ≠ 0; rw [edge_coord]; exact hu.1.ne'⟩
  refine ⟨W, hW, ⟨p, hpW⟩, inter_subset_left,
    fun y => y.val.val.val.2 j, ?_, ?_⟩
  · exact (spec.continuous_coord j).comp (continuous_subtype_val.comp continuous_subtype_val)
  · intro a b hab
    have ha := spec.eq_edge_of_no_above a.property.2
      (fun k hk => a.val.property k (terminal_of_not_even hje k hk))
    have hb := spec.eq_edge_of_no_above b.property.2
      (fun k hk => b.val.property k (terminal_of_not_even hje k hk))
    apply Subtype.ext
    apply Subtype.ext
    exact ha.trans ((congrArg (spec.edge j) (Subtype.ext hab)).trans hb.symm)

private theorem child_incomparable (i : Address) (n : ℕ) {k l : Fin 3} (h : k ≠ l) :
    ¬ (i.child n k.val ≤ i.child n l.val ∨ i.child n l.val ≤ i.child n k.val) := by
  have neq : i.child n k.val ≠ i.child n l.val := by
    intro he
    apply h
    apply Fin.ext
    have hs := congrArg Address.steps he
    change i.steps ++ [(n, k.val)] = i.steps ++ [(n, l.val)] at hs
    simpa using hs
  have hn {a b : Address} (hab : a < b) : a.steps.length < b.steps.length :=
    Address.lt_length hab
  rintro (hle | hle)
  · have hh := hn (lt_of_le_of_ne hle neq)
    simp [Address.child] at hh
  · have hh := hn (lt_of_le_of_ne hle neq.symm)
    simp [Address.child] at hh

/-- Three distinct children at a common attachment point give a tripod in
every nonempty open set of the full forest. -/
theorem no_lineY (U : Set Y) (hU : IsOpen U) (hUn : U.Nonempty)
    (g : U → ℝ) (hg : Continuous g) (hgi : Function.Injective g) : False := by
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨i, _, t, ht, hit⟩ := exists_open_edge
    (M := univ) (fun _ _ _ _ => mem_univ _) (fun _ => mem_univ _) hU hx (by simp)
  obtain ⟨n, hn⟩ := find_child_start hU i t ht hit
  let a (k : Fin 3) := i.child n k.val
  let start (k : Fin 3) : Icc 0 (a k).weight := ⟨0, ⟨le_rfl, (Address.weight_pos _).le⟩⟩
  have hstartU (k : Fin 3) : spec.edge (a k) (start k) ∈ U := hn k.val
  choose ε hε hball using fun k => Metric.isOpen_iff.mp hU _ (hstartU k)
  let δ (k : Fin 3) := min ((a k).weight / 2) (ε k / 2)
  have hδ (k : Fin 3) : 0 < δ k :=
    lt_min (by have := (a k).weight_pos; positivity) (by have := hε k; positivity)
  let parm (k : Fin 3) (s : unitInterval) : Icc 0 (a k).weight :=
    ⟨δ k * s.val, ⟨mul_nonneg (hδ k).le s.property.1,
      (mul_le_of_le_one_right (hδ k).le s.property.2).trans
        ((min_le_left _ _).trans (by have := (a k).weight_pos; linarith))⟩⟩
  have hparm0 (k : Fin 3) : parm k 0 = start k := Subtype.ext (by simp [parm, start])
  have hreach (k : Fin 3) (s : unitInterval) : spec.edge (a k) (parm k s) ∈ U := by
    apply hball k
    have he := (edge_isometry (a k)).dist_eq (parm k s) (start k)
    rw [Metric.mem_ball, he]
    change dist (δ k * s.val) (0 : ℝ) < ε k
    rw [Real.dist_eq]
    rw [sub_zero, abs_of_nonneg (mul_nonneg (hδ k).le s.property.1)]
    have hq : δ k ≤ ε k / 2 := min_le_right _ _
    have hm := mul_le_of_le_one_right (hδ k).le s.property.2
    linarith [hε k]
  let f (k : Fin 3) (s : unitInterval) : U := ⟨_, hreach k s⟩
  apply no_real_injection_of_tripod f ?_ ?_ ?_ ?_ g hg hgi
  · intro k
    exact ((spec.continuous_edge (a k)).comp
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)).subtype_mk _
  · intro k s t he
    have he' := spec.edge_injective _ (congrArg Subtype.val he)
    have hval : δ k * s.val = δ k * t.val := congrArg Subtype.val he'
    exact Subtype.ext (mul_left_cancel₀ (hδ k).ne' hval)
  · intro k
    apply Subtype.ext
    change spec.edge (a k) (parm k 0) = spec.edge (a 0) (parm 0 0)
    rw [hparm0, hparm0]
    change spec.edge (i.child n k.val) _ = spec.edge (i.child n 0) _
    exact (child_start i n k.val).trans (child_start i n 0).symm
  · intro k l hkl s t hs _ he
    have hx : 0 < s.val := lt_of_le_of_ne s.property.1 (fun h => hs (Subtype.ext h.symm))
    have hz : (spec.edge (a l) (parm l t)).val.2 (a k) = 0 := by
      have hcomp := child_incomparable i n hkl
      simp [GraftSpec.edge, show a k ≠ a l from fun h => hcomp (Or.inl h.le),
        show ¬ a k < a l from fun h => hcomp (Or.inl h.le)]
    have hcoord := congrArg (fun z : U => z.val.val.2 (a k)) he
    change (spec.edge (a k) (parm k s)).val.2 (a k) =
      (spec.edge (a l) (parm l t)).val.2 (a k) at hcoord
    rw [edge_coord, hz] at hcoord
    exact (mul_pos (hδ k) hx).ne' hcoord

theorem no_open_homeomorph (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (hUn : U.Nonempty) (_hVn : V.Nonempty) : ¬ Nonempty (U ≃ₜ V) := by
  rintro ⟨e⟩
  obtain ⟨W, hW, hWn, hWU, g, hg, hgi⟩ := open_lineX U hU hUn
  let S : Set U := Subtype.val ⁻¹' W
  let T : Set Y := Subtype.val '' (e '' S)
  have hT : IsOpen T :=
    hV.isOpenMap_subtype_val _ (e.isOpenMap _ (hW.preimage continuous_subtype_val))
  obtain ⟨x, hx⟩ := hWn
  have hTn : T.Nonempty := ⟨(e ⟨x, hWU hx⟩).val, mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  have hTV : T ⊆ V := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  let v (y : T) : V := ⟨y.val, hTV y.property⟩
  have hv : Continuous v := continuous_subtype_val.subtype_mk _
  have hs (y : T) : (e.symm (v y)).val ∈ W := by
    obtain ⟨z, hz, hzy⟩ := y.property
    obtain ⟨w, hw, rfl⟩ := hz
    have he : v y = e w := Subtype.ext hzy.symm
    change w.val ∈ W at hw
    rwa [he, e.symm_apply_apply]
  let f (y : T) : W := ⟨(e.symm (v y)).val, hs y⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp (e.symm.continuous.comp hv)).subtype_mk _
  have hfi : Function.Injective f := by
    intro y z he
    have hval : (f y).val = (f z).val := congrArg (Subtype.val : W → X) he
    have hs' : e.symm (v y) = e.symm (v z) := Subtype.ext hval
    exact Subtype.ext (congrArg (Subtype.val : V → Y) (e.symm.injective hs'))
  exact no_lineY T hT hTn (g ∘ f) (hg.comp hf) (hgi.comp hfi)

end OMA.Mo144221.Forest.Example

open OMA.Mo144221.Forest.Example in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144221.main) := by
  intro h
  have : CompactSpace X := compactX
  have : CompactSpace Y := compactY
  have : ConnectedSpace X := connectedX
  have : ConnectedSpace Y := connectedY
  have : LocallyConnectedSpace X := locallyConnectedX
  have : LocallyConnectedSpace Y := locallyConnectedY
  have hx (d : X → X → ℝ) (hd : OMA.S_mo_144221.IsMetric d)
      (ht : OMA.S_mo_144221.InducesTopology d) := matchXY d hd ht
  have hy (d : Y → Y → ℝ) (hd : OMA.S_mo_144221.IsMetric d)
      (ht : OMA.S_mo_144221.InducesTopology d) := matchYX d hd ht
  obtain ⟨U, V, hU, hV, hUn, hVn, he⟩ := h X Y
    (fun d hd ht => by
      obtain ⟨e, he, hte, hl⟩ := hx d hd ht
      exact ⟨e, he, hte, fun g _ _ hz _ => hl g hz⟩)
    (fun d hd ht => by
      obtain ⟨e, he, hte, hl⟩ := hy d hd ht
      exact ⟨e, he, hte, fun g _ _ hz _ => hl g hz⟩)
  exact no_open_homeomorph U V hU hV hUn hVn he
