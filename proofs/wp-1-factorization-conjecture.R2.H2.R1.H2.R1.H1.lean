import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1

-- Step H1 of wp-1-factorization-conjecture.R2.H2.R1.H2.R1: the near-bipartite case.
-- Proof: pair each inside edge of A with one of its complement and extend the pair to a perfect matching
-- by cross edges (Hall from minimum degree, invariant 2·crossdeg ≥ n + inside pairs); when no inside edge
-- is left the graph is regular bipartite and König's theorem finishes (Hall from integer weights).
-- ===== Hall =====

open Finset

namespace TwoClique

/-- Hall's theorem from a "fractional perfect matching" with integer weights: if every row of a
non-negative integer weight matrix sums to `R > 0`, every column sums to at most `R`, and weights are
supported on the allowed pairs, then there is an injective choice of allowed values. -/
theorem hall_of_weights {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → Finset κ) (w : ι → κ → ℕ) (R : ℕ) (hR : 0 < R)
    (hrow : ∀ i, ∑ γ, w i γ = R) (hcol : ∀ γ, ∑ i, w i γ ≤ R)
    (hsupp : ∀ i γ, 0 < w i γ → γ ∈ t i) :
    ∃ f : ι → κ, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  refine (all_card_le_biUnion_card_iff_exists_injective t).mp ?_
  intro s
  set N := s.biUnion t
  have h1 : s.card * R = ∑ i ∈ s, ∑ γ ∈ N, w i γ := by
    rw [card_eq_sum_ones, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [one_mul, ← hrow i]
    symm
    refine sum_subset (subset_univ _) fun γ _ hγ => ?_
    by_contra hne
    exact hγ (mem_biUnion.2 ⟨i, hi, hsupp i γ (Nat.pos_of_ne_zero hne)⟩)
  have h2 : ∑ i ∈ s, ∑ γ ∈ N, w i γ ≤ N.card * R := by
    rw [sum_comm, card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun γ _ => ?_
    rw [one_mul]
    exact (sum_le_sum_of_subset (subset_univ s)).trans (hcol γ)
  exact Nat.le_of_mul_le_mul_right (h1 ▸ h2) hR

end TwoClique
-- ===== NB0 =====

namespace TwoClique

open SimpleGraph in
lemma coloring_of_pair' {V α : Type*} (G : SimpleGraph V) (c : V → V → α) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z) :
    Nonempty (G.lineGraph.Coloring α) := by
  refine ⟨Coloring.mk (fun e => Sym2.lift ⟨c, hs⟩ e.val) ?_⟩
  rintro ⟨e1, h1⟩ ⟨e2, h2⟩ hadj heq
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  simp only [Sym2.lift_mk] at heq
  obtain rfl := hc v y z h1 h2 heq
  exact hne rfl

end TwoClique
-- ===== NB1 =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Hall from minimum degree: a bipartite relation between `A'` and `B'` (same size `m`) in which every
vertex has at least `m / 2` neighbours on the other side has a perfect matching. -/
theorem pm_of_min_degree (R : SimpleGraph W) [DecidableRel R.Adj] (A' B' : Finset W)
    (hcard : A'.card = B'.card)
    (hA : ∀ a ∈ A', A'.card ≤ 2 * (B'.filter (R.Adj a)).card)
    (hB : ∀ b ∈ B', B'.card ≤ 2 * (A'.filter (R.Adj b)).card) :
    ∃ f : {a // a ∈ A'} → W, Function.Injective f ∧ ∀ a, f a ∈ B' ∧ R.Adj a (f a) := by
  classical
  let t : {a // a ∈ A'} → Finset W := fun a => B'.filter (R.Adj a.1)
  obtain ⟨f, hfi, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro S
    by_cases hS : 2 * S.card ≤ A'.card
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · have h1 := hA a.1 a.2
        have h2 : t a ⊆ S.biUnion t := subset_biUnion_of_mem t ha
        have h3 : (B'.filter (R.Adj a.1)).card ≤ (S.biUnion t).card := card_le_card h2
        omega
    · push Not at hS
      have hfull : B' ⊆ S.biUnion t := by
        intro b hb
        have hnb := hB b hb
        -- the neighbours of b in A' and the vertices of S intersect (pigeonhole inside A')
        have hSimg : (S.map (Function.Embedding.subtype _)).card = S.card := card_map _
        have hsub1 : S.map (Function.Embedding.subtype _) ⊆ A' := by
          intro x hx; obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2
        have hsub2 : A'.filter (R.Adj b) ⊆ A' := filter_subset _ _
        obtain ⟨x, hx⟩ : ((S.map (Function.Embedding.subtype _)) ∩ A'.filter (R.Adj b)).Nonempty := by
          rw [← card_pos]
          have := card_union_add_card_inter (S.map (Function.Embedding.subtype _))
            (A'.filter (R.Adj b))
          have := card_le_card (union_subset hsub1 hsub2)
          omega
        rw [mem_inter] at hx
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hx.1
        rw [mem_biUnion]
        exact ⟨y, hy, mem_filter.2 ⟨hb, (mem_filter.1 hx.2).2.symm⟩⟩
      have := card_le_card hfull
      have hSA : S.card ≤ A'.card := by
        have := card_le_univ S; simpa using this
      omega)
  exact ⟨f, hfi, fun a => ⟨(mem_filter.1 (hft a)).1, (mem_filter.1 (hft a)).2⟩⟩

/-- König, one step: a regular bipartite graph (sides `A`, `Aᶜ` of equal size) of positive degree has a
perfect matching, given as an injection of `A` into `Aᶜ` along edges. -/
theorem pm_of_regular_bipartite (R : SimpleGraph W) [DecidableRel R.Adj] (A : Finset W) {r : ℕ}
    (hr : 0 < r) (hreg : R.IsRegularOfDegree r) (hbip : ∀ x y, R.Adj x y → (x ∈ A ↔ y ∉ A)) :
    ∃ f : {a // a ∈ A} → W, Function.Injective f ∧ ∀ a, f a ∉ A ∧ R.Adj a (f a) := by
  classical
  let t : {a // a ∈ A} → Finset W := fun a => Aᶜ.filter (R.Adj a.1)
  let w : {a // a ∈ A} → W → ℕ := fun a y => if R.Adj a.1 y then 1 else 0
  have hrow : ∀ a, ∑ y, w a y = r := by
    intro a
    simp only [w]
    rw [sum_boole, ← hreg a.1, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine congrArg card ?_; ext y; simp
  have hcol : ∀ y, ∑ a, w a y ≤ r := by
    intro y
    simp only [w]
    rw [sum_boole]
    calc (univ.filter (fun a : {a // a ∈ A} => R.Adj a.1 y)).card
        ≤ (R.neighborFinset y).card := by
          rw [← card_map (Function.Embedding.subtype _)]
          refine card_le_card fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
          rw [mem_filter] at hz
          simpa using hz.2.symm
      _ = r := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg y]
  have hsupp : ∀ a y, 0 < w a y → y ∈ t a := by
    intro a y h
    simp only [w] at h
    split_ifs at h with hy
    · exact mem_filter.2 ⟨mem_compl.2 ((hbip _ _ hy).1 a.2), hy⟩
    · omega
  obtain ⟨f, hfi, hft⟩ := hall_of_weights t w r hr hrow hcol hsupp
  exact ⟨f, hfi, fun a => ⟨mem_compl.1 (mem_filter.1 (hft a)).1,
    (mem_filter.1 (hft a)).2⟩⟩

end TwoClique
-- ===== NB2 =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `R` minus the perfect matching given by the involution `μ` -/
def delPM (R : SimpleGraph W) (μ : W → W) (hμ : ∀ x, μ (μ x) = x) : SimpleGraph W where
  Adj x y := R.Adj x y ∧ y ≠ μ x
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, hμ])⟩⟩
  loopless := ⟨fun x h => R.irrefl h.1⟩

/-- colourings with natural-number colours below `r` -/
def ColN (R : SimpleGraph W) (r : ℕ) : Prop :=
  ∃ c : W → W → ℕ, (∀ x y, c x y = c y x) ∧ (∀ x y, R.Adj x y → c x y < r) ∧
    (∀ v a b, R.Adj v a → R.Adj v b → c v a = c v b → a = b)

lemma delPM_regular (R : SimpleGraph W) [DecidableRel R.Adj] {r : ℕ} (hreg : R.IsRegularOfDegree (r + 1))
    (μ : W → W) (hμ : ∀ x, μ (μ x) = x) (hadj : ∀ x, R.Adj x (μ x))
    [DecidableRel (delPM R μ hμ).Adj] : (delPM R μ hμ).IsRegularOfDegree r := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (delPM R μ hμ).neighborFinset x = (R.neighborFinset x).erase (μ x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, mem_erase, SimpleGraph.mem_neighborFinset]
    show R.Adj x y ∧ y ≠ μ x ↔ y ≠ μ x ∧ R.Adj x y
    tauto
  rw [this, card_erase_of_mem (by simpa using hadj x), SimpleGraph.card_neighborFinset_eq_degree,
    hreg x]; rfl

lemma colN_of_delPM (R : SimpleGraph W) {r : ℕ} (μ : W → W) (hμ : ∀ x, μ (μ x) = x)
    (h : ColN (delPM R μ hμ) r) : ColN R (r + 1) := by
  obtain ⟨c, hs, hlt, hp⟩ := h
  refine ⟨fun x y => if y = μ x then r else c x y, ?_, ?_, ?_⟩
  · intro x y
    by_cases h1 : y = μ x
    · have h2 : x = μ y := by rw [h1, hμ]
      show (if y = μ x then r else c x y) = (if x = μ y then r else c y x)
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬ x = μ y := fun e => h1 (by rw [e, hμ])
      show (if y = μ x then r else c x y) = (if x = μ y then r else c y x)
      rw [if_neg h1, if_neg h2, hs x y]
  · intro x y hxy
    by_cases h1 : y = μ x
    · simp [h1]
    · simp only [h1, if_false]; have := hlt x y ⟨hxy, h1⟩; omega
  · intro v a b ha hb e
    by_cases h1 : a = μ v <;> by_cases h2 : b = μ v
    · rw [h1, h2]
    · simp only [h1, h2, if_true, if_false] at e
      have := hlt v b ⟨hb, h2⟩; omega
    · simp only [h1, h2, if_true, if_false] at e
      have := hlt v a ⟨ha, h1⟩; omega
    · simp only [h1, h2, if_false] at e
      exact hp v a b ⟨ha, h1⟩ ⟨hb, h2⟩ e

/-- partner function from a bijection `f : A' → B'` and an involution `τ` on the rest -/
noncomputable def mkPartner (A' : Finset W) (f : {a // a ∈ A'} → W) (τ : W → W) : W → W := by
  classical
  exact fun x => if hx : x ∈ A' then f ⟨x, hx⟩ else
    if h : ∃ a : {a // a ∈ A'}, f a = x then (Classical.choose h).1 else τ x

lemma mkPartner_spec (R : SimpleGraph W) (A' B' : Finset W) (f : {a // a ∈ A'} → W) (τ : W → W)
    (hfi : Function.Injective f) (hfB : ∀ a, f a ∈ B') (hdisj : Disjoint A' B')
    (hsurj : ∀ y ∈ B', ∃ a, f a = y) (hfR : ∀ a, R.Adj a.1 (f a))
    (hτ : ∀ x, x ∉ A' → x ∉ B' → τ x ∉ A' ∧ τ x ∉ B' ∧ τ (τ x) = x ∧ R.Adj x (τ x)) :
    (∀ x, mkPartner A' f τ (mkPartner A' f τ x) = x) ∧ (∀ x, R.Adj x (mkPartner A' f τ x)) := by
  classical
  have hnotA : ∀ a, f a ∉ A' := fun a h => Finset.disjoint_left.1 hdisj h (hfB a)
  have hB : ∀ y (hy : ∃ a, f a = y), f (Classical.choose hy) = y := fun y hy => Classical.choose_spec hy
  have hval : ∀ x, mkPartner A' f τ x =
      if hx : x ∈ A' then f ⟨x, hx⟩ else
        if h : ∃ a : {a // a ∈ A'}, f a = x then (Classical.choose h).1 else τ x := by
    intro x; unfold mkPartner; congr
  have case_A : ∀ x (hx : x ∈ A'), mkPartner A' f τ x = f ⟨x, hx⟩ := fun x hx => by
    rw [hval]; simp [hx]
  have case_B : ∀ x (hx : x ∉ A') (h : ∃ a : {a // a ∈ A'}, f a = x),
      mkPartner A' f τ x = (Classical.choose h).1 := fun x hx h => by
    rw [hval]; simp [hx, h]
  have case_R : ∀ x, x ∉ A' → (¬ ∃ a : {a // a ∈ A'}, f a = x) → mkPartner A' f τ x = τ x :=
    fun x hx h => by rw [hval]; simp [hx, h]
  constructor
  · intro x
    by_cases hx : x ∈ A'
    · rw [case_A x hx]
      have h : ∃ a : {a // a ∈ A'}, f a = f ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
      rw [case_B _ (hnotA _) h]
      have := hfi (hB _ h)
      rw [this]
    · by_cases h : ∃ a : {a // a ∈ A'}, f a = x
      · rw [case_B x hx h, case_A _ (Classical.choose h).2]
        exact hB x h
      · have hxB : x ∉ B' := fun hxB => h (hsurj x hxB)
        obtain ⟨h1, h2, h3, -⟩ := hτ x hx hxB
        rw [case_R x hx h]
        have h' : ¬ ∃ a : {a // a ∈ A'}, f a = τ x := fun ⟨a, ha⟩ => h2 (ha ▸ hfB a)
        rw [case_R _ h1 h', h3]
  · intro x
    by_cases hx : x ∈ A'
    · rw [case_A x hx]; exact hfR ⟨x, hx⟩
    · by_cases h : ∃ a : {a // a ∈ A'}, f a = x
      · rw [case_B x hx h]
        have := hfR (Classical.choose h)
        rw [hB x h] at this
        exact this.symm
      · have hxB : x ∉ B' := fun hxB => h (hsurj x hxB)
        rw [case_R x hx h]; exact (hτ x hx hxB).2.2.2

/-- an injection between equal-size finsets is onto -/
lemma surj_of_inj {A' B' : Finset W} (hcard : A'.card = B'.card) (f : {a // a ∈ A'} → W)
    (hfi : Function.Injective f) (hfB : ∀ a, f a ∈ B') : ∀ y ∈ B', ∃ a, f a = y := by
  classical
  have himg : (univ.image f) = B' := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hy; exact hfB a
    · rw [card_image_of_injective _ hfi, card_univ, Fintype.card_coe, hcard]
  intro y hy
  rw [← himg] at hy
  obtain ⟨a, -, rfl⟩ := mem_image.1 hy
  exact ⟨a, rfl⟩

/-- König's theorem for regular bipartite graphs with sides `A`, `Aᶜ` of equal size -/
theorem koenig (A : Finset W) (hA : A.card = Aᶜ.card) :
    ∀ r (R : SimpleGraph W) [DecidableRel R.Adj], R.IsRegularOfDegree r →
      (∀ x y, R.Adj x y → (x ∈ A ↔ y ∉ A)) → ColN R r := by
  intro r
  induction r with
  | zero =>
    intro R _ hreg _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun x y h => ?_, fun v a b ha _ _ => ?_⟩
    · have := hreg x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero] at this
      exact absurd (by simpa using h : y ∈ R.neighborFinset x) (by rw [this]; exact notMem_empty _)
    · have := hreg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero] at this
      exact absurd (by simpa using ha : a ∈ R.neighborFinset v) (by rw [this]; exact notMem_empty _)
  | succ r ih =>
    intro R _ hreg hbip
    classical
    obtain ⟨f, hfi, hf⟩ := pm_of_regular_bipartite R A (Nat.succ_pos r) hreg hbip
    have hfB : ∀ a, f a ∈ Aᶜ := fun a => mem_compl.2 (hf a).1
    obtain ⟨hinv, hadj⟩ := mkPartner_spec R A Aᶜ f id hfi hfB disjoint_compl_right
      (surj_of_inj hA f hfi hfB) (fun a => (hf a).2)
      (fun x hx hxB => absurd (mem_compl.2 hx) hxB)
    set μ := mkPartner A f id
    have hreg' := delPM_regular R hreg μ hinv hadj
    exact colN_of_delPM R μ hinv (ih (delPM R μ hinv) hreg' (fun x y h => hbip x y h.1))

end TwoClique
-- ===== NB3 =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- ordered pairs of adjacent vertices inside `S` -/
def inner (R : SimpleGraph W) [DecidableRel R.Adj] (S : Finset W) : ℕ :=
  ((S ×ˢ S).filter (fun p => R.Adj p.1 p.2)).card

/-- neighbours of `x` on the other side of `A | Aᶜ` -/
def cdeg (R : SimpleGraph W) [DecidableRel R.Adj] (A : Finset W) (x : W) : ℕ :=
  (univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A))).card

lemma cdeg_mem (R : SimpleGraph W) [DecidableRel R.Adj] {A : Finset W} {x : W} (hx : x ∈ A) :
    cdeg R A x = (Aᶜ.filter (R.Adj x)).card := by
  unfold cdeg; congr 1; ext y; simp [hx, and_comm]

lemma cdeg_not_mem (R : SimpleGraph W) [DecidableRel R.Adj] {A : Finset W} {x : W} (hx : x ∉ A) :
    cdeg R A x = (A.filter (R.Adj x)).card := by
  unfold cdeg; congr 1; ext y; simp [hx, and_comm]

lemma sum_deg_split (R : SimpleGraph W) [DecidableRel R.Adj] (S : Finset W) :
    ∑ x ∈ S, R.degree x = inner R S + ((S ×ˢ Sᶜ).filter (fun p => R.Adj p.1 p.2)).card := by
  unfold inner
  rw [card_filter, card_filter, sum_product, sum_product,
    ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right)]
  congr 1; ext y; simp only [mem_union, mem_filter, mem_compl,
    SimpleGraph.mem_neighborFinset]; tauto

lemma inner_eq (R : SimpleGraph W) [DecidableRel R.Adj] {r : ℕ} (hreg : R.IsRegularOfDegree r)
    {A : Finset W} (hA : A.card = Aᶜ.card) : inner R Aᶜ = inner R A := by
  have h1 := sum_deg_split R A
  have h2 := sum_deg_split R Aᶜ
  rw [sum_congr rfl fun x _ => hreg x] at h1 h2
  rw [sum_const, smul_eq_mul] at h1 h2
  have h3 : ((Aᶜ ×ˢ Aᶜᶜ).filter (fun p => R.Adj p.1 p.2)).card =
      ((A ×ˢ Aᶜ).filter (fun p => R.Adj p.1 p.2)).card := by
    rw [compl_compl]
    refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
    · simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · simpa using h
    · refine ⟨q.swap, ?_, by simp⟩
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩
  rw [hA] at h1
  omega

/-- The near-bipartite peeling theorem. -/
theorem peel (A : Finset W) (hA : A.card = Aᶜ.card) :
    ∀ r (R : SimpleGraph W) [DecidableRel R.Adj], R.IsRegularOfDegree r →
      (∀ x, A.card + inner R A ≤ 2 * cdeg R A x) → ColN R r := by
  intro r
  induction r with
  | zero =>
    intro R _ hreg _
    refine ⟨fun _ _ => 0, fun _ _ => rfl, fun x y h => ?_, fun v a b ha _ _ => ?_⟩
    · have := hreg x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero] at this
      exact absurd (by simpa using h : y ∈ R.neighborFinset x) (by rw [this]; exact notMem_empty _)
    · have := hreg v
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero] at this
      exact absurd (by simpa using ha : a ∈ R.neighborFinset v) (by rw [this]; exact notMem_empty _)
  | succ r ih =>
    intro R _ hreg hinv
    classical
    by_cases hI : inner R A = 0
    · -- bipartite: König
      have hIc : inner R Aᶜ = 0 := by rw [inner_eq R hreg hA]; exact hI
      refine koenig A hA (r + 1) R hreg fun x y hxy => ?_
      unfold inner at hI hIc
      rw [card_eq_zero, filter_eq_empty_iff] at hI hIc
      constructor
      · intro hx hy; exact hI (x := (x, y)) (mem_product.2 ⟨hx, hy⟩) hxy
      · intro hy; by_contra hx
        exact hIc (x := (x, y)) (mem_product.2 ⟨mem_compl.2 hx, mem_compl.2 hy⟩) hxy
    · -- an inside edge in A and one in Aᶜ
      obtain ⟨⟨a1, a2⟩, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero hI)
      rw [mem_filter, mem_product] at hp
      obtain ⟨⟨ha1, ha2⟩, h12⟩ := hp
      have hIc : 0 < inner R Aᶜ := by rw [inner_eq R hreg hA]; omega
      obtain ⟨⟨b1, b2⟩, hq⟩ := card_pos.1 hIc
      rw [mem_filter, mem_product] at hq
      obtain ⟨⟨hb1, hb2⟩, hb12⟩ := hq
      simp only at h12 hb12
      have hb1A : b1 ∉ A := mem_compl.1 hb1
      have hb2A : b2 ∉ A := mem_compl.1 hb2
      have ha12 : a1 ≠ a2 := R.ne_of_adj h12
      have hbb : b1 ≠ b2 := R.ne_of_adj hb12
      -- inner R A ≥ 2
      have hI2 : 2 ≤ inner R A := by
        unfold inner
        exact one_lt_card.2 ⟨(a1, a2), by simp [ha1, ha2, h12], (a2, a1),
          by simp [ha1, ha2, h12.symm], fun h => ha12 (Prod.mk.inj h).1⟩
      set A' := (A.erase a1).erase a2 with hA'
      set B' := (Aᶜ.erase b1).erase b2 with hB'
      have hA'card : A'.card + 2 = A.card := by
        rw [hA', card_erase_of_mem (mem_erase.2 ⟨ha12.symm, ha2⟩),
          card_erase_of_mem ha1]
        have := card_pos.2 ⟨a1, ha1⟩
        have : 2 ≤ A.card := by
          have := card_le_card (show ({a1, a2} : Finset W) ⊆ A by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rwa [card_pair ha12] at this
        omega
      have hB'card : B'.card + 2 = Aᶜ.card := by
        rw [hB', card_erase_of_mem (mem_erase.2 ⟨hbb.symm, hb2⟩),
          card_erase_of_mem hb1]
        have : 2 ≤ Aᶜ.card := by
          have := card_le_card (show ({b1, b2} : Finset W) ⊆ Aᶜ by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
          rwa [card_pair hbb] at this
        omega
      have hcardAB : A'.card = B'.card := by omega
      -- minimum degrees
      have hdegA : ∀ a ∈ A', A'.card ≤ 2 * (B'.filter (R.Adj a)).card := by
        intro a ha
        have haA : a ∈ A := mem_of_mem_erase (mem_of_mem_erase ha)
        have h1 := hinv a
        rw [cdeg_mem R haA] at h1
        have h2 : (Aᶜ.filter (R.Adj a)).card ≤ (B'.filter (R.Adj a)).card + 2 := by
          have : Aᶜ.filter (R.Adj a) ⊆ insert b1 (insert b2 (B'.filter (R.Adj a))) := by
            intro z hz
            rw [mem_filter] at hz
            simp only [mem_insert, mem_filter, hB', mem_erase]
            by_cases e1 : z = b1
            · exact Or.inl e1
            · by_cases e2 : z = b2
              · exact Or.inr (Or.inl e2)
              · exact Or.inr (Or.inr ⟨⟨e2, e1, hz.1⟩, hz.2⟩)
          have := card_le_card this
          have := card_insert_le b1 (insert b2 (B'.filter (R.Adj a)))
          have := card_insert_le b2 (B'.filter (R.Adj a))
          omega
        omega
      have hdegB : ∀ b ∈ B', B'.card ≤ 2 * (A'.filter (R.Adj b)).card := by
        intro b hb
        have hbA : b ∉ A := mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase hb))
        have h1 := hinv b
        rw [cdeg_not_mem R hbA] at h1
        have h2 : (A.filter (R.Adj b)).card ≤ (A'.filter (R.Adj b)).card + 2 := by
          have : A.filter (R.Adj b) ⊆ insert a1 (insert a2 (A'.filter (R.Adj b))) := by
            intro z hz
            rw [mem_filter] at hz
            simp only [mem_insert, mem_filter, hA', mem_erase]
            by_cases e1 : z = a1
            · exact Or.inl e1
            · by_cases e2 : z = a2
              · exact Or.inr (Or.inl e2)
              · exact Or.inr (Or.inr ⟨⟨e2, e1, hz.1⟩, hz.2⟩)
          have := card_le_card this
          have := card_insert_le a1 (insert a2 (A'.filter (R.Adj b)))
          have := card_insert_le a2 (A'.filter (R.Adj b))
          omega
        omega
      obtain ⟨f, hfi, hf⟩ := pm_of_min_degree R A' B' hcardAB hdegA hdegB
      have hdisj : Disjoint A' B' := by
        rw [Finset.disjoint_left]; intro z hz hz'
        exact mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase hz'))
          (mem_of_mem_erase (mem_of_mem_erase hz))
      let τ : W → W := fun x => if x = a1 then a2 else if x = a2 then a1 else
        if x = b1 then b2 else if x = b2 then b1 else x
      have hab : ∀ i j, (i = a1 ∨ i = a2) → (j = b1 ∨ j = b2) → i ≠ j := by
        rintro i j (rfl | rfl) (rfl | rfl) h <;> simp_all
      have hτ : ∀ x, x ∉ A' → x ∉ B' →
          τ x ∉ A' ∧ τ x ∉ B' ∧ τ (τ x) = x ∧ R.Adj x (τ x) := by
        intro x hx hx'
        have hcases : x = a1 ∨ x = a2 ∨ x = b1 ∨ x = b2 := by
          by_cases hxA : x ∈ A
          · by_contra h; push Not at h
            exact hx (by rw [hA']; simp [hxA, h.1, h.2.1])
          · by_contra h; push Not at h
            exact hx' (by rw [hB']; simp [hxA, h.2.2.1, h.2.2.2])
        have nA1 : a1 ∉ A' := by simp [hA']
        have nA2 : a2 ∉ A' := by simp [hA']
        have nB1 : b1 ∉ B' := by simp [hB']
        have nB2 : b2 ∉ B' := by simp [hB']
        have a1B : a1 ∉ B' := fun h => Finset.disjoint_left.1 hdisj.symm h (by
          exfalso; exact mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase h)) ha1)
        have a2B : a2 ∉ B' := fun h =>
          mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase h)) ha2
        have a1B' : a1 ∉ B' := fun h =>
          mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase h)) ha1
        have b1A : b1 ∉ A' := fun h => hb1A (mem_of_mem_erase (mem_of_mem_erase h))
        have b2A : b2 ∉ A' := fun h => hb2A (mem_of_mem_erase (mem_of_mem_erase h))
        have n1 := hab a1 b1 (Or.inl rfl) (Or.inl rfl)
        have n2 := hab a1 b2 (Or.inl rfl) (Or.inr rfl)
        have n3 := hab a2 b1 (Or.inr rfl) (Or.inl rfl)
        have n4 := hab a2 b2 (Or.inr rfl) (Or.inr rfl)
        have t1 : τ a1 = a2 := by simp [τ]
        have t2 : τ a2 = a1 := by simp [τ, ha12.symm]
        have t3 : τ b1 = b2 := by simp [τ, n1.symm, n3.symm]
        have t4 : τ b2 = b1 := by simp [τ, n2.symm, n4.symm, hbb.symm]
        rcases hcases with h | h | h | h <;> rw [h]
        · rw [t1, t2]; exact ⟨nA2, a2B, rfl, h12⟩
        · rw [t2, t1]; exact ⟨nA1, a1B', rfl, h12.symm⟩
        · rw [t3, t4]; exact ⟨b2A, nB2, rfl, hb12⟩
        · rw [t4, t3]; exact ⟨b1A, nB1, rfl, hb12.symm⟩
      obtain ⟨hμ, hadj⟩ := mkPartner_spec R A' B' f τ hfi (fun a => (hf a).1) hdisj
        (surj_of_inj hcardAB f hfi (fun a => (hf a).1)) (fun a => (hf a).2) hτ
      set μ := mkPartner A' f τ with hμdef
      have hreg' := delPM_regular R hreg μ hμ hadj
      refine colN_of_delPM R μ hμ (ih (delPM R μ hμ) hreg' fun x => ?_)
      -- the matching uses the inside edge a1a2 and only cross edges at A'
      have hfB : ∀ a, f a ∈ B' := fun a => (hf a).1
      have hrest : ∀ x, x ∉ A' → x ∉ B' → μ x = τ x := by
        intro x hx hx'
        have hno : ¬ ∃ a : {a // a ∈ A'}, f a = x := fun ⟨a, ha⟩ => hx' (ha ▸ hfB a)
        rw [hμdef]; unfold mkPartner; simp [hx, hno]
      have a1B : a1 ∉ B' := fun h =>
        mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase h)) ha1
      have a2B : a2 ∉ B' := fun h =>
        mem_compl.1 (mem_of_mem_erase (mem_of_mem_erase h)) ha2
      have hμ1 : μ a1 = a2 := by rw [hrest a1 (by simp [hA']) a1B]; simp [τ]
      have hμ2 : μ a2 = a1 := by rw [hrest a2 (by simp [hA']) a2B]; simp [τ, ha12.symm]
      have hinner : inner (delPM R μ hμ) A + 2 ≤ inner R A := by
        unfold inner
        have hsub : (A ×ˢ A).filter (fun p => (delPM R μ hμ).Adj p.1 p.2) ⊆
            (((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).erase (a1, a2)).erase (a2, a1) := by
          intro p hp
          rw [mem_filter] at hp
          obtain ⟨hpA, hpR, hpμ⟩ := hp
          simp only [mem_erase, mem_filter]
          refine ⟨fun h => hpμ ?_, fun h => hpμ ?_, hpA, hpR⟩
          · rw [h]; exact hμ2.symm
          · rw [h]; exact hμ1.symm
        have hm1 : (a1, a2) ∈ (A ×ˢ A).filter (fun p => R.Adj p.1 p.2) := by simp [ha1, ha2, h12]
        have hm2 : (a2, a1) ∈ ((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).erase (a1, a2) := by
          simp [ha1, ha2, h12.symm, ha12.symm]
        have := card_le_card hsub
        rw [card_erase_of_mem hm2, card_erase_of_mem hm1] at this
        have := card_pos.2 ⟨_, hm1⟩
        have : 2 ≤ ((A ×ˢ A).filter (fun p => R.Adj p.1 p.2)).card := hI2
        omega
      have hcd : cdeg R A x ≤ cdeg (delPM R μ hμ) A x + 1 := by
        unfold cdeg
        have hsub : (univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A))).erase (μ x) ⊆
            univ.filter (fun y => (delPM R μ hμ).Adj x y ∧ (x ∈ A ↔ y ∉ A)) := by
          intro y hy
          rw [mem_erase, mem_filter] at hy
          exact mem_filter.2 ⟨mem_univ _, ⟨hy.2.2.1, hy.1⟩, hy.2.2.2⟩
        have := card_le_card hsub
        have := pred_card_le_card_erase (s := univ.filter (fun y => R.Adj x y ∧ (x ∈ A ↔ y ∉ A)))
          (a := μ x)
        omega
      have := hinv x
      omega

end TwoClique
-- ===== NB4 =====

open Finset

namespace TwoClique

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma two_mul_side_deg_le (R : SimpleGraph W) [DecidableRel R.Adj] {S : Finset W} {x : W} (hx : x ∈ S) :
    2 * (S.filter (R.Adj x)).card ≤ inner R S := by
  unfold inner
  set N := S.filter (R.Adj x)
  have hd : Disjoint (N.map ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩)
      (N.map ⟨fun y => (y, x), fun a b h => (Prod.mk.inj h).1⟩) := by
    rw [Finset.disjoint_left]; intro p hp hp'
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hp
    obtain ⟨z, hz, hz'⟩ := mem_map.1 hp'
    have e2 : x = y := congrArg Prod.snd hz'
    exact R.irrefl (e2 ▸ (mem_filter.1 hy).2)
  have hsub : N.map ⟨fun y => (x, y), fun a b h => (Prod.mk.inj h).2⟩ ∪
      N.map ⟨fun y => (y, x), fun a b h => (Prod.mk.inj h).1⟩ ⊆
      (S ×ˢ S).filter (fun p => R.Adj p.1 p.2) := by
    intro p hp
    rcases mem_union.1 hp with h | h <;> obtain ⟨y, hy, rfl⟩ := mem_map.1 h <;>
      rw [mem_filter] at hy
    · exact mem_filter.2 ⟨mem_product.2 ⟨hx, hy.1⟩, hy.2⟩
    · exact mem_filter.2 ⟨mem_product.2 ⟨hy.1, hx⟩, hy.2.symm⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, card_map, card_map] at this
  omega

/-- near-bipartite theorem, general degree `q`: `|A| + 2·inner ≤ 2q` -/
theorem near_bip_colN (G : SimpleGraph W) [DecidableRel G.Adj] {q : ℕ} (hreg : G.IsRegularOfDegree q)
    (A : Finset W) (hA : A.card = Aᶜ.card) (hcond : A.card + 2 * inner G A ≤ 2 * q) : ColN G q := by
  refine peel A hA q G hreg fun x => ?_
  have hsplit : ∀ S : Finset W, (S.filter (G.Adj x)).card + (Sᶜ.filter (G.Adj x)).card = q := by
    intro S
    rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree, ← card_union_of_disjoint
      (disjoint_filter_filter disjoint_compl_right)]
    congr 1; ext y; simp only [mem_union, mem_filter, mem_compl,
      SimpleGraph.mem_neighborFinset]; tauto
  by_cases hx : x ∈ A
  · rw [cdeg_mem G hx]
    have h1 := hsplit A; have h2 := two_mul_side_deg_le G hx
    omega
  · rw [cdeg_not_mem G hx]
    have h1 := hsplit Aᶜ; rw [compl_compl] at h1
    have h2 := two_mul_side_deg_le G (mem_compl.2 hx)
    rw [inner_eq G hreg hA] at h2
    omega

lemma lineGraph_of_colN (G : SimpleGraph W) {q : ℕ} (hq : 0 < q) (h : ColN G q) :
    Nonempty (G.lineGraph.Coloring (Fin q)) := by
  obtain ⟨c, hs, hlt, hp⟩ := h
  let c' : W → W → Fin q := fun x y => if hc : c x y < q then ⟨c x y, hc⟩ else ⟨0, hq⟩
  refine coloring_of_pair' G c' (fun x y => by simp only [c', hs x y]) fun v y z hy hz e => ?_
  simp only [c', hlt v y hy, hlt v z hz, dite_true, Fin.mk.injEq] at e
  exact hp v y z hy hz e

/-- Near-bipartite case, odd n: a balanced split with at most n/4 edges inside each half. -/
theorem near_bip_odd : ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n →
          Nonempty (G.lineGraph.Coloring (Fin n)) := by
  intro n _ hn G _ hreg A hA hcond
  have hAc : A.card = Aᶜ.card := by rw [card_compl, Fintype.card_fin, hA]; omega
  exact lineGraph_of_colN G (by omega) (near_bip_colN G hreg A hAc (by unfold inner; omega))

/-- Near-bipartite case, even n: a balanced split with at most (n - 2)/4 edges inside each half. -/
theorem near_bip_even : ∀ n : ℕ, Even n → 4 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree (n - 1) →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        2 * ((A ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card ≤ n - 2 →
          Nonempty (G.lineGraph.Coloring (Fin (n - 1))) := by
  intro n _ hn G _ hreg A hA hcond
  have hAc : A.card = Aᶜ.card := by rw [card_compl, Fintype.card_fin, hA]; omega
  exact lineGraph_of_colN G (by omega) (near_bip_colN G hreg A hAc (by unfold inner; omega))

end TwoClique

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2_H2_R1_H2_R1.H1 := TwoClique.near_bip_even
