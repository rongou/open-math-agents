import OMAReductions.R_wp_singular_cardinals_hypothesis_R2
-- Credit: @mrcoven94

open Cardinal Order Set OMA.R_wp_singular_cardinals_hypothesis_R2

theorem OMA.solution : OMA.R_wp_singular_cardinals_hypothesis_R2.H2 := by
  classical
  rintro X _ hX c hc ⟨s, hs⟩
  have hc₀ : ℵ₀ ≤ c := (aleph0_le_mk (Set ℕ)).trans hc
  have base (n : ℕ) : Nonempty (X n) :=
    Order.cof_ne_zero_iff.mp (lt_of_le_of_lt zero_le (hX n)).ne'
  let z := fun n => Classical.choice (base n)
  let res (f : ∀ n, X n) := fun i : s => f i.val
  let extend (g : ∀ i : s, X i.val) := fun n =>
    if h : n ∈ s then g ⟨n, h⟩ else z n
  have leftInv : Function.LeftInverse res extend := by
    intro g
    funext i
    simp only [res, extend, dif_pos i.property]
  -- The coordinates on which a family of size at most c can dominate.
  let J : Set (Set ℕ) := {A | ∃ G : Set (∀ n, X n), #G ≤ c ∧
    ∀ f : ∀ n, X n, ∃ g ∈ G, ∀ n ∈ A, f n ≤ g n}
  have empty : ∅ ∈ J := by
    refine ⟨{z}, ?_, fun _ => ⟨z, rfl, fun _ h => h.elim⟩⟩
    rw [mk_singleton]
    exact one_le_aleph0.trans hc₀
  have down {A B : Set ℕ} (h : B ⊆ A) (ha : A ∈ J) : B ∈ J := by
    obtain ⟨G, hG, dom⟩ := ha
    refine ⟨G, hG, fun f => ?_⟩
    obtain ⟨g, hg, hfg⟩ := dom f
    exact ⟨g, hg, fun n hn => hfg n (h hn)⟩
  have joinSets {A B : Set ℕ} (ha : A ∈ J) (hb : B ∈ J) : A ∪ B ∈ J := by
    obtain ⟨G, hG, domG⟩ := ha
    obtain ⟨H, hH, domH⟩ := hb
    let combine (p : G × H) := p.1.val ⊔ p.2.val
    refine ⟨range combine, mk_range_le.trans ?_, fun f => ?_⟩
    · rw [mk_prod, lift_id, lift_id]
      exact Cardinal.mul_le_of_le hc₀ hG hH
    · obtain ⟨g, hg, hfg⟩ := domG f
      obtain ⟨k, hk, hfk⟩ := domH f
      refine ⟨g ⊔ k, ⟨(⟨g, hg⟩, ⟨k, hk⟩), rfl⟩, fun n hn => ?_⟩
      exact hn.elim (fun h => (hfg n h).trans le_sup_left)
        (fun h => (hfk n h).trans le_sup_right)
  have large : s ∉ J := by
    rintro ⟨G, hG, dom⟩
    have co : IsCofinal (res '' G) := by
      intro f
      obtain ⟨g, hg, hfg⟩ := dom (extend f)
      refine ⟨res g, ⟨g, hg, rfl⟩, ?_⟩
      exact (leftInv f).ge.trans (fun i => hfg i.val i.property)
    have h := (Order.cof_le co).trans (mk_image_le.trans hG)
    rw [hs] at h
    exact (lt_irrefl c) (Order.succ_le_iff.mp h)
  -- A set belongs to the filter when it misses only a member of J inside s.
  let L : Filter ℕ := {
    sets := {B | s \ B ∈ J}
    univ_sets := by simpa only [mem_ofPred_eq, sdiff_univ] using empty
    sets_of_superset := fun h sub => down (sdiff_subset_sdiff_right sub) h
    inter_sets := by
      intro A B ha hb
      change s \ (A ∩ B) ∈ J
      rw [sdiff_inter]
      exact joinSets ha hb }
  have proper : L.NeBot := by
    rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
    change s \ ∅ ∉ J
    rwa [sdiff_empty]
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le L
  have us : s ∈ U := by
    apply hU
    change s \ s ∈ J
    rwa [sdiff_self]
  have avoid {A : Set ℕ} (ha : A ∈ U) : A ∉ J := by
    intro small
    apply Ultrafilter.compl_mem_iff_notMem.mp _ ha
    apply hU
    change s \ Aᶜ ∈ J
    rw [sdiff_compl]
    exact down inter_subset_right small
  refine ⟨U, ?_, ?_⟩
  · obtain ⟨T, co, hT⟩ := Order.exists_cof_eq (∀ i : s, X i.val)
    refine ⟨extend '' T, (mk_image_eq leftInv.injective).trans (hT.trans hs), ?_⟩
    intro f
    obtain ⟨g, hg, hfg⟩ := co (res f)
    refine ⟨extend g, ⟨g, hg, rfl⟩, ?_⟩
    apply Ultrafilter.mem_coe.mp
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr us) ?_
    exact fun n hn => (hfg.trans (leftInv g).ge) ⟨n, hn⟩
  · rintro a ⟨G, rfl, dom⟩
    apply Order.succ_le_iff.mpr
    by_contra! hG
    -- Bound all the witnesses against G at once, one for each member of U.
    have miss (A : {A : Set ℕ // A ∈ U}) :
        ∃ f : ∀ n, X n, ¬ ∃ g ∈ G, ∀ n ∈ A.val, f n ≤ g n :=
      not_forall.mp (fun h => avoid A.property ⟨G, hG, h⟩)
    choose w hw using miss
    choose d hd using fun n => strict_bound (fun A => w A n)
      ((mk_subtype_le _).trans_lt (hX n))
    obtain ⟨g, hg, ha⟩ := dom d
    let A : {A : Set ℕ // A ∈ U} := ⟨{n | d n ≤ g n}, ha⟩
    exact hw A ⟨g, hg, fun n hn => (hd n A).le.trans hn⟩
