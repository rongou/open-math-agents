import OMAStatements.S_mo_351906

namespace OMA.S_mo_351906

/-- A partition of `ℕ` into singletons and pairs. -/
def IsPairPartition (p : Set (Set ℕ)) : Prop :=
  IsPartitionOfNat p ∧ ∀ P ∈ p, P.encard ≤ 2

private theorem IsPairPartition.finitary {p : Set (Set ℕ)} (hp : IsPairPartition p) :
    IsFinitaryPartition p := by
  have hbound : (⨆ P ∈ p, P.encard) ≤ (2 : ENat) :=
    iSup_le fun P => iSup_le fun hP => hp.2 P hP
  exact ⟨hp.1, hbound.trans_lt (ENat.natCast_lt_top 2)⟩

private theorem exists_block_labels {p : Set (Set ℕ)} (hp : IsFinitaryPartition p) :
    ∃ (k : ℕ) (block : ℕ → Set ℕ) (label : ℕ → Fin (k + 1)),
      (∀ x, block x ∈ p ∧ x ∈ block x) ∧ (∀ P ∈ p, ∀ x ∈ P, block x = P) ∧
      (∀ P ∈ p, Set.InjOn label P) := by
  classical
  have hcover (x : ℕ) : ∃ P ∈ p, x ∈ P := by
    apply Set.mem_sUnion.mp
    rw [hp.1.2.2]
    exact Set.mem_univ x
  choose block hb hx using hcover
  have heq (P : Set ℕ) (hP : P ∈ p) (x : ℕ) (hxP : x ∈ P) : block x = P := by
    by_contra hne
    exact Set.disjoint_left.mp (hp.1.2.1 (block x) (hb x) P hP hne) (hx x) hxP
  let k := (⨆ P ∈ p, P.encard).toNat
  have hk : (k : ENat) = ⨆ P ∈ p, P.encard := ENat.natCast_toNat hp.2.ne
  have hlabel (P : Set ℕ) (hP : P ∈ p) : ∃ c : ℕ → Fin (k + 1), Set.InjOn c P := by
    have hle : P.encard ≤ ⨆ Q ∈ p, Q.encard :=
      le_iSup₂ (f := fun Q (_ : Q ∈ p) => Q.encard) P hP
    have hfin : P.Finite := Set.encard_lt_top_iff.mp (hle.trans_lt hp.2)
    have hcard : P.encard ≤ (Set.univ : Set (Fin (k + 1))).encard := by
      calc
        _ ≤ (k : ENat) := by rwa [hk]
        _ ≤ ((k + 1 : ℕ) : ENat) := ENat.natCast_le_natCast.mpr (Nat.le_succ k)
        _ = _ := by simp
    obtain ⟨c, _, hc⟩ := hfin.exists_injOn_of_encard_le hcard
    exact ⟨c, hc⟩
  choose labels hlabels using hlabel
  let label (x : ℕ) := labels (block x) (hb x) x
  refine ⟨k, block, label, fun x => ⟨hb x, hx x⟩, heq, ?_⟩
  intro P hP x hxP y hyP hxy
  have label_on (z : ℕ) (hz : z ∈ P) : label z = labels P hP z := by
    simp [label, heq P hP z hz]
  exact hlabels P hP hxP hyP ((label_on x hxP).symm.trans (hxy.trans (label_on y hyP)))

/-- Every pair in a block of a finitary partition lies in a common block of one of finitely
many pair partitions. -/
theorem exists_pair_partitions_covering_pairs {p : Set (Set ℕ)} (hp : IsFinitaryPartition p) :
    ∃ C : Set (Set (Set ℕ)), C.Finite ∧ (∀ q ∈ C, IsPairPartition q) ∧
      ∀ P ∈ p, ∀ x ∈ P, ∀ y ∈ P, ∃ q ∈ C, ∃ Q ∈ q, x ∈ Q ∧ y ∈ Q := by
  classical
  obtain ⟨k, block, label, hmem, heq, hinj⟩ := exists_block_labels hp
  let key (ij : Fin (k + 1) × Fin (k + 1)) (x : ℕ) : Sum (Set ℕ) ℕ :=
    if label x ∈ ({ij.1, ij.2} : Set (Fin (k + 1))) then .inl (block x) else .inr x
  let parts (ij : Fin (k + 1) × Fin (k + 1)) := (Setoid.ker (key ij)).classes
  have hkey (ij : Fin (k + 1) × Fin (k + 1)) (x : ℕ) :
      match key ij x with
      | .inl P => P ∈ p ∧ x ∈ P ∧ label x ∈ ({ij.1, ij.2} : Set (Fin (k + 1)))
      | .inr y => x = y := by
    by_cases h : label x ∈ ({ij.1, ij.2} : Set (Fin (k + 1)))
    · simpa only [key, if_pos h] using And.intro (hmem x).1 (And.intro (hmem x).2 h)
    · simp only [key, if_neg h]
  refine ⟨Set.range parts, Set.finite_range _, ?_, ?_⟩
  · rintro q ⟨ij, rfl⟩
    have hpart : Setoid.IsPartition (parts ij) := Setoid.isPartition_classes _
    refine ⟨⟨fun Q hQ => Setoid.nonempty_of_mem_partition hpart hQ,
      fun _ hQ _ hR hne => hpart.pairwiseDisjoint hQ hR hne, hpart.sUnion_eq_univ⟩, ?_⟩
    intro Q hQ
    obtain ⟨s, rfl⟩ := Setoid.classes_ker_subset_fiber_set (key ij) hQ
    cases s with
    | inl P =>
      have hm {x : ℕ} (hx : key ij x = Sum.inl P) :
          P ∈ p ∧ x ∈ P ∧ label x ∈ ({ij.1, ij.2} : Set (Fin (k + 1))) := by
        simpa only [hx] using hkey ij x
      calc
        _ ≤ ({ij.1, ij.2} : Set (Fin (k + 1))).encard :=
          Set.encard_le_encard_of_injOn (fun _ hx => (hm hx).2.2)
            (fun _ hx _ hy hxy => hinj P (hm hx).1 (hm hx).2.1 (hm hy).2.1 hxy)
        _ ≤ 2 := by
          simpa only [Set.encard_singleton, one_add_one_eq_two] using
            Set.encard_insert_le ({ij.2} : Set (Fin (k + 1))) ij.1
    | inr y =>
      have hsub : {x | key ij x = Sum.inr y} ⊆ ({y} : Set ℕ) := by
        intro x hx
        change key ij x = Sum.inr y at hx
        simpa only [hx, Set.mem_singleton_iff] using hkey ij x
      exact (Set.encard_mono hsub).trans (by simp)
  · intro P hP x hx y hy
    let ij := (label x, label y)
    refine ⟨parts ij, ⟨ij, rfl⟩, ?_⟩
    apply (Setoid.rel_iff_exists_classes (Setoid.ker (key ij))).mp
    change key ij x = key ij y
    simp [key, ij, heq P hP x hx, heq P hP y hy]

/-- The selector condition for a T-point can be tested on countable families of pair
partitions. -/
theorem isTPoint_iff_pair_partitions (U : Ultrafilter ℕ) :
    IsTPoint U ↔ (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧
      ∀ 𝔓 : Set (Set (Set ℕ)), 𝔓.Countable → (∀ p ∈ 𝔓, IsPairPartition p) →
        ∃ T : Set ℕ, T ∈ U ∧ IsThin 𝔓 T := by
  constructor
  · intro h
    exact ⟨h.1, fun 𝔓 hc hpair => h.2 𝔓 hc fun p hp => (hpair p hp).finitary⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro 𝔓 hc hf
    classical
    have : Countable 𝔓 := hc.to_subtype
    choose C hC hpair hcover using
      (fun p : 𝔓 => exists_pair_partitions_covering_pairs (hf p.1 p.2))
    let D := ⋃ p : 𝔓, C p
    have hD : D.Countable := Set.countable_iUnion fun p => (hC p).countable
    have hDpair (q : Set (Set ℕ)) (hq : q ∈ D) : IsPairPartition q := by
      obtain ⟨p, hqp⟩ := Set.mem_iUnion.mp hq
      exact hpair p q hqp
    obtain ⟨T, hTU, hTinf, hT⟩ := h.2 D hD hDpair
    refine ⟨T, hTU, hTinf, ?_⟩
    intro p hp
    let p' : 𝔓 := ⟨p, hp⟩
    have : Finite (C p') := (hC p').to_subtype
    choose F hFfin hFT hFp using
      (fun q : C p' => hT q.1 (Set.mem_iUnion.mpr ⟨p', q.2⟩))
    refine ⟨⋃ q, F q, Set.finite_iUnion hFfin, Set.iUnion_subset hFT, ?_⟩
    intro P hP x hx y hy
    obtain ⟨q, hq, Q, hQ, hxQ, hyQ⟩ := hcover p' P hP x hx.1 y hy.1
    let q' : C p' := ⟨q, hq⟩
    have hout : F q' ⊆ ⋃ r, F r := Set.subset_iUnion F q'
    exact hFp q' Q hQ ⟨hxQ, hx.2.1, fun hxF => hx.2.2 (hout hxF)⟩
      ⟨hyQ, hy.2.1, fun hyF => hy.2.2 (hout hyF)⟩

/-- A setoid whose equivalence classes all have at most two elements. -/
abbrev PairSetoid (α : Type) := {r : Setoid α // ∀ y, {x | r x y}.encard ≤ 2}

/-- Pulling a pair setoid back along an embedding preserves the bound on class size. -/
def PairSetoid.comap {α β : Type} (r : PairSetoid β) (e : α ↪ β) : PairSetoid α :=
  ⟨Setoid.comap e r.1, fun y =>
    (Set.encard_le_encard_of_injOn (f := e) (fun _ hx => hx) e.injective.injOn).trans (r.2 (e y))⟩

private theorem IsPairPartition.isPartition {p : Set (Set ℕ)} (hp : IsPairPartition p) :
    Setoid.IsPartition p :=
  ⟨fun h => (hp.1.1 ∅ h).ne_empty rfl, Setoid.eqv_classes_of_disjoint_union hp.1.2.2 hp.1.2.1⟩

private def PairSetoid.ofPartition {p : Set (Set ℕ)} (hp : IsPairPartition p) : PairSetoid ℕ := by
  let r := Setoid.mkClasses p hp.isPartition.2
  have hclasses : r.classes = p := Setoid.classes_mkClasses p hp.isPartition
  exact ⟨r, fun y => hp.2 _ (hclasses ▸ r.mem_classes y)⟩

private theorem PairSetoid.classes_ofPartition {p : Set (Set ℕ)} (hp : IsPairPartition p) :
    (PairSetoid.ofPartition hp).1.classes = p :=
  Setoid.classes_mkClasses _ hp.isPartition

private theorem PairSetoid.isPairPartition (r : PairSetoid ℕ) : IsPairPartition r.1.classes := by
  have h := Setoid.isPartition_classes r.1
  refine ⟨⟨fun _ hP => Setoid.nonempty_of_mem_partition h hP,
    fun _ hP _ hQ hne => h.pairwiseDisjoint hP hQ hne, h.sUnion_eq_univ⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact r.2 y

/-- Each setoid in the sequence has only singleton classes on a sufficiently late tail of `T`. -/
def IsEventuallyThinFor (r : ℕ → PairSetoid ℕ) (T : Set ℕ) : Prop :=
  ∀ i, ∃ b : ℕ, ∀ ⦃x y : ℕ⦄,
    x ∈ T → y ∈ T → b ≤ x → b ≤ y → (r i).1 x y → x = y

/-- Some member of `U` is eventually thin for the given sequence of pair setoids. -/
def HasThinMember (U : Ultrafilter ℕ) (r : ℕ → PairSetoid ℕ) : Prop :=
  ∃ T ∈ U, IsEventuallyThinFor r T

theorem isTPoint_iff_pair_setoids (U : Ultrafilter ℕ) :
    IsTPoint U ↔ (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧
      ∀ r : ℕ → PairSetoid ℕ, HasThinMember U r := by
  rw [isTPoint_iff_pair_partitions]
  constructor
  · rintro ⟨hfree, h⟩
    refine ⟨hfree, fun r => ?_⟩
    let p (i : ℕ) := (r i).1.classes
    obtain ⟨T, hTU, _, hT⟩ := h (Set.range p) (Set.countable_range _)
      (by rintro _ ⟨i, rfl⟩; exact (r i).isPairPartition)
    refine ⟨T, hTU, fun i => ?_⟩
    obtain ⟨F, hF, _, hclean⟩ := hT (p i) ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := hF.bddAbove
    refine ⟨b + 1, ?_⟩
    intro x y hx hy hx' hy' hxy
    exact hclean _ ((r i).1.mem_classes y) ⟨hxy, hx, fun h => by have := hb h; omega⟩
      ⟨(r i).1.refl' y, hy, fun h => by have := hb h; omega⟩
  · rintro ⟨hfree, h⟩
    refine ⟨hfree, fun 𝔓 hc hpair => ?_⟩
    by_cases hne : 𝔓.Nonempty
    · obtain ⟨p, h𝔓⟩ := hc.exists_eq_range hne
      let r (i : ℕ) := PairSetoid.ofPartition (hpair (p i) (h𝔓 ▸ Set.mem_range_self i))
      obtain ⟨T, hTU, hT⟩ := h r
      refine ⟨T, hTU, fun hfin => ?_, ?_⟩
      · obtain ⟨x, _, hU⟩ := U.eq_pure_of_finite_mem hfin hTU
        exact hfree x (hU ▸ by simp)
      · intro q hq
        obtain ⟨i, rfl⟩ := Set.mem_range.mp (h𝔓 ▸ hq)
        obtain ⟨b, hb⟩ := hT i
        refine ⟨T ∩ Set.Iio b, (Set.finite_Iio b).subset Set.inter_subset_right,
          Set.inter_subset_left, ?_⟩
        have hi : (r i).1.classes = p i := PairSetoid.classes_ofPartition _
        intro P hP x hx y hy
        exact hb hx.2.1 hy.2.1 (Nat.le_of_not_lt fun h => hx.2.2 ⟨hx.2.1, h⟩)
          (Nat.le_of_not_lt fun h => hy.2.2 ⟨hy.2.1, h⟩)
          (((r i).1.rel_iff_exists_classes).2 ⟨P, hi ▸ hP, hx.1, hy.1⟩)
    · exact ⟨Set.univ, Filter.univ_mem, Set.infinite_univ, fun q hq => (hne ⟨q, hq⟩).elim⟩

private theorem exists_matching_intervals (r : ℕ → PairSetoid ℕ) :
    ∃ cut band : ℕ → ℕ, (∀ x, x < cut (band x + 1)) ∧
      ∀ i x y, cut i ≤ x → cut i ≤ y → (r i).1 x y →
        band x % 2 = band y % 2 → i ≤ band x ∧ band x = band y := by
  have hnext (i b : ℕ) : ∃ c : ℕ, b < c ∧
      ∀ j ≤ i, ∀ x < b, ∀ y, (r j).1 y x → y < c := by
    let s := ⋃ j ∈ Set.Iic i, ⋃ x ∈ Set.Iio b, {y | (r j).1 y x}
    have hs : s.Finite := (Set.finite_Iic i).biUnion fun j _ =>
      (Set.finite_Iio b).biUnion fun x _ =>
        Set.encard_lt_top_iff.mp (((r j).2 x).trans_lt (ENat.natCast_lt_top 2))
    obtain ⟨a, ha⟩ := hs.bddAbove
    refine ⟨max a b + 1, by omega, ?_⟩
    intro j hj x hx y hy
    have hys : y ∈ s := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj,
      Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hy⟩⟩⟩⟩
    have := ha hys
    omega
  choose next hnext hstep using hnext
  let cut : ℕ → ℕ := Nat.rec 0 (fun n b => next n b)
  have hcut (n : ℕ) : cut n < cut (n + 1) := hnext n (cut n)
  have hmono : StrictMono cut := strictMono_nat_of_lt_succ hcut
  have hle (n : ℕ) : n ≤ cut n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hcut n))
  have hex (x : ℕ) : ∃ n, x < cut (n + 1) := ⟨x, (Nat.lt_succ_self x).trans_le (hle _)⟩
  let band (x : ℕ) := Nat.find (hex x)
  have hr (x : ℕ) : x < cut (band x + 1) := Nat.find_spec (hex x)
  have hl (x : ℕ) : cut (band x) ≤ x := by
    cases h : band x with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.le_of_not_lt (Nat.find_min (hex x) (show n < band x by omega))
  have hindex (i x : ℕ) (hx : cut i ≤ x) : i ≤ band x := by
    have h : cut i < cut (band x + 1) := hx.trans_lt (hr x)
    have := (hmono.lt_iff_lt (a := i) (b := band x + 1)).mp h
    omega
  have hnear (i x y : ℕ) (hx : cut i ≤ x) (hxy : (r i).1 y x) : band y ≤ band x + 1 := by
    have hy : y < cut ((band x + 1) + 1) :=
      hstep (band x + 1) (cut (band x + 1)) i (by have := hindex i x hx; omega) x (hr x) y hxy
    have h : cut (band y) < cut ((band x + 1) + 1) := (hl y).trans_lt hy
    have := (hmono.lt_iff_lt (a := band y) (b := band x + 1 + 1)).mp h
    omega
  refine ⟨cut, band, hr, fun i x y hx hy hxy hpar => ⟨hindex i x hx, ?_⟩⟩
  have := hnear i x y hx ((r i).1.symm' hxy)
  have := hnear i y x hy hxy
  omega

private def PairSetoid.singletons (α : Type) : PairSetoid α :=
  ⟨Setoid.ker id, fun y => by
    change ({y} : Set α).encard ≤ 2
    simp⟩

private def PairSetoid.disjointUnion {ι : Type} {β : ι → Type} (r : ∀ i, PairSetoid (β i)) :
    PairSetoid (Sigma β) := by
  let rel (x y : Sigma β) : Prop := ∃ h : x.1 = y.1, (r x.1).1 x.2 (h.symm ▸ y.2)
  refine ⟨⟨rel, ⟨fun x => ⟨rfl, (r x.1).1.refl' x.2⟩, ?_, ?_⟩⟩, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, hxy⟩
    cases h
    exact ⟨rfl, (r i).1.symm' hxy⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨h, hxy⟩ ⟨h', hyz⟩
    cases h
    cases h'
    exact ⟨rfl, (r i).1.trans' hxy hyz⟩
  · rintro ⟨i, y⟩
    have hsub : {x | rel x ⟨i, y⟩} ⊆ Sigma.mk i '' {x | (r i).1 x y} := by
      rintro ⟨j, x⟩ ⟨h, hxy⟩
      cases h
      exact ⟨x, hxy, rfl⟩
    exact (Set.encard_mono hsub).trans ((Set.encard_image_le _ _).trans ((r i).2 y))

private abbrev MatchingTemplate := Σ k : ℕ, Σ m : ℕ, Fin m → PairSetoid (Fin k)

private abbrev MatchingBlock := MatchingTemplate × ℕ

/-- Each finite template contributes infinitely many copies of its finite vertex set. -/
abbrev MatchingVertex := Σ b : MatchingBlock, Fin b.1.1

private instance (k : ℕ) : Countable (PairSetoid (Fin k)) := by
  classical
  apply Function.Injective.countable (f := fun (r : PairSetoid (Fin k)) x y => decide (r.1 x y))
  intro r s h
  exact Subtype.ext (Setoid.ext fun x y => by simpa using congrFun (congrFun h x) y)

instance : Countable MatchingVertex := inferInstance

private def MatchingBlock.pairSetoid (i : ℕ) (b : MatchingBlock) : PairSetoid (Fin b.1.1) :=
  if h : i < b.1.2.1 then b.1.2.2 ⟨i, h⟩ else PairSetoid.singletons _

/-- A fixed sequence of pair setoids which realizes every finite template on infinitely many
disjoint copies of its vertex set. -/
def universalPairSetoid (i : ℕ) : PairSetoid MatchingVertex :=
  PairSetoid.disjointUnion (MatchingBlock.pairSetoid i)

/-- To test a free ultrafilter for the T-point property, it suffices to pull back a single
sequence of pair setoids along all embeddings into a countable set. -/
theorem isTPoint_iff_universal_pair_setoids (U : Ultrafilter ℕ) :
    IsTPoint U ↔ (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧
      ∀ e : ℕ ↪ MatchingVertex, HasThinMember U (fun i => (universalPairSetoid i).comap e) := by
  rw [isTPoint_iff_pair_setoids]
  constructor
  · exact fun ⟨hfree, h⟩ => ⟨hfree, fun e => h _⟩
  · rintro ⟨hfree, h⟩
    refine ⟨hfree, fun r => ?_⟩
    obtain ⟨cut, band, hcut, hband⟩ := exists_matching_intervals r
    let even : Set ℕ := {x | band x % 2 = 0}
    have hparity : ∃ A ∈ U, ∀ ⦃x y : ℕ⦄, x ∈ A → y ∈ A → band x % 2 = band y % 2 := by
      rcases U.mem_or_compl_mem even with heven | hodd
      · refine ⟨even, heven, ?_⟩
        intro x y hx hy
        exact Eq.trans hx (Eq.symm hy)
      · refine ⟨evenᶜ, hodd, ?_⟩
        intro x y hx hy
        change band x % 2 ≠ 0 at hx
        change band y % 2 ≠ 0 at hy
        omega
    obtain ⟨A, hAU, hA⟩ := hparity
    let block (n : ℕ) : MatchingBlock := (⟨cut (n + 1), n + 1,
      fun i => (r i).comap ⟨Fin.val, Fin.val_injective⟩⟩, n)
    let vertex (n x : ℕ) (hx : x < cut (n + 1)) : MatchingVertex := ⟨block n, ⟨x, hx⟩⟩
    let e : ℕ ↪ MatchingVertex := ⟨fun x => vertex (band x) x (hcut x),
      fun _ _ hxy => congrArg (fun v : MatchingVertex => v.2.val) hxy⟩
    have hvertex (n m x : ℕ) (hnm : n = m) (hn : x < cut (n + 1)) (hm : x < cut (m + 1)) :
        vertex n x hn = vertex m x hm := by
      subst m
      rfl
    obtain ⟨T, hTU, hT⟩ := h e
    refine ⟨T ∩ A, Filter.inter_mem hTU hAU, fun i => ?_⟩
    obtain ⟨b, hb⟩ := hT i
    refine ⟨max b (cut i), ?_⟩
    intro x y hx hy hx' hy' hxy
    obtain ⟨hi, heq⟩ := hband i x y ((le_max_right _ _).trans hx')
      ((le_max_right _ _).trans hy') hxy (hA hx.2 hy.2)
    apply hb hx.1 hy.1 ((le_max_left _ _).trans hx') ((le_max_left _ _).trans hy')
    change (universalPairSetoid i).1 (vertex (band x) x (hcut x)) (vertex (band y) y (hcut y))
    rw [hvertex (band y) (band x) y heq.symm (hcut y) (heq.symm ▸ hcut y)]
    refine ⟨rfl, ?_⟩
    change (if h : i < band x + 1 then (r i).comap ⟨Fin.val, Fin.val_injective⟩
      else PairSetoid.singletons (Fin (cut (band x + 1)))).1
      ⟨x, hcut x⟩ ⟨y, heq.symm ▸ hcut y⟩
    rw [dif_pos (Nat.lt_succ_of_le hi)]
    exact hxy

private theorem exists_equiv_eqOn_mem (U : Ultrafilter ℕ) {α : Type} [Countable α] (e : ℕ ↪ α) :
    ∃ A ∈ U, ∃ f : ℕ ≃ α, Set.EqOn f e A := by
  classical
  let even : Set ℕ := {x | x % 2 = 0}
  have hinf (k : ℕ) (hk : k < 2) : ({x : ℕ | x % 2 = k} : Set ℕ).Infinite := by
    let f (n : ℕ) := 2 * n + k
    have hf : Function.Injective f := by
      intro m n h
      dsimp [f] at h
      omega
    refine (Set.infinite_range_of_injective hf).mono ?_
    rintro _ ⟨n, rfl⟩
    change (2 * n + k) % 2 = k
    omega
  have hco : ∃ A ∈ U, (Aᶜ : Set ℕ).Infinite := by
    rcases U.mem_or_compl_mem even with heven | hodd
    · refine ⟨even, heven, (hinf 1 (by decide)).mono ?_⟩
      intro n hn hne
      change n % 2 = 1 at hn
      change n % 2 = 0 at hne
      omega
    · exact ⟨evenᶜ, hodd, by simpa only [compl_compl] using hinf 0 (by decide)⟩
  obtain ⟨A, hAU, hA⟩ := hco
  let B := e '' A
  have hB : (Bᶜ : Set α).Infinite := by
    refine (hA.image e.injective.injOn).mono ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hx (e.injective hxy ▸ hy)
  have : Infinite ↥(Aᶜ : Set ℕ) := hA.to_subtype
  have : Infinite ↥(Bᶜ : Set α) := hB.to_subtype
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ↥(Aᶜ : Set ℕ)) (β := ↥(Bᶜ : Set α))
  let f := (Equiv.Set.compl (Equiv.Set.image e A e.injective)).symm g
  exact ⟨A, hAU, f.1, fun _ hx => f.2 ⟨_, hx⟩⟩

/-- There is one sequence of pair setoids on `ℕ` whose relabelings suffice to test the
T-point property of every free ultrafilter. -/
theorem exists_universal_pair_setoids :
    ∃ r : ℕ → PairSetoid ℕ, ∀ U : Ultrafilter ℕ,
      IsTPoint U ↔ (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧
        ∀ σ : Equiv.Perm ℕ, HasThinMember U (fun i => (r i).comap σ.toEmbedding) := by
  have : Infinite MatchingVertex := Infinite.of_injective
    (fun n : ℕ => (⟨(⟨1, 0, Fin.elim0⟩, n), 0⟩ : MatchingVertex))
    (fun _ _ h => congrArg (fun x : MatchingVertex => x.1.2) h)
  obtain ⟨f⟩ := nonempty_equiv_of_countable (α := ℕ) (β := MatchingVertex)
  refine ⟨fun i => (universalPairSetoid i).comap f.toEmbedding, fun U => ?_⟩
  rw [isTPoint_iff_universal_pair_setoids]
  constructor
  · exact fun ⟨hfree, h⟩ => ⟨hfree, fun σ => h (σ.trans f).toEmbedding⟩
  · rintro ⟨hfree, h⟩
    refine ⟨hfree, fun e => ?_⟩
    obtain ⟨A, hAU, g, hag⟩ := exists_equiv_eqOn_mem U e
    obtain ⟨T, hTU, hT⟩ := h (g.trans f.symm)
    refine ⟨T ∩ A, Filter.inter_mem hTU hAU, fun i => ?_⟩
    obtain ⟨b, hb⟩ := hT i
    refine ⟨b, fun x y hx hy hx' hy' hxy => hb hx.1 hy.1 hx' hy' ?_⟩
    change (universalPairSetoid i).1 (f (f.symm (g x))) (f (f.symm (g y)))
    rw [f.apply_symm_apply, f.apply_symm_apply, hag hx.2, hag hy.2]
    exact hxy

/-- A family of sequences admits one free ultrafilter with a thin member for every sequence
exactly when their thin members can be chosen with all finite intersections infinite. -/
theorem exists_ultrafilter_iff_centered_thin_members {ι : Type*} (r : ι → ℕ → PairSetoid ℕ) :
    (∃ U : Ultrafilter ℕ, (∀ n : ℕ, ({n} : Set ℕ) ∉ U) ∧ ∀ j, HasThinMember U (r j)) ↔
      ∃ T : ι → Set ℕ, (∀ j, IsEventuallyThinFor (r j) (T j)) ∧
        ∀ s : Set ι, s.Finite → (⋂ j ∈ s, T j).Infinite := by
  constructor
  · rintro ⟨U, hfree, h⟩
    choose T hTU hT using h
    refine ⟨T, hT, fun s hs hfin => ?_⟩
    have hmem : (⋂ j ∈ s, T j) ∈ U := (Filter.biInter_mem hs).mpr fun j _ => hTU j
    obtain ⟨x, _, hU⟩ := U.eq_pure_of_finite_mem hfin hmem
    exact hfree x (hU ▸ by simp)
  · rintro ⟨T, hT, hfinite⟩
    let F := Filter.generate (Set.range T)
    have hinf {A : Set ℕ} (hA : A ∈ F) : A.Infinite := by
      obtain ⟨s, hs, hsfin, hsub⟩ := Filter.mem_generate_iff.mp hA
      have : Finite s := hsfin.to_subtype
      choose j hj using fun S : s => Set.mem_range.mp (hs S.2)
      refine (hfinite (Set.range j) (Set.finite_range j)).mono ?_
      intro x hx
      apply hsub
      refine Set.mem_sInter.mpr fun S hS => ?_
      have hx' := Set.mem_iInter₂.mp hx (j ⟨S, hS⟩) ⟨⟨S, hS⟩, rfl⟩
      rwa [hj ⟨S, hS⟩] at hx'
    have hproper : (F ⊓ Filter.cofinite).NeBot := by
      apply Filter.inf_neBot_iff.mpr
      intro A hA B hB
      rw [← Set.sdiff_compl]
      exact ((hinf hA).sdiff (Filter.mem_cofinite.mp hB)).nonempty
    obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_iff.mpr hproper
    refine ⟨U, ?_, fun j => ⟨T j, ?_, hT j⟩⟩
    · intro n hn
      exact U.compl_notMem hn ((hU.trans inf_le_right) (Set.finite_singleton n).compl_mem_cofinite)
    · exact (hU.trans inf_le_left) (Filter.GenerateSets.basic (Set.mem_range_self j))

/-- Existence of a T-point is equivalent to a choice of thin sets for all pullbacks of the
explicit universal sequence, with every finite intersection infinite. -/
theorem exists_tPoint_iff_centered_universal :
    (∃ U : Ultrafilter ℕ, IsTPoint U) ↔
      ∃ T : (ℕ ↪ MatchingVertex) → Set ℕ,
        (∀ e, IsEventuallyThinFor (fun i => (universalPairSetoid i).comap e) (T e)) ∧
        ∀ s : Set (ℕ ↪ MatchingVertex), s.Finite → (⋂ e ∈ s, T e).Infinite := by
  simp only [isTPoint_iff_universal_pair_setoids]
  exact exists_ultrafilter_iff_centered_thin_members _

/-- At most `t` members always meet. For any `t` pair setoids and any forbidden set
of size at most `K`, some member avoids the forbidden set and meets each class at most once. -/
def HasFiniteThinFamily (t K N : ℕ) : Prop :=
  ∃ C : Set (Set (Fin N)),
    (∀ s : Finset (Set (Fin N)), (↑s : Set (Set (Fin N))) ⊆ C → s.card ≤ t →
      ∃ x : Fin N, ∀ A ∈ s, x ∈ A) ∧
    ∀ r : Fin t → PairSetoid (Fin N), ∀ F : Set (Fin N), F.encard ≤ K →
      ∃ A ∈ C, Disjoint A F ∧
        ∀ i, ∀ ⦃x y⦄, x ∈ A → y ∈ A → (r i).1 x y → x = y

private theorem encard_matching_neighbors {t b N : ℕ} (r : ℕ → PairSetoid ℕ) (e : Fin N ↪ ℕ) :
    {z | ∃ i < t, ∃ x < b, (r i).1 (e z) x}.encard ≤ ↑(t * b * 2) := by
  classical
  let s := (Finset.range t) ×ˢ (Finset.range b)
  let D (ix : ℕ × ℕ) := {z | (r ix.1).1 (e z) ix.2}
  have hD (ix : ℕ × ℕ) : (D ix).encard ≤ 2 :=
    (Set.encard_le_encard_of_injOn (f := e) (fun _ hz => hz) e.injective.injOn).trans
      ((r ix.1).2 ix.2)
  have hEq : {z | ∃ i < t, ∃ x < b, (r i).1 (e z) x} = ⋃ ix ∈ s, D ix := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, s, Finset.mem_product, Finset.mem_range, D]
    constructor
    · rintro ⟨i, hi, x, hx, hz⟩
      exact ⟨(i, x), ⟨hi, hx⟩, hz⟩
    · rintro ⟨⟨i, x⟩, ⟨hi, hx⟩, hz⟩
      exact ⟨i, hi, x, hx, hz⟩
  rw [hEq]
  calc
    _ ≤ ∑ ix ∈ s, (D ix).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _ix ∈ s, (2 : ℕ∞) := Finset.sum_le_sum fun ix _ => hD ix
    _ = _ := by simp [s, Finset.card_product]

/-- Finite intersecting families with the matching avoidance property suffice to construct
a T-point. Each finite block also avoids neighbors of all earlier vertices. -/
theorem exists_tPoint_of_finite_thin_families
    (h : ∀ t K, ∃ N, HasFiniteThinFamily (t + 1) K N) : ∃ U : Ultrafilter ℕ, IsTPoint U := by
  classical
  choose size hsize using h
  let cut : ℕ → ℕ := Nat.rec 0 (fun n b => b + size n ((n + 1) * b * 2) + 1)
  let N (n : ℕ) := size n ((n + 1) * cut n * 2)
  have hcut (n : ℕ) : cut (n + 1) = cut n + N n + 1 := rfl
  have hmono : StrictMono cut := strictMono_nat_of_lt_succ fun n => by rw [hcut]; omega
  have hle (n : ℕ) : n ≤ cut n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hmono (Nat.lt_succ_self n)))
  let e (n : ℕ) : Fin (N n) ↪ ℕ :=
    ⟨fun x => cut n + x, fun _ _ hxy => Fin.ext (Nat.add_left_cancel hxy)⟩
  have elo (n : ℕ) (z : Fin (N n)) : cut n ≤ e n z := Nat.le_add_right _ _
  have ehi (n : ℕ) (z : Fin (N n)) : e n z < cut (n + 1) := by
    rw [hcut]
    change cut n + z.val < _
    have := z.isLt
    omega
  have hfamily (n : ℕ) : HasFiniteThinFamily (n + 1) ((n + 1) * cut n * 2) (N n) :=
    hsize n _
  choose C hcenter havoid using hfamily
  let ι := ℕ ↪ MatchingVertex
  let r (j : ι) (i : ℕ) := (universalPairSetoid i).comap j
  let F (j : ι) (n : ℕ) := {z | ∃ i < n + 1, ∃ x < cut n, (r j i).1 (e n z) x}
  have hchoose (j : ι) (n : ℕ) := havoid n (fun i => (r j i).comap (e n)) (F j n)
    (encard_matching_neighbors (r j) (e n))
  choose A hAC hdis hind using hchoose
  let T (j : ι) := ⋃ n, e n '' A j n
  apply exists_tPoint_iff_centered_universal.mpr
  refine ⟨T, ?_, ?_⟩
  · intro j i
    refine ⟨cut i, ?_⟩
    intro x y hx hy hx' hy' hxy
    obtain ⟨m, u, hu, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, v, hv, rfl⟩ := Set.mem_iUnion.mp hy
    have him : i < m + 1 := hmono.lt_iff_lt.mp (hx'.trans_lt (ehi m u))
    have hin : i < n + 1 := hmono.lt_iff_lt.mp (hy'.trans_lt (ehi n v))
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exfalso
      apply Set.disjoint_left.mp (hdis j n) hv
      exact ⟨i, hin, e m u, (ehi m u).trans_le (hmono.monotone hmn), (r j i).1.symm' hxy⟩
    · exact congrArg (e m) (hind j m ⟨i, him⟩ hu hv hxy)
    · exfalso
      apply Set.disjoint_left.mp (hdis j m) hu
      exact ⟨i, him, e n v, (ehi n v).trans_le (hmono.monotone hnm), hxy⟩
  · intro s hs
    apply Set.infinite_of_forall_exists_gt
    intro b
    let n := max (b + 1) hs.toFinset.card
    let S := hs.toFinset.image (fun j => A j n)
    have hsub : (↑S : Set (Set (Fin (N n)))) ⊆ C n := by
      intro D hD
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
      exact hAC j n
    have hcard : S.card ≤ n + 1 := Finset.card_image_le.trans
      ((le_max_right _ _).trans (Nat.le_succ _))
    obtain ⟨z, hz⟩ := hcenter n S hsub hcard
    refine ⟨e n z, Set.mem_iInter₂.mpr fun j hj => ?_, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨n, z, hz _ (Finset.mem_image.mpr
        ⟨j, hs.mem_toFinset.mpr hj, rfl⟩), rfl⟩
    · exact (show b < n from (Nat.lt_succ_self b).trans_le (le_max_left _ _)).trans_le
        ((hle n).trans (elo n z))

private def rowPairSetoid (a b : ℕ) : PairSetoid (ℕ × ℕ) := by
  let key (z : ℕ × ℕ) := (if z.1 = b then a else z.1, z.2)
  refine ⟨Setoid.ker key, fun y => ?_⟩
  have hsub : {x | Setoid.ker key x y} ⊆ {key y, (b, y.2)} := by
    rintro ⟨c, z⟩ (h : key (c, z) = key y)
    by_cases hc : c = b
    · exact Set.mem_insert_of_mem _ (by simpa [hc, key] using congrArg Prod.snd h)
    · have he : (c, z) = key y := by simpa only [key, hc, if_false] using h
      rw [he]
      exact Set.mem_insert _ _
  exact (Set.encard_mono hsub).trans ((Set.encard_insert_le {(b, y.2)} (key y)).trans
    (by change ({(b, y.2)} : Set (ℕ × ℕ)).encard + 1 ≤ 2; norm_num))

/-- The Fubini product of two free ultrafilters, encoded using `Nat.pair`, fails the T-point
condition. Two distinct large rows of any member have infinitely many common columns. -/
theorem not_isTPoint_fubini_product (p q : Ultrafilter ℕ)
    (hp : ∀ n : ℕ, ({n} : Set ℕ) ∉ p) (hq : ∀ n : ℕ, ({n} : Set ℕ) ∉ q) :
    ¬ IsTPoint (p.bind (fun a => q.map (Nat.pair a))) := by
  intro hTPoint
  let r (i : ℕ) : PairSetoid ℕ :=
    (rowPairSetoid (Nat.unpair i).1 (Nat.unpair i).2).comap Nat.pairEquiv.symm.toEmbedding
  obtain ⟨T, hTU, hT⟩ := (isTPoint_iff_pair_setoids _).mp hTPoint |>.2 r
  let L := {a | (Nat.pair a) ⁻¹' T ∈ q}
  have hL : L ∈ p := Filter.mem_bind'.mp hTU
  have hLinf : L.Infinite := by
    intro hfin
    obtain ⟨a, _, hEq⟩ := p.eq_pure_of_finite_mem hfin hL
    exact hp a (hEq ▸ by simp)
  obtain ⟨a, ha⟩ := hLinf.nonempty
  obtain ⟨b, hb, hab⟩ := hLinf.exists_notMem_finite (Set.finite_singleton a)
  let i := Nat.pair a b
  obtain ⟨c, hc⟩ := hT i
  have htail : Set.Ici c ∈ q := by
    rw [← Set.compl_Iio, q.compl_mem_iff_notMem]
    intro hfin
    obtain ⟨z, _, hEq⟩ := q.eq_pure_of_finite_mem (Set.finite_Iio c) hfin
    exact hq z (hEq ▸ by simp)
  obtain ⟨z, ⟨haz, hbz⟩, hcz⟩ := Filter.nonempty_of_mem (f := (q : Filter ℕ))
    (Filter.inter_mem (Filter.inter_mem (show (Nat.pair a) ⁻¹' T ∈ q from ha)
      (show (Nat.pair b) ⁻¹' T ∈ q from hb)) htail)
  have hrel : (r i).1 (Nat.pair a z) (Nat.pair b z) := by
    change (rowPairSetoid (Nat.unpair i).1 (Nat.unpair i).2).1
      (Nat.unpair (Nat.pair a z)) (Nat.unpair (Nat.pair b z))
    rw [show Nat.unpair i = (a, b) from Nat.unpair_pair a b]
    simp only [Nat.unpair_pair]
    change (ite (a = b) a a, z) = (ite (b = b) a b, z)
    simp
  have heq := hc haz hbz (hcz.trans (Nat.right_le_pair a z))
    (hcz.trans (Nat.right_le_pair b z)) hrel
  exact hab (Set.mem_singleton_iff.mpr (Nat.pair_eq_pair.mp heq).1.symm)

private def coreIntersection {ι α : Type*} (B : ι → Set α) (s : Finset ι) : Set α :=
  {x | ∀ j ∈ s, x ∈ B j}

private def pairCollisions {α : Type} (r : PairSetoid α) (B : Set α) : Set α :=
  {x ∈ B | ∃ y ∈ B, x ≠ y ∧ r.1 x y}

/-- Uniform lower bounds on intersections leave room to delete endpoints of matching edges
and the forbidden vertices in the finite-block reduction. -/
theorem hasFiniteThinFamily_of_cores {t K N M : ℕ} {L : ℝ}
    (B : Fin M → Set (Fin N)) (hM : t ≤ M) (hL : 0 ≤ L)
    (hlarge : ∀ s : Finset (Fin M), s.card = t →
      (t : ℝ) * ((t : ℝ) * L + K) < (coreIntersection B s).ncard)
    (hgood : ∀ r : Fin t → PairSetoid (Fin N), ∃ j, ∀ s : Finset (Fin M),
      s.card = t → j ∈ s → ∀ i,
        ((coreIntersection B s ∩ pairCollisions (r i) (B j)).ncard : ℝ) ≤ L) :
    HasFiniteThinFamily t K N := by
  classical
  let C : Set (Set (Fin N)) := {A | ∃ j : Fin M, ∀ s : Finset (Fin M),
    s.card = t → j ∈ s → ((coreIntersection B s \ A).ncard : ℝ) ≤ (t : ℝ) * L + K}
  refine ⟨C, ?_, ?_⟩
  · intro v hv hcard
    choose j hj using fun A : v => hv A.2
    let w := v.attach.image j
    obtain ⟨s, hws, -, hs⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ w) (Finset.card_image_le.trans (by simpa using hcard))
      (by simpa using hM)
    have hmem (A : v) : j A ∈ s := hws (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
    by_contra! hnone
    have hsub : coreIntersection B s ⊆ ⋃ A ∈ v, coreIntersection B s \ A := by
      intro x hx
      obtain ⟨A, hAv, hxA⟩ := hnone x
      exact Set.mem_iUnion₂.mpr ⟨A, hAv, hx, hxA⟩
    have hsum : (∑ A ∈ v, ((coreIntersection B s \ A).ncard : ℝ)) ≤
        (t : ℝ) * ((t : ℝ) * L + K) := by
      calc
        _ ≤ ∑ _A ∈ v, ((t : ℝ) * L + K) := Finset.sum_le_sum fun A hA =>
          hj ⟨A, hA⟩ s hs (hmem ⟨A, hA⟩)
        _ = (v.card : ℝ) * ((t : ℝ) * L + K) := by simp [mul_add]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hle : ((coreIntersection B s).ncard : ℝ) ≤
        ∑ A ∈ v, ((coreIntersection B s \ A).ncard : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Set.ncard_le_ncard hsub).trans (v.set_ncard_biUnion_le _)
    exact ((hlarge s hs).not_ge (hle.trans hsum))
  · intro r F hF
    obtain ⟨j, hj⟩ := hgood r
    let D := ⋃ i, pairCollisions (r i) (B j)
    let A := B j \ (D ∪ F)
    refine ⟨A, ⟨j, ?_⟩, Set.disjoint_left.mpr (fun _ hx hy => hx.2 (Or.inr hy)), ?_⟩
    · intro s hs hjs
      have hsub : coreIntersection B s \ A ⊆
          (⋃ i, coreIntersection B s ∩ pairCollisions (r i) (B j)) ∪ F := by
        rintro x ⟨hx, hxA⟩
        have hxDF : x ∈ D ∪ F := by
          by_contra h
          exact hxA ⟨hx j hjs, h⟩
        rcases hxDF with hxD | hxF
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxD
          exact Or.inl (Set.mem_iUnion.mpr ⟨i, hx, hi⟩)
        · exact Or.inr hxF
      have hD : ((⋃ i, coreIntersection B s ∩ pairCollisions (r i) (B j)).ncard : ℝ) ≤ t * L := by
        calc
          _ ≤ ∑ i, ((coreIntersection B s ∩ pairCollisions (r i) (B j)).ncard : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast Set.ncard_iUnion_le_of_fintype (fun i => coreIntersection B s ∩ pairCollisions (r i) (B j))
          _ ≤ ∑ _i : Fin t, L := Finset.sum_le_sum fun i _ => hj s hs hjs i
          _ = _ := by simp
      have hF' : (F.ncard : ℝ) ≤ K := by
        exact_mod_cast (ENat.toNat_le_of_le_natCast hF)
      calc
        _ ≤ (((⋃ i, coreIntersection B s ∩ pairCollisions (r i) (B j)) ∪ F).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub
        _ ≤ ((⋃ i, coreIntersection B s ∩ pairCollisions (r i) (B j)).ncard : ℝ) + F.ncard := by
          rw [← Nat.cast_add]
          exact_mod_cast Set.ncard_union_le _ _
        _ ≤ _ := add_le_add hD hF'
    · intro i x y hx hy hxy
      by_contra hne
      exact hx.2 (Or.inl (Set.mem_iUnion.mpr ⟨i, hx.1, y, hy.1, hne, hxy⟩))

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal ENNReal BigOperators

noncomputable section

private abbrev bitMeasure (p : I) : Measure Bool := Ber(true, false, p)

private abbrev bitProduct (ι : Type) [Fintype ι] (p : I) : Measure (ι → Bool) :=
  Measure.pi fun _ => bitMeasure p

private def allMarked {ι : Type} (s : Finset ι) : Set (ι → Bool) :=
  {ω | ∀ x ∈ s, ω x = true}

private theorem measure_allMarked {ι : Type} [Fintype ι] (p : I) (s : Finset ι) :
    bitProduct ι p (allMarked s) = ENNReal.ofReal (p : ℝ) ^ s.card := by
  change bitProduct ι p ((s : Set ι).pi fun _ => ({true} : Set Bool)) = _
  rw [Measure.pi_pi_finset]
  have hp : unitInterval.toNNReal p = (p : ℝ).toNNReal := by
    ext
    simp [Real.toNNReal_of_nonneg p.2.1]
  simp [bitMeasure, ENNReal.ofReal, hp]

private theorem indep_allMarked {ι κ : Type} [Fintype ι] (p : I) (u : κ → Finset ι)
    (hu : Pairwise fun i j => Disjoint (u i) (u j)) :
    iIndepSet (fun i => allMarked (u i)) (bitProduct ι p) := by
  classical
  refine (iIndepSet_iff_meas_biInter (fun i => (Set.toFinite _).measurableSet)).mpr ?_
  intro s
  have heq : (⋂ i ∈ s, allMarked (u i)) = allMarked (s.biUnion u) := by
    ext ω
    simp only [Set.mem_iInter, allMarked, Set.mem_ofPred_eq, Finset.mem_biUnion]
    constructor
    · intro h x hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact h i hi x hxi
    · intro h i hi x hxi
      exact h x ⟨i, hi, hxi⟩
  simp only [heq, measure_allMarked, Finset.card_biUnion (fun i _ j _ hij => hu hij), ← Finset.prod_pow_eq_pow_sum]

private theorem ncard_eq_sum_indicator {ι Ω : Type} [Fintype ι] (S : ι → Set Ω) (ω : Ω) :
    ({i | ω ∈ S i}.ncard : ℝ) = ∑ i, (S i).indicator 1 ω := by
  classical
  let s := Finset.univ.filter fun i => ω ∈ S i
  have hs : (↑s : Set ι) = {i | ω ∈ S i} := by ext i; simp [s]
  rw [← hs, Set.ncard_coe_finset]
  calc
    (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
    _ = _ := by simp [s, Set.indicator_apply]

private theorem measure_count_deviation {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ι → Set Ω}
    (hm : ∀ i, MeasurableSet (S i)) (hI : iIndepSet S μ)
    {n : ℕ} (hn : Fintype.card ι ≤ n) {e : ℝ} (he : 0 < e) :
    (μ.real {ω | e ≤ ({i | ω ∈ S i}.ncard : ℝ) - ∑ i, μ.real (S i)} ≤
      Real.exp (-e ^ 2 / (2 * n))) ∧
    (μ.real {ω | e ≤ (∑ i, μ.real (S i)) - ({i | ω ∈ S i}.ncard : ℝ)} ≤
      Real.exp (-e ^ 2 / (2 * n))) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have hcount (ω : Ω) : ({i | ω ∈ S i}.ncard : ℝ) = 0 := by
      simp [ncard_eq_sum_indicator]
    simp [hcount, not_le.mpr he, (Real.exp_pos _).le]
  | inr h =>
    let X (i : ι) (ω : Ω) : ℝ := (S i).indicator 1 ω
    have hX : iIndepFun X μ := hI.iIndepFun_indicator
    have hsub (i : ι) : HasSubgaussianMGF
        (fun ω => X i ω - ∫ ω, X i ω ∂μ) (1 / 4) μ := by
      convert hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := X i) (a := 0) (b := 1)
        (measurable_const.indicator (hm i)).aemeasurable
        (ae_of_all _ fun ω => by by_cases hi : ω ∈ S i <;> simp [X, hi]) using 1
      norm_num
    have hmean (i : ι) : (∫ ω, X i ω ∂μ) = μ.real (S i) := integral_indicator_one (hm i)
    have hc : iIndepFun (fun i ω => X i ω - μ.real (S i)) μ :=
      hX.comp (fun i z => z - μ.real (S i)) (by fun_prop)
    have hh := HasSubgaussianMGF.sum_of_iIndepFun hc (s := Finset.univ)
      (c := fun _ => 1 / 4) (fun i _ => by simpa only [hmean] using hsub i)
    have hsum (ω : Ω) : (∑ i, (X i ω - μ.real (S i))) =
        ({i | ω ∈ S i}.ncard : ℝ) - ∑ i, μ.real (S i) := by
      rw [Finset.sum_sub_distrib, ncard_eq_sum_indicator]
    have hpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hn' : (Fintype.card ι : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := hpos.trans_le hn'
    have hsumc : (∑ _i : ι, (1 / 4 : ℝ)) = (Fintype.card ι : ℝ) / 4 := by
      simp [div_eq_mul_inv]
    have hbound : Real.exp (-e ^ 2 / (2 * ∑ _i : ι, (1 / 4 : ℝ≥0))) ≤
        Real.exp (-e ^ 2 / (2 * n)) := by
      push_cast
      rw [hsumc]
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (sq_nonneg e))
      linarith
    refine ⟨?_, ?_⟩
    · exact (by simpa only [hsum] using hh.measure_ge_le he.le : _ ≤ _).trans hbound
    · have heq : {ω | e ≤ -∑ i, (X i ω - μ.real (S i))} =
          {ω | e ≤ (∑ i, μ.real (S i)) - ({i | ω ∈ S i}.ncard : ℝ)} := by
        simp only [hsum, neg_sub]
      rw [← heq]
      exact (hh.neg.measure_ge_le he.le).trans hbound


private def marked {ι : Type} (ω : ι → Bool) : Set ι :=
  {x | ω x = true}

private abbrev tableProduct (ι α : Type) [Fintype ι] [Fintype α] (p : I) :
    Measure (ι → α → Bool) :=
  Measure.pi fun _ => bitProduct α p

private def overlapEvent {ι α : Type} (s : Finset ι) (x : α) : Set (ι → α → Bool) :=
  {ω | ∀ j ∈ s, ω j x = true}

private theorem measure_overlap_biInter {ι α : Type} [Fintype ι] [Fintype α]
    (p : I) (s : Finset ι) (v : Finset α) :
    tableProduct ι α p (⋂ x ∈ v, overlapEvent s x) =
      (ENNReal.ofReal (p : ℝ) ^ s.card) ^ v.card := by
  classical
  have heq : (⋂ x ∈ v, overlapEvent s x) = (s : Set ι).pi (fun _ => allMarked v) := by
    ext ω
    simp only [Set.mem_iInter, overlapEvent, Set.mem_pi, Finset.mem_coe, allMarked, Set.mem_ofPred_eq]
    exact ⟨fun h j hj x hx => h x hx j hj, fun h x hx j hj => h j hj x hx⟩
  rw [heq, Measure.pi_pi_finset]
  simp [measure_allMarked, ← pow_mul, Nat.mul_comm]

private theorem measure_overlap_event {ι α : Type} [Fintype ι] [Fintype α] (p : I)
    (s : Finset ι) (x : α) : (tableProduct ι α p).real (overlapEvent s x) = (p : ℝ) ^ s.card := by
  classical
  simpa [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal (show 0 ≤ (p : ℝ) from p.2.1)]
    using congrArg ENNReal.toReal (measure_overlap_biInter p s {x})

private theorem indep_overlap_events {ι α : Type} [Fintype ι] [Fintype α] (p : I)
    (s : Finset ι) : iIndepSet (overlapEvent (α := α) s) (tableProduct ι α p) := by
  classical
  refine (iIndepSet_iff_meas_biInter (fun x => (Set.toFinite _).measurableSet)).mpr ?_
  intro v
  rw [measure_overlap_biInter]
  have hsingle (x : α) : tableProduct ι α p (overlapEvent s x) =
      ENNReal.ofReal (p : ℝ) ^ s.card := by
    simpa using measure_overlap_biInter p s {x}
  simp [hsingle]

private theorem measure_overlap_deviation {ι α : Type} [Fintype ι] [Fintype α] (p : I)
    (s : Finset ι) {e : ℝ} (he : 0 < e) :
    ( (tableProduct ι α p).real
        {ω | e ≤ ({x | ω ∈ overlapEvent s x}.ncard : ℝ) -
          (Fintype.card α : ℝ) * (p : ℝ) ^ s.card} ≤ Real.exp (-e ^ 2 / (2 * Fintype.card α))) ∧
    ( (tableProduct ι α p).real
        {ω | e ≤ (Fintype.card α : ℝ) * (p : ℝ) ^ s.card -
          ({x | ω ∈ overlapEvent s x}.ncard : ℝ)} ≤ Real.exp (-e ^ 2 / (2 * Fintype.card α))) := by
  simpa [measure_overlap_event] using measure_count_deviation (μ := tableProduct ι α p)
    (S := overlapEvent s) (fun _ => (Set.toFinite _).measurableSet)
    (indep_overlap_events p s) (le_refl (Fintype.card α)) he


private theorem pairSetoid_class_eq_pair {α : Type} (r : PairSetoid α) {x y : α}
    (hne : x ≠ y) (hxy : r.1 x y) : {z | r.1 z x} = {x, y} := by
  have hsub : ({x, y} : Set α) ⊆ {z | r.1 z x} := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hy
    · exact r.1.refl' _
    · rw [Set.mem_singleton_iff] at hy
      exact hy.symm ▸ r.1.symm' hxy
  exact (((Set.finite_singleton y).insert x).eq_of_subset_of_encard_le hsub
    (by rw [Set.encard_pair hne]; exact r.2 x)).symm

/-- Only two-element classes meeting the test set can contribute to collisions. Their
occupancy indicators are independent because the classes are disjoint. -/
private theorem measure_pairCollisions {α : Type} [Fintype α]
    (p : I) (r : PairSetoid α) (W : Set α) {L e : ℝ} (he : 0 < e)
    (hL : (W.ncard : ℝ) * (p : ℝ) ^ 2 + e ≤ L / 2) :
    (bitProduct α p).real {ω | L < ((W ∩ pairCollisions r (marked ω)).ncard : ℝ)} ≤
      Real.exp (-e ^ 2 / (2 * Fintype.card α)) := by
  classical
  let P := {A : Set α | A ∈ r.1.classes ∧ A.ncard = 2 ∧ (A ∩ W).Nonempty}
  let u (A : P) := (Set.toFinite A.1).toFinset
  have hucard (A : P) : (u A).card = 2 := by
    change (Set.toFinite A.1).toFinset.card = 2
    rw [← Set.ncard_eq_toFinset_card]
    exact A.2.2.1
  have hdis (A B : P) (hne : A ≠ B) : Disjoint (u A) (u B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hpart := Setoid.isPartition_classes r.1
    exact Set.disjoint_left.mp (hpart.pairwiseDisjoint A.2.1 B.2.1 (mt Subtype.ext hne))
      (by simpa [u] using hx) (by simpa [u] using hy)
  let S (A : P) := allMarked (u A)
  have hpmean (A : P) : (bitProduct α p).real (S A) = (p : ℝ) ^ 2 := by
    change (bitProduct α p (allMarked (u A))).toReal = _
    rw [measure_allMarked, hucard, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal p.2.1]
  choose rep hrep using fun A : P => A.2.2.2
  let f (A : P) : W := ⟨rep A, (hrep A).2⟩
  have hf : Function.Injective f := by
    intro A B h
    by_contra hne
    exact Finset.disjoint_left.mp (hdis A B hne)
      (by simpa [u] using (hrep A).1)
      (by simpa [u, show rep A = rep B from congrArg Subtype.val h] using (hrep B).1)
  have hcard : Fintype.card P ≤ W.ncard := by
    simpa [Set.ncard_eq_toFinset_card'] using Fintype.card_le_of_injective f hf
  have hmean : (∑ A : P, (bitProduct α p).real (S A)) ≤ (W.ncard : ℝ) * (p : ℝ) ^ 2 := by
    simp only [hpmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  have hcounter (ω : α → Bool) :
      (W ∩ pairCollisions r (marked ω)).ncard ≤ 2 * {A : P | ω ∈ S A}.ncard := by
    let v := (Set.toFinite {A : P | ω ∈ S A}).toFinset
    have hcov : W ∩ pairCollisions r (marked ω) ⊆ ⋃ A ∈ v, A.1 := by
      rintro x ⟨hxW, hx, y, hy, hxy, hr⟩
      have hpair := pairSetoid_class_eq_pair r hxy hr
      let A : P := ⟨{z | r.1 z x}, r.1.mem_classes x,
        hpair ▸ Set.ncard_pair hxy, ⟨x, r.1.refl' x, hxW⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨A, ?_, r.1.refl' x⟩
      show A ∈ (Set.toFinite {A : P | ω ∈ S A}).toFinset
      rw [Set.Finite.mem_toFinset]
      change ∀ z ∈ u A, ω z = true
      intro z hz
      have hzc : z ∈ A.1 := by simpa [u] using hz
      change z ∈ {z | r.1 z x} at hzc
      rw [hpair] at hzc
      rcases Set.mem_insert_iff.mp hzc with rfl | hzy
      · exact hx
      · rwa [Set.mem_singleton_iff.mp hzy]
    calc
      _ ≤ (⋃ A ∈ v, A.1).ncard := Set.ncard_le_ncard hcov
      _ ≤ ∑ A ∈ v, A.1.ncard := v.set_ncard_biUnion_le _
      _ = 2 * {A : P | ω ∈ S A}.ncard := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite {A : P | ω ∈ S A})]
        simp [fun A : P => A.2.2.1, v, Nat.mul_comm]
  have hcard' : Fintype.card P ≤ Fintype.card α :=
    hcard.trans (by simpa using Set.ncard_le_ncard (Set.subset_univ W))
  refine (measureReal_mono ?_).trans (measure_count_deviation
    (μ := bitProduct α p) (S := S) (fun _ => (Set.toFinite _).measurableSet)
    (indep_allMarked p u hdis) hcard' he).1
  intro ω hω
  have hh : ((W ∩ pairCollisions r (marked ω)).ncard : ℝ) ≤
      2 * ({A : P | ω ∈ S A}.ncard : ℝ) := by exact_mod_cast hcounter ω
  change L < ((W ∩ pairCollisions r (marked ω)).ncard : ℝ) at hω
  change e ≤ ({A : P | ω ∈ S A}.ncard : ℝ) - ∑ A : P, (bitProduct α p).real (S A)
  linarith

private theorem tableProduct_rows_le {ι α : Type} [Fintype ι] [Fintype α]
    (p : I) (R : Finset ι)
    (S : ({j : ι // j ∉ R} → α → Bool) → (j : R) → Set (α → Bool))
    (q : ℝ≥0∞) (hS : ∀ v j, bitProduct α p (S v j) ≤ q) :
    tableProduct ι α p {ω | ∀ j : R, ω j ∈ S (fun k => ω k) j} ≤ q ^ R.card := by
  classical
  let _ : Fintype ↥R := Subtype.fintype (fun j : ι => j ∈ R)
  have hcard : Fintype.card ↥R = R.card := by
    apply Fintype.card_of_subtype
    intro j
    rfl
  let E : Set ((R → α → Bool) × ({j : ι // j ∉ R} → α → Bool)) :=
    {v | ∀ j : R, v.1 j ∈ S v.2 j}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hf := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => bitProduct α p)
    (fun j => j ∈ R)
  change tableProduct ι α p ((MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : ι => α → Bool) (fun j => j ∈ R)) ⁻¹' E) ≤ _
  rw [hf.measure_preimage hE.nullMeasurableSet, Measure.prod_apply_symm hE]
  calc
    _ ≤ ∫⁻ _v, q ^ R.card ∂(Measure.pi fun _ : {j : ι // j ∉ R} => bitProduct α p) := by
      apply lintegral_mono
      intro v
      have heq : (fun x : R → α → Bool => (x, v)) ⁻¹' E = Set.univ.pi (S v) := by
        ext x
        simp [E, Set.mem_pi]
      dsimp only
      rw [heq, Measure.pi_pi]
      exact (Finset.prod_le_prod' (fun j _ => hS v j)).trans_eq
        (by simp only [Finset.prod_const, Finset.card_univ, hcard])
    _ = _ := by simp

/-- Color the candidate indices with independent fair bits and keep a marked index when
none of its witnesses is marked. Some coloring keeps at least the expected number. -/
private theorem exists_separated_witnesses {ι : Type} [Fintype ι] (s : ι → Finset ι) (k : ℕ)
    (hno : ∀ i, i ∉ s i) (hcard : ∀ i, (s i).card = k) :
    ∃ R : Finset ι, (Fintype.card ι : ℝ) / (2 : ℝ) ^ (k + 1) ≤ R.card ∧
      ∀ i ∈ R, Disjoint (s i) R := by
  classical
  let p : I := ⟨1 / 2, by norm_num⟩
  let μ := bitProduct ι p
  let E (i : ι) : Set (ι → Bool) := {ω | ω i = true ∧ ∀ j ∈ s i, ω j = false}
  let R (ω : ι → Bool) := Finset.univ.filter fun i => ω ∈ E i
  have hmass (i : ι) : μ.real (E i) = (1 / 2 : ℝ) ^ (k + 1) := by
    have heq : E i = (↑(insert i (s i)) : Set ι).pi
        (fun j => ({if j = i then true else false} : Set Bool)) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
        Finset.mem_insert, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hi, h⟩ j (rfl | hj)
        · simpa using hi
        · simpa [show j ≠ i from fun hji => hno i (hji ▸ hj)] using h j hj
      · intro h
        refine ⟨by simpa using h i (Or.inl rfl), fun j hj => ?_⟩
        simpa [show j ≠ i from fun hji => hno i (hji ▸ hj)] using h j (Or.inr hj)
    have hbit (j : ι) : bitMeasure p {if j = i then true else false} = (1 / 2 : ℝ≥0∞) := by
      by_cases hji : j = i <;> simp [hji, bitMeasure] <;>
        apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by norm_num)).mp <;>
        norm_num [p]
    rw [measureReal_def, heq]
    change ((bitProduct ι p) _).toReal = _
    rw [Measure.pi_pi_finset]
    simp only [hbit, Finset.prod_const, Finset.card_insert_of_notMem (hno i), hcard, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  have hsum (ω : ι → Bool) : (R ω).card = {i | ω ∈ E i}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [R]
  have hindicator (i : ι) : Integrable ((E i).indicator (1 : (ι → Bool) → ℝ)) μ :=
    (integrable_const 1).indicator (Set.toFinite _).measurableSet
  have hint : (∫ ω, ((R ω).card : ℝ) ∂μ) =
      (Fintype.card ι : ℝ) / (2 : ℝ) ^ (k + 1) := by
    simp_rw [hsum, ncard_eq_sum_indicator]
    rw [integral_finsetSum _ (fun i _ => hindicator i)]
    simp [integral_indicator_one (Set.toFinite _).measurableSet, hmass, div_eq_mul_inv]
  obtain ⟨ω, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Bool))
    (fun w => (R w).card) Finset.univ_nonempty
  refine ⟨R ω, ?_, ?_⟩
  · rw [← hint]
    have hIn : Integrable (fun w => ((R w).card : ℝ)) μ := by
      simp_rw [hsum, ncard_eq_sum_indicator]
      exact integrable_finsetSum _ (fun i _ => hindicator i)
    simpa using integral_mono hIn (integrable_const ((R ω).card : ℝ))
      (fun w => Nat.cast_le.mpr (hmax w (Finset.mem_univ w)))
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro j hj hRj
    have hEi : ω ∈ E i := (Finset.mem_filter.mp hi).2
    have hEj : ω ∈ E j := (Finset.mem_filter.mp hRj).2
    exact Bool.noConfusion (hEj.1.symm.trans (hEi.2 j hj))

private abbrev CoreIndices (M k : ℕ) :=
  ↥((Finset.univ : Finset (Fin M)).powersetCard k)

private theorem CoreIndices.card_eq (M k : ℕ) :
    Fintype.card (CoreIndices M k) = M.choose k := by
  simp [CoreIndices]

private theorem CoreIndices.val_card {M k : ℕ} (s : CoreIndices M k) : s.1.card = k :=
  (Finset.mem_powersetCard.mp s.2).2

private def tableIntersection {M N : ℕ} (ω : Fin M → Fin N → Bool) (s : Finset (Fin M)) :
    Set (Fin N) := coreIntersection (fun j => marked (ω j)) s

/-- If every row has a witness for excessive collisions, a fixed positive fraction can
be tested using witnesses outside that fraction. Fixing the outside rows then allows
the single-row probability bounds to multiply. -/
private theorem measure_many_bad_cores {k N M : ℕ} (p : I)
    (r : Fin (k + 1) → PairSetoid (Fin N)) {U L e : ℝ} (he : 0 < e)
    (hL : U * (p : ℝ) ^ 2 + e ≤ L / 2) :
    (tableProduct (Fin M) (Fin N) p).real
        {ω | ∀ j, ∃ s : CoreIndices M k, j ∉ s.1 ∧ ∃ i : Fin (k + 1),
          ((tableIntersection ω s.1).ncard : ℝ) ≤ U ∧
          L < ((tableIntersection ω s.1 ∩ pairCollisions (r i) (marked (ω j))).ncard : ℝ)} ≤
      (2 : ℝ) ^ M * (((M : ℝ) ^ k) * (k + 1)) ^ M *
        Real.exp (-(e ^ 2 / (2 * N)) * ((M : ℝ) / 2 ^ (k + 1))) := by
  classical
  let μ := tableProduct (Fin M) (Fin N) p
  let X := CoreIndices M k × Fin (k + 1)
  let a := e ^ 2 / (2 * N)
  let b := (M : ℝ) / 2 ^ (k + 1)
  let E (R : Finset (Fin M)) (w : Fin M → X) : Set (Fin M → Fin N → Bool) :=
    if b ≤ (R.card : ℝ) ∧ (∀ j ∈ R, Disjoint (w j).1.1 R) then
      {ω | ∀ j ∈ R,
        ((tableIntersection ω (w j).1.1).ncard : ℝ) ≤ U ∧
        L < ((tableIntersection ω (w j).1.1 ∩
          pairCollisions (r (w j).2) (marked (ω j))).ncard : ℝ)}
    else ∅
  have hE (R : Finset (Fin M)) (w : Fin M → X) : μ.real (E R w) ≤ Real.exp (-a * b) := by
    by_cases hR : b ≤ (R.card : ℝ) ∧ (∀ j ∈ R, Disjoint (w j).1.1 R)
    · let W (v : {j : Fin M // j ∉ R} → Fin N → Bool) (j : R) : Set (Fin N) :=
        {x | ∀ i (hi : i ∈ (w j).1.1), v ⟨i, fun h => Finset.disjoint_left.mp (hR.2 j j.2) hi h⟩ x = true}
      let S (v : {j : Fin M // j ∉ R} → Fin N → Bool) (j : R) : Set (Fin N → Bool) :=
        if ((W v j).ncard : ℝ) ≤ U then
          {ω | L < ((W v j ∩ pairCollisions (r (w j).2) (marked ω)).ncard : ℝ)}
        else ∅
      have hS (v) (j : R) : bitProduct (Fin N) p (S v j) ≤ ENNReal.ofReal (Real.exp (-a)) := by
        by_cases hW : ((W v j).ncard : ℝ) ≤ U
        · simp only [S, if_pos hW]
          apply (ENNReal.toReal_le_toReal (by finiteness) (by simp)).mp
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
          have := measure_pairCollisions p (r (w j).2) (W v j) he
            ((add_le_add (mul_le_mul_of_nonneg_right hW (sq_nonneg (p : ℝ))) (le_refl e)).trans hL)
          simpa [measureReal_def, a, neg_div] using this
        · simp [S, hW]
      have heq : E R w = {ω | ∀ j : R, ω j ∈ S (fun k => ω k) j} := by
        ext ω
        simp only [E, if_pos hR, Set.mem_ofPred_eq]
        constructor
        · intro h j
          have hj := h j j.2
          have hW : W (fun k => ω k) j = tableIntersection ω (w j).1.1 := rfl
          simpa only [S, hW, if_pos hj.1, Set.mem_ofPred_eq] using hj.2
        · intro h j hj
          let j' : R := ⟨j, hj⟩
          have hW : W (fun k => ω k) j' = tableIntersection ω (w j).1.1 := rfl
          have hh := h j'
          have hle : ((tableIntersection ω (w j).1.1).ncard : ℝ) ≤ U := by
            by_contra hn
            simp [S, hW, hn] at hh
          exact ⟨hle, by simpa only [S, hW, if_pos hle, Set.mem_ofPred_eq] using hh⟩
      have hb := tableProduct_rows_le p R S (ENNReal.ofReal (Real.exp (-a))) hS
      rw [heq, measureReal_def]
      refine (ENNReal.toReal_mono (by finiteness) hb).trans ?_
      rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [mul_comm (R.card : ℝ)]
      exact mul_le_mul_of_nonpos_left hR.1 (neg_nonpos.mpr (by dsimp [a]; positivity))
    · simp [E, hR, (Real.exp_pos _).le]
  let Y := Finset (Fin M) × (Fin M → X)
  have hsub :
      {ω | ∀ j, ∃ s : CoreIndices M k, j ∉ s.1 ∧ ∃ i : Fin (k + 1),
        ((tableIntersection ω s.1).ncard : ℝ) ≤ U ∧
        L < ((tableIntersection ω s.1 ∩ pairCollisions (r i) (marked (ω j))).ncard : ℝ)}
      ⊆ ⋃ y : Y, E y.1 y.2 := by
    intro ω hω
    choose s hs i hi using hω
    obtain ⟨R, hR, hd⟩ := exists_separated_witnesses (fun j => (s j).1) k hs
      (fun j => (s j).val_card)
    let w (j : Fin M) : X := (s j, i j)
    have hRb : b ≤ (R.card : ℝ) := by simpa [b] using hR
    refine Set.mem_iUnion.mpr ⟨(R, w), ?_⟩
    change ω ∈ E R w
    have hw : b ≤ (R.card : ℝ) ∧ (∀ j ∈ R, Disjoint (w j).1.1 R) := ⟨hRb, hd⟩
    simp only [E, if_pos hw, Set.mem_ofPred_eq]
    exact fun j _ => hi j
  have hY : (Fintype.card Y : ℝ) ≤ (2 : ℝ) ^ M * (((M : ℝ) ^ k) * (k + 1)) ^ M := by
    have hchoose : (M.choose k : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow M k
    simp only [Y, X, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
      CoreIndices.card_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    gcongr
  calc
    _ ≤ μ.real (⋃ y : Y, E y.1 y.2) := measureReal_mono hsub
    _ ≤ ∑ y : Y, μ.real (E y.1 y.2) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _y : Y, Real.exp (-a * b) := Finset.sum_le_sum fun y _ => hE y.1 y.2
    _ = (Fintype.card Y : ℝ) * Real.exp (-a * b) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le

private def encodeMatchings {t N : ℕ} (r : Fin t → PairSetoid (Fin N)) :
    Fin t → Fin N → Fin N → Bool := by
  classical
  exact fun i x y => decide ((r i).1 x y)

private theorem encodeMatchings_injective (t N : ℕ) :
    Function.Injective (encodeMatchings (t := t) (N := N)) := by
  classical
  intro r s h
  funext i
  apply Subtype.ext
  apply Setoid.ext
  intro x y
  simpa [encodeMatchings] using congrFun (congrFun (congrFun h i) x) y

private noncomputable instance (t N : ℕ) : Fintype (Fin t → PairSetoid (Fin N)) :=
  Fintype.ofInjective _ (encodeMatchings_injective t N)

private theorem card_matchings_le (t N : ℕ) :
    Fintype.card (Fin t → PairSetoid (Fin N)) ≤ 2 ^ (t * N * N) := by
  classical
  have h := Fintype.card_le_of_injective _ (encodeMatchings_injective t N)
  simpa [← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

private theorem measureReal_exists_le_card {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (E : ι → Set Ω) {c : ℝ} (h : ∀ i, μ.real (E i) ≤ c) :
    μ.real {ω | ∃ i, ω ∈ E i} ≤ (Fintype.card ι : ℝ) * c := by
  classical
  have heq : {ω | ∃ i, ω ∈ E i} = ⋃ i, E i := by ext; simp
  rw [heq]
  calc
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : ι, c := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

private theorem hasFiniteThinFamily_of_sample_bounds {k K N M : ℕ}
    (p : I) {L U e : ℝ} (hM : k + 1 ≤ M) (hL0 : 0 ≤ L) (he : 0 < e)
    (hlo : e + (k + 1 : ℝ) * ((k + 1 : ℝ) * L + K) ≤ (N : ℝ) * (p : ℝ) ^ (k + 1))
    (hup : e + (N : ℝ) * (p : ℝ) ^ k ≤ U)
    (hdel : U * (p : ℝ) ^ 2 + e ≤ L / 2)
    (hprob : ((M : ℝ) ^ (k + 1) + (M : ℝ) ^ k) * Real.exp (-(e ^ 2 / (2 * N))) +
      (2 : ℝ) ^ ((k + 1) * N * N) * ((2 : ℝ) ^ M * (((M : ℝ) ^ k) * (k + 1)) ^ M *
        Real.exp (-(e ^ 2 / (2 * N)) * ((M : ℝ) / 2 ^ (k + 1)))) < 1) :
    HasFiniteThinFamily (k + 1) K N := by
  classical
  let Ω := Fin M → Fin N → Bool
  let μ := tableProduct (Fin M) (Fin N) p
  let a := e ^ 2 / (2 * N)
  let b := (M : ℝ) / 2 ^ (k + 1)
  let threshold := (k + 1 : ℝ) * ((k + 1 : ℝ) * L + K)
  let Lo (s : CoreIndices M (k + 1)) : Set Ω :=
    {ω | ((tableIntersection ω s.1).ncard : ℝ) ≤ threshold}
  let Hi (s : CoreIndices M k) : Set Ω :=
    {ω | U < ((tableIntersection ω s.1).ncard : ℝ)}
  let Bad (r : Fin (k + 1) → PairSetoid (Fin N)) : Set Ω :=
    {ω | ∀ j, ∃ s : CoreIndices M k, j ∉ s.1 ∧ ∃ i : Fin (k + 1),
      ((tableIntersection ω s.1).ncard : ℝ) ≤ U ∧
      L < ((tableIntersection ω s.1 ∩ pairCollisions (r i) (marked (ω j))).ncard : ℝ)}
  have hLo (s : CoreIndices M (k + 1)) : μ.real (Lo s) ≤ Real.exp (-a) := by
    have hsub : Lo s ⊆ {ω | e ≤ (Fintype.card (Fin N) : ℝ) * (p : ℝ) ^ s.1.card -
        ({x | ω ∈ overlapEvent s.1 x}.ncard : ℝ)} := by
      intro ω hω
      change e ≤ (Fintype.card (Fin N) : ℝ) * (p : ℝ) ^ s.1.card -
        ({x | ω ∈ overlapEvent s.1 x}.ncard : ℝ)
      rw [Fintype.card_fin, s.val_card]
      change ((tableIntersection ω s.1).ncard : ℝ) ≤ threshold at hω
      change e ≤ (N : ℝ) * (p : ℝ) ^ (k + 1) - (tableIntersection ω s.1).ncard
      dsimp [threshold] at hω
      linarith
    refine (measureReal_mono (μ := μ) hsub).trans ?_
    simpa [a, neg_div] using (measure_overlap_deviation (α := Fin N) p s.1 he).2
  have hHi (s : CoreIndices M k) : μ.real (Hi s) ≤ Real.exp (-a) := by
    have hsub : Hi s ⊆ {ω | e ≤ ({x | ω ∈ overlapEvent s.1 x}.ncard : ℝ) -
        (Fintype.card (Fin N) : ℝ) * (p : ℝ) ^ s.1.card} := by
      intro ω hω
      change e ≤ ({x | ω ∈ overlapEvent s.1 x}.ncard : ℝ) -
        (Fintype.card (Fin N) : ℝ) * (p : ℝ) ^ s.1.card
      rw [Fintype.card_fin, s.val_card]
      change U < ((tableIntersection ω s.1).ncard : ℝ) at hω
      change e ≤ ((tableIntersection ω s.1).ncard : ℝ) - (N : ℝ) * (p : ℝ) ^ k
      linarith
    refine (measureReal_mono (μ := μ) hsub).trans ?_
    simpa [a, neg_div] using (measure_overlap_deviation (α := Fin N) p s.1 he).1
  let Fall := {ω : Ω | ∃ s, ω ∈ Lo s}
  let Rise := {ω : Ω | ∃ s, ω ∈ Hi s}
  let Spoil := {ω : Ω | ∃ r, ω ∈ Bad r}
  have hfall : μ.real Fall ≤ (M : ℝ) ^ (k + 1) * Real.exp (-a) :=
    (measureReal_exists_le_card Lo hLo).trans <| by
      rw [CoreIndices.card_eq]
      gcongr
      exact_mod_cast Nat.choose_le_pow M (k + 1)
  have hrise : μ.real Rise ≤ (M : ℝ) ^ k * Real.exp (-a) :=
    (measureReal_exists_le_card Hi hHi).trans <| by
      rw [CoreIndices.card_eq]
      gcongr
      exact_mod_cast Nat.choose_le_pow M k
  have hspoil : μ.real Spoil ≤
      (2 : ℝ) ^ ((k + 1) * N * N) *
        ((2 : ℝ) ^ M * (((M : ℝ) ^ k) * (k + 1)) ^ M * Real.exp (-a * b)) :=
    (measureReal_exists_le_card Bad (fun r => measure_many_bad_cores p r he hdel)).trans <| by
      gcongr
      exact_mod_cast card_matchings_le (k + 1) N
  have hsmall : μ.real ((Fall ∪ Rise) ∪ Spoil) < 1 := by
    refine (measureReal_union_le _ _).trans_lt ?_
    have hsum := (measureReal_union_le (μ := μ) Fall Rise).trans (add_le_add hfall hrise)
    have hs := add_le_add hsum hspoil
    rw [← add_mul] at hs
    exact hs.trans_lt hprob
  obtain ⟨ω, hω⟩ : (((Fall ∪ Rise) ∪ Spoil)ᶜ).Nonempty := by
    by_contra h
    have heq : (Fall ∪ Rise) ∪ Spoil = (Set.univ : Set Ω) := by
      ext ω
      refine iff_true_intro ?_
      by_contra hω
      exact h ⟨ω, hω⟩
    simp [heq] at hsmall
  refine hasFiniteThinFamily_of_cores (fun j => marked (ω j)) hM hL0 ?_ ?_
  · intro s hs
    apply lt_of_not_ge
    intro hh
    let s' : CoreIndices M (k + 1) := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
    have hh' : ω ∈ Lo s' := by
      simpa [Lo, tableIntersection, threshold] using hh
    exact hω (Or.inl (Or.inl ⟨s', hh'⟩))
  · intro r
    have hj : ∃ j, ∀ s : CoreIndices M k, j ∉ s.1 → ∀ i,
        ((tableIntersection ω s.1 ∩ pairCollisions (r i) (marked (ω j))).ncard : ℝ) ≤ L := by
      by_contra! h
      apply hω
      apply Or.inr
      refine ⟨r, fun j => ?_⟩
      obtain ⟨s, hjs, i, hi⟩ := h j
      exact ⟨s, hjs, i, le_of_not_gt (fun hu => hω (Or.inl (Or.inr ⟨s, hu⟩))), hi⟩
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, fun s hs hjs i => ?_⟩
    have hc : (s.erase j).card = k := by rw [Finset.card_erase_of_mem hjs, hs]; omega
    let s' : CoreIndices M k := ⟨s.erase j, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩
    refine (Nat.cast_le.mpr (Set.ncard_le_ncard ?_)).trans (hj s' (Finset.notMem_erase _ _) i)
    rintro x ⟨hx, hxp⟩
    exact ⟨fun l hl => hx l (Finset.mem_of_mem_erase hl), hxp⟩

open Filter
open scoped Topology

private theorem tendsto_nat_pow_mul_exp_neg (d : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * Real.exp (-(a * n))) atTop (𝓝 0) := by
  have hf : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have hc : Tendsto (fun _ : ℕ => (a ^ d)⁻¹) atTop (𝓝 ((a ^ d)⁻¹)) := tendsto_const_nhds
  have h := hc.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp hf)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  change (a ^ d)⁻¹ * ((a * (n : ℝ)) ^ d * Real.exp (-(a * n))) = _
  rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

private theorem eventually_sample_bound (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) ^ 2) ^ (k + 1) + ((n : ℝ) ^ 2) ^ k) * Real.exp (-(a * n)) +
        (2 : ℝ) ^ ((k + 1) * n * n) *
          ((2 : ℝ) ^ (n ^ 2) * ((((n : ℝ) ^ 2) ^ k) * (k + 1)) ^ (n ^ 2) *
            Real.exp (-(a * n) * ((n : ℝ) ^ 2 / 2 ^ (k + 1)))) < 1 := by
  let b := a / (2 : ℝ) ^ (k + 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hf : Tendsto (fun n : ℕ => b * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have hfirst : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) ^ 2) ^ (k + 1) + ((n : ℝ) ^ 2) ^ k) * Real.exp (-(a * n)) < 1 / 2 := by
    have h := (tendsto_nat_pow_mul_exp_neg (2 * (k + 1)) ha).add
      (tendsto_nat_pow_mul_exp_neg (2 * k) ha)
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) + 0 < 1 / 2 by norm_num))] with n hn
    simpa only [Set.mem_Iio, pow_mul, add_mul] using hn
  have hpre : ∀ᶠ n : ℕ in atTop, (2 : ℝ) * (((n : ℝ) ^ 2) ^ k * (k + 1)) ≤
        Real.exp (b * n) := by
    have hc : Tendsto (fun _ : ℕ => (2 : ℝ) * (k + 1)) atTop (𝓝 ((2 : ℝ) * (k + 1))) :=
      tendsto_const_nhds
    have h := hc.mul (tendsto_nat_pow_mul_exp_neg (2 * k) hb)
    filter_upwards [h.eventually (gt_mem_nhds (show (2 : ℝ) * (k + 1) * 0 < 1 by simp))] with n hn
    have hn' : 2 * (((n : ℝ) ^ 2) ^ k * (k + 1)) * Real.exp (-(b * n)) < 1 := by
      simpa only [Set.mem_Iio, ← pow_mul, mul_assoc, mul_left_comm, mul_comm] using hn
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hn'
    exact hn'.le
  have hscale : ∀ᶠ n : ℕ in atTop, (k + 1 : ℝ) * Real.log 2 + 1 ≤ b * n :=
    hf.eventually (eventually_ge_atTop _)
  filter_upwards [hfirst, hpre, hscale, eventually_ge_atTop (1 : ℕ)] with n h₁ h₂ h₃ hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let m := n ^ 2
  have hprepow : (2 : ℝ) ^ m * ((((n : ℝ) ^ 2) ^ k) * (k + 1)) ^ m ≤
      Real.exp (b * n * (n : ℝ) ^ 2) := by
    rw [← mul_pow, show b * n * (n : ℝ) ^ 2 = (m : ℝ) * (b * n) by push_cast [m]; ring,
      Real.exp_nat_mul]
    gcongr
  have htwo : (2 : ℝ) ^ ((k + 1) * n * n) =
      Real.exp (((k + 1 : ℝ) * Real.log 2) * (n : ℝ) ^ 2) := by
    rw [show ((k + 1 : ℝ) * Real.log 2) * (n : ℝ) ^ 2 =
      (((k + 1) * n * n : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hcancel : a / (2 : ℝ) ^ (k + 1) = 2 * b := by
    dsimp [b]
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring
  have hneg : -(a * n) * ((n : ℝ) ^ 2 / 2 ^ (k + 1)) =
      -(2 * b * n * (n : ℝ) ^ 2) := by
    calc
      _ = -(a / (2 : ℝ) ^ (k + 1)) * n * (n : ℝ) ^ 2 := by ring
      _ = _ := by rw [hcancel]; ring
  have hbound : (2 : ℝ) ^ ((k + 1) * n * n) *
        ((2 : ℝ) ^ m * ((((n : ℝ) ^ 2) ^ k) * (k + 1)) ^ m *
          Real.exp (-(a * n) * ((n : ℝ) ^ 2 / 2 ^ (k + 1)))) < 1 / 2 := by
    calc
      _ ≤ Real.exp (((k + 1 : ℝ) * Real.log 2) * (n : ℝ) ^ 2) *
          (Real.exp (b * n * (n : ℝ) ^ 2) * Real.exp (-(2 * b * n * (n : ℝ) ^ 2))) := by
        rw [htwo, hneg]
        gcongr
      _ = Real.exp (((k + 1 : ℝ) * Real.log 2 - b * n) * (n : ℝ) ^ 2) := by
        simp only [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right (show (k + 1 : ℝ) * Real.log 2 - b * n ≤ -1 by linarith)
          (sq_nonneg (n : ℝ))
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        linarith
      _ < _ := by
        rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
        have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
  linarith [show (2 : ℝ) ^ m * ((((n : ℝ) ^ 2) ^ k) * (k + 1)) ^ m =
    (2 : ℝ) ^ (n ^ 2) * ((((n : ℝ) ^ 2) ^ k) * (k + 1)) ^ (n ^ 2) from rfl]

/-- Finite intersecting families with arbitrarily large intersection order and any fixed
number of forbidden vertices exist by sampling and pruning subsets. -/
theorem exists_finite_thin_family (k K : ℕ) : ∃ N, HasFiniteThinFamily (k + 1) K N := by
  let t : ℝ := k + 1
  have ht : 1 ≤ t := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let p : I := ⟨1 / (32 * t ^ 2), by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    nlinarith⟩
  have hp : 0 < (p : ℝ) := by change 0 < 1 / (32 * t ^ 2); positivity
  have hpc : (p : ℝ) = 1 / (32 * t ^ 2) := rfl
  let δ : ℝ := (p : ℝ) ^ (k + 1) / (16 * t ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let a := δ ^ 2 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hcast : Tendsto (fun n : ℕ => (p : ℝ) ^ (k + 1) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hp _)
  have hforbid : ∀ᶠ n : ℕ in atTop, 2 * t * K ≤ (p : ℝ) ^ (k + 1) * n :=
    hcast.eventually (eventually_ge_atTop _)
  have hex : ∀ᶠ n : ℕ in atTop, HasFiniteThinFamily (k + 1) K n := by
    filter_upwards [hforbid, eventually_sample_bound k ha, eventually_ge_atTop (k + 1)] with n hK hprob hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    let e : ℝ := δ * n
    let L : ℝ := 4 * e
    let U : ℝ := 2 * n * (p : ℝ) ^ k
    have he : 0 < e := mul_pos hδ hn0
    have hδeq : δ = 2 * (p : ℝ) ^ (k + 2) := by
      calc
        δ = (p : ℝ) ^ (k + 1) * (2 * (p : ℝ)) := by
          dsimp only [δ]
          rw [div_eq_mul_inv]
          congr 1
          rw [hpc]
          field_simp
          ring
        _ = _ := by
          rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (p : ℝ) (k + 1)]
          ring
    have hL : t ^ 2 * L = (n : ℝ) * (p : ℝ) ^ (k + 1) / 4 := by
      dsimp [L, e, δ]
      field_simp
      ring
    have hδn : e ≤ (n : ℝ) * (p : ℝ) ^ (k + 1) / 16 := by
      have htn : 1 ≤ t ^ 2 := by nlinarith
      dsimp only [e, δ]
      rw [div_mul_eq_mul_div, mul_comm ((p : ℝ) ^ (k + 1)) (n : ℝ)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hdel : U * (p : ℝ) ^ 2 + e = L / 2 := by
      dsimp only [U, e, L]
      rw [hδeq, pow_add]
      ring
    have hnS : k + 1 ≤ n ^ 2 := by
      rw [pow_two]
      exact hn.trans (Nat.le_mul_of_pos_right n (show 0 < n by omega))
    refine hasFiniteThinFamily_of_sample_bounds p (M := n ^ 2) hnS (show 0 ≤ L by positivity)
      he ?_ ?_ hdel.le ?_
    · change e + t * (t * L + K) ≤ (n : ℝ) * (p : ℝ) ^ (k + 1)
      rw [mul_add, ← mul_assoc, ← pow_two, hL]
      have hnonneg : 0 ≤ (n : ℝ) * (p : ℝ) ^ (k + 1) := by positivity
      linarith
    · have hpn : (n : ℝ) * (p : ℝ) ^ (k + 1) ≤ (n : ℝ) * (p : ℝ) ^ k := by
        rw [pow_succ]
        apply mul_le_mul_of_nonneg_left _ hn0.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left p.2.2 (pow_nonneg p.2.1 k)
      have hnonneg : 0 ≤ (n : ℝ) * (p : ℝ) ^ k := by positivity
      dsimp only [U]
      linarith
    · have heq : e ^ 2 / (2 * (n : ℝ)) = a * n := by
        dsimp [e, a]
        field_simp
      simpa only [heq, Nat.cast_pow] using hprob
  exact hex.exists

end

end OMA.S_mo_351906

-- Problem: The existence of T-ultrafilters in ZFC
-- Credit: @magician-blue
theorem OMA.solution : type_of% @OMA.S_mo_351906.main :=
  OMA.S_mo_351906.exists_tPoint_of_finite_thin_families OMA.S_mo_351906.exists_finite_thin_family
