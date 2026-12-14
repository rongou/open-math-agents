import OMAStatements.S_wp_singular_cardinals_hypothesis

-- Credit: @Ethant35
/-!
# Successor cofinalities of countable subproducts and the bound at ℵ_ω

The unconditional `interval` theorem below concerns λ = ℵ_ω a strong limit.
On any tail of successor alephs above the continuum, every c⁺ with
λ ≤ c < min(λ^ℵ₀, ℵ_{ω₁}) occurs as the pointwise cofinality of a
subproduct. The argument adapts M. Golshani, Shelah’s bounds at ℵ_ω,
https://arxiv.org/abs/2612.14263, Lemmas 1.2–1.5. We replace closure
under a family of Skolem functions by an explicit encoding one level
down in a disjoint union. At each of ω₁ stages only countably many values
per input must be bounded. Decoding uses induction on a natural number.

H1 is a restricted countable pcf conjecture, the open part. H2 transfers
a successor cofinality to an ultrafilter, a separate filter lemma.
No quotient type is needed: a family dominates modulo U precisely when
every function is dominated by a family member on a set in U.
-/

open Cardinal Ordinal Set Order

namespace OMA.R_wp_singular_cardinals_hypothesis_R2

/-- Countably many possible cofinalities above ℵ_ω for ultrafilter
products on some tail above the continuum. -/
def H1 : Prop :=
  (aleph.{0} ω).IsStrongLimit →
  ∃ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph m ∧
    let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
    {k : Cardinal.{0} | aleph ω < k ∧
      ∃ U : Ultrafilter ℕ, IsLeast {a : Cardinal.{0} | ∃ F : Set (∀ n, X n), #F = a ∧
        ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U} k}.Countable

/-- A successor cofinality of a subproduct can be realized modulo an
ultrafilter. The orders need only have cofinality above the continuum. -/
def H2 : Prop :=
  ∀ (X : ℕ → Type) [∀ n, LinearOrder (X n)],
    (∀ n, #(Set ℕ) < Order.cof (X n)) →
    ∀ c : Cardinal.{0}, #(Set ℕ) ≤ c →
    (∃ s : Set ℕ, Order.cof (∀ i : s, X i.val) = succ c) →
    ∃ U : Ultrafilter ℕ, IsLeast {a : Cardinal.{0} | ∃ F : Set (∀ n, X n), #F = a ∧
      ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U} (succ c)

/-- Union of at most c many sets of size at most c. -/
lemma union_bound {ι X : Type} (c : Cardinal.{0}) (hc : ℵ₀ ≤ c) (hi : #ι ≤ c)
    (F : ι → Set X) (h : ∀ i, #(F i) ≤ c) : #(⋃ i, F i) ≤ c := by
  refine (Cardinal.mk_iUnion_le_sum_mk (f := F)).trans ?_
  calc
    _ ≤ Cardinal.sum (fun _ : ι => c) := Cardinal.sum_le_sum _ _ h
    _ = #ι * c := Cardinal.sum_const' ι c
    _ ≤ c * c := by gcongr
    _ = c := Cardinal.mul_eq_self hc

/-- Below the cofinality of a nonempty linear order, every family has a strict upper bound. -/
lemma strict_bound {ι X : Type} [LinearOrder X] (f : ι → X)
    (h : #ι < Order.cof X) : ∃ x, ∀ i, f i < x := by
  by_contra! bad
  have hs : IsCofinal (Set.range f) := by
    intro x
    obtain ⟨i, hi⟩ := bad x
    exact ⟨f i, ⟨i,rfl⟩, hi⟩
  exact h.not_ge ((Order.cof_le hs).trans Cardinal.mk_range_le)

/-- Missing cofinalities give pointwise compression by a smaller family.
For each set of coordinates that defeats simultaneous domination, pick a
witness and bound all witnesses at once. -/
lemma compress (X : ℕ → Type) [∀ i, LinearOrder (X i)]
    (hX : ∀ i, #(Set ℕ) < Order.cof (X i))
    (c : Cardinal.{0}) (hc : ℵ₀ ≤ c) (hr : #(Set ℕ) ≤ c)
    (miss : ∀ s : Set ℕ, Order.cof (∀ i : s, X i.val) ≠ succ c)
    (F : Set (∀ i, X i)) (hF : #F ≤ succ c) :
    ∃ G : Set (∀ i, X i), #G ≤ c ∧ ∀ f ∈ F, ∃ g ∈ G, f ≤ g := by
  classical
  have base (n : ℕ) : Nonempty (X n) := by
    obtain ⟨x,_⟩ := strict_bound (fun i : Empty => i.elim : Empty → X n)
      (by simp only [Cardinal.mk_empty]; exact lt_of_le_of_lt zero_le (hX n))
    exact ⟨x⟩
  let z := fun i => Classical.choice (base i)
  let res (s : Set ℕ) (f : ∀ i, X i) := fun i : s => f i.val
  let ext (s : Set ℕ) (f : ∀ i : s, X i.val) := fun n =>
    if h : n ∈ s then f ⟨n,h⟩ else z n
  have avoid (s : Set ℕ) : ∃ h : ∀ i, X i,
      IsCofinal (res s '' F) ∨ ∀ f ∈ F, ¬ res s f ≥ res s h := by
    by_cases hs : IsCofinal (res s '' F)
    · exact ⟨z, Or.inl hs⟩
    change ¬ ∀ x, ∃ y ∈ res s '' F, x ≤ y at hs
    push Not at hs
    obtain ⟨x,hx⟩ := hs
    refine ⟨ext s x, Or.inr ?_⟩
    intro f hf he
    apply hx (res s f) ⟨f,hf,rfl⟩
    intro i
    simpa only [res,ext,dif_pos i.property] using he i
  choose w hw using avoid
  choose d hd using fun n => strict_bound (fun s => w s n) (hX n)
  have small (f : ∀ i, X i) (hf : f ∈ F) :
      Order.cof (∀ i : {i | d i ≤ f i}, X i.val) ≤ c := by
    let s := {i | d i ≤ f i}
    refine (Order.lt_succ_iff).mp (lt_of_le_of_ne ?_ (miss s))
    apply le_trans _ ((Cardinal.mk_image_le (f := res s)).trans hF)
    apply Order.cof_le
    rcases hw s with co | bad
    · exact co
    · exact False.elim (bad f hf (fun i => (hd i.val s).le.trans i.property))
  have pieces (s : Set ℕ) : ∃ G : Set (∀ i, X i), #G ≤ c ∧
      (Order.cof (∀ i : s, X i.val) ≤ c →
        ∀ f : ∀ i, X i, ∃ g ∈ G, res s f ≤ res s g ∧ d ≤ g) := by
    by_cases hs : Order.cof (∀ i : s, X i.val) ≤ c
    · obtain ⟨T,hT,hcard⟩ := Order.exists_cof_eq (∀ i : s, X i.val)
      refine ⟨(fun t => d ⊔ ext s t) '' T, Cardinal.mk_image_le.trans (hcard.le.trans hs), ?_⟩
      intro _ f
      obtain ⟨t,ht,hle⟩ := hT (res s f)
      refine ⟨_,⟨t,ht,rfl⟩,?_,le_sup_left⟩
      intro i
      exact (hle i).trans (by simpa only [res,ext,dif_pos i.property] using
        (show ext s t i.val ≤ (d ⊔ ext s t) i.val from le_sup_right))
    · exact ⟨∅,by simp,fun h => (hs h).elim⟩
  choose pieces' hcard hdom using pieces
  refine ⟨⋃ s, pieces' s, union_bound _ hc hr _ hcard, ?_⟩
  intro f hf
  let s := {i | d i ≤ f i}
  obtain ⟨g,hg,hres,hg'⟩ := hdom s (small f hf) f
  refine ⟨g,Set.mem_iUnion.mpr ⟨s,hg⟩,fun i => ?_⟩
  by_cases hi : d i ≤ f i
  · exact hres ⟨i,hi⟩
  · exact (le_of_not_ge hi).trans (hg' i)

/-- A countable spectrum misses some successor indexed below the first
uncountable ordinal. -/
lemma find_gap (T : Set Cardinal.{0}) (hT : T.Countable) :
    ∃ c : Cardinal.{0}, aleph ω ≤ c ∧ c < aleph (aleph 1).ord ∧ succ c ∉ T := by
  by_contra! h
  have hs : (Set.Iio (ω : Ordinal.{0})).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal,
        Ordinal.card_omega0, Cardinal.lift_aleph0]
  have hcount : (Set.Iio (aleph.{0} 1).ord).Countable := by
    have pre := hT.preimage (Order.succ_injective.comp Cardinal.aleph.injective)
    apply (hs.union pre).mono
    intro α hα
    rcases lt_or_ge α ω with ha | ha
    · exact Or.inl ha
    · exact Or.inr (h (aleph α) (aleph_le_aleph.mpr ha) (aleph_lt_aleph.mpr hα))
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
      Cardinal.lift_aleph, Ordinal.lift_one] at hcount
  exact Cardinal.aleph0_lt_aleph_one.not_ge hcount

/-- No cardinal between ℵ_ω and ℵ_{ω₁} has cofinality ℵ₁. -/
lemma no_cf_one {k : Cardinal.{0}} (lo : aleph ω ≤ k) (hi : k < aleph (aleph 1).ord) :
    k.ord.cof ≠ aleph 1 := by
  obtain ⟨α,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans lo)
  have big : aleph 1 < aleph α := (aleph_lt_aleph.mpr Ordinal.one_lt_omega0).trans_le lo
  have hα := aleph_lt_aleph.mp hi
  rw [Cardinal.ord_aleph] at hα
  induction α using Ordinal.limitRecOn with
  | zero => exact (big.not_ge (aleph_le_aleph.mpr zero_le)).elim
  | add_one α _ =>
    rw [(Cardinal.isRegular_aleph_add_one α).cof_ord]
    exact big.ne'
  | limit α hl _ =>
    rw [Cardinal.ord_aleph, Ordinal.cof_omega hl, Ordinal.cof_eq_aleph0_of_isSuccLimit hl hα]
    exact Cardinal.aleph0_lt_aleph_one.ne

/-- In an increasing filtration indexed by an initial ordinal of cofinality
different from ℵ₁, an uncountable set of size ℵ₁ meets one stage uncountably. -/
lemma reflect_hits {X : Type} (H Z : Set X) (hz : #Z ≤ aleph 1)
    (hcf : (#H).ord.cof ≠ aleph 1) (e : H ≃ (#H).ord.ToType)
    (hit : ¬ (Z ∩ H).Countable) :
    ∃ t, ¬ (Z ∩ ((fun i => (e.symm i).val) '' Iic t)).Countable := by
  let J := (#H).ord.ToType
  let B (t : J) := (fun i => (e.symm i).val) '' Iic t
  have mem (x : H) (t : J) (hx : e x ≤ t) : x.val ∈ B t :=
    ⟨e x,hx,by simp⟩
  rcases lt_or_gt_of_ne hcf with hl | hg
  · obtain ⟨T,hT,hcard⟩ := Order.exists_cof_eq J
    have : Countable T := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [hcard, Ordinal.cof_toType]
      exact Cardinal.lt_aleph_one_iff.mp hl
    by_contra! bad
    apply hit
    apply (Set.countable_iUnion (fun i : T => bad i.val)).mono
    intro x hx
    obtain ⟨t,ht,hxt⟩ := hT (e ⟨x,hx.2⟩)
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,hx.1,mem ⟨x,hx.2⟩ t hxt⟩
  · have hlt : #(Z ∩ H : Set X) < Order.cof J := by
      rw [Ordinal.cof_toType]
      exact ((Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans hz).trans_lt hg
    obtain ⟨t,ht⟩ := strict_bound (fun x : ↥(Z ∩ H) => e ⟨x.val,x.property.2⟩) hlt
    refine ⟨t, fun h => hit (h.mono ?_)⟩
    intro x hx
    exact ⟨hx.1,mem ⟨x,hx.2⟩ t (ht ⟨x,hx⟩).le⟩

/-- Propagate a bound on the number of hits from sets of cardinality
below ℵ_ω up the entire countable sequence of cardinal indices. -/
lemma bound_hits {X Y : Type} (Z : Y → Set X) (hz : ∀ y, #(Z y) ≤ aleph 1)
    (c : Cardinal.{0}) (hc : aleph ω ≤ c) (hi : c < aleph (aleph 1).ord)
    (small : ∀ H : Set X, #H < aleph ω → #{y | ¬ (Z y ∩ H).Countable} ≤ c)
    (H : Set X) (hh : #H ≤ c) : #{y | ¬ (Z y ∩ H).Countable} ≤ c := by
  induction h : #H using WellFoundedLT.induction generalizing H with | ind k ih
  subst k
  rcases lt_or_ge (#H) (aleph ω) with hs | hs
  · exact small H hs
  have hinf := (Cardinal.aleph0_le_aleph _).trans hs
  have hcf := no_cf_one hs (hh.trans_lt hi)
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (#H)).symm
  let B (t : (#H).ord.ToType) := (fun i => (e.symm i).val) '' Iic t
  have lt (t : (#H).ord.ToType) : #(B t) < #H := by
    apply Cardinal.mk_image_le.trans_lt
    have hlt := Cardinal.mk_Iic_lt t
      (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      (by rw [Cardinal.mk_ord_toType]; exact hinf)
    rwa [Cardinal.mk_ord_toType] at hlt
  have step (t : (#H).ord.ToType) : #{y | ¬ (Z y ∩ B t).Countable} ≤ c :=
    ih _ (lt t) (B t) ((lt t).le.trans hh) rfl
  apply le_trans _ (union_bound c ((aleph0_le_aleph _).trans hc) (by rwa [Cardinal.mk_ord_toType])
    (fun t : (#H).ord.ToType => {y | ¬ (Z y ∩ B t).Countable}) step)
  apply Cardinal.mk_le_mk_of_subset
  intro y hy
  exact Set.mem_iUnion.mpr (reflect_hits H (Z y) (hz y) hcf e hy)

/-- A family of ℵ₁-sized codes over c with local recovery of countable
sequences cannot encode more than c distinct sequences. -/
lemma code_bound {X Y : Type} (sl : (aleph.{0} ω).IsStrongLimit)
    (b : Y ↪ (ℕ → (aleph.{0} ω).ord.ToType))
    (Z : Y → Set X) (hz : ∀ y, #(Z y) = aleph 1)
    (decode : ∀ H : Set X, #H < aleph ω →
      ∃ U : Set (aleph.{0} ω).ord.ToType, #U < aleph ω ∧
      ∀ y, ¬ (Z y ∩ H).Countable → Set.range (b y) ⊆ U)
    (c : Cardinal.{0}) (hc : aleph ω ≤ c) (hi : c < aleph (aleph 1).ord)
    (hx : #X ≤ c) : #Y ≤ c := by
  have small (H : Set X) (hH : #H < aleph ω) :
      #{y | ¬ (Z y ∩ H).Countable} ≤ c := by
    obtain ⟨U,hU,hu⟩ := decode H hH
    let A := {y | ¬ (Z y ∩ H).Countable}
    let g : A → ℕ → U := fun y n => ⟨b y.val n, hu y.val y.property ⟨n,rfl⟩⟩
    have inj : Function.Injective g := by
      intro i j eq
      exact Subtype.ext (b.injective (funext fun n => congrArg Subtype.val (congrFun eq n)))
    have hpow : #U * ℵ₀ < aleph.{0} ω := by
      apply (Cardinal.mul_le_max_of_aleph0_le_right le_rfl).trans_lt
      exact max_lt hU (Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos)
    exact (Cardinal.mk_le_of_injective inj).trans (by
      rw [← Cardinal.power_def, Cardinal.mk_nat]
      apply (Cardinal.power_le_power_right (Cardinal.cantor (#U)).le).trans
      rw [← Cardinal.power_mul]
      exact (sl.isStrongPrelimit hpow).le.trans hc)
  have all := bound_hits Z (fun y => (hz y).le) c hc hi small Set.univ
    (by simpa only [Cardinal.mk_univ] using hx)
  have full : {y | ¬ (Z y ∩ Set.univ).Countable} = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq,Set.inter_univ,Set.mem_univ,iff_true,
      ← Cardinal.le_aleph0_iff_set_countable,hz]
    exact Cardinal.aleph0_lt_aleph_one.not_ge
  rwa [full,Cardinal.mk_univ] at all

/-- Recursively store every input and the one-level encodings supplied by
all previous stages. Every stage is countable, even if the recursion has
length ω₁. -/
lemma coding_stages {Y W P : Type} (B : P → Set W) (D : P → W → W)
    (c : Cardinal.{0}) (b : Y → ℕ → W)
    (choose_boxes : ∀ A : Y → Set W, (∀ y, (A y).Countable) →
      ∃ g : Y → P, #(Set.range g) ≤ c ∧ ∀ y, A y ⊆ B (g y)) :
    let J := (aleph.{0} 1).ord.ToType
    ∃ (A : J → Y → Set W) (g : J → Y → P),
      (∀ t, #(Set.range (g t)) ≤ c) ∧
      (∀ t y, Set.range (b y) ⊆ A t y ∧ A t y ⊆ B (g t y)) ∧
      ∀ t u, t < u → ∀ y, D (g t y) '' A t y ⊆ A u y := by
  classical
  intro J
  let S := {p : (Y → Set W) × (Y → P) //
    (∀ y, (p.1 y).Countable ∧ Set.range (b y) ⊆ p.1 y ∧ p.1 y ⊆ B (p.2 y)) ∧
    #(Set.range p.2) ≤ c}
  have step (t : J) (h : ∀ i, i < t → S) :
      ∃ p : S, ∀ i (hi : i < t) y,
        D ((h i hi).val.2 y) '' (h i hi).val.1 y ⊆ p.val.1 y := by
    have : Countable (Set.Iio t) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      apply Cardinal.lt_aleph_one_iff.mp
      have hlt := Cardinal.mk_Iio_lt t (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at hlt
    let prev (j : Set.Iio t) := h j.val j.property
    let A (y : Y) := Set.range (b y) ∪
      ⋃ j : Set.Iio t, D ((prev j).val.2 y) '' (prev j).val.1 y
    have count (y : Y) : (A y).Countable :=
      (Set.countable_range _).union (Set.countable_iUnion (fun j =>
        ((prev j).property.1 y).1.image _))
    obtain ⟨g,hg,hbox⟩ := choose_boxes A count
    refine ⟨⟨(A,g),fun y => ⟨count y,Set.subset_union_left,hbox y⟩,hg⟩,?_⟩
    intro i hi y w hw
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hw⟩)
  choose nextStage hnext using step
  have wf : WellFounded ((· < ·) : J → J → Prop) := wellFounded_lt
  let f : J → S := wf.fix (C := fun _ => S) nextStage
  refine ⟨fun t => (f t).val.1, fun t => (f t).val.2,
    fun t => (f t).property.2, fun t y => ((f t).property.1 y).2, ?_⟩
  intro t u htu y
  have eq : f u = nextStage u (fun i _ => f i) := wf.fix_eq nextStage u
  change D ((f t).val.2 y) '' (f t).val.1 y ⊆ (f u).val.1 y
  rw [eq]
  exact hnext u (fun i _ => f i) t htu y

/-- Compress labels from all stages into one cardinal, keeping the stage
number. A set of labels meeting one code uncountably often selects an
unbounded set of stages of that code. -/
lemma stage_labels {Y P : Type} (c : Cardinal.{0}) (hc : aleph 1 ≤ c)
    (g : (aleph.{0} 1).ord.ToType → Y → P)
    (hg : ∀ t, #(Set.range (g t)) ≤ c) :
    ∃ Z : Y → Set c.ord.ToType, (∀ y, #(Z y) = aleph 1) ∧
      ∀ H : Set c.ord.ToType, ∃ Q : Set P, #Q ≤ #H ∧
        ∀ y, ¬ (Z y ∩ H).Countable → ∀ t, ∃ u > t, g u y ∈ Q := by
  classical
  let J := (aleph.{0} 1).ord.ToType
  let T : Set (J × P) := ⋃ t : J, (Prod.mk t '' Set.range (g t))
  have ht : #T ≤ #c.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact union_bound _ (Cardinal.aleph0_lt_aleph_one.le.trans hc)
      ((Cardinal.mk_ord_toType _).le.trans hc) _ (fun t => Cardinal.mk_image_le.trans (hg t))
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ht
  let z (y : Y) (t : J) : T := ⟨(t,g t y), Set.mem_iUnion.mpr ⟨t,g t y,⟨y,rfl⟩,rfl⟩⟩
  have inj (y : Y) : Function.Injective (fun t => e (z y t)) := by
    intro t u he
    exact congrArg (fun w : T => w.val.1) (e.injective he)
  refine ⟨fun y => Set.range (fun t => e (z y t)), ?_, ?_⟩
  · intro y
    exact (Cardinal.mk_range_eq _ (inj y)).trans (Cardinal.mk_ord_toType _)
  intro H
  let Q := (fun w : T => w.val.2) '' (e ⁻¹' H)
  refine ⟨Q,Cardinal.mk_image_le.trans (Cardinal.mk_preimage_of_injective e H e.injective),?_⟩
  intro y hy t
  by_contra! bad
  apply hy
  have cnt : (Iic t).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable,← Cardinal.lt_aleph_one_iff]
    have h := Cardinal.mk_Iic_lt t (by rw [Cardinal.mk_ord_toType,Ordinal.type_toType])
      (by rw [Cardinal.mk_ord_toType]; exact Cardinal.aleph0_lt_aleph_one.le)
    rwa [Cardinal.mk_ord_toType] at h
  apply (cnt.image (fun i => e (z y i))).mono
  rintro x ⟨⟨i,rfl⟩,hx⟩
  refine ⟨i,Set.mem_Iic.mpr (le_of_not_gt ?_),rfl⟩
  exact fun hi => bad i hi ⟨z y i,hx,rfl⟩

/-- A small set of labels has a small closure under all its decoding
functions. Only finite compositions occur. -/
lemma decode_closure {W P : Type} (base : Set W) (hb : #base < aleph ω)
    (L : P → W → W) (Q : Set P) (hq : #Q < aleph ω) :
    ∃ U : Set W, #U < aleph ω ∧ base ⊆ U ∧ ∀ p ∈ Q, L p '' U ⊆ U := by
  let μ := max (max (#base) (#Q)) ℵ₀
  have hm : μ < aleph ω := max_lt (max_lt hb hq) (aleph0_lt_aleph.mpr Ordinal.omega0_pos)
  have hinf : ℵ₀ ≤ μ := le_max_right _ _
  have hQ : #Q ≤ μ := (le_max_right _ _).trans (le_max_left _ _)
  let T : ℕ → Set W := Nat.rec base (fun _ V => ⋃ p : Q, L p.val '' V)
  have ht (n : ℕ) : #↥(T n) ≤ μ := by
    induction n with
    | zero => exact (le_max_left _ _).trans (le_max_left _ _)
    | succ n ih =>
      exact union_bound _ hinf hQ (fun p : Q => L p.val '' T n)
        (fun p => Cardinal.mk_image_le.trans ih)
  refine ⟨⋃ n, T n,(union_bound μ hinf (Cardinal.mk_nat.le.trans hinf) T ht).trans_lt hm,
    Set.subset_iUnion T 0, ?_⟩
  rintro p hp _ ⟨w,hw,rfl⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hw
  apply Set.mem_iUnion.mpr
  refine ⟨n+1, ?_⟩
  change L p w ∈ ⋃ q : Q, L q.val '' T n
  exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,w,hn,rfl⟩

/-- The key recovery lemma. Each point lies in a finite level. For any
box, its members at positive levels can be coded injectively one level
lower. At a hit stage we can encode a point, then use a later hit stage
for its lower code. Induction reverses these steps. -/
lemma rank_coding {Y W P : Type} (rank : W → ℕ)
    (small : #{w | rank w = 0} < aleph ω)
    (B : P → Set W) (D L : P → W → W)
    (law : ∀ p, ∀ w ∈ B p, rank w ≠ 0 →
      rank (D p w) < rank w ∧ L p (D p w) = w)
    (c : Cardinal.{0}) (hc : aleph 1 ≤ c) (b : Y → ℕ → W)
    (boxes : ∀ A : Y → Set W, (∀ y, (A y).Countable) →
      ∃ g : Y → P, #(Set.range g) ≤ c ∧ ∀ y, A y ⊆ B (g y)) :
    ∃ Z : Y → Set c.ord.ToType, (∀ y, #(Z y) = aleph 1) ∧
      ∀ H : Set c.ord.ToType, #H < aleph ω →
        ∃ U : Set W, #U < aleph ω ∧
        ∀ y, ¬ (Z y ∩ H).Countable → Set.range (b y) ⊆ U := by
  obtain ⟨A,g,hg,hA,link⟩ := coding_stages B D c b boxes
  obtain ⟨Z,hZ,lab⟩ := stage_labels c hc g hg
  refine ⟨Z,hZ,?_⟩
  intro H hH
  obtain ⟨Q,hq,hit⟩ := lab H
  obtain ⟨U,hU,hbase,hclose⟩ := decode_closure _ small L Q (hq.trans_lt hH)
  refine ⟨U,hU,?_⟩
  intro y hy
  have recover (w : W) (t : (aleph.{0} 1).ord.ToType)
      (ht : g t y ∈ Q) (hw : w ∈ A t y) : w ∈ U := by
    induction h : rank w using WellFoundedLT.induction generalizing w t with | ind n ih
    by_cases hz : rank w = 0
    · exact hbase hz
    obtain ⟨lt,inv⟩ := law _ w ((hA t y).2 hw) hz
    obtain ⟨u,hu,huq⟩ := hit y hy t
    have hd : D (g t y) w ∈ A u y := link t u hu y ⟨w,hw,rfl⟩
    have inU := ih _ (lt.trans_eq h) _ u huq hd rfl
    exact hclose _ ht ⟨_,inU,inv⟩
  have hne : Nonempty (aleph.{0} 1).ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff,Cardinal.mk_ord_toType]
    exact Cardinal.isRegular_aleph_one.ne_zero
  obtain ⟨a⟩ := hne
  obtain ⟨t,_,ht⟩ := hit y hy a
  exact fun w hw => recover w t ht ((hA t y).1 hw)

/-- Every initial segment in the next level fits in the previous level.
Encode it there, keeping a total decoder by extension. -/
lemma level_maps (X : ℕ → Type) [∀ n, LinearOrder (X n)]
    (cap : ∀ n (x : X (n+1)), #(Set.Iic x) ≤ #(X n)) :
    ∃ D L : (∀ n, X n) → (Σ n, X n) → (Σ n, X n),
      ∀ g, ∀ w ∈ {w : Σ n, X n | w.2 ≤ g w.1}, w.1 ≠ 0 →
        (D g w).1 < w.1 ∧ L g (D g w) = w := by
  classical
  have inj (n : ℕ) (x : X (n+1)) : Nonempty (↥(Set.Iic x) ↪ X n) :=
    (Cardinal.le_def _ _).mp (cap n x)
  let code (n : ℕ) (x : X (n+1)) := Classical.choice (inj n x)
  let D (g : ∀ n, X n) : (Σ n, X n) → (Σ n, X n)
    | ⟨0, x⟩ => ⟨0,x⟩
    | ⟨n+1,x⟩ => if h : x ≤ g (n+1) then ⟨n, code n (g (n+1)) ⟨x,h⟩⟩ else ⟨0,g 0⟩
  let L (g : ∀ n, X n) (w : Σ n, X n) : Σ n, X n :=
    ⟨w.1+1, Function.extend (code w.1 (g (w.1+1))) Subtype.val (fun _ => g (w.1+1)) w.2⟩
  refine ⟨D,L,?_⟩
  rintro g ⟨_ | n,x⟩ hx hn
  · exact (hn rfl).elim
  · change x ≤ g (n+1) at hx
    simp only [D, dif_pos hx,L]
    refine ⟨Nat.lt_succ_self n, ?_⟩
    rw [(code n (g (n+1))).injective.extend_apply]

/-- Each countable subset of the disjoint union has a pointwise bound.
Compress the bounds, simultaneously for the whole input family. -/
lemma cover_boxes {Y : Type} (X : ℕ → Type) [∀ i, LinearOrder (X i)]
    (hx : ∀ i, ℵ₀ < Order.cof (X i)) (c : Cardinal.{0}) (hy : #Y ≤ succ c)
    (dom : ∀ F : Set (∀ i, X i), #F ≤ succ c →
      ∃ G : Set (∀ i, X i), #G ≤ c ∧ ∀ f ∈ F, ∃ g ∈ G, f ≤ g)
    (A : Y → Set (Σ n, X n)) (ha : ∀ y, (A y).Countable) :
    ∃ g : Y → (∀ i, X i), #(Set.range g) ≤ c ∧
      ∀ y, A y ⊆ {w : Σ n, X n | w.2 ≤ g y w.1} := by
  classical
  have limit (y : Y) (n : ℕ) : ∃ t : X n, ∀ x : X n, Sigma.mk n x ∈ A y → x ≤ t := by
    let S := {x : X n | Sigma.mk n x ∈ A y}
    have hs : S.Countable := (ha y).preimage (fun x x' hx => by simpa using hx)
    obtain ⟨t,ht⟩ := strict_bound (fun x : S => x.val)
      ((Cardinal.le_aleph0_iff_set_countable.mpr hs).trans_lt (hx n))
    exact ⟨t,fun x h => (ht ⟨x,h⟩).le⟩
  choose f hf using limit
  obtain ⟨G,hG,h⟩ := dom (Set.range f) (Cardinal.mk_range_le.trans hy)
  choose g hg hle using fun y => h (f y) ⟨y,rfl⟩
  refine ⟨g,(Cardinal.mk_le_mk_of_subset (Set.range_subset_iff.mpr hg)).trans hG,?_⟩
  rintro y ⟨n,x⟩ hm
  exact (hf y n x hm).trans (hle y n)

/-- Local recovery of countable sequences under compression of the product. -/
lemma local_coding :
  ∀ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph m →
    let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
    ∀ c : Cardinal.{0}, aleph ω ≤ c →
    (∀ F : Set (∀ n, X n), #F ≤ succ c →
      ∃ G : Set (∀ n, X n), #G ≤ c ∧ ∀ f ∈ F, ∃ g ∈ G, f ≤ g) →
    ∀ b : (succ c).ord.ToType → ℕ → (aleph.{0} ω).ord.ToType,
    ∃ Z : (succ c).ord.ToType → Set c.ord.ToType,
      (∀ y, #(Z y) = aleph 1) ∧
      ∀ H : Set c.ord.ToType, #H < aleph ω →
        ∃ U : Set (aleph.{0} ω).ord.ToType, #U < aleph ω ∧
        ∀ y, ¬ (Z y ∩ H).Countable → Set.range (b y) ⊆ U := by
  classical
  intro m _ X c hc dom b
  let W := Σ n, X n
  let B (g : ∀ n, X n) := {w : W | w.2 ≤ g w.1}
  have card (n : ℕ) : #(X n) = succ (aleph.{0} ((m+n : ℕ) : Ordinal)) :=
    Cardinal.mk_ord_toType _
  have cf (n : ℕ) : ℵ₀ < Order.cof (X n) := by
    unfold X
    rw [Ordinal.cof_toType, (Cardinal.isRegular_succ (aleph0_le_aleph _)).cof_ord]
    exact (Cardinal.aleph0_le_aleph _).trans_lt (lt_succ _)
  have cap (n : ℕ) (x : X (n+1)) : #(Set.Iic x) ≤ #(X n) := by
    have hlt := Cardinal.mk_Iic_lt x (by unfold X; rw [Cardinal.mk_ord_toType,Ordinal.type_toType])
      (by rw [card]; exact (aleph0_le_aleph _).trans (le_succ _))
    have step : #(X (n+1)) = succ (#(X n)) := by
      rw [card,card,← Nat.add_assoc, Nat.cast_add, Nat.cast_one, Cardinal.succ_aleph ((m+n : ℕ) : Ordinal)]
    exact Order.lt_succ_iff.mp (hlt.trans_eq step)
  have big : #(aleph.{0} ω).ord.ToType ≤ #W := by
    rw [Cardinal.mk_ord_toType, Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    apply ciSup_le'
    intro a
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp a.property
    have lower : #(X n) ≤ #W :=
      Cardinal.mk_le_of_injective (f := Sigma.mk (β := X) n) (fun _ _ h => by cases h; rfl)
    rw [card] at lower
    rw [hn]
    exact (Cardinal.aleph_le_aleph.mpr (by exact_mod_cast Nat.le_add_left n m)).trans
      ((le_succ _).trans lower)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp big
  have base : #{w : W | w.1 = 0} < aleph ω := by
    have sub : {w : W | w.1 = 0} ⊆ Set.range (Sigma.mk (β := X) 0) := by
      rintro ⟨n,x⟩ hn
      change n = 0 at hn
      subst n
      exact ⟨x,rfl⟩
    apply (Cardinal.mk_le_mk_of_subset sub).trans_lt
    apply Cardinal.mk_range_le.trans_lt
    rw [card,Cardinal.succ_aleph]
    apply Cardinal.aleph_lt_aleph.mpr
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Ordinal.natCast_lt_omega0 (m+0+1))
  obtain ⟨D,L,law⟩ := level_maps X cap
  have hlo := (aleph_lt_aleph.mpr Ordinal.one_lt_omega0).le.trans hc
  obtain ⟨Z,hZ,HZ⟩ := rank_coding (fun w : W => w.1) base B D L law c hlo
    (fun y i => e (b y i)) (cover_boxes X cf c (Cardinal.mk_ord_toType _).le dom)
  refine ⟨Z,hZ,?_⟩
  intro H hH
  obtain ⟨U,hU,hrec⟩ := HZ H hH
  refine ⟨e ⁻¹' U,(Cardinal.mk_preimage_of_injective e U e.injective).trans_lt hU,?_⟩
  rintro y hy _ ⟨i,rfl⟩
  exact hrec y hy ⟨i,rfl⟩

lemma large_coordinates (m : ℕ) (hm : (2 : Cardinal.{0}) ^ ℵ₀ < aleph m) (n : ℕ) :
    #(Set ℕ) < Order.cof (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType := by
  rw [Cardinal.mk_set, Cardinal.mk_nat, Ordinal.cof_toType,
      (Cardinal.isRegular_succ (aleph0_le_aleph _)).cof_ord]
  exact hm.trans_le ((aleph_le_aleph.mpr (by exact_mod_cast Nat.le_add_right m n)).trans (le_succ _))

/-- Every successor in the specified interval occurs on some pointwise
subproduct. No spectrum or ultrafilter hypothesis is used here. -/
theorem interval (sl : (aleph.{0} ω).IsStrongLimit)
    (m : ℕ) (hm : (2 : Cardinal.{0}) ^ ℵ₀ < aleph m)
    (c : Cardinal.{0}) (hc : aleph ω ≤ c) (hi : c < aleph (aleph 1).ord)
    (high : c < (aleph ω) ^ ℵ₀) :
    let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
    ∃ s : Set ℕ, Order.cof (∀ i : s, X i.val) = succ c := by
  intro X
  by_contra! gap
  have hr : #(Set ℕ) ≤ c := by
    rw [Cardinal.mk_set,Cardinal.mk_nat]
    exact hm.le.trans ((aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)).le.trans hc)
  have dom := compress X (large_coordinates m hm) c ((aleph0_le_aleph _).trans hc) hr gap
  have raw : #(succ c).ord.ToType ≤ #(ℕ → (aleph.{0} ω).ord.ToType) := by
    rw [Cardinal.mk_ord_toType, ← Cardinal.power_def, Cardinal.mk_ord_toType, Cardinal.mk_nat]
    exact Order.succ_le_iff.mpr high
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp raw
  obtain ⟨Z,hz,hd⟩ := local_coding m hm c hc dom b
  have bad := code_bound sl b Z hz hd c hc hi (Cardinal.mk_ord_toType c).le
  rw [Cardinal.mk_ord_toType] at bad
  exact (lt_succ c).not_ge bad

lemma countable_exponent (h1 : H1) (h2 : H2) (sl : (aleph.{0} ω).IsStrongLimit) :
    (aleph.{0} ω) ^ ℵ₀ < aleph (aleph 1).ord := by
  obtain ⟨m,hm,ht⟩ := h1 sl
  let X (n : ℕ) := (succ (aleph.{0} ((m+n : ℕ) : Ordinal))).ord.ToType
  obtain ⟨c,hc,hi,miss⟩ := find_gap _ ht
  have hr : #(Set ℕ) ≤ c := by
    rw [Cardinal.mk_set,Cardinal.mk_nat]
    exact hm.le.trans ((aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _)).le.trans hc)
  apply lt_of_le_of_lt _ hi
  by_contra! high
  exact miss ⟨hc.trans_lt (lt_succ c),
    h2 X (large_coordinates m hm) c hr (interval sl m hm c hc hi high)⟩

/-- The spectrum hypothesis loses nothing. Under the proposed bound the
cofinalities in question form a countable set of cardinal indices. -/
theorem converse
    (bound : (aleph.{0} ω).IsStrongLimit →
      (2 : Cardinal.{0}) ^ aleph ω < aleph (aleph 1).ord) : H1 := by
  intro sl
  have hsmall : (2 : Cardinal.{0}) ^ ℵ₀ < aleph ω :=
    sl.isStrongPrelimit (Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos)
  obtain ⟨a,ha,hm⟩ :=
    (Cardinal.isNormal_aleph.lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hsmall
  obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp ha
  refine ⟨m,hm,?_⟩
  intro X
  let P := ∀ n, X n
  have prod : #P ≤ (aleph.{0} ω) ^ ℵ₀ := by
    unfold P
    rw [Cardinal.mk_pi, ← Cardinal.mk_nat, ← Cardinal.prod_const']
    apply Cardinal.prod_le_prod
    intro i
    unfold X
    rw [Cardinal.mk_ord_toType]
    exact Order.succ_le_iff.mpr (aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 _))
  have low := Cardinal.aleph0_le_aleph (ω : Ordinal.{0})
  have power : (aleph.{0} ω) ^ ℵ₀ ≤ (2 : Cardinal.{0}) ^ aleph ω := by
    apply (Cardinal.power_le_power_right (Cardinal.cantor _).le).trans
    rw [← Cardinal.power_mul,Cardinal.mul_aleph0_eq low]
  obtain ⟨α,hα⟩ := Cardinal.mem_range_aleph_iff.mpr
    (low.trans (Cardinal.cantor _).le)
  have hlt : α < (aleph.{0} 1).ord := aleph_lt_aleph.mp (hα.trans_lt (bound sl))
  have hsucc := (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).succ_lt hlt
  have ct : (Set.Iio (succ α)).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_le_aleph0.mpr
      (Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hsucc))
  apply (ct.image Cardinal.aleph).mono
  rintro k ⟨hk,U,hU⟩
  obtain ⟨β,rfl⟩ := Cardinal.mem_range_aleph_iff.mpr (low.trans hk.le)
  have all : aleph β ≤ #P := by
    apply hU.2
    refine ⟨Set.univ,Cardinal.mk_univ,fun f => ⟨f,Set.mem_univ _,?_⟩⟩
    simp
    exact Ultrafilter.mem_coe.mp Filter.univ_mem
  have le := (((all.trans prod).trans power).trans_eq hα.symm)
  exact ⟨β,Order.lt_succ_iff.mpr (Cardinal.aleph_le_aleph.mp le),rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/wp-singular-cardinals-hypothesis.R1.H1.lean#L22-L56 (via LTS Wiki)
private lemma power_bound (sl : (aleph.{0} ω).IsStrongLimit) :
    (2 : Cardinal.{0}) ^ aleph ω ≤ (aleph ω) ^ ℵ₀ := by
  let f : ℕ → Cardinal.{0} := fun n => aleph (n : Ordinal)
  have hf (n : ℕ) : f n < aleph ω := aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)
  have hs : aleph ω ≤ Cardinal.sum f := by
    rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun a => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp a.2
    rw [hn]
    exact Cardinal.le_sum f n
  calc
    _ ≤ (2 : Cardinal.{0}) ^ Cardinal.sum f := Cardinal.power_le_power_left (by norm_num) hs
    _ = Cardinal.prod (fun n : ℕ => (2 : Cardinal.{0}) ^ f n) := Cardinal.power_sum 2 f
    _ ≤ Cardinal.prod (fun _ : ℕ => aleph ω) :=
      Cardinal.prod_le_prod _ _ fun n => (sl.isStrongPrelimit (hf n)).le
    _ = aleph ω ^ Cardinal.mk ℕ := Cardinal.prod_const' ℕ _
    _ = aleph ω ^ ℵ₀ := by rw [Cardinal.mk_nat]

-- Universe transfer adapted from the merged R1 by @Oceanswave.
theorem main : H1 → H2 → type_of% @OMA.S_wp_singular_cardinals_hypothesis.main := by
  intro h1 h2 hsl
  rw [show Cardinal.aleph Ordinal.omega0 =
      Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}) by
    rw [Cardinal.lift_aleph, Ordinal.lift_omega0]] at hsl ⊢
  have hsl0 : (Cardinal.aleph.{0} Ordinal.omega0.{0}).IsStrongLimit := by
    refine ⟨fun h0 => hsl.ne_zero (by rw [h0, Cardinal.lift_zero]), fun x hx => ?_⟩
    have hpre : ∀ b < Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}),
        (2 : Cardinal) ^ b < Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
      hsl.isStrongPrelimit
    have hlt := hpre _ (Cardinal.lift_lt.mpr hx)
    rw [← Cardinal.lift_two.{_, 0}, ← Cardinal.lift_power, Cardinal.lift_lt] at hlt
    exact hlt
  have h0 :
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord := by
    exact (power_bound hsl0).trans_lt (countable_exponent h1 h2 hsl0)
  rw [← Cardinal.lift_two.{_, 0}, ← Cardinal.lift_power]
  rw [show Cardinal.aleph (Cardinal.aleph 1).ord =
      Cardinal.lift (Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord) by
    rw [Cardinal.lift_aleph, Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]]
  exact Cardinal.lift_lt.mpr h0

end OMA.R_wp_singular_cardinals_hypothesis_R2
