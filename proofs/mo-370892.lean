import OMAStatements.S_mo_370892

-- Crux. For every finite-dimensional real inner product space V, every
-- root system Φ on V, every Shi region R of Φ, and every three alcoves
-- A, B, C contained in R, suppose B and C are adjacent to A across
-- single walls separating A from the fundamental alcove. Then there
-- exists an alcove D contained in R and finite galleries in R from B
-- to D and from C to D, each step crossing a single wall separating
-- its starting alcove from the fundamental alcove.
--
-- In Lean, for every R : ShiRegion Φ and A B C : Within Φ R,
-- descent Φ R A B → descent Φ R A C →
-- ∃ D : Within Φ R, Relation.ReflTransGen (descent Φ R) B D ∧
--   Relation.ReflTransGen (descent Φ R) C D.

namespace OMA.ShiProof

open S_mo_370892
open scoped Pointwise

universe u
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable (Φ : RootSystem V)

private lemma torusTranslate_one (x : RootTorus Φ) :
    torusTranslate Φ 1 x = x := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private lemma torusTranslate_mul (w u : weylGroup Φ) (x : RootTorus Φ) :
    torusTranslate Φ (w * u) x = torusTranslate Φ w (torusTranslate Φ u x) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

private noncomputable def transportAction (e : ShiRegion Φ ≃ RootTorus Φ) :
    MulAction (weylGroup Φ) (ShiRegion Φ) where
  smul w r := e.symm (torusTranslate Φ w (e r))
  one_smul r := by
    change e.symm (torusTranslate Φ 1 (e r)) = r
    rw [torusTranslate_one, e.symm_apply_apply]
  mul_smul w u r := by
    change e.symm (torusTranslate Φ (w * u) (e r)) =
      e.symm (torusTranslate Φ w (e (e.symm (torusTranslate Φ u (e r)))))
    rw [e.apply_symm_apply, torusTranslate_mul]

private def signCell (levels : Set ℤ) (x : V) : Set V :=
  {y | ∀ α ∈ positiveRoots Φ, ∀ k ∈ levels,
    (inner ℝ x α < (k : ℝ) → inner ℝ y α < (k : ℝ)) ∧
    ((k : ℝ) < inner ℝ x α → (k : ℝ) < inner ℝ y α)}

private lemma mem_signCell_self (levels : Set ℤ) (x : V) :
    x ∈ signCell Φ levels x :=
  fun _ _ _ _ => ⟨id, id⟩

private lemma convex_signCell (levels : Set ℤ) (x : V) :
    Convex ℝ (signCell Φ levels x) := by
  intro a ha b hb s t hs ht hst α hα k hk
  have ha' := ha α hα k hk
  have hb' := hb α hα k hk
  simp only [inner_add_left, real_inner_smul_left]
  constructor
  · intro hh
    have h₁ := ha'.1 hh
    have h₂ := hb'.1 hh
    rcases hs.eq_or_lt with rfl | hs
    · simp only [zero_add] at hst
      simpa [hst] using h₂
    · calc
        s * inner ℝ a α + t * inner ℝ b α < s * (k : ℝ) + t * (k : ℝ) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hs)
            (mul_le_mul_of_nonneg_left h₂.le ht)
        _ = k := by rw [← add_mul, hst, one_mul]
  · intro hh
    have h₁ := ha'.2 hh
    have h₂ := hb'.2 hh
    rcases hs.eq_or_lt with rfl | hs
    · simp only [zero_add] at hst
      simpa [hst] using h₂
    · calc
        (k : ℝ) = s * (k : ℝ) + t * (k : ℝ) := by rw [← add_mul, hst, one_mul]
        _ < s * inner ℝ a α + t * inner ℝ b α :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hs)
            (mul_le_mul_of_nonneg_left h₂.le ht)

private lemma signCell_subset (levels : Set ℤ) {x : V}
    (hx : x ∈ arrangementComplement Φ levels) :
    signCell Φ levels x ⊆ arrangementComplement Φ levels := by
  intro y hy α hα k hk
  rcases lt_or_gt_of_ne (hx α hα k hk) with h | h
  · exact ((hy α hα k hk).1 h).ne
  · exact ((hy α hα k hk).2 h).ne'

private lemma region_eq_signCell (levels : Set ℤ) {x : V}
    (hx : x ∈ arrangementComplement Φ levels) :
    connectedComponentIn (arrangementComplement Φ levels) x = signCell Φ levels x := by
  apply Set.Subset.antisymm
  · intro y hy α hα k hk
    let s := connectedComponentIn (arrangementComplement Φ levels) x
    have hs : IsPreconnected s := isPreconnected_connectedComponentIn
    have hxs : x ∈ s := mem_connectedComponentIn hx
    have hne : ∀ z ∈ s, inner ℝ z α ≠ (k : ℝ) :=
      fun z hz => connectedComponentIn_subset _ _ hz α hα k hk
    have hc : ContinuousOn (fun z => inner ℝ z α) s :=
      (continuous_id.inner continuous_const).continuousOn
    exact ⟨fun h => hs.gt_of_ne hc hne ⟨x, hxs, h⟩ hy,
      fun h => hs.lt_of_ne hc hne ⟨x, hxs, h⟩ hy⟩
  · exact (convex_signCell Φ levels x).isPreconnected.subset_connectedComponentIn
      (mem_signCell_self Φ levels x) (signCell_subset Φ levels hx)

private lemma complement_mono {l m : Set ℤ} (h : l ⊆ m) :
    arrangementComplement Φ m ⊆ arrangementComplement Φ l :=
  fun _ hx α ha k hk => hx α ha k (h hk)

private lemma region_unique_of_inter {levels : Set ℤ} {R R' : Set V}
    (hR : R ∈ regions Φ levels) (hR' : R' ∈ regions Φ levels)
    (h : (R ∩ R').Nonempty) : R = R' := by
  obtain ⟨x, hx, rfl⟩ := hR
  obtain ⟨y, hy, rfl⟩ := hR'
  obtain ⟨z, hz, hz'⟩ := h
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

private lemma region_nonempty {levels : Set ℤ} {R : Set V}
    (hR : R ∈ regions Φ levels) : R.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hR
  exact ⟨x, mem_connectedComponentIn hx⟩

private lemma region_isOpen_fin {levels : Set ℤ} (hl : levels.Finite)
    {R : Set V} (hR : R ∈ regions Φ levels) : IsOpen R := by
  obtain ⟨x, hx, rfl⟩ := hR
  rw [region_eq_signCell Φ levels hx]
  have hp : (positiveRoots Φ).Finite :=
    Φ.roots.finite_toSet.subset (fun _ h => h.1)
  have h : IsOpen (⋂ α ∈ positiveRoots Φ, ⋂ k ∈ levels,
      {y : V | (inner ℝ x α < (k : ℝ) → inner ℝ y α < (k : ℝ)) ∧
        ((k : ℝ) < inner ℝ x α → (k : ℝ) < inner ℝ y α)}) := by
    apply hp.isOpen_biInter
    intro α hα
    apply hl.isOpen_biInter
    intro k hk
    rcases lt_or_gt_of_ne (hx α hα k hk) with hlt | hgt
    · simpa [hlt, hlt.not_gt] using
        isOpen_lt (continuous_id.inner (continuous_const (y := α))) (continuous_const (y := (k : ℝ)))
    · simpa [hgt, hgt.not_gt] using
        isOpen_lt (continuous_const (y := (k : ℝ))) (continuous_id.inner (continuous_const (y := α)))
  convert h using 1
  ext y
  simp [signCell]

private lemma open_dense_off_wall {α : V} (hα : α ≠ 0) (k : ℝ) :
    IsOpen {x : V | inner ℝ x α ≠ (k : ℝ)} ∧
      Dense {x : V | inner ℝ x α ≠ (k : ℝ)} := by
  let f := (innerSL ℝ α).toLinearMap
  have hcoe : ∀ x, f x = inner ℝ x α := fun x => real_inner_comm _ _
  have hsurj : Function.Surjective f := by
    intro r
    have hp : inner ℝ α α ≠ 0 := by simpa using hα
    refine ⟨(r / inner ℝ α α) • α, ?_⟩
    rw [hcoe, real_inner_smul_left, div_mul_cancel₀ _ hp]
  have hopen : IsOpenMap f := f.isOpenMap_of_finiteDimensional hsurj
  have hct : Continuous f := (innerSL ℝ α).continuous
  have hd : Dense ({(k : ℝ)}ᶜ : Set ℝ) := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact interior_singleton (k : ℝ)
  have hopen' : IsOpen (f ⁻¹' ({(k : ℝ)}ᶜ : Set ℝ)) :=
    isClosed_singleton.isOpen_compl.preimage hct
  have hdense : Dense (f ⁻¹' ({(k : ℝ)}ᶜ : Set ℝ)) :=
    hd.preimage hopen
  simpa only [Set.preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hcoe] using
    And.intro hopen' hdense

private lemma dense_alcoveComplement :
    Dense (arrangementComplement Φ (Set.univ : Set ℤ)) := by
  letI : Finite (positiveRoots Φ) :=
    (Φ.roots.finite_toSet.subset (fun _ h => h.1)).to_subtype
  let s : positiveRoots Φ × ℤ → Set V :=
    fun ak => {x | inner ℝ x ak.1 ≠ (ak.2 : ℝ)}
  have h := dense_iInter_of_isOpen (f := s)
    (fun ak => (open_dense_off_wall (Φ.root_ne_zero ak.1 ak.1.2.1) ak.2).1)
    (fun ak => (open_dense_off_wall (Φ.root_ne_zero ak.1 ak.1.2.1) ak.2).2)
  convert h using 1
  ext x
  simp only [arrangementComplement, Set.mem_setOf_eq, Set.mem_univ, forall_const, Set.mem_iInter, s,
    Prod.forall, Subtype.forall]

private lemma exists_alcove_in (R : ShiRegion Φ) : ∃ A : Alcove Φ, (A : Set V) ⊆ R := by
  obtain ⟨x, hxR, hx⟩ := (dense_alcoveComplement Φ).inter_open_nonempty _ 
    (region_isOpen_fin Φ (by simp) R.2) (region_nonempty Φ R.2)
  let A : Alcove Φ := ⟨_, x, hx, rfl⟩
  refine ⟨A, ?_⟩
  obtain ⟨y, hy, hyR⟩ := R.2
  have hyx : x ∈ connectedComponentIn (arrangementComplement Φ {0, 1}) y := hyR ▸ hxR
  change connectedComponentIn (arrangementComplement Φ Set.univ) x ⊆ R.val
  rw [← hyR, connectedComponentIn_eq hyx]
  exact connectedComponentIn_mono x (complement_mono Φ (Set.subset_univ _))

private lemma exists_minimal (R : ShiRegion Φ) : ∃ A : Alcove Φ, IsMinimalAlcove Φ R A := by
  classical
  obtain ⟨a, ha⟩ := exists_alcove_in Φ R
  let P : ℕ → Prop := fun n => ∃ a : Alcove Φ, (a : Set V) ⊆ R ∧ alcoveLength Φ a = n
  have h : ∃ n, P n := ⟨alcoveLength Φ a, a, ha, rfl⟩
  obtain ⟨b, hb, heq⟩ := Nat.find_spec h
  refine ⟨b, hb, fun c hc => ?_⟩
  rw [heq]
  exact Nat.find_min' h ⟨c, hc, rfl⟩


private lemma unique_normalForm {X : Type*} (height : X → ℕ) (step : X → X → Prop)
    (decrease : ∀ {x y}, step x y → height y < height x)
    (diamond : ∀ {x y z}, step x y → step x z →
      ∃ t, Relation.ReflTransGen step y t ∧ Relation.ReflTransGen step z t) (x : X) :
    ∃! n, Relation.ReflTransGen step x n ∧ ∀ t, ¬ step n t := by
  classical
  induction x using (measure height).wf.induction with
  | h x ih =>
    by_cases hx : ∃ y, step x y
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨n, hn, hun⟩ := ih y (decrease hy)
      refine ⟨n, ⟨hn.1.head hy, hn.2⟩, ?_⟩
      intro m hm
      rcases hm.1.cases_head with rfl | ⟨z, hz, hzm⟩
      · exact (hm.2 y hy).elim
      · obtain ⟨t, hyt, hzt⟩ := diamond hy hz
        have hle {a b : X} (h : Relation.ReflTransGen step a b) : height b ≤ height a := by
          induction h with
          | refl => rfl
          | tail _ hab ih => exact (decrease hab).le.trans ih
        obtain ⟨u, hu, _⟩ := ih t ((hle hyt).trans_lt (decrease hy))
        have hun' := hun u ⟨hyt.trans hu.1, hu.2⟩
        obtain ⟨v, _, huv⟩ := ih z (decrease hz)
        exact (huv m ⟨hzm, hm.2⟩).trans
          ((huv u ⟨hzt.trans hu.1, hu.2⟩).symm.trans hun')
    · refine ⟨x, ⟨.refl, fun t ht => hx ⟨t, ht⟩⟩, ?_⟩
      intro n hn
      rcases hn.1.cases_head with h | ⟨t, ht, _⟩
      · exact h.symm
      · exact (hx ⟨t, ht⟩).elim

private lemma normalForm_eq_of_connected {X : Type*} (height : X → ℕ) (step : X → X → Prop)
    (decrease : ∀ {x y}, step x y → height y < height x)
    (diamond : ∀ {x y z}, step x y → step x z →
      ∃ t, Relation.ReflTransGen step y t ∧ Relation.ReflTransGen step z t)
    {x y : X} (hx : ∀ t, ¬ step x t) (hy : ∀ t, ¬ step y t)
    (hxy : Relation.EqvGen step x y) : x = y := by
  classical
  have hf := unique_normalForm height step decrease diamond
  let f (a : X) : X := (hf a).choose
  have hspec (a : X) : Relation.ReflTransGen step a (f a) ∧ ∀ t, ¬step (f a) t :=
    (hf a).choose_spec.1
  have huniq (a b : X) (hab : Relation.ReflTransGen step a b) (hb : ∀ t, ¬step b t) :
      b = f a := (hf a).choose_spec.2 b ⟨hab, hb⟩
  have heq : f x = f y := by
    clear hx hy
    induction hxy with
    | rel a b hab => exact (huniq a (f b) ((hspec b).1.head hab) (hspec b).2).symm
    | refl a => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  exact (huniq x x .refl hx).trans (heq.trans (huniq y y .refl hy).symm)

private def baseAlcove : Set V :=
  {v | ∀ α ∈ positiveRoots Φ, 0 < inner ℝ v α ∧ inner ℝ v α < 1}

private lemma mem_baseAlcove_complement {x : V} (hx : x ∈ baseAlcove Φ) :
    x ∈ arrangementComplement Φ Set.univ := by
  intro α hα k _
  obtain ⟨hp, hq⟩ := hx α hα
  intro he
  rw [he] at hp hq
  have hp' : 0 < k := by exact_mod_cast hp
  have hq' : k < 1 := by exact_mod_cast hq
  omega

private lemma baseAlcove_nonempty : (baseAlcove Φ).Nonempty := by
  classical
  let M : ℝ := 1 + ∑ α ∈ Φ.roots, |inner ℝ Φ.positiveDirection α|
  have hM : 0 < M := by
    have h := Finset.sum_nonneg (s := Φ.roots)
      (f := fun α => |inner ℝ Φ.positiveDirection α|) (fun α _ => abs_nonneg _)
    dsimp [M]
    linarith
  refine ⟨M⁻¹ • Φ.positiveDirection, ?_⟩
  intro α hα
  have hbound : |inner ℝ Φ.positiveDirection α| ≤ ∑ β ∈ Φ.roots, |inner ℝ Φ.positiveDirection β| :=
    Finset.single_le_sum (f := fun β => |inner ℝ Φ.positiveDirection β|) (fun β _ => abs_nonneg _) hα.1
  have ha : 0 < inner ℝ Φ.positiveDirection α := hα.2
  have hlt : inner ℝ Φ.positiveDirection α < M := by
    dsimp [M]
    linarith [le_abs_self (inner ℝ Φ.positiveDirection α)]
  rw [real_inner_smul_left, ← div_eq_inv_mul]
  exact ⟨div_pos ha hM, (div_lt_one hM).2 hlt⟩

private lemma signCell_base (x : V) (hx : x ∈ baseAlcove Φ) :
    signCell Φ Set.univ x = baseAlcove Φ := by
  ext y
  constructor
  · intro hy α hα
    have h₀ := (hy α hα 0 trivial).2
    have h₁ := (hy α hα 1 trivial).1
    exact ⟨(by simpa using h₀ (by simpa using (hx α hα).1)),
      (by simpa using h₁ (by simpa using (hx α hα).2))⟩
  · intro hy α hα k _
    obtain ⟨hxp, hxq⟩ := hx α hα
    obtain ⟨hyp, hyq⟩ := hy α hα
    by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      exact ⟨fun h => (not_lt_of_ge (hk'.trans hxp.le) h).elim,
        fun _ => hk'.trans_lt hyp⟩
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact ⟨fun _ => hyq.trans_le hk', fun h => (not_lt_of_ge (hxq.le.trans hk') h).elim⟩

private lemma baseAlcove_isAlcove : baseAlcove Φ ∈ regions Φ (Set.univ : Set ℤ) := by
  obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
  have hx' := mem_baseAlcove_complement Φ hx
  exact ⟨x, hx', (region_eq_signCell Φ Set.univ hx').trans (signCell_base Φ x hx)⟩

private def separatorSet (A : Alcove Φ) : Set (V × ℤ) :=
  {p | p.1 ∈ positiveRoots Φ ∧
    ((p.2 ≤ 0 ∧ ∀ v ∈ (A : Set V), inner ℝ v p.1 < (p.2 : ℝ)) ∨
     (1 ≤ p.2 ∧ ∀ v ∈ (A : Set V), (p.2 : ℝ) < inner ℝ v p.1))}

private lemma separatorSet_finite (A : Alcove Φ) : (separatorSet Φ A).Finite := by
  classical
  obtain ⟨x, hx⟩ := region_nonempty Φ A.2
  have hfin : (positiveRoots Φ).Finite :=
    Φ.roots.finite_toSet.subset (fun _ h => h.1)
  let s (α : V) : Set (V × ℤ) :=
    (fun k : ℤ => (α, k)) '' Set.Icc (min 0 ⌊inner ℝ x α⌋) (max 0 ⌊inner ℝ x α⌋)
  refine (hfin.biUnion (t := s) (fun α _ => (Set.finite_Icc _ _).image _)).subset ?_
  rintro ⟨α, k⟩ ⟨hα, hk⟩
  refine Set.mem_iUnion₂.mpr ⟨α, hα, k, ⟨?_, ?_⟩, rfl⟩
  · rcases hk with ⟨_, hall⟩ | ⟨hk, _⟩
    · exact (min_le_right 0 _).trans ((by simpa using Int.floor_mono (hall x hx).le))
    · exact (min_le_left _ _).trans (by omega)
  · rcases hk with ⟨hk, _⟩ | ⟨_, hall⟩
    · exact hk.trans (le_max_left _ _)
    · exact (Int.le_floor.mpr (hall x hx).le).trans (le_max_right _ _)

private def Within (R : ShiRegion Φ) := {A : Alcove Φ // (A : Set V) ⊆ R}

private def descent (R : ShiRegion Φ) (A B : Within Φ R) : Prop :=
  ∃ p ∈ separatorSet Φ A.val, separatorSet Φ B.val = separatorSet Φ A.val \ {p}

private lemma descent_decreases {R : ShiRegion Φ} {A B : Within Φ R}
    (h : descent Φ R A B) : alcoveLength Φ B.val < alcoveLength Φ A.val := by
  obtain ⟨p, hp, he⟩ := h
  change (separatorSet Φ B.val).ncard < (separatorSet Φ A.val).ncard
  rw [he]
  apply Set.ncard_lt_ncard _ (separatorSet_finite Φ A.val)
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩
  intro h
  have h' : p ∈ separatorSet Φ A.val \ {p} := h.symm ▸ hp
  exact h'.2 rfl

private lemma minimal_iff_no_descent (R : ShiRegion Φ)
    (diamond : ∀ {a b c : Within Φ R}, descent Φ R a b → descent Φ R a c →
      ∃ t, Relation.ReflTransGen (descent Φ R) b t ∧ Relation.ReflTransGen (descent Φ R) c t)
    (connected : ∀ a b : Within Φ R, Relation.EqvGen (descent Φ R) a b)
    (A : Within Φ R) :
    IsMinimalAlcove Φ R A.val ↔ ∀ B : Within Φ R, ¬ descent Φ R A B := by
  constructor
  · intro h B hstep
    exact (not_lt_of_ge (h.2 B.val B.2)) (descent_decreases Φ hstep)
  · intro h
    obtain ⟨B, hB⟩ := exists_minimal Φ R
    let b : Within Φ R := ⟨B, hB.1⟩
    have hb (t : Within Φ R) (ht : descent Φ R b t) : False :=
      (not_lt_of_ge (hB.2 t.val t.2)) (descent_decreases Φ ht)
    have he := normalForm_eq_of_connected (fun a : Within Φ R => alcoveLength Φ a.val)
      (descent Φ R) (descent_decreases Φ) diamond h hb (connected A b)
    exact he.symm ▸ hB


private abbrev WallIndex := positiveRoots Φ × ℤ

private def wallHeight (p : WallIndex Φ) (x : V) : ℝ :=
  inner ℝ x p.1.val - p.2

private def crossingWalls (x y : V) : Set (WallIndex Φ) :=
  {p | wallHeight Φ p x * wallHeight Φ p y < 0}

private lemma wallHeight_ne {x : V} (hx : x ∈ arrangementComplement Φ Set.univ)
    (p : WallIndex Φ) : wallHeight Φ p x ≠ 0 :=
  sub_ne_zero.mpr (hx p.1.val p.1.property p.2 trivial)

private lemma crossingWalls_finite (x y : V) : (crossingWalls Φ x y).Finite := by
  classical
  letI : Finite (positiveRoots Φ) :=
    (Φ.roots.finite_toSet.subset (fun _ h => h.1)).to_subtype
  let s (a : positiveRoots Φ) : Set (WallIndex Φ) :=
    (fun k => (a, k)) '' Set.Icc (min ⌊inner ℝ x a.val⌋ ⌊inner ℝ y a.val⌋)
      (max ⌊inner ℝ x a.val⌋ ⌊inner ℝ y a.val⌋)
  have hfin : (⋃ a, s a).Finite :=
    Set.finite_iUnion (fun a => (Set.finite_Icc _ _).image _)
  refine hfin.subset ?_
  rintro ⟨a, k⟩ h
  refine Set.mem_iUnion.mpr ⟨a, k, ?_, rfl⟩
  change (inner ℝ x a.val - ↑k) * (inner ℝ y a.val - ↑k) < 0 at h
  rcases (mul_neg_iff.mp h) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨(min_le_right _ _).trans (by simpa using Int.floor_mono (sub_nonpos.mp hy.le)),
      (Int.le_floor.mpr (sub_nonneg.mp hx.le)).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (by simpa using Int.floor_mono (sub_nonpos.mp hx.le)),
      (Int.le_floor.mpr (sub_nonneg.mp hy.le)).trans (le_max_right _ _)⟩

private def alcoveAt (x : V) (hx : x ∈ arrangementComplement Φ Set.univ) : Alcove Φ :=
  ⟨_, x, hx, rfl⟩

private lemma alcove_eq_at (A : Alcove Φ) {x : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxA : x ∈ (A : Set V)) :
    alcoveAt Φ x hx = A :=
  Subtype.ext (region_unique_of_inter Φ (alcoveAt Φ x hx).2 A.2
    ⟨x, mem_connectedComponentIn hx, hxA⟩)

private lemma crossingWalls_empty_iff {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hy : y ∈ arrangementComplement Φ Set.univ) :
    crossingWalls Φ x y = ∅ ↔ alcoveAt Φ x hx = alcoveAt Φ y hy := by
  have hl : y ∈ (alcoveAt Φ x hx : Set V) ↔ y ∈ signCell Φ Set.univ x := by
    change y ∈ connectedComponentIn _ x ↔ _
    rw [region_eq_signCell Φ Set.univ hx]
  have hu : alcoveAt Φ x hx = alcoveAt Φ y hy ↔ y ∈ signCell Φ Set.univ x := by
    rw [← hl]
    exact ⟨fun h => h.symm ▸ mem_connectedComponentIn hy,
      fun h => (alcove_eq_at Φ (alcoveAt Φ x hx) hy h).symm⟩
  rw [hu, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h a ha k _
    have h' := h ⟨⟨a, ha⟩, k⟩
    change ¬ (inner ℝ x a - ↑k) * (inner ℝ y a - ↑k) < 0 at h'
    rw [mul_neg_iff] at h'
    constructor <;> intro hside
    · rcases lt_or_gt_of_ne (hy a ha k trivial) with ht | ht
      · exact ht
      · exact (h' (Or.inr ⟨sub_neg.mpr hside, sub_pos.mpr ht⟩)).elim
    · rcases lt_or_gt_of_ne (hy a ha k trivial) with ht | ht
      · exact (h' (Or.inl ⟨sub_pos.mpr hside, sub_neg.mpr ht⟩)).elim
      · exact ht
  · intro h p hp
    obtain ⟨a, k⟩ := p
    have h' := h a.val a.2 k trivial
    change (inner ℝ x a.val - ↑k) * (inner ℝ y a.val - ↑k) < 0 at hp
    rcases mul_neg_iff.mp hp with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · exact (sub_neg.mp hy').not_gt (h'.2 (sub_pos.mp hx'))
    · exact (sub_pos.mp hy').not_gt (h'.1 (sub_neg.mp hx'))

private lemma alcove_open (A : Alcove Φ) : IsOpen (A : Set V) := by
  obtain ⟨x, hx, hA⟩ := A.2
  let s (a : V) : Set V := {y | (⌊inner ℝ x a⌋ : ℝ) < inner ℝ y a ∧
    inner ℝ y a < (⌊inner ℝ x a⌋ : ℝ) + 1}
  rw [← hA, region_eq_signCell Φ Set.univ hx]
  suffices signCell Φ Set.univ x = ⋂ a ∈ positiveRoots Φ, s a by
    rw [this]
    apply (Φ.roots.finite_toSet.subset (fun _ h => h.1)).isOpen_biInter
    intro a _
    have hf : Continuous (fun y : V => inner ℝ y a) := continuous_id.inner continuous_const
    exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  ext y
  simp only [Set.mem_iInter]
  constructor
  · intro hy a ha
    have hxa₀ : (⌊inner ℝ x a⌋ : ℝ) < inner ℝ x a :=
      (Int.floor_le _).lt_of_ne (Ne.symm (hx a ha _ trivial))
    have hxa₁ := Int.lt_floor_add_one (inner ℝ x a)
    refine ⟨(hy a ha _ trivial).2 hxa₀, ?_⟩
    exact_mod_cast (hy a ha (⌊inner ℝ x a⌋ + 1) trivial).1 (by exact_mod_cast hxa₁)
  · intro hy a ha k _
    obtain ⟨hy₀, hy₁⟩ := hy a ha
    have hx₀ := Int.floor_le (inner ℝ x a)
    have hx₁ := Int.lt_floor_add_one (inner ℝ x a)
    constructor
    · intro hk
      have hl : ⌊inner ℝ x a⌋ < k := (Int.floor_lt).2 hk
      have hl' : (⌊inner ℝ x a⌋ : ℝ) + 1 ≤ k := by
        exact_mod_cast (show ⌊inner ℝ x a⌋ + 1 ≤ k by omega)
      exact hy₁.trans_le hl'
    · intro hk
      exact (Int.le_floor.mpr hk.le |> Int.cast_le.mpr : (k : ℝ) ≤ ⌊inner ℝ x a⌋).trans_lt hy₀

private def lerpPoint (x y : V) (t : ℝ) : V := (1 - t) • x + t • y

private lemma wallHeight_lerp (p : WallIndex Φ) (x y : V) (t : ℝ) :
    wallHeight Φ p (lerpPoint x y t) =
      (1 - t) * wallHeight Φ p x + t * wallHeight Φ p y := by
  simp only [wallHeight, lerpPoint, inner_add_left, real_inner_smul_left]
  ring

private noncomputable def crossingTime (p : WallIndex Φ) (x y : V) : ℝ :=
  wallHeight Φ p x / (wallHeight Φ p x - wallHeight Φ p y)

private lemma crossingTime_spec {p : WallIndex Φ} {x y : V}
    (hp : p ∈ crossingWalls Φ x y) :
    crossingTime Φ p x y ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ t, wallHeight Φ p (lerpPoint x y t) =
        (crossingTime Φ p x y - t) * (wallHeight Φ p x - wallHeight Φ p y) := by
  have h : wallHeight Φ p x * wallHeight Φ p y < 0 := hp
  have hd : wallHeight Φ p x - wallHeight Φ p y ≠ 0 := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
  constructor
  · change 0 < crossingTime Φ p x y ∧ crossingTime Φ p x y < 1
    unfold crossingTime
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hd' : 0 < wallHeight Φ p x - wallHeight Φ p y := by linarith
      exact ⟨div_pos ha hd', (div_lt_iff₀ hd').mpr (by linarith)⟩
    · have hd' : wallHeight Φ p x - wallHeight Φ p y < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg ha hd', (div_lt_iff_of_neg hd').mpr (by linarith)⟩
  · intro t
    rw [wallHeight_lerp, crossingTime]
    field_simp [hd]
    ring

private lemma lerp_same_sides {a b t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ¬ a * b < 0) :
    0 < a * ((1 - t) * a + t * b) ∧ 0 < b * ((1 - t) * a + t * b) := by
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1 - t := sub_pos.mpr ht.2
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · have hb' : b < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hab (mul_neg_of_neg_of_pos ha' h))) hb
    have hg := add_neg (mul_neg_of_pos_of_neg ht₁ ha') (mul_neg_of_pos_of_neg ht₀ hb')
    exact ⟨mul_pos_of_neg_of_neg ha' hg, mul_pos_of_neg_of_neg hb' hg⟩
  · have hb' : 0 < b := by
      exact lt_of_le_of_ne (le_of_not_gt (fun h => hab (mul_neg_of_pos_of_neg ha' h))) hb.symm
    have hg := add_pos (mul_pos ht₁ ha') (mul_pos ht₀ hb')
    exact ⟨mul_pos ha' hg, mul_pos hb' hg⟩

private lemma lerp_crossing_sides {p : WallIndex Φ} {x y : V}
    (hp : p ∈ crossingWalls Φ x y) {t : ℝ} (ht : t ≠ crossingTime Φ p x y) :
    wallHeight Φ p (lerpPoint x y t) ≠ 0 ∧
      (p ∈ crossingWalls Φ x (lerpPoint x y t) ↔ crossingTime Φ p x y < t) ∧
      (p ∈ crossingWalls Φ (lerpPoint x y t) y ↔ t < crossingTime Φ p x y) := by
  have h : wallHeight Φ p x * wallHeight Φ p y < 0 := hp
  have hw := (crossingTime_spec Φ hp).2 t
  have hne : crossingTime Φ p x y - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hd : wallHeight Φ p x - wallHeight Φ p y ≠ 0 := by
    rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
  refine ⟨by rw [hw]; exact mul_ne_zero hne hd, ?_, ?_⟩
  · change wallHeight Φ p x * wallHeight Φ p (lerpPoint x y t) < 0 ↔ _
    rw [hw, mul_left_comm]
    have hpos : 0 < wallHeight Φ p x * (wallHeight Φ p x - wallHeight Φ p y) := by
      rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact mul_pos ha (by linarith)
      · exact mul_pos_of_neg_of_neg ha (by linarith)
    rw [mul_neg_iff, sub_neg, sub_pos]
    simp [hpos, hpos.not_gt]
  · change wallHeight Φ p (lerpPoint x y t) * wallHeight Φ p y < 0 ↔ _
    rw [hw, mul_assoc]
    have hneg : (wallHeight Φ p x - wallHeight Φ p y) * wallHeight Φ p y < 0 := by
      rcases mul_neg_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact mul_neg_of_pos_of_neg (by linarith) hb
      · exact mul_neg_of_neg_of_pos (by linarith) hb
    rw [mul_neg_iff, sub_neg, sub_pos]
    simp [hneg, hneg.not_gt]


private def GenericEndpoint (x y : V) : Prop :=
  ∀ p q : WallIndex Φ, p.1 ≠ q.1 →
    wallHeight Φ p x * wallHeight Φ q y ≠ wallHeight Φ q x * wallHeight Φ p y

private lemma badEndpoint_normal_ne {x : V} (hx : x ∈ arrangementComplement Φ Set.univ)
    {p q : WallIndex Φ} (hpq : p.1 ≠ q.1) :
    wallHeight Φ p x • q.1.val - wallHeight Φ q x • p.1.val ≠ 0 := by
  intro h
  have hs := wallHeight_ne Φ hx p
  have ht := wallHeight_ne Φ hx q
  have he : (wallHeight Φ q x / wallHeight Φ p x) • p.1.val = q.1.val := by
    have h' := congrArg (fun t : V => (wallHeight Φ p x)⁻¹ • t) (sub_eq_zero.mp h)
    change (wallHeight Φ p x)⁻¹ • (wallHeight Φ p x • q.1.val) =
      (wallHeight Φ p x)⁻¹ • (wallHeight Φ q x • p.1.val) at h'
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, ← div_eq_inv_mul] at h'
    exact h'.symm
  rcases Φ.reduced p.1.val p.1.2.1 _ (he.symm ▸ q.1.2.1) with hc | hc
  · exact hpq (Subtype.ext (by simpa only [hc, one_smul] using he))
  · rw [hc, neg_one_smul] at he
    have ht := q.1.2.2
    change 0 < inner ℝ Φ.positiveDirection q.1.val at ht
    rw [← he, inner_neg_right] at ht
    exact (not_lt_of_ge (neg_nonpos.mpr p.1.2.2.le)) ht

private lemma genericEndpoint_dense {x : V} (hx : x ∈ arrangementComplement Φ Set.univ) :
    Dense {y : V | GenericEndpoint Φ x y} := by
  letI : Finite (positiveRoots Φ) :=
    (Φ.roots.finite_toSet.subset (fun _ h => h.1)).to_subtype
  let P := {pq : WallIndex Φ × WallIndex Φ // pq.1.1 ≠ pq.2.1}
  let s : P → Set V := fun z =>
    {y | inner ℝ y (wallHeight Φ z.val.1 x • z.val.2.1.val -
        wallHeight Φ z.val.2 x • z.val.1.1.val) ≠
      wallHeight Φ z.val.1 x * z.val.2.2 - wallHeight Φ z.val.2 x * z.val.1.2}
  have hd := dense_iInter_of_isOpen (f := s)
    (fun z => (open_dense_off_wall (badEndpoint_normal_ne Φ hx z.2) _).1)
    (fun z => (open_dense_off_wall (badEndpoint_normal_ne Φ hx z.2) _).2)
  convert hd using 1
  ext y
  simp only [s, Set.mem_iInter, Set.mem_setOf_eq]
  have h (p q : WallIndex Φ) :
      (wallHeight Φ p x * wallHeight Φ q y ≠ wallHeight Φ q x * wallHeight Φ p y) ↔
      (inner ℝ y (wallHeight Φ p x • q.1.val - wallHeight Φ q x • p.1.val) ≠
        wallHeight Φ p x * (q.2 : ℝ) - wallHeight Φ q x * (p.2 : ℝ)) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    constructor
    · intro h he
      apply h
      simp only [wallHeight] at he ⊢
      linear_combination he
    · intro h he
      apply h
      simp only [wallHeight] at he ⊢
      linear_combination he
  exact ⟨fun hy z => (h _ _).1 (hy _ _ z.2), fun hy p q hpq => (h p q).2 (hy ⟨(p, q), hpq⟩)⟩

private lemma crossingTime_injective {x y : V} (hg : GenericEndpoint Φ x y) :
    Set.InjOn (fun p => crossingTime Φ p x y) (crossingWalls Φ x y) := by
  intro p hp q hq he
  change crossingTime Φ p x y = crossingTime Φ q x y at he
  have hp' := (crossingTime_spec Φ hp).2 (crossingTime Φ p x y)
  have hq' := (crossingTime_spec Φ hq).2 (crossingTime Φ p x y)
  rw [← he] at hq'
  simp only [sub_self, zero_mul, wallHeight] at hp' hq'
  by_cases h : p.1 = q.1
  · exact Prod.ext h (by
      rw [h] at hp'
      exact_mod_cast ((sub_eq_zero.mp hp').symm.trans (sub_eq_zero.mp hq')))
  · exfalso
    apply hg p q h
    have hd {p : WallIndex Φ} (hp : p ∈ crossingWalls Φ x y) :
        wallHeight Φ p x - wallHeight Φ p y ≠ 0 := by
      change wallHeight Φ p x * wallHeight Φ p y < 0 at hp
      rcases mul_neg_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
    unfold crossingTime at he
    have h' := (div_eq_div_iff (hd hp) (hd hq)).mp he
    linear_combination -h'

private lemma genericEndpoint_lerp {x y : V} (hg : GenericEndpoint Φ x y)
    {t : ℝ} (ht : t < 1) : GenericEndpoint Φ (lerpPoint x y t) y := by
  intro p q hpq he
  rw [wallHeight_lerp, wallHeight_lerp] at he
  have hn := hg p q hpq
  apply hn
  have h : (1 - t) * (wallHeight Φ p x * wallHeight Φ q y -
      wallHeight Φ q x * wallHeight Φ p y) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_pos.mpr ht).ne')

private lemma lerpPoint_mem {levels : Set ℤ} {R : Set V} (hR : R ∈ regions Φ levels)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    lerpPoint x y t ∈ R := by
  obtain ⟨z, hz, rfl⟩ := hR
  rw [region_eq_signCell Φ levels hz] at hx hy ⊢
  exact convex_signCell Φ levels z hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)


private lemma exists_first_crossing {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hy : y ∈ arrangementComplement Φ Set.univ)
    (hg : GenericEndpoint Φ x y) (hs : (crossingWalls Φ x y).Nonempty) :
    ∃ p ∈ crossingWalls Φ x y, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let z := lerpPoint x y t
      z ∈ arrangementComplement Φ Set.univ ∧ crossingWalls Φ x z = {p} ∧
        crossingWalls Φ z y = crossingWalls Φ x y \ {p} := by
  classical
  let s := crossingWalls Φ x y
  let f := fun p => crossingTime Φ p x y
  have hf : s.Finite := crossingWalls_finite Φ x y
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image f hf hs
  let S := insert 1 (f '' (s \ {p}))
  have hS : S.Finite := ((hf.subset Set.diff_subset).image f).insert 1
  obtain ⟨m, hm, hm_le⟩ := S.exists_min_image id hS ⟨1, Set.mem_insert _ _⟩
  have hm1 : m ≤ 1 := hm_le 1 (Set.mem_insert _ _)
  have hfp : 0 < f p := (crossingTime_spec Φ hp).1.1
  have hfm : f p < m := by
    rcases Set.mem_insert_iff.mp hm with rfl | ⟨q, hq, rfl⟩
    · exact (crossingTime_spec Φ hp).1.2
    · refine lt_of_le_of_ne (hmin q hq.1) (fun he => ?_)
      exact hq.2 ((crossingTime_injective Φ hg hp hq.1 he).symm)
  obtain ⟨t, hpt, htm⟩ := exists_between hfm
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hfp.trans hpt, htm.trans_le hm1⟩
  refine ⟨p, hp, t, ht, ?_⟩
  dsimp only
  have h (q : WallIndex Φ) :
      wallHeight Φ q (lerpPoint x y t) ≠ 0 ∧
      (q ∈ crossingWalls Φ x (lerpPoint x y t) ↔ q = p) ∧
      (q ∈ crossingWalls Φ (lerpPoint x y t) y ↔ q ∈ s \ {p}) := by
    by_cases hq : q ∈ s
    · by_cases he : q = p
      · subst q
        obtain ⟨hn, h1, h2⟩ := lerp_crossing_sides Φ hp hpt.ne'
        refine ⟨hn, ⟨fun _ => rfl, fun _ => h1.mpr hpt⟩, ?_⟩
        exact iff_of_false (fun hh => (not_lt_of_ge hpt.le) (h2.mp hh)) (fun hh => hh.2 rfl)
      · have hle : m ≤ f q := hm_le (f q) (Set.mem_insert_of_mem _ ⟨q, ⟨hq, he⟩, rfl⟩)
        have htq : t < f q := htm.trans_le hle
        obtain ⟨hn, h1, h2⟩ := lerp_crossing_sides Φ hq htq.ne
        refine ⟨hn, iff_of_false (fun hh => (not_lt_of_ge htq.le) (h1.mp hh)) he, ?_⟩
        exact iff_of_true (h2.mpr htq) ⟨hq, he⟩
    · obtain ⟨h1, h2⟩ := lerp_same_sides ht (wallHeight_ne Φ hx q) (wallHeight_ne Φ hy q) hq
      have hne : wallHeight Φ q (lerpPoint x y t) ≠ 0 := by
        intro he
        rw [← wallHeight_lerp, he, mul_zero] at h1
        exact (lt_irrefl _ h1)
      rw [← wallHeight_lerp] at h1 h2
      have hnp : q ≠ p := fun he => hq (he ▸ hp)
      refine ⟨hne, iff_of_false h1.not_gt hnp, iff_of_false ?_ (fun h => hq h.1)⟩
      rw [crossingWalls, Set.mem_setOf_eq, mul_comm]
      exact h2.not_gt
  refine ⟨?_, Set.ext (fun q => (h q).2.1), Set.ext (fun q => (h q).2.2)⟩
  intro a ha k _ he
  exact (h (⟨a, ha⟩, k)).1 (sub_eq_zero.mpr he)

private lemma separatorSet_iff_crossing {b x : V} (hb : b ∈ baseAlcove Φ)
    (hx : x ∈ arrangementComplement Φ Set.univ)
    (p : WallIndex Φ) :
    (p.1.val, p.2) ∈ separatorSet Φ (alcoveAt Φ x hx) ↔ p ∈ crossingWalls Φ b x := by
  obtain ⟨⟨a, ha⟩, k⟩ := p
  have hall (z : V) (hz : z ∈ (alcoveAt Φ x hx : Set V)) := by
    have h : z ∈ signCell Φ Set.univ x := by
      rw [← region_eq_signCell Φ Set.univ hx]
      exact hz
    exact h a ha k trivial
  have hmx : x ∈ (alcoveAt Φ x hx : Set V) := mem_connectedComponentIn hx
  change (a ∈ positiveRoots Φ ∧ ((k ≤ 0 ∧ _) ∨ (1 ≤ k ∧ _))) ↔
    (inner ℝ b a - ↑k) * (inner ℝ x a - ↑k) < 0
  rcases le_or_gt k 0 with hk | hk
  · have hcast : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have hpos : 0 < inner ℝ b a - ↑k := by linarith [(hb a ha).1]
    have hn : ¬1 ≤ k := by omega
    simp only [ha, true_and, hk, hn, false_and, or_false, mul_neg_iff, hpos, hpos.not_gt,
      false_and, false_or, sub_neg]
    exact ⟨fun h => h x hmx, fun h z hz => (hall z hz).1 h⟩
  · have hk' : 1 ≤ k := by omega
    have hcast : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hneg : inner ℝ b a - ↑k < 0 := by linarith [(hb a ha).2]
    simp only [ha, true_and, hk.not_ge, hk', false_and, false_or, mul_neg_iff, hneg,
      hneg.not_gt, false_and, false_or, sub_pos]
    exact ⟨fun h => h x hmx, fun h z hz => (hall z hz).2 h⟩

private lemma adjacent_separatorSets {b x z : V} (hb : b ∈ baseAlcove Φ)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hz : z ∈ arrangementComplement Φ Set.univ)
    (p : WallIndex Φ) (hp : crossingWalls Φ x z = {p}) :
    let SX := separatorSet Φ (alcoveAt Φ x hx)
    let SZ := separatorSet Φ (alcoveAt Φ z hz)
    let j := (p.1.val, p.2)
    (j ∈ SX ∧ SZ = SX \ {j}) ∨ (j ∈ SZ ∧ SX = SZ \ {j}) := by
  classical
  let SX := separatorSet Φ (alcoveAt Φ x hx)
  let SZ := separatorSet Φ (alcoveAt Φ z hz)
  let j := (p.1.val, p.2)
  change (j ∈ SX ∧ SZ = SX \ {j}) ∨ (j ∈ SZ ∧ SX = SZ \ {j})
  have hsign (q : WallIndex Φ) :
      (q.1.val, q.2) ∈ SZ ↔
        ((q.1.val, q.2) ∈ SX ↔ q ≠ p) := by
    rw [separatorSet_iff_crossing Φ hb hz, separatorSet_iff_crossing Φ hb hx]
    have hh : q ∈ crossingWalls Φ x z ↔ q = p := by rw [hp]; rfl
    simp only [crossingWalls, Set.mem_setOf_eq] at hh ⊢
    rcases lt_or_gt_of_ne (wallHeight_ne Φ (mem_baseAlcove_complement Φ hb) q) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (wallHeight_ne Φ hx q) with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne (wallHeight_ne Φ hz q) with h₃ | h₃ <;>
      simp only [mul_neg_iff, h₁, h₁.not_gt, h₂, h₂.not_gt, h₃, h₃.not_gt,
        true_and, false_and, true_or, false_or, or_false, iff_true, iff_false] at hh ⊢ <;>
      tauto
  have hs := hsign p
  simp only [ne_eq, not_true_eq_false, iff_false] at hs
  have hagree (k : V × ℤ) (hk : k ≠ j) : k ∈ SX ↔ k ∈ SZ := by
    by_cases ha : k.1 ∈ positiveRoots Φ
    · let q : WallIndex Φ := (⟨k.1, ha⟩, k.2)
      have hq : q ≠ p := fun he => hk (congrArg (fun q : WallIndex Φ => (q.1.val, q.2)) he)
      change (q.1.val, q.2) ∈ SX ↔ (q.1.val, q.2) ∈ SZ
      exact ⟨fun h => (hsign q).2 ⟨fun _ => hq, fun _ => h⟩,
        fun h => ((hsign q).1 h).2 hq⟩
    · simp [SX, SZ, separatorSet, ha]
  by_cases h : j ∈ SX
  · refine Or.inl ⟨h, Set.ext (fun k => ?_)⟩
    by_cases hk : k = j
    · subst k
      have hn : j ∉ SZ := fun hm => (hs.mp hm) h
      simp [hn]
    · simpa [hk] using (hagree k hk).symm
  · refine Or.inr ⟨hs.mpr h, Set.ext (fun k => ?_)⟩
    by_cases hk : k = j
    · subst k
      simp [h]
    · simpa [hk] using hagree k hk


private lemma alcoveAt_subset_region (R : ShiRegion Φ) {x : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V)) :
    (alcoveAt Φ x hx : Set V) ⊆ R := by
  obtain ⟨r, hr, he⟩ := R.2
  have hm : x ∈ connectedComponentIn (arrangementComplement Φ {0, 1}) r := he ▸ hxR
  rw [← he, connectedComponentIn_eq hm]
  exact connectedComponentIn_mono x (complement_mono Φ (Set.subset_univ _))

private def withinAt (R : ShiRegion Φ) (x : V)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V)) : Within Φ R :=
  ⟨alcoveAt Φ x hx, alcoveAt_subset_region Φ R hx hxR⟩

private lemma generic_gallery_connected (R : ShiRegion Φ) {b : V} (hb : b ∈ baseAlcove Φ)
    {y : V} (hy : y ∈ arrangementComplement Φ Set.univ) (hyR : y ∈ (R : Set V)) (x : V)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hg : GenericEndpoint Φ x y) :
    Relation.EqvGen (descent Φ R) (withinAt Φ R x hx hxR) (withinAt Φ R y hy hyR) := by
  induction x using (measure fun z => (crossingWalls Φ z y).ncard).wf.induction with
  | h x ih =>
    by_cases hs : (crossingWalls Φ x y).Nonempty
    · obtain ⟨p, hp, t, ht, hz, hpz, hzy⟩ := exists_first_crossing Φ hx hy hg hs
      let z := lerpPoint x y t
      have hzR : z ∈ (R : Set V) := lerpPoint_mem Φ R.2 hxR hyR ht
      have hxy : (crossingWalls Φ z y).ncard < (crossingWalls Φ x y).ncard := by
        rw [hzy]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩)
          (crossingWalls_finite Φ x y)
        intro he
        exact (show p ∉ ({p} : Set (WallIndex Φ)) from (he.symm ▸ hp).2) rfl
      have hrec := ih z hxy hz hzR (genericEndpoint_lerp Φ hg ht.2)
      have hstep : Relation.EqvGen (descent Φ R) (withinAt Φ R x hx hxR) (withinAt Φ R z hz hzR) := by
        rcases adjacent_separatorSets Φ hb hx hz p hpz with ⟨hp, he⟩ | ⟨hp, he⟩
        · exact .rel _ _ ⟨_, hp, he⟩
        · exact .symm _ _ (.rel _ _ ⟨_, hp, he⟩)
      exact .trans _ _ _ hstep hrec
    · have he := (crossingWalls_empty_iff Φ hx hy).mp (Set.not_nonempty_iff_eq_empty.mp hs)
      have he' : withinAt Φ R x hx hxR = withinAt Φ R y hy hyR := Subtype.ext he
      rw [he']
      exact .refl _

private lemma gallery_connected (R : ShiRegion Φ) (A B : Within Φ R) :
    Relation.EqvGen (descent Φ R) A B := by
  obtain ⟨b, hb⟩ := baseAlcove_nonempty Φ
  obtain ⟨x, hxA⟩ := region_nonempty Φ A.val.2
  have hreg (a : Alcove Φ) : (a : Set V) ⊆ arrangementComplement Φ Set.univ := by
    obtain ⟨z, hz, he⟩ := a.2
    rw [← he]
    exact connectedComponentIn_subset _ _
  have hx := hreg A.val hxA
  obtain ⟨y, hyB, hgen⟩ := (genericEndpoint_dense Φ hx).inter_open_nonempty _
    (alcove_open Φ B.val) (region_nonempty Φ B.val.2)
  have hy := hreg B.val hyB
  have h := generic_gallery_connected Φ R hb hy (B.2 hyB) x hx (A.2 hxA) hgen
  have hA : withinAt Φ R x hx (A.2 hxA) = A := Subtype.ext (alcove_eq_at Φ A.val hx hxA)
  have hB : withinAt Φ R y hy (B.2 hyB) = B := Subtype.ext (alcove_eq_at Φ B.val hy hyB)
  rwa [hA, hB] at h

private lemma rootReflection_formula (a x : V) :
    rootReflection a x = x - (2 * inner ℝ x a / inner ℝ a a) • a := by
  change (Submodule.span ℝ {a})ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq, ← real_inner_self_eq_norm_sq, real_inner_comm a x,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_smul, ← mul_div_assoc, neg_sub]

private lemma neg_mem_roots {a : V} (ha : a ∈ Φ.roots) : -a ∈ Φ.roots := by
  have h := Φ.reflects a ha a ha
  have hn : inner ℝ a a ≠ 0 := by simpa using Φ.root_ne_zero a ha
  rw [rootReflection_formula] at h
  have he : 2 * inner ℝ a a / inner ℝ a a = 2 := mul_div_cancel_right₀ _ hn
  rw [he, two_smul, sub_add_cancel_left] at h
  exact h

private lemma pos_or_neg_pos {a : V} (ha : a ∈ Φ.roots) :
    a ∈ positiveRoots Φ ∨ -a ∈ positiveRoots Φ := by
  rcases lt_or_gt_of_ne (Φ.regular a ha) with h | h
  · exact Or.inr ⟨neg_mem_roots Φ ha, by simpa only [inner_neg_right, neg_pos] using h⟩
  · exact Or.inl ⟨ha, h⟩

private lemma weyl_inner (w : weylGroup Φ) (x y : V) :
    inner ℝ (w.val x) (w.val y) = inner ℝ x y := by
  have h : ∀ x y, inner ℝ (w.val x) (w.val y) = inner ℝ x y := by
    refine Subgroup.closure_induction
      (p := fun g _ => ∀ a b, inner ℝ (g a) (g b) = inner ℝ a b) ?_ ?_ ?_ ?_ w.property
    · rintro _ ⟨a, _, rfl⟩ x y
      exact (Submodule.span ℝ {a})ᗮ.reflection.inner_map_map x y
    · intro a b
      rfl
    · intro g h _ _ hg hh a b
      change inner ℝ (g (h a)) (g (h b)) = _
      rw [hg, hh]
    · intro g _ hg a b
      simpa using (hg (g.symm a) (g.symm b)).symm
  exact h x y

private lemma weyl_roots (w : weylGroup Φ) {x : V} (hx : x ∈ Φ.roots) :
    w.val x ∈ Φ.roots := by
  have hw : w.val ∈ MulAction.stabilizer (V ≃ₗ[ℝ] V) (Φ.roots : Set V) := by
    refine (Subgroup.closure_le (K := MulAction.stabilizer (V ≃ₗ[ℝ] V)
      (Φ.roots : Set V))).mpr ?_ w.property
    rintro _ ⟨a, ha, rfl⟩
    apply MulAction.mem_stabilizer_iff.mpr
    change rootReflection a '' (Φ.roots : Set V) = (Φ.roots : Set V)
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      exact Φ.reflects a ha b hb
    · intro b hb
      exact ⟨rootReflection a b, Φ.reflects a ha b hb, Submodule.reflection_involutive _ b⟩
  have himg : w.val '' (Φ.roots : Set V) = (Φ.roots : Set V) :=
    MulAction.mem_stabilizer_iff.mp hw
  change w.val x ∈ (Φ.roots : Set V)
  rw [← himg]
  exact ⟨x, hx, rfl⟩

private noncomputable def coroot (a : V) : V :=
  (2 / inner ℝ a a) • a

private noncomputable def corootLattice : Submodule ℤ V :=
  Submodule.span ℤ (coroot '' (Φ.roots : Set V))

private lemma weyl_coroot (w : weylGroup Φ) (a : V) :
    w.val (coroot a) = coroot (w.val a) := by
  rw [coroot, coroot, weyl_inner Φ, map_smul]

private lemma weyl_corootLattice (w : weylGroup Φ) {t : V} (ht : t ∈ corootLattice Φ) :
    w.val t ∈ corootLattice Φ := by
  refine Submodule.span_induction (p := fun t _ => w.val t ∈ corootLattice Φ) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, ha, rfl⟩
    rw [weyl_coroot Φ w]
    exact Submodule.subset_span ⟨w.val a, weyl_roots Φ w ha, rfl⟩
  · simpa using (corootLattice Φ).zero_mem
  · intro x y _ _ hx hy
    simpa using (corootLattice Φ).add_mem hx hy
  · intro n x _ hx
    rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, Int.cast_smul_eq_zsmul]
    exact (corootLattice Φ).smul_mem n hx

private lemma coroot_integral {a b : V} (ha : a ∈ Φ.roots) (hb : b ∈ Φ.roots) :
    ∃ n : ℤ, inner ℝ (coroot a) b = (n : ℝ) := by
  obtain ⟨n, hn⟩ := Φ.crystallographic a ha b hb
  have hne : inner ℝ a a ≠ 0 := by simpa using Φ.root_ne_zero a ha
  refine ⟨n, ?_⟩
  rw [coroot, real_inner_smul_left, real_inner_comm b a, div_mul_eq_mul_div, hn,
    mul_div_cancel_right₀ _ hne]

private lemma corootLattice_integral {t a : V} (ht : t ∈ corootLattice Φ)
    (ha : a ∈ Φ.roots) : ∃ n : ℤ, inner ℝ t a = (n : ℝ) := by
  refine Submodule.span_induction (p := fun t _ => ∃ n : ℤ, inner ℝ t a = (n : ℝ))
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨b, hb, rfl⟩
    exact coroot_integral Φ hb ha
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by simp [inner_add_left, hn, hm]⟩
  · rintro n x _ ⟨m, hm⟩
    exact ⟨n * m, by simp [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hm]⟩

private abbrev AffineWeyl := weylGroup Φ × corootLattice Φ

private def affineApply (g : AffineWeyl Φ) (x : V) : V :=
  g.1.val x + g.2.val

private def affineUnapply (g : AffineWeyl Φ) (x : V) : V :=
  g.1.val.symm (x - g.2.val)

private lemma affine_apply_unapply (g : AffineWeyl Φ) (x : V) :
    affineApply Φ g (affineUnapply Φ g x) = x := by
  simp [affineApply, affineUnapply]

private lemma affine_unapply_apply (g : AffineWeyl Φ) (x : V) :
    affineUnapply Φ g (affineApply Φ g x) = x := by
  simp [affineApply, affineUnapply]

private def affineLeft (w : weylGroup Φ) (g : AffineWeyl Φ) : AffineWeyl Φ :=
  (w * g.1, ⟨w.val g.2, weyl_corootLattice Φ w g.2.property⟩)

private lemma affineApply_left (w : weylGroup Φ) (g : AffineWeyl Φ) (x : V) :
    affineApply Φ (affineLeft Φ w g) x = w.val (affineApply Φ g x) :=
  (map_add w.val _ _).symm

private lemma fullComplement_neg {x : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) {a : V} (ha : a ∈ Φ.roots) (k : ℤ) :
    inner ℝ x a ≠ (k : ℝ) := by
  rcases pos_or_neg_pos Φ ha with ha' | ha'
  · exact hx _ ha' _ trivial
  · have h := hx _ ha' (-k) trivial
    simpa using h

private lemma affineApply_complement (g : AffineWeyl Φ) {x : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) :
    affineApply Φ g x ∈ arrangementComplement Φ Set.univ := by
  intro a ha k _
  obtain ⟨l, hl⟩ := corootLattice_integral Φ g.2.property ha.1
  have hw := weyl_roots Φ g.1⁻¹ ha.1
  have he : inner ℝ (g.1.val x) a = inner ℝ x (g.1.val.symm a) := by
    simpa using weyl_inner Φ g.1 x (g.1.val.symm a)
  have hn := fullComplement_neg Φ hx hw (k - l)
  intro h
  rw [affineApply, inner_add_left, hl, he] at h
  apply hn
  change inner ℝ x (g.1.val.symm a) = ((k - l : ℤ) : ℝ)
  push_cast
  linarith


private def affineMul (g h : AffineWeyl Φ) : AffineWeyl Φ :=
  (g.1 * h.1, ⟨g.1.val h.2 + g.2, (corootLattice Φ).add_mem
    (weyl_corootLattice Φ g.1 h.2.property) g.2.property⟩)

private def affineInv (g : AffineWeyl Φ) : AffineWeyl Φ :=
  (g.1⁻¹, ⟨-g.1.val.symm g.2, (corootLattice Φ).neg_mem
    (weyl_corootLattice Φ g.1⁻¹ g.2.property)⟩)

private lemma affineApply_mul (g h : AffineWeyl Φ) (x : V) :
    affineApply Φ (affineMul Φ g h) x = affineApply Φ g (affineApply Φ h x) := by
  change g.1.val (h.1.val x) + (g.1.val h.2 + g.2) = g.1.val (h.1.val x + h.2) + g.2
  rw [map_add, add_assoc]

private lemma affineApply_inv (g : AffineWeyl Φ) (x : V) :
    affineApply Φ (affineInv Φ g) x = affineUnapply Φ g x := by
  change g.1.val.symm x + -g.1.val.symm g.2 = g.1.val.symm (x - g.2)
  rw [map_sub, sub_eq_add_neg]

private lemma affine_ext {g h : AffineWeyl Φ} (he : ∀ x, affineApply Φ g x = affineApply Φ h x) :
    g = h := by
  have ht : (g.2.val : V) = h.2.val := by simpa [affineApply] using he 0
  apply Prod.ext
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact add_right_cancel (show g.1.val x + g.2.val = h.1.val x + g.2.val by
      simpa only [affineApply, ht] using he x)
  · exact Subtype.ext ht

private lemma affineUnapply_shift (g shift : AffineWeyl Φ) (x : V) :
    affineUnapply Φ (affineMul Φ g (affineInv Φ shift)) x =
      affineApply Φ shift (affineUnapply Φ g x) := by
  apply (show Function.Injective (affineApply Φ (affineMul Φ g (affineInv Φ shift))) from
    Function.LeftInverse.injective (affine_unapply_apply Φ _))
  rw [affine_apply_unapply, affineApply_mul, affineApply_inv, affine_unapply_apply, affine_apply_unapply]

private lemma affineRightShift_bijective (shift : AffineWeyl Φ) :
    Function.Bijective (fun g => affineMul Φ g (affineInv Φ shift)) := by
  refine ⟨?_, ?_⟩
  · intro g h he
    apply affine_ext Φ
    intro x
    have he' := congrArg (fun v => affineApply Φ v (affineApply Φ shift x)) he
    simpa only [affineApply_mul, affineApply_inv, affine_unapply_apply] using he'
  · intro g
    refine ⟨affineMul Φ g shift, ?_⟩
    apply affine_ext Φ
    intro x
    rw [affineApply_mul, affineApply_mul, affineApply_inv, affine_apply_unapply]

private noncomputable def modulo {L : Type*} [AddCommGroup L] (p : ℤ) : Submodule ℤ L :=
  LinearMap.range (p • LinearMap.id)

private noncomputable abbrev CorootTorus (Φ : RootSystem V) (p : ℤ) :=
  corootLattice Φ ⧸ modulo (L := ↥(corootLattice Φ)) p

private def scaled (p : ℤ) (C : Set V) : Set V :=
  (fun y => (p : ℝ) • y) '' C

private def affineTile (C : Set V) (g : AffineWeyl Φ) : Set V :=
  affineApply Φ g '' C

private def ScaledRepresentatives (C : Set V) (x : V) (p : ℤ) :=
  {g : AffineWeyl Φ // affineUnapply Φ g x ∈ scaled p C}

private lemma rescale_regular {x : V} (hx : x ∈ arrangementComplement Φ Set.univ)
    (q : corootLattice Φ) {p : ℤ} (hp : p ≠ 0) :
    (p : ℝ)⁻¹ • (x - q.val) ∈ arrangementComplement Φ Set.univ := by
  intro a ha k _ he
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  obtain ⟨c, hc⟩ := corootLattice_integral Φ q.property ha.1
  rw [real_inner_smul_left, inner_sub_left, hc, ← div_eq_inv_mul, div_eq_iff hp'] at he
  apply hx a ha (k * p + c) trivial
  push_cast
  linarith

private lemma scaled_tile_iff {p : ℤ} (hp : p ≠ 0) (C : Set V) (x : V)
    (q : corootLattice Φ) (g : AffineWeyl Φ) :
    affineUnapply Φ (g.1, q + p • g.2) x ∈ scaled p C ↔
      (p : ℝ)⁻¹ • (x - q.val) ∈ affineTile Φ C g := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have he (y : V) :
      affineApply Φ (g.1, q + p • g.2) ((p : ℝ) • y) =
        (p : ℝ) • affineApply Φ g y + q.val := by
    change g.1.val ((p : ℝ) • y) + (q.val + p • g.2.val) =
      (p : ℝ) • (g.1.val y + g.2.val) + q.val
    rw [← Int.cast_smul_eq_zsmul ℝ p g.2.val, map_smul, smul_add]
    abel
  constructor
  · rintro ⟨y, hy, hyx⟩
    change (p : ℝ) • y = _ at hyx
    have h := calc
      (p : ℝ) • affineApply Φ g y + q.val =
          affineApply Φ (g.1, q + p • g.2) ((p : ℝ) • y) := (he y).symm
      _ = x := by rw [hyx, affine_apply_unapply]
    refine ⟨y, hy, ?_⟩
    rw [← h, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hp', one_smul]
  · rintro ⟨y, hy, hyx⟩
    refine ⟨y, hy, ?_⟩
    have h := calc
      affineApply Φ (g.1, q + p • g.2) ((p : ℝ) • y) =
          (p : ℝ) • affineApply Φ g y + q.val := he y
      _ = x := by rw [hyx, smul_smul, mul_inv_cancel₀ hp', one_smul, sub_add_cancel]
    rw [← h, affine_unapply_apply]

private lemma zsmul_coroot_injective {p : ℤ} (hp : p ≠ 0) :
    Function.Injective (fun q : corootLattice Φ => p • q) := by
  intro a b h
  have h' : p • a.val = p • b.val := congrArg Subtype.val h
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h'
  exact Subtype.ext ((smul_right_injective V (Int.cast_ne_zero.mpr hp : (p : ℝ) ≠ 0)) h')

private lemma scaledRepresentatives_bijective (C : Set V) (x : V)
    (hx : x ∈ arrangementComplement Φ Set.univ) {p : ℤ} (hp : p ≠ 0)
    (fundamental : ∀ y ∈ arrangementComplement Φ Set.univ,
      ∃! g : AffineWeyl Φ, y ∈ affineTile Φ C g) :
    Function.Bijective (fun g : ScaledRepresentatives Φ C x p =>
      (Submodule.Quotient.mk g.val.2 : CorootTorus Φ p)) := by
  constructor
  · intro g h he
    obtain ⟨d, hd⟩ := (Submodule.Quotient.eq (modulo p)).mp he
    change p • d = g.val.2 - h.val.2 at hd
    have ht : h.val.2 + p • d = g.val.2 := by rw [hd, add_sub_cancel]
    obtain ⟨base, _, huniq⟩ := fundamental _ (rescale_regular Φ hx h.val.2 hp)
    have hg' : (p : ℝ)⁻¹ • (x - h.val.2.val) ∈ affineTile Φ C (g.val.1, d) := by
      apply (scaled_tile_iff Φ hp C x h.val.2 (g.val.1, d)).1
      simpa only [ht] using g.2
    have hh' : (p : ℝ)⁻¹ • (x - h.val.2.val) ∈ affineTile Φ C (h.val.1, 0) := by
      apply (scaled_tile_iff Φ hp C x h.val.2 (h.val.1, 0)).1
      simpa only [smul_zero, add_zero] using h.2
    have hpair : (g.val.1, d) = (h.val.1, (0 : corootLattice Φ)) :=
      (huniq _ hg').trans (huniq _ hh').symm
    have hd0 : d = 0 := congrArg Prod.snd hpair
    apply Subtype.ext
    have hw := (Prod.mk.inj hpair).1
    exact Prod.ext hw (by simpa [hd0] using ht.symm)
  · intro q
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (modulo p) q
    obtain ⟨g, hg, _⟩ := fundamental _ (rescale_regular Φ hx q hp)
    refine ⟨⟨(g.1, q + p • g.2), (scaled_tile_iff Φ hp C x q g).2 hg⟩, ?_⟩
    apply (Submodule.Quotient.eq (modulo p)).mpr
    exact ⟨g.2, by change p • g.2 = (q + p • g.2) - q; abel⟩

private noncomputable def corootLatticeMap (w : weylGroup Φ) : corootLattice Φ →ₗ[ℤ] corootLattice Φ :=
  (w.val.toLinearMap.restrictScalars ℤ).restrict (fun _ hx => weyl_corootLattice Φ w hx)

private noncomputable def corootTranslate (p : ℤ) (w : weylGroup Φ) :
    CorootTorus Φ p →ₗ[ℤ] CorootTorus Φ p :=
  (modulo p).mapQ (modulo p) (corootLatticeMap Φ w) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨corootLatticeMap Φ w q, by simp⟩)

private lemma affineMul_left (w : weylGroup Φ) (g h : AffineWeyl Φ) :
    affineMul Φ (affineLeft Φ w g) h = affineLeft Φ w (affineMul Φ g h) := by
  apply affine_ext Φ
  intro x
  rw [affineApply_mul, affineApply_left, affineApply_left, affineApply_mul]

private lemma affineTile_left (C : Set V) (w : weylGroup Φ) (g : AffineWeyl Φ) :
    affineTile Φ C (affineLeft Φ w g) = w.val '' affineTile Φ C g := by
  rw [affineTile, affineTile, Set.image_image]
  simp only [Function.comp_apply, affineApply_left]

private noncomputable def andersonMark {p : ℤ} (shift : AffineWeyl Φ) (g : AffineWeyl Φ) :
    CorootTorus Φ p :=
  Submodule.Quotient.mk (affineMul Φ g (affineInv Φ shift)).2

private lemma andersonMark_left {p : ℤ} (shift : AffineWeyl Φ) (w : weylGroup Φ)
    (g : AffineWeyl Φ) :
    andersonMark Φ (p := p) shift (affineLeft Φ w g) =
      corootTranslate Φ p w (andersonMark Φ shift g) := by
  unfold andersonMark
  rw [affineMul_left]
  rfl


private def shiWall (a : V) (k : ℤ) : Prop :=
  k = 0 ∨ (a ∈ positiveRoots Φ ∧ k = 1) ∨ (-a ∈ positiveRoots Φ ∧ k = -1)

private def nonShiFloor (x : V) (a : V) (k : ℤ) : Prop :=
  inner ℝ x a < (k : ℝ) ∧ ¬shiWall Φ a k

private lemma nonShiFloor_not_iff {x : V} (hx : x ∈ baseAlcove Φ)
    {a : V} (ha : a ∈ Φ.roots) (k : ℤ) :
    ¬ nonShiFloor Φ x a k ↔ (k : ℝ) - 1 < inner ℝ x a := by
  change ¬ (inner ℝ x a < (k : ℝ) ∧ ¬shiWall Φ a k) ↔ _
  rcases pos_or_neg_pos Φ ha with hp | hn
  · have hn : -a ∉ positiveRoots Φ := by
      intro h
      have hh := h.2
      rw [inner_neg_right] at hh
      linarith [hp.2]
    have h := hx a hp
    simp only [shiWall, hp, hn, true_and, false_and, or_false]
    by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      exact iff_of_true (fun hh => by linarith [h.1, hh.1]) (by linarith [h.1])
    · by_cases h1 : k = 1
      · subst k
        simp [h.1]
      · have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hn0 : k ≠ 0 := by omega
        simp only [hn0, h1, or_self, not_false_eq_true, and_true]
        exact iff_of_false (by push_neg; linarith [h.2]) (by linarith [h.2])
  · have hp : a ∉ positiveRoots Φ := by
      intro h
      have hh := hn.2
      rw [inner_neg_right] at hh
      linarith [h.2]
    have h := hx (-a) hn
    rw [inner_neg_right] at h
    simp only [shiWall, hp, hn, false_and, true_and, false_or]
    by_cases hk : k ≤ -1
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      exact iff_of_true (fun hh => by linarith [h.2, hh.1]) (by linarith [h.2])
    · by_cases h0 : k = 0
      · subst k
        simp only [Int.cast_zero, zero_sub, true_or, not_true_eq_false, and_false, not_false_eq_true,
          true_iff]
        linarith [h.2]
      · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have h1 : k ≠ -1 := by omega
        simp only [h0, h1, or_self, not_false_eq_true, and_true]
        exact iff_of_false (by push_neg; linarith [h.1]) (by linarith [h.1])

private noncomputable def wallImage (g : AffineWeyl Φ) (wall : V × ℤ) : V × ℤ :=
  (g.1.val wall.1, wall.2 + ⌊inner ℝ g.2.val (g.1.val wall.1)⌋)

private lemma wallImage_level (g : AffineWeyl Φ) {wall : V × ℤ} (h : wall.1 ∈ Φ.roots) :
    ((wallImage Φ g wall).2 : ℝ) = (wall.2 : ℝ) + inner ℝ g.2.val (g.1.val wall.1) := by
  have ha := weyl_roots Φ g.1 h
  obtain ⟨k, hk⟩ := corootLattice_integral Φ g.2.property ha
  simp [wallImage, hk]

private lemma affineUnapply_inner (g : AffineWeyl Φ) (x a : V) :
    inner ℝ (affineUnapply Φ g x) a =
      inner ℝ x (g.1.val a) - inner ℝ g.2.val (g.1.val a) := by
  have h := weyl_inner Φ g.1 (g.1.val.symm (x - g.2.val)) a
  rw [LinearEquiv.apply_symm_apply, inner_sub_left] at h
  exact h.symm

private def sommers (walls : Set (V × ℤ)) : Set V :=
  {x | ∀ wall ∈ walls, (wall.2 : ℝ) - 1 < inner ℝ x wall.1}

private lemma no_nonShi_floors_iff (walls : Set (V × ℤ))
    (hroot : ∀ wall ∈ walls, wall.1 ∈ Φ.roots)
    {x : V} (hx : x ∈ baseAlcove Φ) (g : AffineWeyl Φ) :
    (∀ wall ∈ walls, ¬ nonShiFloor Φ x (wallImage Φ g wall).1 (wallImage Φ g wall).2) ↔
      affineUnapply Φ g x ∈ sommers walls := by
  change (∀ wall ∈ walls, _) ↔ ∀ wall ∈ walls, _
  refine forall_congr' (fun wall => forall_congr' (fun hwall => ?_))
  have ha : (wallImage Φ g wall).1 ∈ Φ.roots := weyl_roots Φ g.1 (hroot _ hwall)
  rw [nonShiFloor_not_iff Φ hx ha, wallImage_level Φ g (hroot _ hwall), affineUnapply_inner Φ]
  change (wall.2 : ℝ) + inner ℝ g.2.val (g.1.val wall.1) - 1 < inner ℝ x (g.1.val wall.1) ↔ _
  constructor <;> intro h <;> linarith

private lemma nonShiFloor_level_pos {x : V} (hx : x ∈ baseAlcove Φ)
    {a : V} (ha : a ∈ Φ.roots) {k : ℤ} (hf : nonShiFloor Φ x a k) : 1 ≤ k := by
  have hne : k ≠ 0 := fun hh => hf.2 (Or.inl hh)
  rcases pos_or_neg_pos Φ ha with hp | hn
  · have hp' := (hx a hp).1
    have hk : (0 : ℝ) < k := hp'.trans hf.1
    exact_mod_cast hk
  · have hn' := (hx (-a) hn).2
    rw [inner_neg_right] at hn'
    have hk : (-1 : ℝ) < k := by linarith [hf.1]
    have hk' : (-1 : ℤ) < k := by exact_mod_cast hk
    omega

private lemma intermediate_not_shi (x : V) (hx : x ∈ baseAlcove Φ)
    {a b : V} (ha : a ∈ Φ.roots) (hb : b ∈ Φ.roots) {k l : ℤ}
    (hka : nonShiFloor Φ x a k) (hlb : nonShiFloor Φ x b l)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    nonShiFloor Φ x (m • a + n • b) ((m : ℤ) * k + (n : ℤ) * l) := by
  have hk := nonShiFloor_level_pos Φ hx ha hka
  have hl := nonShiFloor_level_pos Φ hx hb hlb
  have hm' : (1 : ℤ) ≤ m := by omega
  have hn' : (1 : ℤ) ≤ n := by omega
  have hk' : (2 : ℤ) ≤ (m : ℤ) * k + (n : ℤ) * l := by
    nlinarith
  refine ⟨?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, inner_add_right,
      ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
    exact add_lt_add (mul_lt_mul_of_pos_left hka.1 (by exact_mod_cast Nat.pos_of_ne_zero hm))
      (mul_lt_mul_of_pos_left hlb.1 (by exact_mod_cast Nat.pos_of_ne_zero hn))
  · intro h
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega


private lemma affineTile_mem_iff {C : Set V} {g : AffineWeyl Φ} {x : V} :
    x ∈ affineTile Φ C g ↔ affineUnapply Φ g x ∈ C := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [affine_unapply_apply] using hy
  · intro hx
    exact ⟨affineUnapply Φ g x, hx, affine_apply_unapply Φ g x⟩

private def affineHomeomorph (g : AffineWeyl Φ) : V ≃ₜ V where
  toFun := affineApply Φ g
  invFun := affineUnapply Φ g
  left_inv := affine_unapply_apply Φ g
  right_inv := affine_apply_unapply Φ g
  continuous_toFun := g.1.val.continuous_of_finiteDimensional.add continuous_const
  continuous_invFun := g.1.val.symm.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)

private lemma affineHomeomorph_image_complement (g : AffineWeyl Φ) :
    affineHomeomorph Φ g '' arrangementComplement Φ Set.univ =
      arrangementComplement Φ Set.univ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact affineApply_complement Φ g hy
  · intro x hx
    have h := affineApply_complement Φ (affineInv Φ g) hx
    rw [affineApply_inv] at h
    exact (affineTile_mem_iff Φ).mpr h

private lemma affineTile_alcove (g : AffineWeyl Φ) :
    affineTile Φ (baseAlcove Φ) g ∈ regions Φ Set.univ := by
  obtain ⟨x, hx, he⟩ := baseAlcove_isAlcove Φ
  let f := affineHomeomorph Φ g
  refine ⟨f x, affineApply_complement Φ g hx, ?_⟩
  change connectedComponentIn (arrangementComplement Φ Set.univ) (f x) =
    f '' baseAlcove Φ
  rw [← he]
  have he' := f.image_connectedComponentIn hx
  rw [show f '' arrangementComplement Φ Set.univ = _ from
    affineHomeomorph_image_complement Φ g] at he'
  exact he'.symm

private def tileAlcove (g : AffineWeyl Φ) : Alcove Φ :=
  ⟨affineTile Φ (baseAlcove Φ) g, affineTile_alcove Φ g⟩

private lemma alcove_shiRegion (A : Alcove Φ) :
    ∃! R : ShiRegion Φ, (A : Set V) ⊆ R := by
  obtain ⟨x, hx, he⟩ := A.2
  have hx' := complement_mono Φ (Set.subset_univ ({0, 1} : Set ℤ)) hx
  let R : ShiRegion Φ := ⟨_, x, hx', rfl⟩
  have hR : (A : Set V) ⊆ R := by
    rw [← he]
    exact connectedComponentIn_mono x (complement_mono Φ (Set.subset_univ _))
  refine ⟨R, hR, ?_⟩
  intro R' hR'
  obtain ⟨y, hy⟩ := region_nonempty Φ A.2
  exact Subtype.ext (region_unique_of_inter Φ R'.2 R.2 ⟨y, hR' hy, hR hy⟩)

private lemma tileAlcove_bijective
    (fundamental : ∀ y ∈ arrangementComplement Φ Set.univ,
      ∃! g : AffineWeyl Φ, y ∈ affineTile Φ (baseAlcove Φ) g) :
    Function.Bijective (tileAlcove Φ) := by
  constructor
  · intro g h he
    obtain ⟨x, hx⟩ := region_nonempty Φ (tileAlcove Φ g).2
    have hx' : x ∈ affineTile Φ (baseAlcove Φ) h := by
      change x ∈ (tileAlcove Φ h : Set V)
      exact he ▸ hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨k, _, hu⟩ := fundamental _ (affineApply_complement Φ g
      (mem_baseAlcove_complement Φ hy))
    exact (hu g ⟨y, hy, rfl⟩).trans (hu h hx').symm
  · intro A
    obtain ⟨x, hx, he⟩ := A.2
    obtain ⟨g, hg, _⟩ := fundamental x hx
    exact ⟨g, Subtype.ext (region_unique_of_inter Φ (tileAlcove Φ g).2 A.2
      ⟨x, hg, he ▸ mem_connectedComponentIn hx⟩)⟩

private def StableElements (x : V) (walls : Set (V × ℤ)) :=
  {g : AffineWeyl Φ // affineUnapply Φ g x ∈ sommers walls}

private lemma stableElements_to_scaled_bijective (x : V) (walls : Set (V × ℤ))
    (shift : AffineWeyl Φ) (p : ℤ)
    (he : ∀ y, y ∈ sommers walls ↔ affineApply Φ shift y ∈ scaled p (baseAlcove Φ)) :
    Function.Bijective (fun g : StableElements Φ x walls =>
      (⟨affineMul Φ g.val (affineInv Φ shift), by
        rw [affineUnapply_shift]
        exact (he _).mp g.2⟩ : ScaledRepresentatives Φ (baseAlcove Φ) x p)) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    exact (affineRightShift_bijective Φ shift).1 (congrArg Subtype.val hab)
  · intro g
    obtain ⟨a, ha⟩ := (affineRightShift_bijective Φ shift).2 g.val
    have h := g.2
    rw [← ha, affineUnapply_shift] at h
    exact ⟨⟨a, (he _).mpr h⟩, Subtype.ext ha⟩

private lemma andersonMark_bijective {x : V} (hx : x ∈ baseAlcove Φ)
    (walls : Set (V × ℤ)) (shift : AffineWeyl Φ) {p : ℤ} (hp : p ≠ 0)
    (fundamental : ∀ y ∈ arrangementComplement Φ Set.univ,
      ∃! g : AffineWeyl Φ, y ∈ affineTile Φ (baseAlcove Φ) g)
    (he : ∀ y, y ∈ sommers walls ↔ affineApply Φ shift y ∈ scaled p (baseAlcove Φ)) :
    Function.Bijective (fun g : StableElements Φ x walls =>
      andersonMark Φ (p := p) shift g.val) :=
  (scaledRepresentatives_bijective Φ (baseAlcove Φ) x
    (mem_baseAlcove_complement Φ hx) hp fundamental).comp
      (stableElements_to_scaled_bijective Φ x walls shift p he)

private lemma modulo_bijective_of_bezout {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (hf : Function.Injective f) (p d a b : ℤ)
    (hab : a * d + b * p = 1) (hspan : ∀ q : N, d • q ∈ LinearMap.range f) :
    Function.Bijective ((modulo p).mapQ (modulo p) f (by
      rintro _ ⟨v, rfl⟩
      exact ⟨f v, by simp⟩)) := by
  have he (q : N) : q = a • (d • q) + b • (p • q) := by
    rw [smul_smul, smul_smul, ← add_smul, hab, one_smul]
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨q, hq⟩ := (Submodule.Quotient.eq (modulo p)).mp h
    change p • q = f x - f y at hq
    obtain ⟨t, ht⟩ := hspan q
    have hqt : f (a • t + b • (x - y)) = q := by
      simp only [map_add, map_smul, map_sub, ht, ← hq]
      exact (he q).symm
    apply (Submodule.Quotient.eq (modulo p)).mpr
    refine ⟨a • t + b • (x - y), hf ?_⟩
    change f (p • (a • t + b • (x - y))) = f (x - y)
    rw [map_smul, hqt, hq, map_sub]
  · intro q
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨t, ht⟩ := hspan q
    refine ⟨Submodule.Quotient.mk (a • t), (Submodule.Quotient.eq (modulo p)).mpr ?_⟩
    refine ⟨-(b • q), ?_⟩
    change p • -(b • q) = f (a • t) - q
    rw [map_smul, ht, smul_neg, smul_comm p b, eq_sub_iff_add_eq]
    calc
      -(b • (p • q)) + q = -(b • (p • q)) + (a • (d • q) + b • (p • q)) :=
        congrArg (fun r : N => -(b • (p • q)) + r) (he q)
      _ = a • (d • q) := by abel

private noncomputable def shiModulus : ℤ :=
  ((coxeterNumber Φ + 1 : ℕ) : ℤ)

private lemma shiModulus_ne_zero : shiModulus Φ ≠ 0 := by
  unfold shiModulus
  exact_mod_cast Nat.succ_ne_zero (coxeterNumber Φ)

private noncomputable def corootToRoot (s : ℝ)
    (hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ) :
    corootLattice Φ →ₗ[ℤ] rootLattice Φ :=
  ((s • (LinearMap.id : V →ₗ[ℝ] V)).restrictScalars ℤ).restrict hs

private lemma corootToRoot_injective {s : ℝ} (hs0 : s ≠ 0)
    (hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ) :
    Function.Injective (corootToRoot Φ s hs) := by
  intro x y h
  exact Subtype.ext ((smul_right_injective V hs0)
    (show s • x.val = s • y.val from congrArg Subtype.val h))

private noncomputable def corootTorusToRoot {s : ℝ}
    (hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ) :
    CorootTorus Φ (shiModulus Φ) →ₗ[ℤ] RootTorus Φ :=
  (modulo (shiModulus Φ)).mapQ (modulusLattice Φ) (corootToRoot Φ s hs) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨corootToRoot Φ s hs q, by simp [shiModulus]⟩)

private lemma corootTorusToRoot_equivariant {s : ℝ}
    (hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ)
    (w : weylGroup Φ) (q : CorootTorus Φ (shiModulus Φ)) :
    corootTorusToRoot Φ hs (corootTranslate Φ (shiModulus Φ) w q) =
      torusTranslate Φ w (corootTorusToRoot Φ hs q) := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact (map_smul w.val s q.val).symm


private lemma exists_local_wallSigns (x : V) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ p : WallIndex Φ,
      (wallHeight Φ p x < 0 → wallHeight Φ p y < 0) ∧
      (0 < wallHeight Φ p x → 0 < wallHeight Φ p y) := by
  let s (a : V) : Set V := {y | (⌈inner ℝ x a⌉ : ℝ) - 1 < inner ℝ y a ∧
    inner ℝ y a < (⌊inner ℝ x a⌋ : ℝ) + 1}
  refine ⟨⋂ a ∈ positiveRoots Φ, s a, ?_, ?_, ?_⟩
  · apply (Φ.roots.finite_toSet.subset (fun _ h => h.1)).isOpen_biInter
    intro a _
    have hf : Continuous (fun y : V => inner ℝ y a) := continuous_id.inner continuous_const
    exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  · simp only [Set.mem_iInter]
    intro a ha
    exact ⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _), Int.lt_floor_add_one _⟩
  · intro y hy p
    simp only [Set.mem_iInter] at hy
    obtain ⟨ha, hb⟩ := hy p.1.val p.1.property
    simp only [wallHeight, sub_neg, sub_pos]
    constructor
    · intro h
      have hk : ⌊inner ℝ x p.1.val⌋ < p.2 := Int.floor_lt.mpr h
      have hk' : (⌊inner ℝ x p.1.val⌋ : ℝ) + 1 ≤ p.2 := by
        exact_mod_cast (show ⌊inner ℝ x p.1.val⌋ + 1 ≤ p.2 by omega)
      exact hb.trans_le hk'
    · intro h
      have hk : p.2 < ⌈inner ℝ x p.1.val⌉ := Int.lt_ceil.mpr h
      have hk' : (p.2 : ℝ) ≤ (⌈inner ℝ x p.1.val⌉ : ℝ) - 1 := by
        exact_mod_cast (show p.2 ≤ ⌈inner ℝ x p.1.val⌉ - 1 by omega)
      exact hk'.trans_lt ha

private lemma generic_hit_soleWall {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hy : y ∈ arrangementComplement Φ Set.univ)
    (hg : GenericEndpoint Φ x y) {p : WallIndex Φ} (hp : p ∈ crossingWalls Φ x y) :
    ∀ q : WallIndex Φ,
      wallHeight Φ q (lerpPoint x y (crossingTime Φ p x y)) = 0 ↔ q = p := by
  intro q
  constructor
  · intro hq
    have hq' : q ∈ crossingWalls Φ x y := by
      by_contra h
      have hh := (lerp_same_sides (crossingTime_spec Φ hp).1 (wallHeight_ne Φ hx q)
        (wallHeight_ne Φ hy q) h).1
      rw [← wallHeight_lerp, hq, mul_zero] at hh
      exact lt_irrefl _ hh
    have hh := (crossingTime_spec Φ hq').2 (crossingTime Φ p x y)
    rw [hq] at hh
    have he : crossingTime Φ q x y = crossingTime Φ p x y := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp hh.symm).resolve_right
      change wallHeight Φ q x * wallHeight Φ q y < 0 at hq'
      rcases mul_neg_iff.mp hq' with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> linarith
    exact crossingTime_injective Φ hg hq' hp he
  · intro h
    subst q
    rw [(crossingTime_spec Φ hp).2, sub_self, zero_mul]


private noncomputable def wallReflectionWeyl (a : V) (ha : a ∈ Φ.roots) : weylGroup Φ :=
  ⟨rootReflection a, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩

private noncomputable def wallReflection (p : WallIndex Φ) : AffineWeyl Φ :=
  (wallReflectionWeyl Φ p.1.val p.1.2.1,
    ⟨p.2 • coroot p.1.val, (corootLattice Φ).smul_mem p.2
      (Submodule.subset_span ⟨p.1.val, p.1.2.1, rfl⟩)⟩)

private lemma wallReflection_formula (p : WallIndex Φ) (x : V) :
    affineApply Φ (wallReflection Φ p) x = x - wallHeight Φ p x • coroot p.1.val := by
  change rootReflection p.1.val x + p.2 • coroot p.1.val = _
  have hn : inner ℝ p.1.val p.1.val ≠ 0 := by
    simpa using Φ.root_ne_zero p.1.val p.1.2.1
  rw [rootReflection_formula, ← Int.cast_smul_eq_zsmul ℝ p.2, wallHeight, sub_smul]
  have he : (2 * inner ℝ x p.1.val / inner ℝ p.1.val p.1.val) • p.1.val =
      inner ℝ x p.1.val • coroot p.1.val := by rw [coroot, smul_smul]; ring_nf
  rw [he]
  abel

private lemma wallReflection_fixes (p : WallIndex Φ) {x : V} (hx : wallHeight Φ p x = 0) :
    affineApply Φ (wallReflection Φ p) x = x := by
  rw [wallReflection_formula, hx, zero_smul, sub_zero]

private lemma wallHeight_reflected (p : WallIndex Φ) (x : V) :
    wallHeight Φ p (affineApply Φ (wallReflection Φ p) x) = -wallHeight Φ p x := by
  have hn : inner ℝ p.1.val p.1.val ≠ 0 := by
    simpa using Φ.root_ne_zero p.1.val p.1.2.1
  have hc : inner ℝ (coroot p.1.val) p.1.val = 2 := by
    rw [coroot, real_inner_smul_left, div_mul_cancel₀ _ hn]
  rw [wallReflection_formula]
  change inner ℝ (x - wallHeight Φ p x • coroot p.1.val) p.1.val - (p.2 : ℝ) =
    -wallHeight Φ p x
  rw [inner_sub_left, real_inner_smul_left, hc]
  unfold wallHeight
  ring

private lemma wallReflection_sq (p : WallIndex Φ) (x : V) :
    affineApply Φ (wallReflection Φ p) (affineApply Φ (wallReflection Φ p) x) = x := by
  nth_rw 1 [wallReflection_formula]
  rw [wallHeight_reflected, wallReflection_formula, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma affineAlcove_image (g : AffineWeyl Φ) (A : Alcove Φ) :
    affineApply Φ g '' (A : Set V) ∈ regions Φ Set.univ := by
  obtain ⟨x, hx, he⟩ := A.2
  let f := affineHomeomorph Φ g
  refine ⟨f x, affineApply_complement Φ g hx, ?_⟩
  change connectedComponentIn (arrangementComplement Φ Set.univ) (f x) = f '' A.val
  rw [← he]
  have he' := f.image_connectedComponentIn hx
  rw [show f '' arrangementComplement Φ Set.univ = _ from
    affineHomeomorph_image_complement Φ g] at he'
  exact he'.symm


private lemma affineReflection_of_single_crossing {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hy : y ∈ arrangementComplement Φ Set.univ)
    (p : WallIndex Φ) (hs : crossingWalls Φ x y = {p}) :
    affineApply Φ (wallReflection Φ p) '' (alcoveAt Φ x hx : Set V) =
      (alcoveAt Φ y hy : Set V) := by
  have hp : p ∈ crossingWalls Φ x y := by rw [hs]; rfl
  let z := lerpPoint x y (crossingTime Φ p x y)
  have hz : wallHeight Φ p z = 0 := by
    dsimp [z]
    rw [(crossingTime_spec Φ hp).2, sub_self, zero_mul]
  obtain ⟨U, hopen, hzU, hU⟩ := exists_local_wallSigns Φ z
  let f := affineHomeomorph Φ (wallReflection Φ p)
  have hfz : f z = z := wallReflection_fixes Φ p hz
  have hc : Continuous (fun s : ℝ => lerpPoint z x s) := by
    unfold lerpPoint
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hv0 : lerpPoint z x 0 = z := by simp [lerpPoint]
  have hU' : IsOpen ((fun s : ℝ => lerpPoint z x s) ⁻¹' (U ∩ f ⁻¹' U)) :=
    (hopen.inter (hopen.preimage f.continuous)).preimage hc
  have h0 : (0 : ℝ) ∈ (fun s : ℝ => lerpPoint z x s) ⁻¹' (U ∩ f ⁻¹' U) := by
    change lerpPoint z x 0 ∈ U ∧ f (lerpPoint z x 0) ∈ U
    rw [hv0, hfz]
    exact ⟨hzU, hzU⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU' 0 h0
  obtain ⟨s, hs0, hsmin⟩ := exists_between (lt_min hδ (zero_lt_one : (0 : ℝ) < 1))
  have hsδ := hsmin.trans_le (min_le_left δ 1)
  let v := lerpPoint z x s
  have hvU : v ∈ U ∧ f v ∈ U := hball (by simpa [Real.dist_eq, abs_of_pos hs0] using hsδ)
  have hsame (q : WallIndex Φ) (hq : q ≠ p) :
      0 < wallHeight Φ q x * wallHeight Φ q z ∧
        0 < wallHeight Φ q y * wallHeight Φ q z := by
    have hq' : q ∉ crossingWalls Φ x y := by rw [hs]; exact hq
    have hh := lerp_same_sides (crossingTime_spec Φ hp).1 (wallHeight_ne Φ hx q)
      (wallHeight_ne Φ hy q) hq'
    simpa only [z, wallHeight_lerp] using hh
  have hvp : wallHeight Φ p v = s * wallHeight Φ p x := by
    dsimp [v]
    rw [wallHeight_lerp, hz, mul_zero, zero_add]
  have hsides : v ∈ signCell Φ Set.univ x ∧ f v ∈ signCell Φ Set.univ y := by
    have hpoint (q : WallIndex Φ) :
        0 < wallHeight Φ q x * wallHeight Φ q v ∧
        0 < wallHeight Φ q y * wallHeight Φ q (f v) := by
      by_cases hq : q = p
      · have hxy : wallHeight Φ p x * wallHeight Φ p y < 0 := hp
        have hx' : wallHeight Φ p x ≠ 0 := wallHeight_ne Φ hx p
        subst q
        change 0 < wallHeight Φ p x * wallHeight Φ p v ∧
          0 < wallHeight Φ p y * wallHeight Φ p (affineApply Φ (wallReflection Φ p) v)
        rw [wallHeight_reflected, hvp]
        constructor
        · rw [mul_left_comm, ← sq]
          exact mul_pos hs0 (sq_pos_of_ne_zero hx')
        · rw [mul_neg, neg_pos, mul_left_comm, mul_comm (wallHeight Φ p y)]
          exact mul_neg_of_pos_of_neg hs0 (by simpa [mul_comm] using hxy)
      · obtain ⟨h₁, h₂⟩ := hsame q hq
        rcases mul_pos_iff.mp h₁ with ⟨hx', hz'⟩ | ⟨hx', hz'⟩
        · have hy' := (pos_iff_pos_of_mul_pos h₂).2 hz'
          exact ⟨mul_pos hx' ((hU _ hvU.1 q).2 hz'), mul_pos hy' ((hU _ hvU.2 q).2 hz')⟩
        · have hy' := (neg_iff_neg_of_mul_pos h₂).2 hz'
          exact ⟨mul_pos_of_neg_of_neg hx' ((hU _ hvU.1 q).1 hz'),
            mul_pos_of_neg_of_neg hy' ((hU _ hvU.2 q).1 hz')⟩
    constructor <;> intro a ha k _
    · have h := (hpoint (⟨a, ha⟩, k)).1
      change 0 < (inner ℝ x a - ↑k) * (inner ℝ v a - ↑k) at h
      rcases mul_pos_iff.mp h with ⟨hx', hv'⟩ | ⟨hx', hv'⟩
      · exact ⟨fun hh => (hx'.not_gt (sub_neg.mpr hh)).elim, fun _ => sub_pos.mp hv'⟩
      · exact ⟨fun _ => sub_neg.mp hv', fun hh => (hx'.not_gt (sub_pos.mpr hh)).elim⟩
    · have h := (hpoint (⟨a, ha⟩, k)).2
      change 0 < (inner ℝ y a - ↑k) * (inner ℝ (f v) a - ↑k) at h
      rcases mul_pos_iff.mp h with ⟨hy', hv'⟩ | ⟨hy', hv'⟩
      · exact ⟨fun hh => (hy'.not_gt (sub_neg.mpr hh)).elim, fun _ => sub_pos.mp hv'⟩
      · exact ⟨fun _ => sub_neg.mp hv', fun hh => (hy'.not_gt (sub_pos.mpr hh)).elim⟩
  apply region_unique_of_inter Φ (affineAlcove_image Φ (wallReflection Φ p) (alcoveAt Φ x hx))
    (alcoveAt Φ y hy).2
  refine ⟨f v, ⟨v, ?_, rfl⟩, ?_⟩
  · change v ∈ connectedComponentIn (arrangementComplement Φ Set.univ) x
    rw [region_eq_signCell Φ Set.univ hx]
    exact hsides.1
  · change f v ∈ connectedComponentIn (arrangementComplement Φ Set.univ) y
    rw [region_eq_signCell Φ Set.univ hy]
    exact hsides.2


private lemma affineTile_mul (C : Set V) (g h : AffineWeyl Φ) :
    affineTile Φ C (affineMul Φ g h) = affineApply Φ g '' affineTile Φ C h := by
  rw [affineTile, affineTile, Set.image_image]
  simp only [Function.comp_apply, affineApply_mul]

private lemma generic_affine_cover {y : V} (hy : y ∈ arrangementComplement Φ Set.univ)
    (x : V) (hx : x ∈ arrangementComplement Φ Set.univ) (hg : GenericEndpoint Φ x y)
    (hcover : ∃ g, tileAlcove Φ g = alcoveAt Φ x hx) :
    ∃ g, tileAlcove Φ g = alcoveAt Φ y hy := by
  induction x using (measure fun z => (crossingWalls Φ z y).ncard).wf.induction with
  | h x ih =>
    by_cases hs : (crossingWalls Φ x y).Nonempty
    · obtain ⟨p, hp, t, ht, hz, hpz, hzy⟩ := exists_first_crossing Φ hx hy hg hs
      let z := lerpPoint x y t
      have hxy : (crossingWalls Φ z y).ncard < (crossingWalls Φ x y).ncard := by
        rw [hzy]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩)
          (crossingWalls_finite Φ x y)
        intro he
        exact (show p ∉ ({p} : Set (WallIndex Φ)) from (he.symm ▸ hp).2) rfl
      apply ih z hxy hz (genericEndpoint_lerp Φ hg ht.2)
      obtain ⟨g, hg'⟩ := hcover
      refine ⟨affineMul Φ (wallReflection Φ p) g, Subtype.ext ?_⟩
      change affineTile Φ (baseAlcove Φ) (affineMul Φ (wallReflection Φ p) g) =
        (alcoveAt Φ z hz : Set V)
      rw [affineTile_mul]
      change affineApply Φ (wallReflection Φ p) '' (tileAlcove Φ g : Set V) = _
      rw [hg']
      exact affineReflection_of_single_crossing Φ hx hz p hpz
    · have he := (crossingWalls_empty_iff Φ hx hy).mp (Set.not_nonempty_iff_eq_empty.mp hs)
      rwa [he] at hcover

private lemma tileAlcove_surjective : Function.Surjective (tileAlcove Φ) := by
  intro A
  obtain ⟨x, hxF⟩ := baseAlcove_nonempty Φ
  have hx := mem_baseAlcove_complement Φ hxF
  obtain ⟨y, hyA, hg⟩ := (genericEndpoint_dense Φ hx).inter_open_nonempty _
    (alcove_open Φ A) (region_nonempty Φ A.2)
  have hy : y ∈ arrangementComplement Φ Set.univ := by
    obtain ⟨z, hz, hA⟩ := A.2
    exact connectedComponentIn_subset _ _ (hA ▸ hyA)
  rw [← alcove_eq_at Φ A hy hyA]
  apply generic_affine_cover Φ hy x hx hg
  refine ⟨(1, 0), Subtype.ext ?_⟩
  change affineTile Φ (baseAlcove Φ) (1, 0) = connectedComponentIn _ x
  rw [region_eq_signCell Φ Set.univ hx, signCell_base Φ x hxF]
  show (fun v : V => v + 0) '' baseAlcove Φ = baseAlcove Φ
  simp


private noncomputable def moveWall (g : AffineWeyl Φ) (p : WallIndex Φ) : WallIndex Φ := by
  classical
  let a := g.1.val p.1.val
  let k := p.2 + ⌊inner ℝ g.2.val a⌋
  have ha : a ∈ Φ.roots := weyl_roots Φ g.1 p.1.property.1
  exact if h : a ∈ positiveRoots Φ then (⟨a, h⟩, k)
    else (⟨-a, (pos_or_neg_pos Φ ha).resolve_left h⟩, -k)

private lemma moveWall_spec (g : AffineWeyl Φ) (p : WallIndex Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (moveWall Φ g p).1.val = ε • g.1.val p.1.val ∧
      ∀ x, wallHeight Φ (moveWall Φ g p) (affineApply Φ g x) = ε * wallHeight Φ p x := by
  classical
  have he (x : V) : inner ℝ (affineApply Φ g x) (g.1.val p.1.val) -
      ((p.2 + ⌊inner ℝ g.2.val (g.1.val p.1.val)⌋ : ℤ) : ℝ) =
      wallHeight Φ p x := by
    obtain ⟨k, hk⟩ := corootLattice_integral Φ g.2.property
      (weyl_roots Φ g.1 p.1.property.1)
    simp only [affineApply, inner_add_left, weyl_inner, hk, Int.floor_intCast, Int.cast_add,
      wallHeight]
    ring
  by_cases h : g.1.val p.1.val ∈ positiveRoots Φ
  · refine ⟨1, Or.inl rfl, ?_, fun x => ?_⟩
    · simp [moveWall, h]
    · simpa [moveWall, h, wallHeight] using he x
  · refine ⟨-1, Or.inr rfl, ?_, fun x => ?_⟩
    · simp [moveWall, h]
    · simp only [moveWall, dif_neg h, wallHeight, inner_neg_right, Int.cast_neg, neg_mul,
        one_mul]
      have hx := he x
      dsimp [wallHeight] at hx
      linarith

private lemma wall_eq_of_height {p q : WallIndex Φ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : ∀ x, wallHeight Φ p x = ε * wallHeight Φ q x) : p = q := by
  have h0 := h 0
  simp only [wallHeight, inner_zero_left, zero_sub, mul_neg, neg_inj] at h0
  have hlin (x : V) : inner ℝ x p.1.val = inner ℝ x (ε • q.1.val) := by
    have hx := h x
    simp only [wallHeight, real_inner_smul_right] at hx ⊢
    rw [h0] at hx
    linarith
  have hroot : p.1.val = ε • q.1.val := by
    have hx := hlin (p.1.val - ε • q.1.val)
    have he : inner ℝ (p.1.val - ε • q.1.val) (p.1.val - ε • q.1.val) = 0 := by
      rw [inner_sub_right, hx, sub_self]
    exact sub_eq_zero.mp (by simpa using he)
  rcases hε with rfl | rfl
  · apply Prod.ext
    · exact Subtype.ext (by simpa using hroot)
    · exact_mod_cast (show (p.2 : ℝ) = (q.2 : ℝ) by simpa using h0)
  · exfalso
    have hp := p.1.property.2
    rw [hroot, neg_one_smul, inner_neg_right] at hp
    linarith [q.1.property.2]

private lemma moveWall_inv (g : AffineWeyl Φ) (p : WallIndex Φ) :
    moveWall Φ (affineInv Φ g) (moveWall Φ g p) = p := by
  obtain ⟨ε, hε, _, he⟩ := moveWall_spec Φ g p
  obtain ⟨δ, hδ, _, hd⟩ := moveWall_spec Φ (affineInv Φ g) (moveWall Φ g p)
  apply wall_eq_of_height Φ (ε := δ * ε)
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · intro x
    specialize hd (affineApply Φ g x)
    rw [affineApply_inv, affine_unapply_apply, he] at hd
    simpa only [mul_assoc] using hd

private lemma crossing_moveWall (g : AffineWeyl Φ) (p : WallIndex Φ) (x y : V) :
    moveWall Φ g p ∈ crossingWalls Φ (affineApply Φ g x) (affineApply Φ g y) ↔
      p ∈ crossingWalls Φ x y := by
  obtain ⟨ε, hε, _, he⟩ := moveWall_spec Φ g p
  simp only [crossingWalls, Set.mem_setOf_eq, he]
  rcases hε with rfl | rfl <;> simp

private lemma crossingWalls_move_single (g : AffineWeyl Φ) {p : WallIndex Φ} {x y : V}
    (h : crossingWalls Φ x y = {p}) :
    crossingWalls Φ (affineApply Φ g x) (affineApply Φ g y) = {moveWall Φ g p} := by
  ext q
  constructor
  · intro hq
    have hq' := (crossing_moveWall Φ (affineInv Φ g) q _ _).2 hq
    rw [affineApply_inv, affineApply_inv, affine_unapply_apply, affine_unapply_apply, h] at hq'
    have he : moveWall Φ (affineInv Φ g) q = p := hq'
    have hinv : affineInv Φ (affineInv Φ g) = g := by
      apply affine_ext Φ
      intro z
      rw [affineApply_inv]
      apply (Function.LeftInverse.injective (affine_unapply_apply Φ (affineInv Φ g)))
      rw [affine_apply_unapply, affineApply_inv, affine_unapply_apply]
    have hq'' := moveWall_inv Φ (affineInv Φ g) q
    rw [hinv, he] at hq''
    exact hq''.symm
  · intro hq
    have he : q = moveWall Φ g p := hq
    subst q
    exact (crossing_moveWall Φ g p x y).2 (by rw [h]; rfl)

private lemma coroot_neg (a : V) : coroot (-a) = -coroot a := by
  simp [coroot]

private lemma wallReflection_move (g : AffineWeyl Φ) (p : WallIndex Φ) (x : V) :
    affineApply Φ (wallReflection Φ (moveWall Φ g p)) (affineApply Φ g x) =
      affineApply Φ g (affineApply Φ (wallReflection Φ p) x) := by
  obtain ⟨ε, hε, hroot, he⟩ := moveWall_spec Φ g p
  rw [wallReflection_formula, wallReflection_formula, he, hroot]
  change (g.1.val x + g.2.val) - (ε * wallHeight Φ p x) • coroot (ε • g.1.val p.1.val) =
    g.1.val (x - wallHeight Φ p x • coroot p.1.val) + g.2.val
  rw [map_sub, map_smul, weyl_coroot Φ]
  rcases hε with rfl | rfl
  · simp
    abel
  · simp only [neg_one_smul, coroot_neg, neg_mul, one_mul, neg_smul, smul_neg, neg_neg, one_smul]
    abel

private def BaseWall (p : WallIndex Φ) : Prop :=
  ∃ x ∈ baseAlcove Φ, ∃ y ∈ arrangementComplement Φ Set.univ, crossingWalls Φ x y = {p}

private noncomputable def reflectWord : List (WallIndex Φ) → AffineWeyl Φ
  | [] => (1, 0)
  | p :: ps => affineMul Φ (wallReflection Φ p) (reflectWord ps)

private lemma reflectWord_nil_apply (x : V) : affineApply Φ (reflectWord Φ []) x = x := by
  change x + 0 = x
  exact add_zero x

private lemma reflectWord_cons_apply (p : WallIndex Φ) (ps : List (WallIndex Φ)) (x : V) :
    affineApply Φ (reflectWord Φ (p :: ps)) x =
      affineApply Φ (wallReflection Φ p) (affineApply Φ (reflectWord Φ ps) x) :=
  affineApply_mul Φ _ _ _

private lemma reflectWord_append_apply (ps qs : List (WallIndex Φ)) (x : V) :
    affineApply Φ (reflectWord Φ (ps ++ qs)) x =
      affineApply Φ (reflectWord Φ ps) (affineApply Φ (reflectWord Φ qs) x) := by
  induction ps with
  | nil => simp [reflectWord_nil_apply]
  | cons p ps ih => rw [List.cons_append, reflectWord_cons_apply, ih, reflectWord_cons_apply]

private lemma reflectWord_reverse_apply (ps : List (WallIndex Φ)) (x : V) :
    affineApply Φ (reflectWord Φ ps.reverse) (affineApply Φ (reflectWord Φ ps) x) = x := by
  induction ps with
  | nil => simp [reflectWord_nil_apply]
  | cons p ps ih =>
    rw [List.reverse_cons, reflectWord_append_apply, reflectWord_cons_apply,
      reflectWord_cons_apply, reflectWord_nil_apply, wallReflection_sq, ih]

private lemma reflectWord_reverse_left (ps : List (WallIndex Φ)) (x : V) :
    affineApply Φ (reflectWord Φ ps) (affineApply Φ (reflectWord Φ ps.reverse) x) = x := by
  simpa using reflectWord_reverse_apply Φ ps.reverse x

private lemma baseWall_cover_step {x y : V} (hx : x ∈ arrangementComplement Φ Set.univ)
    (hy : y ∈ arrangementComplement Φ Set.univ) {p : WallIndex Φ}
    (hp : crossingWalls Φ x y = {p}) (g : AffineWeyl Φ)
    (hg : tileAlcove Φ g = alcoveAt Φ x hx) :
    BaseWall Φ (moveWall Φ (affineInv Φ g) p) ∧
      tileAlcove Φ (affineMul Φ g (wallReflection Φ (moveWall Φ (affineInv Φ g) p))) =
        alcoveAt Φ y hy := by
  have hxg : x ∈ affineTile Φ (baseAlcove Φ) g := by
    change x ∈ (tileAlcove Φ g : Set V)
    rw [hg]
    exact mem_connectedComponentIn hx
  have hc := crossingWalls_move_single Φ (affineInv Φ g) hp
  have he (z : V) :
      affineApply Φ g (affineApply Φ (wallReflection Φ (moveWall Φ (affineInv Φ g) p)) z) =
        affineApply Φ (wallReflection Φ p) (affineApply Φ g z) := by
    have hh := wallReflection_move Φ (affineInv Φ g) p (affineApply Φ g z)
    rw [affineApply_inv, affine_unapply_apply, affineApply_inv] at hh
    rw [hh, affine_apply_unapply]
  refine ⟨⟨_, ?_, _, affineApply_complement Φ (affineInv Φ g) hy, hc⟩, Subtype.ext ?_⟩
  · rw [affineApply_inv, ← affineTile_mem_iff Φ]
    exact hxg
  · change affineTile Φ (baseAlcove Φ) (affineMul Φ g _) = _
    rw [← affineReflection_of_single_crossing Φ hx hy p hp, ← hg]
    change affineTile Φ (baseAlcove Φ) (affineMul Φ g _) =
      affineApply Φ (wallReflection Φ p) '' affineTile Φ (baseAlcove Φ) g
    simp only [affineTile, Set.image_image]
    congr 1
    funext z
    exact (affineApply_mul Φ _ _ _).trans (he z)

private lemma generic_word_cover {y : V} (hy : y ∈ arrangementComplement Φ Set.univ)
    (x : V) (hx : x ∈ arrangementComplement Φ Set.univ) (hg : GenericEndpoint Φ x y)
    (hcover : ∃ l, (∀ p ∈ l, BaseWall Φ p) ∧ tileAlcove Φ (reflectWord Φ l) = alcoveAt Φ x hx) :
    ∃ l, (∀ p ∈ l, BaseWall Φ p) ∧ tileAlcove Φ (reflectWord Φ l) = alcoveAt Φ y hy := by
  induction x using (measure fun z => (crossingWalls Φ z y).ncard).wf.induction with
  | h x ih =>
    by_cases hs : (crossingWalls Φ x y).Nonempty
    · obtain ⟨p, hp, t, ht, hz, hpz, hzy⟩ := exists_first_crossing Φ hx hy hg hs
      let z := lerpPoint x y t
      have hxy : (crossingWalls Φ z y).ncard < (crossingWalls Φ x y).ncard := by
        rw [hzy]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩)
          (crossingWalls_finite Φ x y)
        intro he
        exact (show p ∉ ({p} : Set (WallIndex Φ)) from (he.symm ▸ hp).2) rfl
      apply ih z hxy hz (genericEndpoint_lerp Φ hg ht.2)
      obtain ⟨l, hl, hlx⟩ := hcover
      let q := moveWall Φ (affineInv Φ (reflectWord Φ l)) p
      obtain ⟨hq, hqz⟩ := baseWall_cover_step Φ hx hz hpz (reflectWord Φ l) hlx
      refine ⟨l ++ [q], ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hl r h
        · simpa only [List.mem_singleton.mp h] using hq
      · rw [← hqz]
        congr 1
        apply affine_ext Φ
        intro v
        rw [reflectWord_append_apply, affineApply_mul, reflectWord_cons_apply, reflectWord_nil_apply]
    · have he := (crossingWalls_empty_iff Φ hx hy).mp (Set.not_nonempty_iff_eq_empty.mp hs)
      rwa [he] at hcover

private lemma alcove_word_cover (A : Alcove Φ) :
    ∃ l, (∀ p ∈ l, BaseWall Φ p) ∧ tileAlcove Φ (reflectWord Φ l) = A := by
  obtain ⟨x, hxF⟩ := baseAlcove_nonempty Φ
  have hx := mem_baseAlcove_complement Φ hxF
  obtain ⟨y, hyA, hg⟩ := (genericEndpoint_dense Φ hx).inter_open_nonempty _
    (alcove_open Φ A) (region_nonempty Φ A.2)
  have hy : y ∈ arrangementComplement Φ Set.univ := by
    obtain ⟨z, hz, hA⟩ := A.2
    exact connectedComponentIn_subset _ _ (hA ▸ hyA)
  rw [← alcove_eq_at Φ A hy hyA]
  apply generic_word_cover Φ hy x hx hg
  refine ⟨[], by simp, Subtype.ext ?_⟩
  change affineTile Φ (baseAlcove Φ) (reflectWord Φ []) = connectedComponentIn _ x
  rw [region_eq_signCell Φ Set.univ hx, signCell_base Φ x hxF]
  simp [affineTile, reflectWord_nil_apply]

private lemma regular_iff_wallHeight {x : V} :
    x ∈ arrangementComplement Φ Set.univ ↔ ∀ q : WallIndex Φ, wallHeight Φ q x ≠ 0 := by
  refine ⟨fun hx => wallHeight_ne Φ hx, fun h a ha k _ => ?_⟩
  exact sub_ne_zero.mp (h (⟨a, ha⟩, k))

private lemma sole_wall_single_crossing (p : WallIndex Φ) (z : V)
    (hp : wallHeight Φ p z = 0)
    (hz : ∀ q : WallIndex Φ, wallHeight Φ q z = 0 → q = p) :
    ∃ x ∈ arrangementComplement Φ Set.univ, ∃ y ∈ arrangementComplement Φ Set.univ,
      crossingWalls Φ x y = {p} := by
  obtain ⟨U, hU, hzU, hsign⟩ := exists_local_wallSigns Φ z
  let f := affineHomeomorph Φ (wallReflection Φ p)
  have hfz : f z = z := wallReflection_fixes Φ p hp
  obtain ⟨x, hx, hxreg⟩ := (dense_alcoveComplement Φ).inter_open_nonempty _
    (hU.inter (hU.preimage f.continuous)) ⟨z, hzU, by simpa [hfz] using hzU⟩
  refine ⟨x, hxreg, f x, affineApply_complement Φ (wallReflection Φ p) hxreg, ?_⟩
  ext q
  change wallHeight Φ q x * wallHeight Φ q (f x) < 0 ↔ q = p
  by_cases hq : q = p
  · subst q
    change wallHeight Φ p x * wallHeight Φ p (affineApply Φ (wallReflection Φ p) x) < 0 ↔ _
    rw [wallHeight_reflected, mul_neg]
    exact iff_of_true (neg_neg_of_pos (mul_self_pos.mpr (wallHeight_ne Φ hxreg p))) rfl
  · refine iff_of_false ?_ hq
    rcases lt_or_gt_of_ne (fun h => hq (hz q h)) with h | h
    · exact (mul_pos_of_neg_of_neg ((hsign x hx.1 q).1 h)
        ((hsign (f x) hx.2 q).1 h)).not_gt
    · exact (mul_pos ((hsign x hx.1 q).2 h)
        ((hsign (f x) hx.2 q).2 h)).not_gt

private lemma wall_has_single_crossing (p : WallIndex Φ) :
    ∃ x ∈ arrangementComplement Φ Set.univ, ∃ y ∈ arrangementComplement Φ Set.univ,
      crossingWalls Φ x y = {p} := by
  obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
  have hxreg := mem_baseAlcove_complement Φ hx
  let f := affineHomeomorph Φ (wallReflection Φ p)
  let U := {y | wallHeight Φ p x * wallHeight Φ p y < 0}
  have hU : IsOpen U := isOpen_lt (continuous_const.mul
    ((continuous_id.inner continuous_const).sub continuous_const)) continuous_const
  have hf : f x ∈ U := by
    change wallHeight Φ p x * wallHeight Φ p (affineApply Φ (wallReflection Φ p) x) < 0
    rw [wallHeight_reflected, mul_neg]
    exact neg_neg_of_pos (mul_self_pos.mpr (wallHeight_ne Φ hxreg p))
  have hregU : IsOpen (arrangementComplement Φ Set.univ) := by
    rw [show arrangementComplement Φ Set.univ =
        ⋃ (A : Alcove Φ), (A : Set V) from ?_]
    · exact isOpen_iUnion (alcove_open Φ)
    · ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun h => ⟨alcoveAt Φ z h, mem_connectedComponentIn h⟩, fun ⟨A, h⟩ => by
        obtain ⟨v, hv, he⟩ := A.2
        exact connectedComponentIn_subset _ _ (he ▸ h)⟩
  obtain ⟨w, hw, hg⟩ := (genericEndpoint_dense Φ hxreg).inter_open_nonempty _
    (hU.inter hregU) ⟨f x, hf, affineApply_complement Φ (wallReflection Φ p) hxreg⟩
  have hh := generic_hit_soleWall Φ hxreg hw.2 hg (show p ∈ crossingWalls Φ x w from hw.1)
  exact sole_wall_single_crossing Φ p _ ((hh p).2 rfl) (fun q => (hh q).1)

private def GeneratedByBase (g : AffineWeyl Φ) : Prop :=
  ∃ l, (∀ p ∈ l, BaseWall Φ p) ∧ reflectWord Φ l = g

private lemma generated_base_one : GeneratedByBase Φ (1, 0) := ⟨[], by simp, rfl⟩

private lemma generated_base_mul {g h : AffineWeyl Φ}
    (hg : GeneratedByBase Φ g) (hh : GeneratedByBase Φ h) :
    GeneratedByBase Φ (affineMul Φ g h) := by
  obtain ⟨l, hl, rfl⟩ := hg
  obtain ⟨m, hm, rfl⟩ := hh
  refine ⟨l ++ m, fun p hp => (List.mem_append.mp hp).elim (hl p) (hm p), ?_⟩
  exact affine_ext Φ (fun x => (reflectWord_append_apply Φ l m x).trans
    (affineApply_mul Φ _ _ _).symm)

private lemma generated_base_inv {g : AffineWeyl Φ} (hg : GeneratedByBase Φ g) :
    GeneratedByBase Φ (affineInv Φ g) := by
  obtain ⟨l, hl, rfl⟩ := hg
  refine ⟨l.reverse, fun p hp => hl p (List.mem_reverse.mp hp), affine_ext Φ (fun x => ?_)⟩
  rw [← affine_apply_unapply Φ (reflectWord Φ l) x, reflectWord_reverse_apply,
    affineApply_inv, affine_unapply_apply]

private lemma generated_base_reflection (p : WallIndex Φ) :
    GeneratedByBase Φ (wallReflection Φ p) := by
  obtain ⟨x, hx, y, hy, he⟩ := wall_has_single_crossing Φ p
  obtain ⟨l, hl, hlx⟩ := alcove_word_cover Φ (alcoveAt Φ x hx)
  let g := reflectWord Φ l
  let q := moveWall Φ (affineInv Φ g) p
  have hq := (baseWall_cover_step Φ hx hy he g hlx).1
  have hsingle : GeneratedByBase Φ (wallReflection Φ q) := by
    refine ⟨[q], fun r hr => by simpa [List.mem_singleton.mp hr] using hq, ?_⟩
    exact affine_ext Φ (fun z => by rw [reflectWord_cons_apply, reflectWord_nil_apply])
  have hg : GeneratedByBase Φ g := ⟨l, hl, rfl⟩
  have ht := generated_base_mul Φ (generated_base_mul Φ hg hsingle) (generated_base_inv Φ hg)
  convert ht using 1
  apply affine_ext Φ
  intro z
  have hh := wallReflection_move Φ (affineInv Φ g) p z
  rw [affineApply_mul, affineApply_mul, hh, affineApply_inv, affine_apply_unapply]

private lemma rootReflection_neg (a : V) : rootReflection (-a) = rootReflection a := by
  ext x
  simp only [rootReflection_formula, inner_neg_right, inner_neg_left, neg_neg, mul_neg,
    neg_div, neg_smul, smul_neg]

private lemma generated_base_linear (w : weylGroup Φ) :
    GeneratedByBase Φ (w, 0) := by
  refine Subgroup.closure_induction
    (p := fun u hu => GeneratedByBase Φ (⟨u, hu⟩, 0)) ?_ ?_ ?_ ?_ w.property
  · rintro _ ⟨a, ha, rfl⟩
    rcases pos_or_neg_pos Φ ha with h | h
    · convert generated_base_reflection Φ (⟨a, h⟩, 0) using 1
      apply affine_ext Φ
      intro x
      change rootReflection a x + 0 = rootReflection a x + (0 : ℤ) • coroot a
      simp
    · convert generated_base_reflection Φ (⟨-a, h⟩, 0) using 1
      apply affine_ext Φ
      intro x
      change rootReflection a x + 0 = rootReflection (-a) x + (0 : ℤ) • coroot (-a)
      simp [rootReflection_neg]
  · exact generated_base_one Φ
  · intro u v hu hv h₁ h₂
    convert generated_base_mul Φ h₁ h₂ using 1
    apply affine_ext Φ
    intro x
    rw [affineApply_mul]
    simp [affineApply]
  · intro u hu h
    convert generated_base_inv Φ h using 1
    apply affine_ext Φ
    intro x
    rw [affineApply_inv]
    simp [affineApply, affineUnapply]

private lemma generated_base_translation (t : corootLattice Φ) :
    GeneratedByBase Φ (1, t) := by
  let S : AddSubgroup V :=
    { carrier := {v | ∃ l, (∀ p ∈ l, BaseWall Φ p) ∧
        ∀ x, affineApply Φ (reflectWord Φ l) x = x + v}
      zero_mem' := ⟨[], by simp, fun x => by rw [reflectWord_nil_apply, add_zero]⟩
      add_mem' := by
        rintro a b ⟨l, hl, he⟩ ⟨m, hm, hf⟩
        refine ⟨l ++ m, fun p hp => (List.mem_append.mp hp).elim (hl p) (hm p), fun x => ?_⟩
        rw [reflectWord_append_apply, hf, he, add_assoc, add_comm b a]
      neg_mem' := by
        rintro a ⟨l, hl, he⟩
        refine ⟨l.reverse, fun p hp => hl p (List.mem_reverse.mp hp), fun x => ?_⟩
        have hh := reflectWord_reverse_left Φ l x
        rw [he] at hh
        exact sub_eq_add_neg x a ▸ eq_sub_of_add_eq hh }
  have hle : corootLattice Φ ≤ S.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    have hpos (b : V) (hb : b ∈ positiveRoots Φ) : coroot b ∈ S := by
      let p₀ : WallIndex Φ := (⟨b, hb⟩, 0)
      let p₁ : WallIndex Φ := (⟨b, hb⟩, 1)
      obtain ⟨l, hl, he⟩ := generated_base_mul Φ (generated_base_reflection Φ p₁)
        (generated_base_reflection Φ p₀)
      refine ⟨l, hl, fun x => ?_⟩
      rw [he, affineApply_mul]
      change rootReflection b (rootReflection b x + (0 : ℤ) • coroot b) +
        (1 : ℤ) • coroot b = _
      rw [zero_zsmul, add_zero, one_zsmul]
      exact congrArg (fun z : V => z + coroot b) (Submodule.reflection_involutive _ x)
    rcases pos_or_neg_pos Φ ha with hp | hn
    · exact hpos a hp
    · have hh := S.neg_mem (hpos (-a) hn)
      rwa [coroot_neg, neg_neg] at hh
  obtain ⟨l, hl, he⟩ := hle t.property
  exact ⟨l, hl, affine_ext Φ he⟩

private lemma generated_base_all (g : AffineWeyl Φ) : GeneratedByBase Φ g := by
  convert generated_base_mul Φ (generated_base_translation Φ g.2)
    (generated_base_linear Φ g.1) using 1
  apply affine_ext Φ
  intro x
  rw [affineApply_mul]
  simp [affineApply]

private lemma crossingWalls_alcove_congr {x x' y y' : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hx' : x' ∈ arrangementComplement Φ Set.univ)
    (hy : y ∈ arrangementComplement Φ Set.univ) (hy' : y' ∈ arrangementComplement Φ Set.univ)
    (hxx : alcoveAt Φ x hx = alcoveAt Φ x' hx')
    (hyy : alcoveAt Φ y hy = alcoveAt Φ y' hy') :
    crossingWalls Φ x y = crossingWalls Φ x' y' := by
  have hxx' := (crossingWalls_empty_iff Φ hx hx').mpr hxx
  have hyy' := (crossingWalls_empty_iff Φ hy hy').mpr hyy
  ext p
  have h₁ : p ∉ crossingWalls Φ x x' := by rw [hxx']; exact Set.notMem_empty _
  have h₂ : p ∉ crossingWalls Φ y y' := by rw [hyy']; exact Set.notMem_empty _
  simp only [crossingWalls, Set.mem_setOf_eq] at *
  rcases lt_or_gt_of_ne (wallHeight_ne Φ hx p) with h | h <;>
    rcases lt_or_gt_of_ne (wallHeight_ne Φ hx' p) with h' | h' <;>
    rcases lt_or_gt_of_ne (wallHeight_ne Φ hy p) with k | k <;>
    rcases lt_or_gt_of_ne (wallHeight_ne Φ hy' p) with k' | k' <;>
    simp only [mul_neg_iff, h, h.not_gt, h', h'.not_gt, k, k.not_gt, k', k'.not_gt,
      true_and, false_and, true_or, false_or, not_true_eq_false, not_false_eq_true] at *

private lemma alcoveAt_apply (g : AffineWeyl Φ) {x : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) :
    (alcoveAt Φ (affineApply Φ g x) (affineApply_complement Φ g hx) : Set V) =
      affineApply Φ g '' (alcoveAt Φ x hx : Set V) := by
  symm
  exact region_unique_of_inter Φ (affineAlcove_image Φ g (alcoveAt Φ x hx)) (alcoveAt Φ _ _).2
    ⟨_, ⟨x, mem_connectedComponentIn hx, rfl⟩, mem_connectedComponentIn (affineApply_complement Φ g hx)⟩

private lemma crossing_baseReflection {x : V} (hx : x ∈ baseAlcove Φ) {p : WallIndex Φ}
    (hp : BaseWall Φ p) : crossingWalls Φ x (affineApply Φ (wallReflection Φ p) x) = {p} := by
  obtain ⟨v, hv, y, hy, hcross⟩ := hp
  have hx' := mem_baseAlcove_complement Φ hx
  have hv' := mem_baseAlcove_complement Φ hv
  have h₁ : alcoveAt Φ x hx' = alcoveAt Φ v hv' := by
    apply Subtype.ext
    change connectedComponentIn _ x = connectedComponentIn _ v
    rw [region_eq_signCell Φ Set.univ hx', region_eq_signCell Φ Set.univ hv',
      signCell_base Φ x hx, signCell_base Φ v hv]
  rw [← hcross]
  apply crossingWalls_alcove_congr Φ hx' hv' (affineApply_complement Φ _ hx') hy h₁
  apply Subtype.ext
  rw [alcoveAt_apply Φ _ hx', h₁]
  exact affineReflection_of_single_crossing Φ hv' hy p hcross

private lemma reflectWord_crossing {x : V} (hx : x ∈ baseAlcove Φ) (p : WallIndex Φ)
    (l : List (WallIndex Φ)) (hl : ∀ q ∈ l, BaseWall Φ q) (g : AffineWeyl Φ)
    (h : p ∈ crossingWalls Φ (affineApply Φ g x)
      (affineApply Φ g (affineApply Φ (reflectWord Φ l) x))) :
    ∃ a q b, l = a ++ q :: b ∧ moveWall Φ (affineMul Φ g (reflectWord Φ a)) q = p := by
  induction l generalizing g with
  | nil =>
    simp only [reflectWord_nil_apply, crossingWalls, Set.mem_setOf_eq] at h
    exact ((mul_self_nonneg _).not_gt h).elim
  | cons q l ih =>
    let g' := affineMul Φ g (wallReflection Φ q)
    have hleg : crossingWalls Φ (affineApply Φ g x) (affineApply Φ g' x) =
        {moveWall Φ g q} := by
      rw [affineApply_mul]
      exact crossingWalls_move_single Φ g (crossing_baseReflection Φ hx (hl q (by simp)))
    by_cases he : moveWall Φ g q = p
    · refine ⟨[], q, l, rfl, ?_⟩
      have he' : affineMul Φ g (reflectWord Φ []) = g :=
        affine_ext Φ (fun z => by rw [affineApply_mul, reflectWord_nil_apply])
      rwa [he']
    · have hrest : p ∈ crossingWalls Φ (affineApply Φ g' x)
          (affineApply Φ g' (affineApply Φ (reflectWord Φ l) x)) := by
        rw [reflectWord_cons_apply, ← affineApply_mul] at h
        have hn : p ∉ crossingWalls Φ (affineApply Φ g x) (affineApply Φ g' x) := by
          rw [hleg]
          exact fun h => he h.symm
        have hz := wallHeight_ne Φ (affineApply_complement Φ g' (mem_baseAlcove_complement Φ hx)) p
        simp only [crossingWalls, Set.mem_setOf_eq] at h hn ⊢
        rcases mul_neg_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases lt_or_gt_of_ne hz with h₃ | h₃
        · exact (hn (mul_neg_of_pos_of_neg h₁ h₃)).elim
        · exact mul_neg_of_pos_of_neg h₃ h₂
        · exact mul_neg_of_neg_of_pos h₃ h₂
        · exact (hn (mul_neg_of_neg_of_pos h₁ h₃)).elim
      obtain ⟨a, r, b, rfl, hr⟩ := ih (fun v hv => hl v (by simp [hv])) g' hrest
      refine ⟨q :: a, r, b, rfl, ?_⟩
      have hmul : affineMul Φ g (reflectWord Φ (q :: a)) = affineMul Φ g' (reflectWord Φ a) := by
        apply affine_ext Φ
        intro z
        rw [affineApply_mul, affineApply_mul, reflectWord_cons_apply, affineApply_mul]
      rwa [hmul]

private lemma base_stabilizer_trivial (g : AffineWeyl Φ)
    (hg : affineTile Φ (baseAlcove Φ) g = baseAlcove Φ) : g = (1, 0) := by
  classical
  let P (n : ℕ) := ∃ l : List (WallIndex Φ), l.length = n ∧
    (∀ p ∈ l, BaseWall Φ p) ∧ reflectWord Φ l = g
  obtain ⟨l, hl, hlg⟩ := generated_base_all Φ g
  have hex : ∃ n, P n := ⟨l.length, l, rfl, hl, hlg⟩
  obtain ⟨l, hlen, hl, rfl⟩ := Nat.find_spec hex
  cases l with
  | nil => rfl
  | cons p l =>
    obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
    have hx' := mem_baseAlcove_complement Φ hx
    let z := affineApply Φ (reflectWord Φ (p :: l)) x
    have hz : z ∈ baseAlcove Φ := by rw [← hg]; exact ⟨x, hx, rfl⟩
    have hn : p ∉ crossingWalls Φ x z := by
      have hh : alcoveAt Φ x hx' = alcoveAt Φ z (mem_baseAlcove_complement Φ hz) := by
        apply Subtype.ext
        change connectedComponentIn _ x = connectedComponentIn _ z
        rw [region_eq_signCell Φ Set.univ hx', region_eq_signCell Φ Set.univ (mem_baseAlcove_complement Φ hz),
          signCell_base Φ x hx, signCell_base Φ z hz]
      rw [(crossingWalls_empty_iff Φ hx' (mem_baseAlcove_complement Φ hz)).mpr hh]
      exact Set.notMem_empty _
    have hlast : p ∈ crossingWalls Φ (affineApply Φ (wallReflection Φ p) x) z := by
      change wallHeight Φ p (affineApply Φ (wallReflection Φ p) x) * wallHeight Φ p z < 0
      rw [wallHeight_reflected, neg_mul, neg_neg_iff_pos]
      exact lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (mul_ne_zero (wallHeight_ne Φ hx' p)
        (wallHeight_ne Φ (mem_baseAlcove_complement Φ hz) p)))
    dsimp [z] at hlast
    rw [reflectWord_cons_apply] at hlast
    obtain ⟨a, q, b, rfl, hq⟩ := reflectWord_crossing Φ hx p l
      (fun q hq => hl q (by simp [hq])) (wallReflection Φ p) hlast
    have he : reflectWord Φ (p :: (a ++ q :: b)) = reflectWord Φ (a ++ b) := by
      apply affine_ext Φ
      intro v
      have hh := wallReflection_move Φ (affineMul Φ (wallReflection Φ p) (reflectWord Φ a)) q
        (affineApply Φ (reflectWord Φ b) v)
      rw [hq, affineApply_mul, wallReflection_sq, affineApply_mul] at hh
      rw [reflectWord_cons_apply, reflectWord_append_apply, reflectWord_cons_apply,
        reflectWord_append_apply]
      exact hh.symm
    have hm : P (a ++ b).length := ⟨a ++ b, rfl, fun q hq => by
      apply hl q
      simp only [List.mem_cons, List.mem_append] at hq ⊢
      tauto, he.symm⟩
    have hlt : (a ++ b).length < Nat.find hex := by
      rw [← hlen]
      simp
    exact (Nat.find_min hex hlt hm).elim

private lemma tile_fundamental (y : V) (hy : y ∈ arrangementComplement Φ Set.univ) :
    ∃! g : AffineWeyl Φ, y ∈ affineTile Φ (baseAlcove Φ) g := by
  obtain ⟨g, hg⟩ := tileAlcove_surjective Φ (alcoveAt Φ y hy)
  refine ⟨g, ?_, fun h hh => ?_⟩
  · change y ∈ (tileAlcove Φ g : Set V)
    rw [hg]
    exact mem_connectedComponentIn hy
  · have he : affineTile Φ (baseAlcove Φ) h = affineTile Φ (baseAlcove Φ) g := by
      change (tileAlcove Φ h : Set V) = (tileAlcove Φ g : Set V)
      exact congrArg Subtype.val ((alcove_eq_at Φ (tileAlcove Φ h) hy hh).symm.trans hg.symm)
    have hf : affineTile Φ (baseAlcove Φ) (affineMul Φ (affineInv Φ g) h) = baseAlcove Φ := by
      rw [affineTile_mul, he, affineTile, Set.image_image]
      simp [Function.comp_def, affineApply_inv, affine_unapply_apply]
    have ht := base_stabilizer_trivial Φ _ hf
    apply affine_ext Φ
    intro x
    have ht' := congrArg (fun j => affineApply Φ j x) ht
    rw [affineApply_mul, affineApply_inv] at ht'
    apply (Function.LeftInverse.injective (affine_apply_unapply Φ g))
    rw [affine_unapply_apply]
    simpa [affineApply] using ht'

private lemma rootReflection_sq (a x : V) :
    rootReflection a (rootReflection a x) = x :=
  Submodule.reflection_involutive _ _

private lemma coroot_pair_self {a : V} (ha : a ≠ 0) : inner ℝ a (coroot a) = 2 := by
  have hn : inner ℝ a a ≠ 0 := by simpa
  rw [coroot, real_inner_smul_right, div_mul_cancel₀ _ hn]

private lemma reflection_sub_coroot (a x : V) :
    rootReflection a x = x - inner ℝ x (coroot a) • a := by
  rw [rootReflection_formula, coroot, real_inner_smul_right, div_mul_eq_mul_div, mul_comm 2]

private lemma innerₗ_injective : Function.Injective (innerₗ V) := by
  intro x y h
  have hz : innerₗ V (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hh : inner ℝ (x - y) (x - y) = 0 := DFunLike.congr_fun hz (x - y)
  simpa [sub_eq_zero] using hh

private lemma innerₗ_flip : (innerₗ V).flip = innerₗ V := by
  ext x y
  exact real_inner_comm _ _

private lemma roots_coroot_injective {a b : V} (ha : a ∈ Φ.roots) (hb : b ∈ Φ.roots)
    (h : coroot a = coroot b) : a = b := by
  have hn : (2 / inner ℝ a a) ≠ 0 := div_ne_zero (by norm_num)
    (by simpa using Φ.root_ne_zero a ha)
  let c := (2 / inner ℝ a a)⁻¹ * (2 / inner ℝ b b)
  have hs : a = c • b := by
    dsimp [c]
    rw [← smul_smul, ← coroot, ← h, coroot, inv_smul_smul₀ hn]
  rcases Φ.reduced b hb c (hs ▸ ha) with h₁ | h₁
  · simpa [h₁] using hs
  · have hab : a = -b := by simpa [h₁] using hs
    rw [hab, coroot_neg, neg_eq_iff_add_eq_zero] at h
    have hp := coroot_pair_self (Φ.root_ne_zero b hb)
    have hh := congrArg (fun x => inner ℝ b x) h
    simp only [inner_add_right, hp, inner_zero_right] at hh
    norm_num at hh

private noncomputable def rootPerm (a : (Φ.roots : Set V)) :
    (Φ.roots : Set V) ≃ (Φ.roots : Set V) :=
  let f (b : (Φ.roots : Set V)) : (Φ.roots : Set V) :=
    ⟨rootReflection a.val b.val, Φ.reflects a.val a.property b.val b.property⟩
  ⟨f, f, fun b => Subtype.ext (rootReflection_sq a.val b.val),
    fun b => Subtype.ext (rootReflection_sq a.val b.val)⟩

private lemma reflect_coroot (a b : V) :
    rootReflection a (coroot b) = coroot (rootReflection a b) := by
  rw [coroot, map_smul, coroot]
  have h := (Submodule.span ℝ {a})ᗮ.reflection.inner_map_map b b
  change inner ℝ (rootReflection a b) (rootReflection a b) = inner ℝ b b at h
  rw [h]

private noncomputable def rootPairing : RootPairing (Φ.roots : Set V) ℝ V V where
  toLinearMap := innerₗ V
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_injective (p := innerₗ V) innerₗ_injective
    (by rw [innerₗ_flip]; exact innerₗ_injective)
  root := ⟨Subtype.val, Subtype.val_injective⟩
  coroot := ⟨fun a => coroot a.val, fun a b h => Subtype.ext
    (roots_coroot_injective Φ a.property b.property h)⟩
  root_coroot_two i := coroot_pair_self (Φ.root_ne_zero _ i.property)
  reflectionPerm := rootPerm Φ
  reflectionPerm_root i j := (reflection_sub_coroot i.val j.val).symm
  reflectionPerm_coroot i j := by
    change coroot j.val - inner ℝ i.val (coroot j.val) • coroot i.val =
      coroot (rootReflection i.val j.val)
    rw [← reflect_coroot, rootReflection_formula, real_inner_comm i.val (coroot j.val)]
    simp only [coroot, smul_smul]
    congr 1
    ring

private lemma rootPairing_system : (rootPairing Φ).IsRootSystem := by
  refine ⟨?_, ?_⟩
  · simpa [rootPairing] using Φ.spans
  · apply le_antisymm le_top
    rw [← Φ.spans]
    apply Submodule.span_le.mpr
    intro a ha
    have hh : (inner ℝ a a / 2) • coroot a = a := by
      rw [coroot, smul_smul]
      have hn : inner ℝ a a ≠ 0 := by simpa using Φ.root_ne_zero a ha
      field_simp
      exact one_smul ℝ a
    rw [← hh]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)

private lemma rootPairing_crystallographic : (rootPairing Φ).IsCrystallographic := by
  apply (RootPairing.isValuedIn_iff_mem_range (rootPairing Φ)).mpr
  intro a b
  change ∃ n : ℤ, (n : ℝ) = inner ℝ a.val (coroot b.val)
  obtain ⟨n, hn⟩ := coroot_integral Φ b.property a.property
  exact ⟨n, by rw [real_inner_comm, hn]⟩

private lemma rootPairing_reduced : (rootPairing Φ).IsReduced := by
  rw [RootPairing.isReduced_iff]
  intro a b h
  rw [linearIndependent_fin2] at h
  change ¬ (b.val ≠ 0 ∧ ∀ c : ℝ, c • b.val ≠ a.val) at h
  push_neg at h
  obtain ⟨c, hc⟩ := h (Φ.root_ne_zero _ b.property)
  change a.val = b.val ∨ a.val = -b.val
  rcases Φ.reduced b.val b.property c (hc.symm ▸ a.property) with he | he
  · left
    simpa [he] using hc.symm
  · right
    simpa [he] using hc.symm

private lemma rootPairing_pairing (a b : (Φ.roots : Set V)) :
    (rootPairing Φ).pairing a b = inner ℝ a.val (coroot b.val) := rfl

private lemma rootPairing_irreducible : (rootPairing Φ).IsIrreducible := by
  obtain ⟨a, ha⟩ := Φ.nonempty
  haveI : Nontrivial V := ⟨⟨a, 0, Φ.root_ne_zero a ha⟩⟩
  apply RootPairing.IsIrreducible.mk'
  intro q hq hne
  have horth (b : V) (hb : b ∈ Φ.roots) (hbq : b ∉ q) (x : V) (hx : x ∈ q) :
      inner ℝ x b = 0 := by
    have hm := hq ⟨b, hb⟩
    rw [Module.End.mem_invtSubmodule] at hm
    have hs := hm hx
    change (rootPairing Φ).reflection ⟨b, hb⟩ x ∈ q at hs
    rw [RootPairing.reflection_apply] at hs
    change x - inner ℝ x (coroot b) • b ∈ q at hs
    have hh : inner ℝ x (coroot b) • b ∈ q := by
      simpa using q.sub_mem hx hs
    have hz : inner ℝ x (coroot b) = 0 := by
      by_contra h
      exact hbq ((q.smul_mem_iff h).mp hh)
    rw [coroot, real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_left (div_ne_zero (by norm_num)
      (by simpa using Φ.root_ne_zero b hb))
  let S : Set V := (Φ.roots : Set V) ∩ q
  have hs : S.Nonempty := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    by_contra h
    have hle : Submodule.span ℝ (Φ.roots : Set V) ≤ LinearMap.ker (innerₗ V x) := by
      apply Submodule.span_le.mpr
      intro b hb
      exact horth b hb (fun hbq => h ⟨b, hb, hbq⟩) x hx
    rw [Φ.spans] at hle
    have hh : inner ℝ x x = 0 := hle (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ V))
    exact hx0 (by simpa using hh)
  have he := Φ.irreducible S (fun _ h => h.1) hs
    (fun x hx b hb => horth b hb.1 (fun h => hb.2 ⟨hb.1, h⟩) x hx.2)
  have hle : Submodule.span ℝ (Φ.roots : Set V) ≤ q := by
    apply Submodule.span_le.mpr
    rw [← he]
    exact fun _ h => h.2
  rwa [Φ.spans, top_le_iff] at hle

private noncomputable def simpleBase : (rootPairing Φ).Base := by
  letI := rootPairing_system Φ
  letI := rootPairing_crystallographic Φ
  letI := rootPairing_reduced Φ
  let P := rootPairing Φ
  letI := P.indexNeg
  let f : Module.Dual ℝ V := innerₗ V Φ.positiveDirection
  have hf (a : (Φ.roots : Set V)) : f (P.root a) ≠ 0 := Φ.regular a.val a.property
  exact RootPairing.Base.mk' P (IsAddIndecomposable.baseOf P.root (f : V →+ ℝ))
    (P.linearIndepOn_root_baseOf' f hf)
    (fun i => IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root (f : V →+ ℝ) i (hf i)
      (by simp))

private noncomputable abbrev SimpleIndex := (simpleBase Φ).support

private noncomputable def simpleBasis : Module.Basis (SimpleIndex Φ) ℝ V :=
  letI := rootPairing_system Φ
  (simpleBase Φ).toWeightBasis

private lemma simpleBasis_apply (i : SimpleIndex Φ) : simpleBasis Φ i = i.val.val := by
  letI := rootPairing_system Φ
  exact (simpleBase Φ).toWeightBasis_apply i

private lemma simple_positive {i : (Φ.roots : Set V)} (hi : i ∈ (simpleBase Φ).support) :
    i.val ∈ positiveRoots Φ := by
  refine ⟨i.property, ?_⟩
  unfold simpleBase at hi
  simp only [RootPairing.Base.mk', Set.Finite.mem_toFinset] at hi
  change i ∈ (IsAddIndecomposable.baseOf (rootPairing Φ).root
    ((innerₗ V Φ.positiveDirection : Module.Dual ℝ V) : V →+ ℝ)) at hi
  exact hi.1

private noncomputable def simpleCoord (x : V) (i : SimpleIndex Φ) : ℝ := (simpleBasis Φ).repr x i

private lemma simpleCoord_sum (x : V) : ∑ i, simpleCoord Φ x i • i.val.val = x := by
  simpa only [simpleCoord, ← simpleBasis_apply Φ] using (simpleBasis Φ).sum_repr x

private lemma simpleCoord_map (i : SimpleIndex Φ) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ x, f x = simpleCoord Φ x i :=
  ⟨(Finsupp.lapply i).comp (simpleBasis Φ).repr.toLinearMap, fun _ => rfl⟩

private lemma simpleCoord_positive {a : (Φ.roots : Set V)} (ha : a.val ∈ positiveRoots Φ) :
    ∃ f : SimpleIndex Φ → ℕ, ∀ i, simpleCoord Φ a.val i = (f i : ℝ) := by
  classical
  obtain ⟨f, hf, he | he⟩ := (simpleBase Φ).exists_root_eq_sum_nat_or_neg a
  · refine ⟨fun i => f i.val, fun i => ?_⟩
    change a.val = ∑ j ∈ (simpleBase Φ).support, f j • j.val at he
    rw [← Finset.sum_coe_sort] at he
    have he' : a.val = ∑ j : SimpleIndex Φ, (f j.val : ℝ) • simpleBasis Φ j := by
      simpa only [simpleBasis_apply, Nat.cast_smul_eq_nsmul] using he
    rw [simpleCoord, he']
    simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finset_sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq']
  · exfalso
    change a.val = - ∑ j ∈ (simpleBase Φ).support, f j • j.val at he
    have hh : 0 ≤ inner ℝ Φ.positiveDirection
        (∑ j ∈ (simpleBase Φ).support, f j • j.val) := by
      rw [inner_sum]
      exact Finset.sum_nonneg (fun j hj => by
        rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
        exact mul_nonneg (Nat.cast_nonneg _) (simple_positive Φ hj).2.le)
    have ha' := ha.2
    rw [he, inner_neg_right] at ha'
    linarith

private lemma simpleCoord_root (a : (Φ.roots : Set V)) :
    ∃ f : SimpleIndex Φ → ℤ, ∀ i, simpleCoord Φ a.val i = (f i : ℝ) := by
  rcases pos_or_neg_pos Φ a.property with ha | ha
  · obtain ⟨f, hf⟩ := simpleCoord_positive Φ ha
    exact ⟨fun i => f i, fun i => by simpa using hf i⟩
  · obtain ⟨f, hf⟩ := simpleCoord_positive Φ (a := ⟨-a.val, ha.1⟩) ha
    refine ⟨fun i => -(f i : ℤ), fun i => ?_⟩
    have h := hf i
    change simpleCoord Φ (-a.val) i = _ at h
    rw [simpleCoord, map_neg, Finsupp.neg_apply] at h
    change ((simpleBasis Φ).repr a.val) i = _
    push_cast
    linarith

private lemma simple_inner_nonpos (i j : SimpleIndex Φ) (hij : i ≠ j) :
    inner ℝ i.val.val j.val.val ≤ 0 := by
  letI := rootPairing_crystallographic Φ
  letI := rootPairing_reduced Φ
  have h := (simpleBase Φ).pairingIn_le_zero_of_ne (i := i.val) (j := j.val)
    (fun h => hij (Subtype.ext h)) i.property j.property
  have h' : (rootPairing Φ).pairing i.val j.val ≤ 0 := by
    rw [← (rootPairing Φ).algebraMap_pairingIn ℤ]
    change ((↑((rootPairing Φ).pairingIn ℤ i.val j.val)) : ℝ) ≤ 0
    exact_mod_cast h
  rw [rootPairing_pairing, coroot, real_inner_smul_right] at h'
  exact nonpos_of_mul_nonpos_right h' (div_pos (by norm_num)
    (real_inner_self_pos.mpr (Φ.root_ne_zero _ j.val.property)))


private lemma simpleCoord_add (x y : V) (i : SimpleIndex Φ) :
    simpleCoord Φ (x + y) i = simpleCoord Φ x i + simpleCoord Φ y i := by
  simp [simpleCoord]

private lemma simpleCoord_sub (x y : V) (i : SimpleIndex Φ) :
    simpleCoord Φ (x - y) i = simpleCoord Φ x i - simpleCoord Φ y i := by
  simp [simpleCoord]

private lemma simpleCoord_smul (x : V) (c : ℝ) (i : SimpleIndex Φ) :
    simpleCoord Φ (c • x) i = c * simpleCoord Φ x i := by
  simp [simpleCoord]

private lemma simpleCoord_basis (i j : SimpleIndex Φ) :
    simpleCoord Φ i.val.val j = @ite ℝ (i = j) (Classical.propDecidable _) 1 0 := by
  classical
  rw [← simpleBasis_apply Φ i, simpleCoord, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> rfl

private lemma inner_simpleCoord_left (x y : V) :
    inner ℝ x y = ∑ i, simpleCoord Φ x i * inner ℝ i.val.val y := by
  nth_rw 1 [← simpleCoord_sum Φ x]
  simp only [sum_inner, real_inner_smul_left]

private def Dominant (x : V) : Prop :=
  ∀ i : SimpleIndex Φ, 0 ≤ inner ℝ x i.val.val

private lemma simpleCoord_pos_of_dominant {a : (Φ.roots : Set V)}
    (ha : a.val ∈ positiveRoots Φ) (hd : Dominant Φ a.val) :
    ∀ i, 0 < simpleCoord Φ a.val i := by
  classical
  letI := rootPairing_crystallographic Φ
  letI := rootPairing_reduced Φ
  letI := rootPairing_irreducible Φ
  obtain ⟨f, hf⟩ := simpleCoord_positive Φ ha
  have hnon (i : SimpleIndex Φ) : 0 ≤ simpleCoord Φ a.val i :=
    hf i ▸ Nat.cast_nonneg _
  have hex : ∃ i, 0 < simpleCoord Φ a.val i := by
    by_contra! h
    have hz (i : SimpleIndex Φ) : simpleCoord Φ a.val i = 0 :=
      le_antisymm (h i) (hnon i)
    have he := simpleCoord_sum Φ a.val
    simp only [hz, zero_smul, Finset.sum_const_zero] at he
    exact Φ.root_ne_zero _ a.property he.symm
  obtain ⟨i, hi⟩ := hex
  intro j
  refine (simpleBase Φ).induction_on_cartanMatrix
    (fun k => 0 < simpleCoord Φ a.val k) (i := i) (j := j) hi (fun k l hk hkl => ?_)
  by_contra! hl
  have hz := le_antisymm hl (hnon l)
  have hne : k ≠ l := by rintro rfl; linarith
  have hpair : (rootPairing Φ).pairing l.val k.val ≠ 0 :=
    fun h => hkl ((simpleBase Φ).cartanMatrix_apply_eq_zero_iff_pairing.mpr h)
  have hinner : inner ℝ k.val.val l.val.val ≠ 0 := by
    intro he
    apply hpair
    rw [rootPairing_pairing, coroot, real_inner_smul_right, real_inner_comm k.val.val l.val.val, he, mul_zero]
  have hlt := lt_of_le_of_ne (simple_inner_nonpos Φ k l hne) hinner
  have hsum : ∑ i, simpleCoord Φ a.val i * inner ℝ i.val.val l.val.val < 0 := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (SimpleIndex Φ)))]
    refine Finset.sum_lt_sum (fun m _ => ?_) ⟨k, Finset.mem_univ _, mul_neg_of_pos_of_neg hk hlt⟩
    by_cases hm : m = l
    · subst m
      rw [hz, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (hnon m) (simple_inner_nonpos Φ m l hm)
  rw [← inner_simpleCoord_left Φ] at hsum
  exact (not_lt_of_ge (hd l)) hsum

private lemma dominant_positive_pair {a b : (Φ.roots : Set V)}
    (ha : a.val ∈ positiveRoots Φ) (hda : Dominant Φ a.val) (hdb : Dominant Φ b.val) :
    0 < inner ℝ a.val b.val := by
  classical
  have hp := simpleCoord_pos_of_dominant Φ ha hda
  have he : ∃ i : SimpleIndex Φ, 0 < inner ℝ i.val.val b.val := by
    by_contra! h
    have hh (i : SimpleIndex Φ) : inner ℝ i.val.val b.val = 0 :=
      le_antisymm (h i) (by rw [real_inner_comm]; exact hdb i)
    have hz : inner ℝ b.val b.val = 0 := by
      rw [inner_simpleCoord_left Φ b.val b.val]
      simp [hh]
    exact Φ.root_ne_zero _ b.property (by simpa using hz)
  obtain ⟨i, hi⟩ := he
  rw [inner_simpleCoord_left Φ]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le ?_)
    ⟨i, Finset.mem_univ _, mul_pos (hp i) hi⟩
  rw [real_inner_comm]
  exact hdb j

private lemma reflect_increase {b : V} (hb : b ∈ positiveRoots Φ)
    (i : SimpleIndex Φ) (hi : inner ℝ b i.val.val < 0) :
    let c := rootReflection i.val.val b
    c ∈ positiveRoots Φ ∧ (∀ j, simpleCoord Φ b j ≤ simpleCoord Φ c j) ∧
      inner ℝ Φ.positiveDirection b < inner ℝ Φ.positiveDirection c := by
  classical
  dsimp
  let d := -(inner ℝ b (coroot i.val.val))
  have hd : 0 < d := by
    have h := mul_neg_of_pos_of_neg (div_pos (show (0 : ℝ) < 2 by norm_num)
      (real_inner_self_pos.mpr (Φ.root_ne_zero _ i.val.property))) hi
    simpa [d, coroot, real_inner_smul_right] using h
  have hc : rootReflection i.val.val b = b + d • i.val.val := by
    simp only [d, reflection_sub_coroot, ← sub_eq_add_neg, neg_smul]
  have hs : inner ℝ Φ.positiveDirection b <
      inner ℝ Φ.positiveDirection (rootReflection i.val.val b) := by
    rw [hc, inner_add_right, real_inner_smul_right]
    linarith [mul_pos hd (simple_positive Φ i.property).2]
  refine ⟨⟨Φ.reflects _ i.val.property _ hb.1, hb.2.trans hs⟩, fun j => ?_, hs⟩
  rw [hc, simpleCoord_add, simpleCoord_smul, simpleCoord_basis]
  split <;> simp [hd.le]

private lemma exists_dominant_above {a : V} (ha : a ∈ positiveRoots Φ) :
    ∃ b : (Φ.roots : Set V), b.val ∈ positiveRoots Φ ∧ Dominant Φ b.val ∧
      (∀ i, simpleCoord Φ a i ≤ simpleCoord Φ b.val i) ∧
      inner ℝ b.val b.val = inner ℝ a a := by
  classical
  let S := Φ.roots.filter (fun b => b ∈ positiveRoots Φ ∧
    (∀ i, simpleCoord Φ a i ≤ simpleCoord Φ b i) ∧ inner ℝ b b = inner ℝ a a)
  have hS : a ∈ S := Finset.mem_filter.mpr ⟨ha.1, ha, fun _ => le_rfl, rfl⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image S (inner ℝ Φ.positiveDirection) ⟨a, hS⟩
  obtain ⟨hbr, hbp, hba, hlen⟩ := Finset.mem_filter.mp hb
  refine ⟨⟨b, hbr⟩, hbp, fun i => ?_, hba, hlen⟩
  by_contra! hi
  let c := rootReflection i.val.val b
  obtain ⟨hcp, hbc, hc⟩ := reflect_increase Φ hbp i hi
  have hlen' : inner ℝ c c = inner ℝ b b :=
    (Submodule.span ℝ {i.val.val})ᗮ.reflection.inner_map_map b b
  exact (not_lt_of_ge (hmax c (Finset.mem_filter.mpr ⟨hcp.1, hcp,
    fun j => (hba j).trans (hbc j), hlen'.trans hlen⟩))) hc

private lemma positiveRoots_nonempty : (positiveRoots Φ).Nonempty := by
  obtain ⟨a, ha⟩ := Φ.nonempty
  rcases pos_or_neg_pos Φ ha with hp | hp
  · exact ⟨_, hp⟩
  · exact ⟨_, hp⟩

private lemma exists_highest_root :
    ∃ θ : (Φ.roots : Set V), θ.val ∈ positiveRoots Φ ∧ Dominant Φ θ.val ∧
      (∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i) ∧
      (∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val) := by
  classical
  letI := rootPairing_crystallographic Φ
  let S := Φ.roots.filter (· ∈ positiveRoots Φ)
  obtain ⟨a, ha⟩ := positiveRoots_nonempty Φ
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image S (inner ℝ Φ.positiveDirection)
    ⟨a, Finset.mem_filter.mpr ⟨ha.1, ha⟩⟩
  obtain ⟨htr, htp⟩ := Finset.mem_filter.mp ht
  let θ : (Φ.roots : Set V) := ⟨t, htr⟩
  have hd : Dominant Φ t := by
    intro i
    by_contra! hi
    obtain ⟨hcp, _, hc⟩ := reflect_increase Φ htp i hi
    exact (not_lt_of_ge (hmax _ (Finset.mem_filter.mpr ⟨hcp.1, hcp⟩))) hc
  have hdom (b : (Φ.roots : Set V)) (hbp : b.val ∈ positiveRoots Φ) (hb : Dominant Φ b.val) :
      ∀ i, simpleCoord Φ b.val i ≤ simpleCoord Φ θ.val i := by
    by_cases hne : θ = b
    · simp [hne]
    have hh := dominant_positive_pair Φ (a := θ) (b := b) htp hd hb
    have hpair : 0 < (rootPairing Φ).pairingIn ℤ θ b := by
      rw [← Int.cast_pos (R := ℝ)]
      change 0 < algebraMap ℤ ℝ ((rootPairing Φ).pairingIn ℤ θ b)
      rw [RootPairing.algebraMap_pairingIn, rootPairing_pairing, coroot, real_inner_smul_right]
      exact mul_pos (div_pos (by norm_num)
        (real_inner_self_pos.mpr (Φ.root_ne_zero _ b.property))) hh
    obtain ⟨c, hc⟩ := (rootPairing Φ).root_sub_root_mem_of_pairingIn_pos hpair hne
    change c.val = t - b.val at hc
    have hcp : c.val ∈ positiveRoots Φ := by
      refine ⟨c.property, ?_⟩
      have h := hmax b.val (Finset.mem_filter.mpr ⟨b.property, hbp⟩)
      have hn := Φ.regular _ c.property
      rw [hc, inner_sub_right] at hn ⊢
      exact lt_of_le_of_ne (sub_nonneg.mpr h) hn.symm
    obtain ⟨f, hf⟩ := simpleCoord_positive Φ hcp
    intro i
    have h : 0 ≤ simpleCoord Φ c.val i := hf i ▸ Nat.cast_nonneg _
    rw [hc, simpleCoord_sub] at h
    exact sub_nonneg.mp h
  refine ⟨θ, htp, hd, fun a ha i => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hbp, hbd, hab, _⟩ := exists_dominant_above Φ ha
    exact (hab i).trans (hdom b hbp hbd i)
  · have hpos (a : V) (ha : a ∈ positiveRoots Φ) : inner ℝ a a ≤ inner ℝ t t := by
      obtain ⟨b, hbp, hbd, _, hlen⟩ := exists_dominant_above Φ ha
      have hh : 0 ≤ inner ℝ (t - b.val) b.val := by
        rw [inner_simpleCoord_left Φ]
        refine Finset.sum_nonneg (fun i _ => mul_nonneg ?_ ?_)
        · rw [simpleCoord_sub]
          exact sub_nonneg.mpr (hdom b hbp hbd i)
        · rw [real_inner_comm]
          exact hbd i
      have hn : 0 ≤ inner ℝ (t - b.val) (t - b.val) := real_inner_self_nonneg
      rw [inner_sub_left] at hh
      simp only [inner_sub_left, inner_sub_right] at hn
      rw [real_inner_comm t b.val, hlen] at hn
      rw [hlen] at hh
      linarith
    rcases pos_or_neg_pos Φ ha with hp | hp
    · exact hpos a hp
    · simpa using hpos (-a) hp

private lemma baseAlcove_simple {θ : V} (hθ : θ ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ i) (x : V) :
    x ∈ baseAlcove Φ ↔ (∀ i : SimpleIndex Φ, 0 < inner ℝ x i.val.val) ∧ inner ℝ x θ < 1 := by
  classical
  constructor
  · intro hx
    exact ⟨fun i => (hx _ (simple_positive Φ i.property)).1, (hx θ hθ).2⟩
  · intro ⟨hs, ht⟩ a ha
    obtain ⟨f, hf⟩ := simpleCoord_positive Φ (a := ⟨a, ha.1⟩) ha
    have hn (i : SimpleIndex Φ) : 0 ≤ simpleCoord Φ a i := hf i ▸ Nat.cast_nonneg _
    have hex : ∃ i, 0 < simpleCoord Φ a i := by
      by_contra! h
      have hz (i : SimpleIndex Φ) : simpleCoord Φ a i = 0 := le_antisymm (h i) (hn i)
      have hh := simpleCoord_sum Φ a
      simp only [hz, zero_smul, Finset.sum_const_zero] at hh
      exact Φ.root_ne_zero _ ha.1 hh.symm
    obtain ⟨i, hi⟩ := hex
    rw [real_inner_comm a x, inner_simpleCoord_left Φ]
    constructor
    · exact Finset.sum_pos' (fun j _ => mul_nonneg (hn j)
        (by rw [real_inner_comm]; exact (hs j).le))
        ⟨i, Finset.mem_univ _, mul_pos hi (by rw [real_inner_comm]; exact hs i)⟩
    · apply lt_of_le_of_lt _ ht
      rw [real_inner_comm θ x, inner_simpleCoord_left Φ]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hhigh _ ha j)
        (by rw [real_inner_comm]; exact (hs j).le))



private noncomputable def rootAverage (S : Finset V) : V →ₗ[ℝ] V :=
  ∑ a ∈ S, (InnerProductSpace.rankOne ℝ (coroot a) a).toLinearMap

private lemma rootAverage_apply (S : Finset V) (x : V) :
    rootAverage S x = ∑ a ∈ S, inner ℝ a x • coroot a := by
  simp [rootAverage, LinearMap.sum_apply]

private lemma rootAverage_symmetric (S : Finset V) (x y : V) :
    inner ℝ (rootAverage S x) y = inner ℝ x (rootAverage S y) := by
  classical
  simp only [rootAverage_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    coroot]
  apply Finset.sum_congr rfl
  intro a ha
  rw [real_inner_comm a x]
  ring

private lemma rootAverage_reflect (S : Finset V)
    (hS : ∀ b ∈ Φ.roots, ∀ a ∈ S, rootReflection b a ∈ S)
    {b : V} (hb : b ∈ Φ.roots) (x : V) :
    rootAverage S (rootReflection b x) = rootReflection b (rootAverage S x) := by
  classical
  let w : weylGroup Φ := ⟨rootReflection b, Subgroup.subset_closure ⟨b, hb, rfl⟩⟩
  simp only [rootAverage_apply, map_sum, map_smul]
  refine (Finset.sum_bij (fun a _ => rootReflection b a) (fun a ha => hS b hb a ha)
    (fun a _ c _ h => (rootReflection b).injective h)
    (fun a ha => ⟨rootReflection b a, hS b hb a ha, rootReflection_sq b a⟩)
    (fun a _ => ?_)).symm
  rw [← reflect_coroot b a]
  exact congrArg (fun t : ℝ => t • rootReflection b (coroot a)) (weyl_inner Φ w a x).symm

private lemma rootAverage_root_eigen (S : Finset V)
    (hS : ∀ b ∈ Φ.roots, ∀ a ∈ S, rootReflection b a ∈ S)
    {a : V} (ha : a ∈ Φ.roots) :
    rootAverage S a = (inner ℝ (rootAverage S a) (coroot a) / 2) • a := by
  have hh := rootAverage_reflect Φ S hS ha a
  rw [reflection_sub_coroot, coroot_pair_self (Φ.root_ne_zero _ ha), two_smul,
    show a - (a + a) = -a by abel, map_neg, reflection_sub_coroot] at hh
  have ht : (2 : ℝ) • rootAverage S a = inner ℝ (rootAverage S a) (coroot a) • a := by
    rw [two_smul]
    calc
      rootAverage S a + rootAverage S a =
          rootAverage S a - (-rootAverage S a) := by rw [sub_neg_eq_add]
      _ = _ := by rw [hh]; abel
  calc
    rootAverage S a = (2 : ℝ)⁻¹ • ((2 : ℝ) • rootAverage S a) := by
      rw [inv_smul_smul₀ (by norm_num)]
    _ = _ := by rw [ht, smul_smul, div_eq_inv_mul]

private lemma rootAverage_eq_smul_id (S : Finset V)
    (hS : ∀ b ∈ Φ.roots, ∀ a ∈ S, rootReflection b a ∈ S)
    {a : V} (ha : a ∈ Φ.roots) :
    rootAverage S = (inner ℝ (rootAverage S a) (coroot a) / 2) • LinearMap.id := by
  classical
  let c (b : V) := inner ℝ (rootAverage S b) (coroot b) / 2
  have hroot (b : V) (hb : b ∈ Φ.roots) : rootAverage S b = c b • b :=
    rootAverage_root_eigen Φ S hS hb
  let T : Set V := {b | b ∈ Φ.roots ∧ c b = c a}
  have hT : T = (Φ.roots : Set V) := by
    refine Φ.irreducible T (fun _ h => h.1) ⟨a, ha, rfl⟩ ?_
    intro b hb d hd
    have hb' : c b = c a := hb.2
    have hd' : c d ≠ c a := fun h => hd.2 ⟨hd.1, h⟩
    have hh := rootAverage_symmetric S b d
    rw [hroot b hb.1, hroot d hd.1, real_inner_smul_left, real_inner_smul_right] at hh
    have hn : c b ≠ c d := fun h => hd' (h.symm.trans hb')
    by_contra hz
    exact hn (mul_right_cancel₀ hz hh)
  change rootAverage S = c a • LinearMap.id
  apply LinearMap.ext_on Φ.spans
  intro b hb
  change rootAverage S b = c a • b
  have h : b ∈ T := hT ▸ hb
  rw [hroot b hb, h.2]

private lemma trace_rootAverage (S : Finset V) (hS : S ⊆ Φ.roots) :
    LinearMap.trace ℝ V (rootAverage S) = 2 * (S.card : ℝ) := by
  classical
  simp only [rootAverage, map_sum, InnerProductSpace.trace_rankOne]
  calc
    (∑ a ∈ S, inner ℝ a (coroot a)) = ∑ _ ∈ S, (2 : ℝ) :=
      Finset.sum_congr rfl (fun a ha => coroot_pair_self (Φ.root_ne_zero a (hS ha)))
    _ = _ := by simp [mul_comm]

private noncomputable def positiveFinset : Finset V := by
  classical
  exact Φ.roots.filter (· ∈ positiveRoots Φ)

private lemma mem_positiveFinset {a : V} : a ∈ positiveFinset Φ ↔ a ∈ positiveRoots Φ := by
  classical
  simp only [positiveFinset, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

private lemma sum_roots_eq_double (f : V → V) (hf : ∀ a, f (-a) = f a) :
    ∑ a ∈ Φ.roots, f a = (2 : ℝ) • ∑ a ∈ positiveFinset Φ, f a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Φ.roots (· ∈ positiveRoots Φ)]
  rw [two_smul]
  congr 1
  refine (Finset.sum_bij (fun a _ => -a) (fun a ha => ?_)
    (fun a _ b _ h => neg_injective h) (fun b hb => ?_) (fun a _ => (hf a).symm)).symm
  · have hp := (mem_positiveFinset Φ).mp ha
    refine Finset.mem_filter.mpr ⟨neg_mem_roots Φ hp.1, ?_⟩
    intro hn
    have hh := hn.2
    rw [inner_neg_right] at hh
    linarith [hp.2]
  · obtain ⟨hbr, hbn⟩ := Finset.mem_filter.mp hb
    refine ⟨-b, ?_, neg_neg b⟩
    exact (mem_positiveFinset Φ).mpr ((pos_or_neg_pos Φ hbr).resolve_left hbn)

private lemma rootAverage_double (x : V) :
    rootAverage Φ.roots x = (2 : ℝ) • rootAverage (positiveFinset Φ) x := by
  rw [rootAverage_apply, rootAverage_apply]
  apply sum_roots_eq_double Φ
  intro a
  rw [inner_neg_left, coroot_neg, neg_smul_neg]

private lemma positiveAverage_eq_smul (x : V) :
    rootAverage (positiveFinset Φ) x =
      ((Φ.roots.card : ℝ) / (Module.finrank ℝ V : ℝ)) • x := by
  obtain ⟨a, ha⟩ := Φ.nonempty
  have he := rootAverage_eq_smul_id Φ Φ.roots Φ.reflects ha
  have hc (b : V) : rootAverage Φ.roots b =
      (inner ℝ (rootAverage Φ.roots a) (coroot a) / 2) • b := by
    exact DFunLike.congr_fun he b
  have ht := trace_rootAverage Φ Φ.roots (fun _ h => h)
  rw [he, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  haveI : Nontrivial V := ⟨⟨a, 0, Φ.root_ne_zero a ha⟩⟩
  have hr : (Module.finrank ℝ V : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hl : inner ℝ (rootAverage Φ.roots a) (coroot a) / 2 =
      2 * ((Φ.roots.card : ℝ) / (Module.finrank ℝ V : ℝ)) := by
    apply (eq_div_iff hr).mpr at ht
    convert ht using 1 <;> ring
  have hh := hc x
  rw [rootAverage_double Φ, hl, mul_smul] at hh
  exact (smul_right_injective V (show (2 : ℝ) ≠ 0 by norm_num)) hh


private noncomputable def rhoDual : V :=
  (1 / 2 : ℝ) • ∑ a ∈ positiveFinset Φ, coroot a

private lemma nonnegative_rootCoords {a : (Φ.roots : Set V)}
    (ha : a.val ∈ positiveRoots Φ) (i : SimpleIndex Φ) : 0 ≤ simpleCoord Φ a.val i := by
  obtain ⟨f, hf⟩ := simpleCoord_positive Φ ha
  rw [hf]
  exact Nat.cast_nonneg _

private lemma simple_reflect_other_pos (i : SimpleIndex Φ) {a : V}
    (ha : a ∈ positiveRoots Φ) (hne : a ≠ i.val.val) :
    rootReflection i.val.val a ∈ positiveRoots Φ := by
  classical
  have hsome : ∃ j : SimpleIndex Φ, j ≠ i ∧ 0 < simpleCoord Φ a j := by
    by_contra! hh
    have hz (j : SimpleIndex Φ) (hj : j ≠ i) : simpleCoord Φ a j = 0 :=
      le_antisymm (hh j hj) (nonnegative_rootCoords Φ (a := ⟨a, ha.1⟩) ha j)
    have he : ∑ j, simpleCoord Φ a j • j.val.val = simpleCoord Φ a i • i.val.val := by
      refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
      rw [hz j hj, zero_smul]
    have h := (simpleCoord_sum Φ a).symm.trans he
    rcases Φ.reduced _ i.val.property _ (h ▸ ha.1) with h₁ | h₁
    · exact hne (by simpa [h₁] using h)
    · have he' : a = -i.val.val := by simpa [h₁] using h
      have hp := ha.2
      rw [he', inner_neg_right] at hp
      linarith [(simple_positive Φ i.property).2]
  obtain ⟨j, hji, hj⟩ := hsome
  let b := rootReflection i.val.val a
  have hb : b ∈ Φ.roots := Φ.reflects _ i.val.property _ ha.1
  have hc : simpleCoord Φ b j = simpleCoord Φ a j := by
    dsimp [b]
    rw [reflection_sub_coroot, simpleCoord_sub, simpleCoord_smul, simpleCoord_basis]
    simp [Ne.symm hji]
  rcases pos_or_neg_pos Φ hb with hp | hp
  · exact hp
  · have hn := nonnegative_rootCoords Φ (a := ⟨-b, hp.1⟩) hp j
    change 0 ≤ simpleCoord Φ (-b) j at hn
    simp only [simpleCoord, map_neg, Finsupp.neg_apply, neg_nonneg] at hn
    change simpleCoord Φ b j ≤ 0 at hn
    exact False.elim ((not_le_of_gt (hc.symm ▸ hj)) hn)

private lemma reflect_inner_root (a : V) (ha : a ≠ 0) (x : V) :
    inner ℝ (rootReflection a x) a = -inner ℝ x a := by
  rw [rootReflection_formula, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _]
  · ring
  · exact (real_inner_self_pos.mpr ha).ne'

private lemma rhoDual_pair_simple (i : SimpleIndex Φ) :
    inner ℝ (rhoDual Φ) i.val.val = 1 := by
  classical
  let s : V := i.val.val
  let f (a : V) := inner ℝ (coroot a) s
  let S := (positiveFinset Φ).erase s
  have hs : s ∈ positiveFinset Φ := (mem_positiveFinset Φ).mpr (simple_positive Φ i.property)
  have hss : inner ℝ s (coroot s) = 2 := coroot_pair_self (Φ.root_ne_zero _ i.val.property)
  have hS (a : V) (ha : a ∈ S) : rootReflection s a ∈ S := by
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp ha
    apply Finset.mem_erase.mpr
    refine ⟨?_, (mem_positiveFinset Φ).mpr
      (simple_reflect_other_pos Φ i ((mem_positiveFinset Φ).mp hp) hne)⟩
    intro h
    have he : rootReflection s s = -s := by
      rw [reflection_sub_coroot, hss, two_smul]
      abel
    have hh := congrArg (rootReflection s) h
    rw [rootReflection_sq, he] at hh
    have hpos := ((mem_positiveFinset Φ).mp hp).2
    rw [hh, inner_neg_right] at hpos
    linarith [(simple_positive Φ i.property).2]
  have hsum : ∑ a ∈ S, f a = 0 := by
    have hbij : ∑ a ∈ S, (-f a) = ∑ a ∈ S, f a := by
      refine Finset.sum_bij (fun a _ => rootReflection s a) hS
        (fun a _ b _ h => (rootReflection s).injective h)
        (fun b hb => ⟨rootReflection s b, hS b hb, rootReflection_sq s b⟩) ?_
      intro a _
      dsimp only [f]
      rw [← reflect_coroot, reflect_inner_root s (Φ.root_ne_zero _ i.val.property)]
    rw [Finset.sum_neg_distrib] at hbij
    linarith
  have htotal := Finset.sum_erase_add (f := f) (s := positiveFinset Φ) hs
  change (∑ a ∈ S, f a) + f s = ∑ a ∈ positiveFinset Φ, f a at htotal
  rw [hsum, zero_add] at htotal
  rw [rhoDual, real_inner_smul_left, sum_inner]
  change 1 / 2 * (∑ a ∈ positiveFinset Φ, f a) = 1
  rw [← htotal, show f s = 2 by exact (real_inner_comm s (coroot s)).trans hss]
  norm_num

private lemma rhoDual_pair_coord (a : V) :
    inner ℝ (rhoDual Φ) a = ∑ i, simpleCoord Φ a i := by
  rw [real_inner_comm a (rhoDual Φ), inner_simpleCoord_left Φ]
  simp only [real_inner_comm (rhoDual Φ), rhoDual_pair_simple, mul_one]

private lemma rhoDual_integral (a : V) (ha : a ∈ Φ.roots) :
    ∃ n : ℤ, inner ℝ (rhoDual Φ) a = n := by
  classical
  obtain ⟨f, hf⟩ := simpleCoord_root Φ ⟨a, ha⟩
  exact ⟨∑ i, f i, by simpa [rhoDual_pair_coord, hf]⟩

private lemma highest_pairing {θ : (Φ.roots : Set V)} (hd : Dominant Φ θ.val)
    (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val)
    {a : V} (ha : a ∈ positiveRoots Φ) (hne : a ≠ θ.val) :
    inner ℝ a (coroot θ.val) = 0 ∨ inner ℝ a (coroot θ.val) = 1 := by
  have hn : 0 ≤ inner ℝ a θ.val := by
    rw [inner_simpleCoord_left Φ]
    refine Finset.sum_nonneg (fun i _ => mul_nonneg
      (nonnegative_rootCoords Φ (a := ⟨a, ha.1⟩) ha i) ?_)
    rw [real_inner_comm θ.val i.val.val]
    exact hd i
  have ht : 0 < inner ℝ θ.val θ.val := real_inner_self_pos.mpr (Φ.root_ne_zero _ θ.property)
  have hh : 2 * inner ℝ a θ.val < 2 * inner ℝ θ.val θ.val := by
    have h := real_inner_self_pos.mpr (sub_ne_zero.mpr hne :
      a - θ.val ≠ 0)
    simp only [inner_sub_left, inner_sub_right] at h
    rw [real_inner_comm a θ.val] at h
    linarith [hmax _ ha.1]
  obtain ⟨n, hn'⟩ := coroot_integral Φ θ.property ha.1
  rw [real_inner_comm a (coroot θ.val)] at hn'
  have h : 0 ≤ inner ℝ a (coroot θ.val) ∧ inner ℝ a (coroot θ.val) < 2 := by
    rw [coroot, real_inner_smul_right, div_mul_eq_mul_div]
    exact ⟨div_nonneg (by linarith) ht.le, (div_lt_iff₀ ht).2 hh⟩
  rw [hn'] at h ⊢
  have h₁ : 0 ≤ n := by exact_mod_cast h.1
  have h₂ : n < 2 := by exact_mod_cast h.2
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp

private lemma highest_pairing_sum {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val) :
    (Φ.roots.card : ℝ) / (Module.finrank ℝ V : ℝ) = inner ℝ (rhoDual Φ) θ.val + 1 := by
  classical
  let t := θ.val
  let P := positiveFinset Φ
  have ht : t ∈ P := (mem_positiveFinset Φ).2 hθ
  have hself : inner ℝ t (coroot t) = 2 := coroot_pair_self (Φ.root_ne_zero _ θ.property)
  have heq := congrArg (fun v => inner ℝ v (coroot t)) (positiveAverage_eq_smul Φ t)
  simp only [rootAverage_apply, sum_inner, real_inner_smul_left, hself] at heq
  have term (a : V) : inner ℝ a t * inner ℝ (coroot a) (coroot t) =
      inner ℝ a (coroot t) * inner ℝ (coroot a) t := by
    rw [show coroot t = (2 / inner ℝ t t) • t from rfl, real_inner_smul_right, real_inner_smul_right]
    ring
  have hzero (a : V) (h : inner ℝ a (coroot t) = 0) : inner ℝ (coroot a) t = 0 := by
    have hn : 0 < 2 / inner ℝ t t :=
      div_pos (by norm_num) (real_inner_self_pos.mpr (Φ.root_ne_zero _ θ.property))
    rw [show coroot t = (2 / inner ℝ t t) • t from rfl, real_inner_smul_right] at h
    rw [coroot, real_inner_smul_left, (mul_eq_zero.mp h).resolve_left hn.ne', mul_zero]
  have hrest : (∑ a ∈ P.erase t, inner ℝ a t * inner ℝ (coroot a) (coroot t)) =
      ∑ a ∈ P.erase t, inner ℝ (coroot a) t := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [term]
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
    rcases highest_pairing Φ hd hmax ((mem_positiveFinset Φ).1 ha) hne with h | h
    · rw [h, hzero a h, mul_zero]
    · rw [h, one_mul]
  change (∑ a ∈ P, inner ℝ a t * inner ℝ (coroot a) (coroot t)) = _ at heq
  rw [← Finset.sum_erase_add (s := P) (f := fun a => inner ℝ a t * inner ℝ (coroot a) (coroot t)) ht] at heq
  change (∑ a ∈ P.erase t, inner ℝ a t * inner ℝ (coroot a) (coroot t)) +
    inner ℝ t t * inner ℝ (coroot t) (coroot t) = _ at heq
  rw [hrest, term, hself, real_inner_comm t (coroot t), hself] at heq
  rw [rhoDual, real_inner_smul_left, sum_inner]
  change _ = (1 / 2 : ℝ) * (∑ a ∈ P, inner ℝ (coroot a) t) + 1
  rw [← Finset.sum_erase_add (s := P) (f := fun a => inner ℝ (coroot a) t) ht]
  change _ = 1 / 2 * ((∑ a ∈ P.erase t, inner ℝ (coroot a) t) + inner ℝ (coroot t) t) + 1
  rw [real_inner_comm t (coroot t), hself]
  linarith

private lemma coxeterNumber_highest {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val) :
    (coxeterNumber Φ : ℝ) = inner ℝ (rhoDual Φ) θ.val + 1 ∧
      (Φ.roots.card : ℝ) / (Module.finrank ℝ V : ℝ) = (coxeterNumber Φ : ℝ) := by
  classical
  obtain ⟨f, hf⟩ := simpleCoord_positive Φ hθ
  let h : ℕ := (∑ i, f i) + 1
  have hrhop : inner ℝ (rhoDual Φ) θ.val + 1 = (h : ℝ) := by
    rw [rhoDual_pair_coord]
    simp [h, hf]
  have he := (highest_pairing_sum Φ hθ hd hmax).trans hrhop
  haveI : Nontrivial V := ⟨⟨θ.val, 0, Φ.root_ne_zero _ θ.property⟩⟩
  have hn := Module.finrank_pos (R := ℝ) (M := V)
  have hn' : (Module.finrank ℝ V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard : Φ.roots.card = h * Module.finrank ℝ V := by exact_mod_cast (div_eq_iff hn').mp he
  have hc : coxeterNumber Φ = h := by
    simp [coxeterNumber, hcard, hn.ne']
  exact ⟨by rw [hc, hrhop], by rw [hc, he]⟩

private lemma coxeter_rhoDual_mem {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val) :
    (coxeterNumber Φ : ℝ) • rhoDual Φ ∈ corootLattice Φ := by
  classical
  rw [← (coxeterNumber_highest Φ hθ hd hmax).2, ← positiveAverage_eq_smul Φ,
    rootAverage_apply]
  apply Submodule.sum_mem
  intro a ha
  have har := ((mem_positiveFinset Φ).1 ha).1
  obtain ⟨n, hn⟩ := rhoDual_integral Φ a har
  rw [real_inner_comm (rhoDual Φ) a, hn, Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, har, rfl⟩)



private lemma translate_regular {x rho : V}
    (hx : x ∈ arrangementComplement Φ Set.univ)
    (hrho : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ rho a = k) :
    x + rho ∈ arrangementComplement Φ Set.univ := by
  intro a ha k _ he
  obtain ⟨b, hb⟩ := hrho a ha.1
  apply hx a ha (k - b) trivial
  push_cast
  rw [inner_add_left, hb] at he
  linarith

private def translateHomeomorph (rho : V) : V ≃ₜ V where
  toFun x := x + rho
  invFun x := x - rho
  left_inv x := add_sub_cancel_right x rho
  right_inv x := sub_add_cancel x rho
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

private lemma translateHomeomorph_complement (rho : V)
    (hrho : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ rho a = k) :
    translateHomeomorph rho '' arrangementComplement Φ Set.univ =
      arrangementComplement Φ Set.univ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact translate_regular Φ hx hrho
  · intro x hx
    have hneg : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ (-rho) a = k := by
      intro a ha
      obtain ⟨k, hk⟩ := hrho a ha
      exact ⟨-k, by simp [hk]⟩
    exact ⟨x - rho, by simpa only [sub_eq_add_neg] using translate_regular Φ hx hneg,
      sub_add_cancel _ _⟩

private lemma translate_base_isAlcove (rho : V)
    (hrho : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ rho a = k) :
    translateHomeomorph rho '' baseAlcove Φ ∈ regions Φ Set.univ := by
  obtain ⟨x, hx, he⟩ := baseAlcove_isAlcove Φ
  refine ⟨translateHomeomorph rho x, translate_regular Φ hx hrho, ?_⟩
  rw [← he]
  have hh := (translateHomeomorph rho).image_connectedComponentIn hx
  rw [translateHomeomorph_complement Φ rho hrho] at hh
  exact hh.symm

private lemma exists_sommers_shift (walls : Set (V × ℤ)) (rho : V)
    (hrho : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ rho a = k)
    (hhrho : (coxeterNumber Φ : ℝ) • rho ∈ corootLattice Φ)
    (hsom : ∀ y, y ∈ sommers walls ↔ y + rho ∈ scaled (shiModulus Φ) (baseAlcove Φ))
    (htile : Function.Surjective (tileAlcove Φ)) :
    ∃ shift : AffineWeyl Φ, ∀ y, y ∈ sommers walls ↔
      affineApply Φ shift y ∈ scaled (shiModulus Φ) (baseAlcove Φ) := by
  have hneg : ∀ a ∈ Φ.roots, ∃ k : ℤ, inner ℝ (-rho) a = k := by
    intro a ha
    obtain ⟨k, hk⟩ := hrho a ha
    exact ⟨-k, by simp [hk]⟩
  obtain ⟨g, hge⟩ := htile ⟨_, translate_base_isAlcove Φ (-rho) hneg⟩
  have he : affineTile Φ (baseAlcove Φ) g = (fun x => x + -rho) '' baseAlcove Φ :=
    congrArg Subtype.val hge
  let u := g.1.val.symm
  let p := shiModulus Φ
  let h := (coxeterNumber Φ : ℝ)
  let t : V := u (-(h • rho) - (p : ℝ) • g.2.val)
  have ht : t ∈ corootLattice Φ := by
    apply weyl_corootLattice Φ g.1⁻¹
    apply (corootLattice Φ).sub_mem ((corootLattice Φ).neg_mem hhrho)
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact (corootLattice Φ).smul_mem p g.2.property
  let shift : AffineWeyl Φ := (g.1⁻¹, ⟨t, ht⟩)
  refine ⟨shift, fun y => ?_⟩
  have hu : ∀ z, z ∈ baseAlcove Φ ↔ u (z + -rho - g.2.val) ∈ baseAlcove Φ := by
    intro z
    change z ∈ baseAlcove Φ ↔ affineUnapply Φ g (z + -rho) ∈ baseAlcove Φ
    rw [← affineTile_mem_iff Φ, he]
    refine ⟨fun hz => ⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨v, hv, hvz⟩
    exact (add_right_cancel hvz) ▸ hv
  have hp : (p : ℝ) = h + 1 := by simp [p, h, shiModulus]
  have hpt (z : V) :
      affineApply Φ shift ((p : ℝ) • z - rho) =
        (p : ℝ) • u (z + -rho - g.2.val) := by
    change u ((p : ℝ) • z - rho) + u (-(h • rho) - (p : ℝ) • g.2.val) = _
    have hh : ((p : ℝ) • z - rho) + (-(h • rho) - (p : ℝ) • g.2.val) =
        (p : ℝ) • (z + -rho - g.2.val) := by
      rw [hp]
      module
    simpa only [map_add, map_smul] using congrArg (fun v : V => u v) hh
  rw [hsom]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hz' : y = (p : ℝ) • z - rho := (sub_eq_iff_eq_add.mpr hzy).symm
    exact ⟨u (z + -rho - g.2.val), (hu z).1 hz, hz' ▸ (hpt z).symm⟩
  · rintro ⟨z, hz, hzy⟩
    obtain ⟨v, hv, hvz⟩ : ∃ v ∈ baseAlcove Φ, u (v + -rho - g.2.val) = z := by
      refine ⟨g.1.val z + g.2.val + rho, ?_, ?_⟩
      · apply (hu _).2
        simpa [u, add_assoc] using hz
      · simp [u, add_assoc]
    change (p : ℝ) • z = affineApply Φ shift y at hzy
    have he' : affineApply Φ shift ((p : ℝ) • v - rho) = affineApply Φ shift y := by
      rw [hpt, hvz, hzy]
    have hy' := (Function.LeftInverse.injective (affine_unapply_apply Φ shift)) he'
    exact ⟨v, hv, by rw [← hy', sub_add_cancel]⟩



private lemma crossing_xor {b x y : V}
    (hb : b ∈ arrangementComplement Φ Set.univ)
    (hx : x ∈ arrangementComplement Φ Set.univ)
    (hy : y ∈ arrangementComplement Φ Set.univ) (p : WallIndex Φ) :
    p ∈ crossingWalls Φ x y ↔
      (p ∈ crossingWalls Φ b x ∧ p ∉ crossingWalls Φ b y) ∨
      (p ∉ crossingWalls Φ b x ∧ p ∈ crossingWalls Φ b y) := by
  simp only [crossingWalls, Set.mem_setOf_eq]
  rcases lt_or_gt_of_ne (wallHeight_ne Φ hb p) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (wallHeight_ne Φ hx p) with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne (wallHeight_ne Φ hy p) with h₃ | h₃ <;>
    simp [mul_neg_iff, h₁, h₁.not_gt, h₂, h₂.not_gt, h₃, h₃.not_gt]

private lemma descent_iff_single {R : ShiRegion Φ} {b x y : V} (hb : b ∈ baseAlcove Φ)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hy : y ∈ arrangementComplement Φ Set.univ) (hyR : y ∈ (R : Set V)) :
    descent Φ R (withinAt Φ R x hx hxR) (withinAt Φ R y hy hyR) ↔
      ∃ p ∈ crossingWalls Φ b x, crossingWalls Φ x y = {p} := by
  constructor
  · rintro ⟨⟨a, k⟩, hp, he⟩
    change separatorSet Φ (alcoveAt Φ y hy) = separatorSet Φ (alcoveAt Φ x hx) \ {(a, k)} at he
    let p : WallIndex Φ := (⟨a, hp.1⟩, k)
    have hpx : p ∈ crossingWalls Φ b x :=
      (separatorSet_iff_crossing Φ hb hx p).1 hp
    refine ⟨p, hpx, Set.ext (fun q => ?_)⟩
    have hs (q : WallIndex Φ) : q ∈ crossingWalls Φ b y ↔
        q ∈ crossingWalls Φ b x ∧ q ≠ p := by
      rw [← separatorSet_iff_crossing Φ hb hy, ← separatorSet_iff_crossing Φ hb hx]
      change (q.1.val, q.2) ∈ separatorSet Φ (alcoveAt Φ y hy) ↔ _
      rw [he]
      refine and_congr_right (fun _ => ?_)
      apply not_congr
      change (q.1.val, q.2) = (a, k) ↔ q = p
      constructor
      · intro h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun v : V × ℤ => v.2) h)
      · intro h
        simpa [p] using congrArg (fun v : WallIndex Φ => (v.1.val, v.2)) h
    rw [crossing_xor Φ (mem_baseAlcove_complement Φ hb) hx hy, hs]
    by_cases hq : q = p
    · subst q
      simp [hpx]
    · simp [hq]
  · rintro ⟨p, hp, he⟩
    have hpx := (separatorSet_iff_crossing Φ hb hx p).2 hp
    rcases adjacent_separatorSets Φ hb hx hy p he with h | h
    · exact ⟨_, h⟩
    · rw [h.2] at hpx
      exact False.elim (hpx.2 rfl)

private lemma same_region_of_nonShi_crossing {R : ShiRegion Φ} {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hy : y ∈ arrangementComplement Φ Set.univ)
    (h : ∀ p ∈ crossingWalls Φ x y, p.2 ≠ 0 ∧ p.2 ≠ 1) :
    y ∈ (R : Set V) := by
  obtain ⟨z, hz, hr⟩ := R.2
  have he : (R : Set V) = signCell Φ {0, 1} x := by
    have hxc : x ∈ arrangementComplement Φ ({0, 1} : Set ℤ) :=
      complement_mono Φ (Set.subset_univ _) hx
    change connectedComponentIn _ z = (R : Set V) at hr
    rw [← hr, connectedComponentIn_eq (hr ▸ hxR), region_eq_signCell Φ _ hxc]
  rw [he]
  intro a ha k hk
  let p : WallIndex Φ := (⟨a, ha⟩, k)
  have hn : p ∉ crossingWalls Φ x y := by
    intro hp
    obtain ⟨h₀, h₁⟩ := h p hp
    rcases (show k = 0 ∨ k = 1 by simpa using hk) with h₀' | h₁'
    · exact h₀ h₀'
    · exact h₁ h₁'
  have hneq := wallHeight_ne Φ hy p
  change ¬ wallHeight Φ p x * wallHeight Φ p y < 0 at hn
  change (inner ℝ y a - (k : ℝ)) ≠ 0 at hneq
  change ¬ (inner ℝ x a - (k : ℝ)) * (inner ℝ y a - (k : ℝ)) < 0 at hn
  exact ⟨fun hlt => by rcases lt_or_gt_of_ne hneq with hh | hh <;> nlinarith,
    fun hlt => by rcases lt_or_gt_of_ne hneq with hh | hh <;> nlinarith⟩

private lemma nonShi_of_crossing_within {R : ShiRegion Φ} {x y : V}
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hyR : y ∈ (R : Set V)) {p : WallIndex Φ}
    (hp : p ∈ crossingWalls Φ x y) :
    p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  obtain ⟨z, hz, hr⟩ := R.2
  have hxc : x ∈ arrangementComplement Φ ({0, 1} : Set ℤ) :=
    complement_mono Φ (Set.subset_univ _) hx
  have he : (R : Set V) = signCell Φ {0, 1} x := by
    change connectedComponentIn _ z = (R : Set V) at hr
    rw [← hr, connectedComponentIn_eq (hr ▸ hxR), region_eq_signCell Φ _ hxc]
  have hy : y ∈ signCell Φ {0, 1} x := he ▸ hyR
  have h : p.2 ∉ ({0, 1} : Set ℤ) := by
    intro hk
    have hh := hy p.1.val p.1.property p.2 hk
    change wallHeight Φ p x * wallHeight Φ p y < 0 at hp
    rcases mul_neg_iff.mp hp with h | h
    · exact (not_lt_of_ge (hh.2 (sub_pos.mp h.1)).le) (sub_neg.mp h.2)
    · exact (not_lt_of_ge (hh.1 (sub_neg.mp h.1)).le) (sub_pos.mp h.2)
  simpa using h

private lemma generic_downward_gallery (R : ShiRegion Φ) {b : V} (hb : b ∈ baseAlcove Φ)
    {y : V} (hy : y ∈ arrangementComplement Φ Set.univ) (hyR : y ∈ (R : Set V)) (x : V)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hg : GenericEndpoint Φ x y) (hdown : crossingWalls Φ x y ⊆ crossingWalls Φ b x) :
    Relation.ReflTransGen (descent Φ R) (withinAt Φ R x hx hxR) (withinAt Φ R y hy hyR) := by
  induction x using (measure fun z => (crossingWalls Φ z y).ncard).wf.induction with
  | h x ih =>
    by_cases hs : (crossingWalls Φ x y).Nonempty
    · obtain ⟨p, hp, t, ht, hz, hpz, hzy⟩ := exists_first_crossing Φ hx hy hg hs
      let z := lerpPoint x y t
      have hzR : z ∈ (R : Set V) := lerpPoint_mem Φ R.2 hxR hyR ht
      have hxy : (crossingWalls Φ z y).ncard < (crossingWalls Φ x y).ncard := by
        rw [hzy]
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.diff_subset, ?_⟩)
          (crossingWalls_finite Φ x y)
        intro he
        exact (show p ∉ ({p} : Set (WallIndex Φ)) from (he.symm ▸ hp).2) rfl
      have hsub : crossingWalls Φ z y ⊆ crossingWalls Φ b z := by
        intro q hq
        have hq' := hzy ▸ hq
        have hqx : q ∈ crossingWalls Φ b x := hdown hq'.1
        have hh : q ∉ crossingWalls Φ x z := hpz.symm ▸ hq'.2
        rw [crossing_xor Φ (mem_baseAlcove_complement Φ hb) hx hz] at hh
        tauto
      exact .head ((descent_iff_single Φ hb hx hxR hz hzR).2 ⟨p, hdown hp, hpz⟩)
        (ih z hxy hz hzR (genericEndpoint_lerp Φ hg ht.2) hsub)
    · have he := (crossingWalls_empty_iff Φ hx hy).mp (Set.not_nonempty_iff_eq_empty.mp hs)
      rw [show withinAt Φ R x hx hxR = withinAt Φ R y hy hyR from Subtype.ext he]

private lemma downward_gallery (R : ShiRegion Φ) {b x y : V} (hb : b ∈ baseAlcove Φ)
    (hx : x ∈ arrangementComplement Φ Set.univ) (hxR : x ∈ (R : Set V))
    (hy : y ∈ arrangementComplement Φ Set.univ) (hyR : y ∈ (R : Set V))
    (hdown : crossingWalls Φ x y ⊆ crossingWalls Φ b x) :
    Relation.ReflTransGen (descent Φ R) (withinAt Φ R x hx hxR) (withinAt Φ R y hy hyR) := by
  let B := alcoveAt Φ y hy
  obtain ⟨v, hvB, hgen⟩ := (genericEndpoint_dense Φ hx).inter_open_nonempty _
    (alcove_open Φ B) (region_nonempty Φ B.2)
  have hv := connectedComponentIn_subset _ _ hvB
  have hvR := alcoveAt_subset_region Φ R hy hyR hvB
  have he : alcoveAt Φ v hv = B := alcove_eq_at Φ B hv hvB
  have hh := crossingWalls_alcove_congr Φ hx hx hv hy rfl he
  have hc := generic_downward_gallery Φ R hb hv hvR x hx hxR hgen (hh.symm ▸ hdown)
  rw [show withinAt Φ R v hv hvR = withinAt Φ R y hy hyR from Subtype.ext he] at hc
  exact hc


private noncomputable abbrev Facet := Option (SimpleIndex Φ)

private def facetPair (θ : V) : Facet Φ → V × ℤ
  | none => (-θ, -1)
  | some i => (i.val.val, 0)

private def affineHeight (a : V) (k : ℤ) (x : V) : ℝ :=
  inner ℝ x a - (k : ℝ)

private def facetHeight (θ x : V) (i : Facet Φ) : ℝ :=
  affineHeight (facetPair Φ θ i).1 (facetPair Φ θ i).2 x

private lemma facetHeight_none (θ x : V) :
    facetHeight Φ θ x none = 1 - inner ℝ x θ := by
  simp [facetHeight, facetPair, affineHeight]
  ring

private lemma facetHeight_some (θ x : V) (i : SimpleIndex Φ) :
    facetHeight Φ θ x (some i) = inner ℝ x i.val.val := by
  simp [facetHeight, facetPair, affineHeight]

private lemma baseAlcove_facets {θ : V} (hθ : θ ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ i) (x : V) :
    x ∈ baseAlcove Φ ↔ ∀ i : Facet Φ, 0 < facetHeight Φ θ x i := by
  rw [baseAlcove_simple Φ hθ hhigh]
  constructor
  · rintro ⟨hs, ht⟩ (_ | i)
    · rw [facetHeight_none]
      exact sub_pos.mpr ht
    · simpa only [facetHeight_some] using hs i
  · intro h
    exact ⟨fun i => by simpa only [facetHeight_some] using h (some i),
      sub_pos.mp (by simpa only [facetHeight_none] using h none)⟩

private noncomputable def facetWeight (θ : V) : Facet Φ → ℝ
  | none => 1
  | some i => simpleCoord Φ θ i

private lemma facetWeight_pos {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (i : Facet Φ) : 0 < facetWeight Φ θ.val i := by
  cases i with
  | none => exact zero_lt_one
  | some j => exact simpleCoord_pos_of_dominant Φ hθ hd j

private lemma exists_simpleInner (f : SimpleIndex Φ → ℝ) :
    ∃ x : V, ∀ i, inner ℝ x i.val.val = f i := by
  let l : V →ₗ[ℝ] ℝ := (simpleBasis Φ).constr ℝ f
  let lc : V →L[ℝ] ℝ := ⟨l, l.continuous_of_finiteDimensional⟩
  obtain ⟨x, hx⟩ := (InnerProductSpace.toDual ℝ V).surjective lc
  refine ⟨x, fun i => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply, hx, ← simpleBasis_apply Φ i]
  exact (simpleBasis Φ).constr_basis ℝ f i

private lemma exists_facetHeight (θ : V) (f : Facet Φ → ℝ)
    (hf : ∑ i, facetWeight Φ θ i * f i = 1) :
    ∃ x : V, ∀ i, facetHeight Φ θ x i = f i := by
  obtain ⟨x, hx⟩ := exists_simpleInner Φ (fun i => f (some i))
  refine ⟨x, fun i => ?_⟩
  cases i with
  | some i => exact (facetHeight_some Φ θ x i).trans (hx i)
  | none =>
    rw [Fintype.sum_option] at hf
    simp only [facetWeight, one_mul] at hf
    rw [facetHeight_none, real_inner_comm θ x, inner_simpleCoord_left Φ]
    simp_rw [real_inner_comm x, hx]
    linarith

private lemma exists_facePoint {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (S : Set (Facet Φ)) (hS : S ≠ Set.univ) :
    ∃ x : V, (∀ i ∈ S, facetHeight Φ θ.val x i = 0) ∧
      (∀ i ∉ S, 0 < facetHeight Φ θ.val x i) := by
  classical
  let f (i : Facet Φ) : ℝ := if i ∈ S then 0 else 1
  have hex : ∃ i, i ∉ S := by
    by_contra! h
    exact hS (Set.eq_univ_of_forall h)
  obtain ⟨i, hi⟩ := hex
  let d := ∑ j, facetWeight Φ θ.val j * f j
  have hd' : 0 < d := by
    refine Finset.sum_pos' (fun j _ => mul_nonneg (facetWeight_pos Φ hθ hd j).le ?_)
      ⟨i, Finset.mem_univ _, mul_pos (facetWeight_pos Φ hθ hd i) (by simp [f, hi])⟩
    simp [f, apply_ite (fun (r : ℝ) => 0 ≤ r)]
  obtain ⟨x, hx⟩ := exists_facetHeight Φ θ.val (fun j => f j / d) (by
    change (∑ j, facetWeight Φ θ.val j * (f j / d)) = 1
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_self hd'.ne')
  refine ⟨x, fun j hj => ?_, fun j hj => ?_⟩
  · simp [hx, f, hj]
  · simpa [hx, f, hj] using (inv_pos.mpr hd' : 0 < d⁻¹)

private noncomputable def facetCoeff (θ a : V) (k : ℤ) : Facet Φ → ℝ
  | none => -(k : ℝ)
  | some i => simpleCoord Φ (a - (k : ℝ) • θ) i

private lemma affineHeight_facetCoeff (θ a : V) (k : ℤ) (x : V) :
    affineHeight a k x = ∑ i, facetCoeff Φ θ a k i * facetHeight Φ θ x i := by
  rw [Fintype.sum_option]
  simp only [facetCoeff, facetHeight_none, facetHeight_some]
  have hh := inner_simpleCoord_left Φ (a - (k : ℝ) • θ) x
  simp only [inner_sub_left, real_inner_smul_left] at hh
  simp_rw [real_inner_comm x] at hh
  unfold affineHeight
  rw [← hh]
  ring

private lemma facetCoeff_integral {θ a : V} (hθ : θ ∈ Φ.roots)
    (ha : a ∈ Φ.roots) (k : ℤ) (i : Facet Φ) :
    ∃ z : ℤ, facetCoeff Φ θ a k i = z := by
  cases i with
  | none => exact ⟨-k, by simp [facetCoeff]⟩
  | some i =>
    obtain ⟨f, hf⟩ := simpleCoord_root Φ ⟨a, ha⟩
    obtain ⟨g, hg⟩ := simpleCoord_root Φ ⟨θ, hθ⟩
    exact ⟨f i - k * g i, by simp [facetCoeff, simpleCoord_sub, simpleCoord_smul,
      show simpleCoord Φ a i = f i from hf i, show simpleCoord Φ θ i = g i from hg i]⟩

private lemma facetHeight_lerp (θ x y : V) (t : ℝ) (i : Facet Φ) :
    facetHeight Φ θ (lerpPoint x y t) i =
      (1 - t) * facetHeight Φ θ x i + t * facetHeight Φ θ y i := by
  simp [facetHeight, affineHeight, lerpPoint, inner_add_left, real_inner_smul_left]
  ring

open scoped Topology in
private lemma facetClosure {θ : V} (hθ : θ ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ i)
    {x : V} (hx : ∀ i : Facet Φ, 0 ≤ facetHeight Φ θ x i) :
    x ∈ closure (baseAlcove Φ) := by
  obtain ⟨b, hb⟩ := baseAlcove_nonempty Φ
  have hc : Continuous (fun t : ℝ => lerpPoint x b t) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  haveI : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  refine mem_closure_of_tendsto (b := 𝓝[Set.Ioo (0 : ℝ) 1] 0)
    (show Filter.Tendsto (fun t : ℝ => lerpPoint x b t) _ (𝓝 x) by
      have hh := hc.continuousAt.continuousWithinAt (x := (0 : ℝ))
        (s := Set.Ioo (0 : ℝ) 1)
      change Filter.Tendsto _ _ (𝓝 (lerpPoint x b 0)) at hh
      rwa [show lerpPoint x b 0 = x by simp [lerpPoint]] at hh) ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioo (0 : ℝ) 1) (a := 0)] with t ht
  apply (baseAlcove_facets Φ hθ hhigh _).mpr
  intro i
  rw [facetHeight_lerp]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (hx i))
    (mul_pos ht.1 ((baseAlcove_facets Φ hθ hhigh b).mp hb i))

private lemma facetCoeff_nonneg {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    {a : V} {k : ℤ} (ha : ∀ x ∈ baseAlcove Φ, 0 < affineHeight a k x)
    (i : Facet Φ) : 0 ≤ facetCoeff Φ θ.val a k i := by
  classical
  let S : Set (Facet Φ) := {j | j ≠ i}
  obtain ⟨x, hz, hp⟩ := exists_facePoint Φ hθ hd S (by
    intro h
    exact (show i ∉ S from fun h => h rfl) (h ▸ Set.mem_univ i))
  have hpos := hp i (show i ∉ S from fun h => h rfl)
  have hx := facetClosure Φ hθ hhigh (x := x) (fun j => by
    by_cases h : j = i
    · exact h ▸ hpos.le
    · exact (hz j h).ge)
  have hc : Continuous (affineHeight a k) :=
    (continuous_id.inner continuous_const).sub continuous_const
  have hh : 0 ≤ affineHeight a k x :=
    (closure_minimal (t := {v | 0 ≤ affineHeight a k v}) (fun y hy => (ha y hy).le)
      (isClosed_le continuous_const hc)) hx
  rw [affineHeight_facetCoeff Φ θ.val, Finset.sum_eq_single i] at hh
  · exact nonneg_of_mul_nonneg_left hh hpos
  · intro j _ hj
    rw [hz j hj, mul_zero]
  · simp


private def facetWalls (θ : V) : Set (V × ℤ) := Set.range (facetPair Φ θ)

private lemma facetPair_root {θ : V} (hθ : θ ∈ Φ.roots) (i : Facet Φ) :
    (facetPair Φ θ i).1 ∈ Φ.roots := by
  cases i with
  | none => exact neg_mem_roots Φ hθ
  | some j => exact j.val.property

private lemma facetWalls_root {θ : V} (hθ : θ ∈ Φ.roots) :
    ∀ wall ∈ facetWalls Φ θ, wall.1 ∈ Φ.roots := by
  rintro _ ⟨i, rfl⟩
  exact facetPair_root Φ hθ i

private lemma mem_scaled_baseAlcove {θ : V} (hθ : θ ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ i)
    {p : ℤ} (hp : 0 < p) (y : V) :
    y ∈ scaled p (baseAlcove Φ) ↔
      (∀ i : SimpleIndex Φ, 0 < inner ℝ y i.val.val) ∧ inner ℝ y θ < (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hs, ht⟩ := (baseAlcove_simple Φ hθ hhigh x).1 hx
    refine ⟨fun i => by rw [real_inner_smul_left]; exact mul_pos hp' (hs i), ?_⟩
    rw [real_inner_smul_left]
    simpa using mul_lt_mul_of_pos_left ht hp'
  · intro ⟨hs, ht⟩
    refine ⟨((p : ℝ)⁻¹) • y, (baseAlcove_simple Φ hθ hhigh _).2 ⟨?_, ?_⟩, ?_⟩
    · intro i
      rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hp') (hs i)
    · rw [real_inner_smul_left, inv_mul_eq_div]
      exact (div_lt_iff₀ hp').2 (by simpa using ht)
    · change (p : ℝ) • ((p : ℝ)⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hp'.ne', one_smul]

private lemma sommers_facets {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (y : V) :
    y ∈ sommers (facetWalls Φ θ.val) ↔
      y + rhoDual Φ ∈ scaled (shiModulus Φ) (baseAlcove Φ) := by
  have hp : 0 < shiModulus Φ := by
    unfold shiModulus
    exact_mod_cast Nat.succ_pos (coxeterNumber Φ)
  rw [mem_scaled_baseAlcove Φ hθ hhigh hp]
  have hh := (coxeterNumber_highest Φ hθ hd hmax).1
  have hh' : (shiModulus Φ : ℝ) = inner ℝ (rhoDual Φ) θ.val + 2 := by
    simp [shiModulus, hh]
    ring
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h (facetPair Φ θ.val (some i)) ⟨some i, rfl⟩
      simp only [facetPair, Int.cast_zero] at hi
      rw [inner_add_left, rhoDual_pair_simple Φ]
      linarith
    · have hi := h (facetPair Φ θ.val none) ⟨none, rfl⟩
      change ((-1 : ℤ) : ℝ) - 1 < inner ℝ y (-θ.val) at hi
      rw [inner_neg_right] at hi
      rw [inner_add_left, hh']
      norm_num at hi
      linarith
  · rintro ⟨hs, ht⟩ _ ⟨i, rfl⟩
    cases i with
    | none =>
      change ((-1 : ℤ) : ℝ) - 1 < inner ℝ y (-θ.val)
      rw [inner_neg_right]
      rw [inner_add_left, hh'] at ht
      norm_num
      linarith
    | some i =>
      simp only [sommers, Set.mem_setOf_eq, facetPair, Int.cast_zero]
      have hi := hs i
      rw [inner_add_left, rhoDual_pair_simple Φ] at hi
      linarith

private lemma facet_shift_exists {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val) (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i) :
    ∃ shift : AffineWeyl Φ, ∀ y, y ∈ sommers (facetWalls Φ θ.val) ↔
      affineApply Φ shift y ∈ scaled (shiModulus Φ) (baseAlcove Φ) :=
  exists_sommers_shift Φ (facetWalls Φ θ.val) (rhoDual Φ) (rhoDual_integral Φ)
    (coxeter_rhoDual_mem Φ hθ hd hmax) (sommers_facets Φ hθ hd hmax hhigh) (tileAlcove_surjective Φ)


private lemma rootPairing_reflection (i : (Φ.roots : Set V)) (x : V) :
    (rootPairing Φ).reflection i x = rootReflection i.val x := by
  rw [RootPairing.reflection_apply, reflection_sub_coroot]
  rfl

private noncomputable def euclideanRootForm : (rootPairing Φ).InvariantForm where
  form := innerₗ V
  symm := ⟨fun _ _ => real_inner_comm _ _⟩
  ne_zero i := (real_inner_self_pos.mpr (Φ.root_ne_zero _ i.property)).ne'
  isOrthogonal_reflection i := by
    intro x y
    change inner ℝ ((rootPairing Φ).reflection i x) ((rootPairing Φ).reflection i y) = inner ℝ x y
    rw [rootPairing_reflection, rootPairing_reflection]
    exact (Submodule.span ℝ {i.val})ᗮ.reflection.inner_map_map x y

private lemma root_lengths {θ : (Φ.roots : Set V)}
    (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val) :
    (∀ a ∈ Φ.roots, inner ℝ a a = inner ℝ θ.val θ.val) ∨
    ∃ b : (Φ.roots : Set V), ∃ d : ℤ, (d = 2 ∨ d = 3) ∧
      inner ℝ θ.val θ.val = (d : ℝ) * inner ℝ b.val b.val ∧
      ∀ a ∈ Φ.roots, inner ℝ a a = inner ℝ θ.val θ.val ∨
        inner ℝ a a = inner ℝ b.val b.val := by
  classical
  letI := rootPairing_reduced Φ
  letI := rootPairing_crystallographic Φ
  letI := rootPairing_irreducible Φ
  by_cases! h : ∀ a ∈ Φ.roots, inner ℝ a a = inner ℝ θ.val θ.val
  · exact Or.inl h
  · obtain ⟨b, hb, hne⟩ := h
    let i : (Φ.roots : Set V) := ⟨b, hb⟩
    have hb' : 0 < inner ℝ b b := real_inner_self_pos.mpr (Φ.root_ne_zero _ hb)
    have ht' : 0 < inner ℝ θ.val θ.val :=
      real_inner_self_pos.mpr (Φ.root_ne_zero _ θ.property)
    have hi : ∀ a ∈ Φ.roots, inner ℝ a a = inner ℝ θ.val θ.val ∨ inner ℝ a a = inner ℝ b b :=
      fun a ha => (euclideanRootForm Φ).apply_eq_or_of_apply_ne (i := θ) (j := i) hne.symm ⟨a, ha⟩
    have he := (euclideanRootForm Φ).apply_eq_or θ i
    change inner ℝ θ.val θ.val = inner ℝ b b ∨
      inner ℝ θ.val θ.val = 2 * inner ℝ b b ∨
      inner ℝ θ.val θ.val = 3 * inner ℝ b b ∨
      inner ℝ b b = 2 * inner ℝ θ.val θ.val ∨
      inner ℝ b b = 3 * inner ℝ θ.val θ.val at he
    rcases he with he | he | he | he | he
    · exact False.elim (hne he.symm)
    · exact Or.inr ⟨i, 2, Or.inl rfl, by simpa using he, hi⟩
    · exact Or.inr ⟨i, 3, Or.inr rfl, by simpa using he, hi⟩
    · linarith [hmax b hb]
    · linarith [hmax b hb]

private lemma scale_lattices {θ : (Φ.roots : Set V)} (d : ℤ)
    (hl : ∀ a ∈ Φ.roots, inner ℝ θ.val θ.val = inner ℝ a a ∨
       inner ℝ θ.val θ.val = (d : ℝ) * inner ℝ a a) :
    let s := inner ℝ θ.val θ.val / 2
    ∃ hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ,
      ∀ q : rootLattice Φ, d • q ∈ LinearMap.range (corootToRoot Φ s hs) := by
  classical
  dsimp
  let s := inner ℝ θ.val θ.val / 2
  have hlong {a : V} (ha : a ∈ Φ.roots) (h : inner ℝ θ.val θ.val = inner ℝ a a) :
      s • coroot a = a := by
    have hn := (real_inner_self_pos.mpr (Φ.root_ne_zero _ ha)).ne'
    rw [coroot, smul_smul]
    have he : s * (2 / inner ℝ a a) = 1 := by
      dsimp [s]
      rw [h]
      field_simp
    rw [he, one_smul]
  have hshort {a : V} (ha : a ∈ Φ.roots)
      (h : inner ℝ θ.val θ.val = (d : ℝ) * inner ℝ a a) :
      s • coroot a = d • a := by
    rw [← Int.cast_smul_eq_zsmul ℝ, coroot, smul_smul]
    congr 1
    have hn := (real_inner_self_pos.mpr (Φ.root_ne_zero _ ha)).ne'
    dsimp [s]
    rw [h]
    field_simp
  have hs : ∀ t ∈ corootLattice Φ, s • t ∈ rootLattice Φ := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rcases hl a ha with h | h
      · rw [hlong ha h]
        exact Submodule.subset_span ha
      · rw [hshort ha h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    | zero => simp
    | add x y _ _ hx hy => simpa [smul_add] using (rootLattice Φ).add_mem hx hy
    | smul n x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ _ hx
  refine ⟨hs, fun q => ?_⟩
  obtain ⟨q, hq⟩ := q
  have hex : ∃ t ∈ corootLattice Φ, s • t = d • q := by
    induction hq using Submodule.span_induction with
    | mem x hx =>
      have ht : coroot x ∈ corootLattice Φ := Submodule.subset_span ⟨x, hx, rfl⟩
      rcases hl x hx with h | h
      · exact ⟨d • coroot x, Submodule.smul_mem _ _ ht, by rw [smul_comm, hlong hx h]⟩
      · exact ⟨coroot x, ht, hshort hx h⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      exact ⟨a + b, Submodule.add_mem _ ha hb, by rw [smul_add, smul_add, hax, hby]⟩
    | smul n x _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      exact ⟨n • a, Submodule.smul_mem _ _ ha, by rw [smul_comm s, hax, smul_comm n]⟩
  obtain ⟨t, ht, htq⟩ := hex
  exact ⟨⟨t, ht⟩, Subtype.ext htq⟩



private lemma even_card_of_involution {α : Type*} (S : Finset α) (f : α → α)
    (hf : Function.Involutive f) (hmem : ∀ a ∈ S, f a ∈ S)
    (hne : ∀ a ∈ S, f a ≠ a) :
    ∃ n : ℕ, S.card = 2 * n := by
  classical
  letI : LinearOrder α := linearOrderOfSTO WellOrderingRel
  let T := S.filter (fun a => a < f a)
  let U := S.filter (fun a => ¬ a < f a)
  have hc : T.card = U.card := by
    refine Finset.card_bij (fun a _ => f a) (fun a ha => ?_)
      (fun a _ b _ hh => hf.injective hh) (fun a ha => ?_)
    · obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hmem _ ha, by rw [hf]; exact ha'.not_gt⟩
    · obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      refine ⟨f a, Finset.mem_filter.mpr ⟨hmem _ ha, ?_⟩, hf a⟩
      rw [hf]
      exact lt_of_le_of_ne (le_of_not_gt ha') (hne _ ha)
  have hsum : T.card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun a => a < f a)
  exact ⟨T.card, by omega⟩

private lemma four_dvd_card_cross_length {x : V} (hx : x ∈ Φ.roots) (L : ℝ)
    (hne : L ≠ inner ℝ x x) :
    ∃ n : ℕ, (Φ.roots.filter (fun a => inner ℝ a a = L ∧ inner ℝ a x ≠ 0)).card =
      4 * n := by
  classical
  let S := Φ.roots.filter (fun a => inner ℝ a a = L ∧ inner ℝ a x ≠ 0)
  let T := S.filter (fun a => 0 < inner ℝ a x)
  let U := S.filter (fun a => ¬ 0 < inner ℝ a x)
  have hneg : ∀ a ∈ S, -a ∈ S := by
    intro a ha
    obtain ⟨ha, hl, hz⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨neg_mem_roots Φ ha, by simpa only [inner_neg_left, inner_neg_right, neg_neg] using hl, by simpa⟩
  have hcard : T.card = U.card := by
    refine Finset.card_bij (fun a _ => -a) (fun a ha => ?_)
      (fun a _ b _ h => neg_injective h) (fun a ha => ?_)
    · obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hneg _ ha, by rw [inner_neg_left]; linarith⟩
    · obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      refine ⟨-a, Finset.mem_filter.mpr ⟨hneg _ ha, ?_⟩, neg_neg a⟩
      rw [inner_neg_left]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ha') (Finset.mem_filter.mp ha).2.2)
  let f (a : V) := -rootReflection x a
  have hf : Function.Involutive f := by
    intro a
    simp only [f, map_neg, neg_neg, rootReflection_sq]
  have hT : ∀ a ∈ T, f a ∈ T := by
    intro a ha
    obtain ⟨hS, hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha, hl, hz⟩ := Finset.mem_filter.mp hS
    have hfa : inner ℝ (f a) x = inner ℝ a x := by
      simp only [f, inner_neg_left, reflect_inner_root x (Φ.root_ne_zero _ hx), neg_neg]
    have hlen : inner ℝ (f a) (f a) = inner ℝ a a := by
      simp only [f, inner_neg_left, inner_neg_right, neg_neg]
      change inner ℝ ((Submodule.span ℝ {x})ᗮ.reflection a)
        ((Submodule.span ℝ {x})ᗮ.reflection a) = inner ℝ a a
      exact (Submodule.span ℝ {x})ᗮ.reflection.inner_map_map a a
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨neg_mem_roots Φ (Φ.reflects _ hx _ ha), hlen.trans hl, hfa ▸ hz⟩, hfa ▸ hpa⟩
  have hne' : ∀ a ∈ T, f a ≠ a := by
    intro a ha he
    obtain ⟨har, hlen, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
    have h : a = (inner ℝ a (coroot x) / 2) • x := by
      change -rootReflection x a = a at he
      rw [reflection_sub_coroot, neg_sub, sub_eq_iff_eq_add, ← two_smul ℝ a] at he
      have hh := congrArg (fun v : V => (2 : ℝ)⁻¹ • v) he
      simpa only [smul_smul, inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num),
        one_smul, div_eq_inv_mul] using hh.symm
    rcases Φ.reduced x hx _ (h ▸ har) with h' | h'
    · have heq : a = x := by simpa [h'] using h
      exact hne (hlen.symm.trans (by simp [heq]))
    · have heq : a = -x := by simpa [h'] using h
      exact hne (hlen.symm.trans (by simp [heq]))
  obtain ⟨n, hn⟩ := even_card_of_involution T f hf hT hne'
  have hsum : T.card + U.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun a => 0 < inner ℝ a x)
  change ∃ n : ℕ, S.card = 4 * n
  exact ⟨n, by omega⟩

private lemma cross_pairing_square {a b : (Φ.roots : Set V)} {d : ℤ} (hd : d = 2 ∨ d = 3)
    (hlen : inner ℝ a.val a.val = (d : ℝ) * inner ℝ b.val b.val)
    (hnz : inner ℝ b.val a.val ≠ 0) :
    (inner ℝ b.val (coroot a.val)) ^ 2 = 1 := by
  letI := rootPairing_crystallographic Φ
  let P := rootPairing Φ
  let n := P.pairingIn ℤ b a
  let m := P.pairingIn ℤ a b
  have hn : (n : ℝ) = inner ℝ b.val (coroot a.val) := by
    change algebraMap ℤ ℝ (P.pairingIn ℤ b a) = _
    rw [P.algebraMap_pairingIn, rootPairing_pairing]
  have hm : (m : ℝ) = inner ℝ a.val (coroot b.val) := by
    change algebraMap ℤ ℝ (P.pairingIn ℤ a b) = _
    rw [P.algebraMap_pairingIn, rootPairing_pairing]
  have ha := real_inner_self_pos.mpr (Φ.root_ne_zero _ a.property)
  have hb := real_inner_self_pos.mpr (Φ.root_ne_zero _ b.property)
  have hform := (euclideanRootForm Φ).pairing_mul_eq_pairing_mul_swap a b
  have hdm : m = d * n := by
    apply @Int.cast_injective ℝ
    push_cast
    rw [hn, hm]
    change P.pairing b a * inner ℝ a.val a.val =
      P.pairing a b * inner ℝ b.val b.val at hform
    rw [rootPairing_pairing, rootPairing_pairing, hlen, mul_left_comm, ← mul_assoc] at hform
    exact (mul_right_cancel₀ hb.ne' hform).symm
  have hbound : n * m ≤ 4 := P.coxeterWeightIn_le_four ℤ b a
  have hne : n ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, coroot, real_inner_smul_right] at hn
    exact hnz ((mul_eq_zero.mp hn.symm).resolve_left (div_pos (by norm_num) ha).ne')
  rw [← hn]
  have hcases : n = 1 ∨ n = -1 := by
    rcases hd with rfl | rfl <;> rw [hdm] at hbound <;> by_contra! hh <;>
      have h := (show n ≤ -2 ∨ 2 ≤ n by omega) <;>
      rcases h with h | h <;> nlinarith
  rcases hcases with h | h <;> simp [h]

private lemma cross_energy {x a : (Φ.roots : Set V)} {d : ℤ} (hd : d = 2 ∨ d = 3)
    (hlen : inner ℝ a.val a.val = (d : ℝ) * inner ℝ x.val x.val ∨
      inner ℝ x.val x.val = (d : ℝ) * inner ℝ a.val a.val)
    (hnz : inner ℝ a.val x.val ≠ 0) :
    inner ℝ a.val x.val * inner ℝ (coroot a.val) x.val =
      ((d : ℝ) / 2) * inner ℝ x.val x.val := by
  have energy (b c : V) (hb : b ≠ 0) :
      inner ℝ b c * inner ℝ (coroot b) c =
        inner ℝ b b / 2 * (inner ℝ c (coroot b)) ^ 2 := by
    have hbb := (real_inner_self_pos.mpr hb).ne'
    rw [real_inner_comm c b]
    simp only [coroot, real_inner_smul_right, real_inner_smul_left]
    field_simp
    rw [real_inner_comm b c]
    ring
  rw [energy _ _ (Φ.root_ne_zero _ a.property)]
  rcases hlen with h | h
  · rw [cross_pairing_square Φ hd h (by rwa [real_inner_comm]), h]
    ring
  · have hax := (euclideanRootForm Φ).pairing_mul_eq_pairing_mul_swap x a
    change (rootPairing Φ).pairing a x * inner ℝ x.val x.val =
      (rootPairing Φ).pairing x a * inner ℝ a.val a.val at hax
    rw [rootPairing_pairing, rootPairing_pairing, h, mul_left_comm, ← mul_assoc] at hax
    have he := (mul_right_cancel₀
      (real_inner_self_pos.mpr (Φ.root_ne_zero _ a.property)).ne' hax).symm
    rw [he, mul_pow, cross_pairing_square Φ hd h hnz, h]
    ring

private lemma length_class_card {x : (Φ.roots : Set V)} (L : ℝ)
    (hne : L ≠ inner ℝ x.val x.val) {d : ℤ} (hd : d = 2 ∨ d = 3)
    (hlen : L = (d : ℝ) * inner ℝ x.val x.val ∨ inner ℝ x.val x.val = (d : ℝ) * L) :
    ∃ n : ℕ, (((Φ.roots.filter (fun a => inner ℝ a a = L)).card : ℕ) : ℤ) =
      d * (n : ℤ) * (Module.finrank ℝ V : ℤ) := by
  classical
  let S := Φ.roots.filter (fun a => inner ℝ a a = L)
  let T := Φ.roots.filter (fun a => inner ℝ a a = L ∧ inner ℝ a x.val ≠ 0)
  obtain ⟨n, hn⟩ := four_dvd_card_cross_length Φ x.property L hne
  change T.card = 4 * n at hn
  have hS (b : V) (hb : b ∈ Φ.roots) (a : V) (ha : a ∈ S) :
      rootReflection b a ∈ S := by
    have h := Finset.mem_filter.mp ha
    have hl : inner ℝ (rootReflection b a) (rootReflection b a) = inner ℝ a a :=
      (Submodule.span ℝ {b})ᗮ.reflection.inner_map_map a a
    exact Finset.mem_filter.mpr ⟨Φ.reflects _ hb _ h.1, hl.trans h.2⟩
  let c := inner ℝ (rootAverage S x.val) (coroot x.val) / 2
  have hscalar : rootAverage S = c • LinearMap.id := rootAverage_eq_smul_id Φ S hS x.property
  have hsum : inner ℝ (rootAverage S x.val) x.val =
      (T.card : ℝ) * ((d : ℝ) / 2 * inner ℝ x.val x.val) := by
    rw [rootAverage_apply, sum_inner]
    simp only [real_inner_smul_left]
    rw [← Finset.sum_subset (s₁ := T) (fun a ha => by
      obtain ⟨har, hl, _⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨har, hl⟩)]
    · calc
        _ = ∑ _ ∈ T, (d : ℝ) / 2 * inner ℝ x.val x.val := by
          apply Finset.sum_congr rfl
          intro a ha
          obtain ⟨har, hl, haz⟩ := Finset.mem_filter.mp ha
          exact cross_energy Φ (x := x) (a := ⟨a, har⟩) hd (by
            change inner ℝ a a = _ ∨ _ = (d : ℝ) * inner ℝ a a
            rwa [hl]) haz
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
    · intro a ha hat
      obtain ⟨har, hl⟩ := Finset.mem_filter.mp ha
      have hz : inner ℝ a x.val = 0 := by
        by_contra hh
        exact hat (Finset.mem_filter.mpr ⟨har, hl, hh⟩)
      rw [hz, zero_mul]
  have hc : c = 2 * (d : ℝ) * (n : ℝ) := by
    rw [hscalar, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left, hn] at hsum
    have hxx := (real_inner_self_pos.mpr (Φ.root_ne_zero _ x.property)).ne'
    apply mul_right_cancel₀ hxx
    push_cast at hsum
    nlinarith only [hsum]
  have htr := trace_rootAverage Φ S (Finset.filter_subset _ _)
  rw [hscalar, map_smul, LinearMap.trace_id, smul_eq_mul, hc] at htr
  refine ⟨n, ?_⟩
  exact_mod_cast (show (S.card : ℝ) = (d : ℝ) * (n : ℝ) * (Module.finrank ℝ V : ℝ) by
    nlinarith only [htr])

private lemma lacing_dvd_coxeter {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hdom : Dominant Φ θ.val)
    (hmax : ∀ a ∈ Φ.roots, inner ℝ a a ≤ inner ℝ θ.val θ.val)
    (b : (Φ.roots : Set V)) (d : ℤ) (hd : d = 2 ∨ d = 3)
    (hlen : inner ℝ θ.val θ.val = (d : ℝ) * inner ℝ b.val b.val)
    (hall : ∀ a ∈ Φ.roots, inner ℝ a a = inner ℝ θ.val θ.val ∨
      inner ℝ a a = inner ℝ b.val b.val) : d ∣ (coxeterNumber Φ : ℤ) := by
  classical
  have hb := real_inner_self_pos.mpr (Φ.root_ne_zero _ b.property)
  have hne : inner ℝ b.val b.val ≠ inner ℝ θ.val θ.val := by
    rw [hlen]
    intro hh
    rcases hd with rfl | rfl <;> norm_num only [Int.cast_ofNat] at hh <;> linarith
  obtain ⟨n, hn⟩ := length_class_card Φ (x := θ) _ hne hd (Or.inr hlen)
  obtain ⟨m, hm⟩ := length_class_card Φ (x := b) _ hne.symm hd (Or.inl hlen)
  have he : Φ.roots.filter (fun a => ¬ inner ℝ a a = inner ℝ θ.val θ.val) =
      Φ.roots.filter (fun a => inner ℝ a a = inner ℝ b.val b.val) := by
    ext a
    simp only [Finset.mem_filter]
    exact and_congr_right (fun ha => ⟨(hall a ha).resolve_left, fun h => h ▸ hne⟩)
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Φ.roots) (fun a => inner ℝ a a = inner ℝ θ.val θ.val)
  rw [he] at hsum
  haveI : Nontrivial V := ⟨⟨b.val, 0, Φ.root_ne_zero _ b.property⟩⟩
  have hrank : (Module.finrank ℝ V : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hcard : (Φ.roots.card : ℤ) =
      (coxeterNumber Φ : ℤ) * (Module.finrank ℝ V : ℤ) := by
    exact_mod_cast (div_eq_iff hrank).mp (coxeterNumber_highest Φ hθ hdom hmax).2
  have hsum' := congrArg (fun k : ℕ => (k : ℤ)) hsum
  push_cast at hsum'
  rw [hn, hm, hcard] at hsum'
  refine ⟨(n : ℤ) + (m : ℤ), mul_right_cancel₀ (b := (Module.finrank ℝ V : ℤ)) ?_ ?_⟩
  · exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne'
  · nlinarith only [hsum']

open scoped Topology in
private lemma exists_opposite_at_face {b u : V} (hb : b ∈ baseAlcove Φ)
    (hu : u ∈ closure (baseAlcove Φ)) :
    ∃ y ∈ arrangementComplement Φ Set.univ,
      ∀ p : WallIndex Φ, p ∈ crossingWalls Φ b y ↔ wallHeight Φ p u = 0 := by
  obtain ⟨U, hU, huU, hUwall⟩ := exists_local_wallSigns Φ u
  let f : ℝ → V := lerpPoint u b
  have hf : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf0 : f 0 = u := by simp [f, lerpPoint]
  haveI : (𝓝[Set.Iio (0 : ℝ)] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have hneigh : ∀ᶠ t in 𝓝[Set.Iio (0 : ℝ)] 0, f t ∈ U := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    refine hf.continuousAt ?_
    rw [hf0]
    exact hU.mem_nhds huU
  obtain ⟨t, htU, ht⟩ := (hneigh.and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)) (a := 0))).exists
  have ht' : t < 0 := ht
  let y := f t
  have hwall : ∀ p : WallIndex Φ, wallHeight Φ p y ≠ 0 ∧
      (p ∈ crossingWalls Φ b y ↔ wallHeight Φ p u = 0) := by
    intro p
    have hreg := wallHeight_ne Φ (mem_baseAlcove_complement Φ hb) p
    by_cases hz : wallHeight Φ p u = 0
    · have hy : wallHeight Φ p y = t * wallHeight Φ p b := by
        change wallHeight Φ p (lerpPoint u b t) = _
        rw [wallHeight_lerp, hz, mul_zero, zero_add]
      refine ⟨hy ▸ mul_ne_zero ht'.ne hreg, iff_of_true ?_ hz⟩
      change wallHeight Φ p b * wallHeight Φ p y < 0
      rw [hy, mul_left_comm]
      exact mul_neg_of_neg_of_pos ht' (mul_self_pos.mpr hreg)
    · have hloc := hUwall y htU p
      have hc : Continuous (wallHeight Φ p) :=
        (continuous_id.inner continuous_const).sub continuous_const
      have hsign (x : V) (hx : x ∈ baseAlcove Φ) :
          p ∉ crossingWalls Φ b x := by
        have hrx := mem_baseAlcove_complement Φ hx
        have hrb := mem_baseAlcove_complement Φ hb
        have he : alcoveAt Φ b hrb = alcoveAt Φ x hrx := by
          apply Subtype.ext
          change connectedComponentIn _ b = connectedComponentIn _ x
          rw [region_eq_signCell Φ _ hrb, region_eq_signCell Φ _ hrx,
            signCell_base Φ _ hb, signCell_base Φ _ hx]
        rw [(crossingWalls_empty_iff Φ hrb hrx).mpr he]
        exact Set.notMem_empty _
      have hc' : 0 ≤ wallHeight Φ p b * wallHeight Φ p u :=
        (closure_minimal (t := {x | 0 ≤ wallHeight Φ p b * wallHeight Φ p x})
          (fun x hx => show 0 ≤ wallHeight Φ p b * wallHeight Φ p x from le_of_not_gt (hsign x hx))
          (isClosed_le continuous_const (continuous_const.mul hc))) hu
      have hb' : 0 < wallHeight Φ p b * wallHeight Φ p u :=
        lt_of_le_of_ne hc' (mul_ne_zero hreg hz).symm
      rcases lt_or_gt_of_ne hz with hu' | hu'
      · have hy := hloc.1 hu'
        refine ⟨hy.ne, iff_of_false ?_ hz⟩
        change ¬ wallHeight Φ p b * wallHeight Φ p y < 0
        have hneg : wallHeight Φ p b < 0 := by
          rcases mul_pos_iff.mp hb' with h | h
          · exact False.elim ((not_lt_of_ge hu'.le) h.2)
          · exact h.1
        exact (mul_pos_of_neg_of_neg hneg hy).not_gt
      · have hy := hloc.2 hu'
        refine ⟨hy.ne', iff_of_false ?_ hz⟩
        change ¬ wallHeight Φ p b * wallHeight Φ p y < 0
        have hpos : 0 < wallHeight Φ p b := by
          rcases mul_pos_iff.mp hb' with h | h
          · exact h.1
          · exact False.elim ((not_lt_of_ge hu'.le) h.2)
        exact (mul_pos hpos hy).not_gt
  refine ⟨y, ?_, fun p => (hwall p).2⟩
  intro a ha k _ hk
  exact (hwall (⟨a, ha⟩, k)).1 (sub_eq_zero.mpr hk)

private noncomputable def facetIndex {θ : V} (hθ : θ ∈ positiveRoots Φ) :
    Facet Φ → WallIndex Φ
  | none => (⟨θ, hθ⟩, 1)
  | some i => (⟨i.val.val, simple_positive Φ i.property⟩, 0)

private def inwardPair (p : WallIndex Φ) : V × ℤ :=
  if p.2 ≤ 0 then (p.1.val, p.2) else (-p.1.val, -p.2)

private lemma inwardPair_root (p : WallIndex Φ) : (inwardPair Φ p).1 ∈ Φ.roots := by
  unfold inwardPair
  split
  · exact p.1.property.1
  · exact neg_mem_roots Φ p.1.property.1

private lemma inwardPair_facet {θ : V} (hθ : θ ∈ positiveRoots Φ) (i : Facet Φ) :
    inwardPair Φ (facetIndex Φ hθ i) = facetPair Φ θ i := by
  cases i <;> simp [inwardPair, facetIndex, facetPair]

private lemma inwardPair_sign (p : WallIndex Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x,
      affineHeight (inwardPair Φ p).1 (inwardPair Φ p).2 x = ε * wallHeight Φ p x := by
  by_cases h : p.2 ≤ 0
  · exact ⟨1, Or.inl rfl, by simp [inwardPair, h, affineHeight, wallHeight]⟩
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    simp [inwardPair, h, affineHeight, wallHeight]
    ring

private lemma inwardPair_pos (p : WallIndex Φ) {x : V} (hx : x ∈ baseAlcove Φ) :
    0 < affineHeight (inwardPair Φ p).1 (inwardPair Φ p).2 x := by
  obtain ⟨h₀, h₁⟩ := hx p.1.val p.1.property
  by_cases h : p.2 ≤ 0
  · have hk : (p.2 : ℝ) ≤ 0 := by exact_mod_cast h
    simp [inwardPair, h, affineHeight]
    linarith
  · have hk : (1 : ℝ) ≤ p.2 := by exact_mod_cast (show 1 ≤ p.2 by omega)
    simp [inwardPair, h, affineHeight]
    linarith

private lemma facetWeight_sum (θ x : V) :
    ∑ i, facetWeight Φ θ i * facetHeight Φ θ x i = 1 := by
  have h := affineHeight_facetCoeff Φ θ 0 (-1) x
  simpa [facetWeight, affineHeight, facetCoeff, Fintype.sum_option] using h.symm

private lemma affineHeight_scaled_eq {a b : V} {k l : ℤ} {c : ℝ}
    (h : ∀ x : V, affineHeight a k x = c * affineHeight b l x) :
    a = c • b ∧ (k : ℝ) = c * (l : ℝ) := by
  have hk : (k : ℝ) = c * (l : ℝ) := by
    simpa only [affineHeight, inner_zero_left, zero_sub, mul_neg, neg_inj] using h 0
  refine ⟨innerₗ_injective ?_, hk⟩
  ext x
  change inner ℝ a x = inner ℝ (c • b) x
  rw [real_inner_smul_left]
  have hx := h x
  simp only [affineHeight, hk, real_inner_comm _ x] at hx
  linarith

private lemma affineHeight_injective {p q : V × ℤ}
    (h : ∀ x : V, affineHeight p.1 p.2 x = affineHeight q.1 q.2 x) : p = q := by
  obtain ⟨h₁, h₂⟩ := affineHeight_scaled_eq (c := 1) (by simpa only [one_mul] using h)
  exact Prod.ext (by simpa using h₁) (by exact_mod_cast (by simpa using h₂ : (p.2 : ℝ) = (q.2 : ℝ)))

private lemma affineHeight_nat_add (p q : V × ℤ) (m n : ℕ) (x : V) :
    affineHeight (m • p.1 + n • q.1) ((m : ℤ) * p.2 + (n : ℤ) * q.2) x =
      (m : ℝ) * affineHeight p.1 p.2 x + (n : ℝ) * affineHeight q.1 q.2 x := by
  simp only [affineHeight, inner_add_right, ← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_right, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

private lemma wall_of_single_facet {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (p : WallIndex Φ) (i : Facet Φ) {c : ℝ}
    (h : ∀ x, affineHeight (inwardPair Φ p).1 (inwardPair Φ p).2 x =
      c * facetHeight Φ θ.val x i) : p = facetIndex Φ hθ i := by
  have h' : ∀ x, affineHeight (inwardPair Φ p).1 (inwardPair Φ p).2 x =
      c * affineHeight (facetPair Φ θ.val i).1 (facetPair Φ θ.val i).2 x := h
  have hr := (affineHeight_scaled_eq h').1
  have hc := Φ.reduced _ (facetPair_root Φ θ.property i) _ (hr ▸ inwardPair_root Φ p)
  obtain ⟨ε, hε, he⟩ := inwardPair_sign Φ p
  obtain ⟨δ, hδ, hh⟩ := inwardPair_sign Φ (facetIndex Φ hθ i)
  simp only [inwardPair_facet] at hh
  apply wall_eq_of_height Φ (ε := ε * c * δ)
  · rcases hε with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · intro x
    have hx := h' x
    rw [he, hh] at hx
    rcases hε with rfl | rfl <;> ring_nf at hx ⊢ <;> linarith only [hx]

private lemma wall_facet_support {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (S : Finset (Facet Φ)) (p : WallIndex Φ) {u : V}
    (hzero : ∀ i ∈ S, facetHeight Φ θ.val u i = 0)
    (hpos : ∀ i ∉ S, 0 < facetHeight Φ θ.val u i) (hu : wallHeight Φ p u = 0) :
    (∀ i, 0 ≤ facetCoeff Φ θ.val (inwardPair Φ p).1 (inwardPair Φ p).2 i) ∧
    ∀ x, affineHeight (inwardPair Φ p).1 (inwardPair Φ p).2 x =
      ∑ i ∈ S, facetCoeff Φ θ.val (inwardPair Φ p).1 (inwardPair Φ p).2 i * facetHeight Φ θ.val x i := by
  classical
  let c := facetCoeff Φ θ.val (inwardPair Φ p).1 (inwardPair Φ p).2
  have hc (i : Facet Φ) : 0 ≤ c i :=
    facetCoeff_nonneg Φ hθ hd hhigh (fun _ hx => inwardPair_pos Φ p hx) i
  obtain ⟨ε, _, he⟩ := inwardPair_sign Φ p
  have hz : ∑ i, c i * facetHeight Φ θ.val u i = 0 := by
    rw [← affineHeight_facetCoeff Φ θ.val, he, hu, mul_zero]
  refine ⟨hc, fun x => ?_⟩
  rw [affineHeight_facetCoeff Φ θ.val]
  apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  intro i _ hi
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hc j) (by
    by_cases hj : j ∈ S
    · rw [hzero j hj]
    · exact (hpos j hj).le))).mp hz i (Finset.mem_univ _)
  change c i * facetHeight Φ θ.val x i = 0
  rw [(mul_eq_zero.mp hterm).resolve_right (hpos i hi).ne', zero_mul]

private lemma baseWall_facet {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (p : WallIndex Φ) (hp : BaseWall Φ p) : ∃ i, p = facetIndex Φ hθ i := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hp
  by_contra! hn
  have hyF : y ∈ baseAlcove Φ := (baseAlcove_facets Φ hθ hhigh y).2 (fun i => by
    let q := facetIndex Φ hθ i
    have hq : q ∉ crossingWalls Φ x y := by
      rw [hxy]
      exact (hn i).symm
    have hx' := inwardPair_pos Φ q hx
    obtain ⟨ε, hε, he⟩ := inwardPair_sign Φ q
    have hyne := wallHeight_ne Φ hy q
    have hprod : 0 < wallHeight Φ q x * wallHeight Φ q y :=
      lt_of_le_of_ne (le_of_not_gt hq) (mul_ne_zero
        (wallHeight_ne Φ (mem_baseAlcove_complement Φ hx) q) hyne).symm
    change 0 < affineHeight (facetPair Φ θ.val i).1 (facetPair Φ θ.val i).2 y
    rw [← inwardPair_facet Φ hθ, he]
    rw [he] at hx'
    rcases hε with rfl | rfl
    · simp only [one_mul] at hx' ⊢
      exact (pos_iff_pos_of_mul_pos hprod).1 hx'
    · simp only [neg_one_mul, neg_pos] at hx' ⊢
      exact (neg_iff_neg_of_mul_pos hprod).1 hx')
  have hp' : p ∈ crossingWalls Φ x y := by rw [hxy]; rfl
  have hx' := inwardPair_pos Φ p hx
  have hy' := inwardPair_pos Φ p hyF
  obtain ⟨ε, hε, he⟩ := inwardPair_sign Φ p
  rw [he] at hx' hy'
  change wallHeight Φ p x * wallHeight Φ p y < 0 at hp'
  rcases hε with rfl | rfl
  · simp only [one_mul] at hx' hy'
    exact (mul_pos hx' hy').not_gt hp'
  · simp only [neg_one_mul, neg_pos] at hx' hy'
    exact (mul_pos_of_neg_of_neg hx' hy').not_gt hp'

private lemma facet_baseWall {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (i : Facet Φ) : BaseWall Φ (facetIndex Φ hθ i) := by
  classical
  let S : Set (Facet Φ) := {i}
  have hS : S ≠ Set.univ := by
    haveI : Nontrivial V := ⟨⟨θ.val, 0, Φ.root_ne_zero _ θ.property⟩⟩
    have hcard : Fintype.card (SimpleIndex Φ) = Module.finrank ℝ V :=
      (Module.finrank_eq_card_basis (simpleBasis Φ)).symm
    have hn : 0 < Fintype.card (SimpleIndex Φ) := hcard.symm ▸ Module.finrank_pos
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
    cases i with
    | none =>
      intro h
      have hj : some j ∈ S := h.symm ▸ Set.mem_univ (some j)
      exact Option.some_ne_none j (Set.mem_singleton_iff.mp hj)
    | some k =>
      intro h
      have hj : (none : Facet Φ) ∈ S := h.symm ▸ Set.mem_univ none
      have he : none = some k := Set.mem_singleton_iff.mp hj
      cases he
  obtain ⟨u, hzero, hpos⟩ := exists_facePoint Φ hθ hd S hS
  have hu := facetClosure Φ hθ hhigh (x := u) (fun j => by
    by_cases hj : j ∈ S
    · rw [hzero j hj]
    · exact (hpos j hj).le)
  obtain ⟨b, hb⟩ := baseAlcove_nonempty Φ
  obtain ⟨y, hy, hcross⟩ := exists_opposite_at_face Φ hb hu
  refine ⟨b, hb, y, hy, Set.ext (fun p => ?_)⟩
  rw [hcross]
  constructor
  · intro hp
    apply wall_of_single_facet Φ hθ p i
    intro x
    have hh := (wall_facet_support Φ hθ hd hhigh {i} p
      (by simpa [S] using hzero) (by simpa [S] using hpos) hp).2 x
    simpa only [Finset.sum_singleton] using hh
  · intro hp
    have hp' : p = facetIndex Φ hθ i := hp
    subst p
    obtain ⟨ε, hε, he⟩ := inwardPair_sign Φ (facetIndex Φ hθ i)
    have hh := he u
    rw [inwardPair_facet Φ hθ] at hh
    change facetHeight Φ θ.val u i = _ at hh
    rw [hzero i rfl] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by rcases hε with rfl | rfl <;> norm_num)

private lemma wallImage_height (g : AffineWeyl Φ) (p : V × ℤ) (hp : p.1 ∈ Φ.roots) (x : V) :
    affineHeight (wallImage Φ g p).1 (wallImage Φ g p).2 (affineApply Φ g x) =
      affineHeight p.1 p.2 x := by
  unfold affineHeight
  rw [wallImage_level Φ g hp]
  change inner ℝ (g.1.val x + g.2.val) (g.1.val p.1) -
    ((p.2 : ℝ) + inner ℝ g.2.val (g.1.val p.1)) = _
  rw [inner_add_left, weyl_inner]
  ring

private lemma image_inward_sign (g : AffineWeyl Φ) (p : WallIndex Φ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x,
      affineHeight (wallImage Φ g (inwardPair Φ p)).1 (wallImage Φ g (inwardPair Φ p)).2 x =
        ε * wallHeight Φ (moveWall Φ g p) x := by
  obtain ⟨ε, hε, hpre⟩ := inwardPair_sign Φ p
  obtain ⟨δ, hδ, _, hpost⟩ := moveWall_spec Φ g p
  refine ⟨ε * δ, ?_, fun x => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · let y := affineUnapply Φ g x
    have he : affineApply Φ g y = x := affine_apply_unapply Φ g x
    have h₁ := wallImage_height Φ g (inwardPair Φ p) (inwardPair_root Φ p) y
    rw [he, hpre] at h₁
    have h₂ := hpost y
    rw [he] at h₂
    rw [h₁, h₂]
    rcases hδ with rfl | rfl <;> ring

private lemma shiWall_of_signed_height (w : V × ℤ) (q : WallIndex Φ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (he : ∀ x, affineHeight w.1 w.2 x = ε * wallHeight Φ q x) :
    shiWall Φ w.1 w.2 ↔ q.2 = 0 ∨ q.2 = 1 := by
  obtain ⟨ha, hk⟩ := affineHeight_scaled_eq (b := q.1.val) (l := q.2) he
  have hp : -q.1.val ∉ positiveRoots Φ := by
    intro h
    have h' := h.2
    rw [inner_neg_right] at h'
    linarith [q.1.property.2]
  rcases hε with rfl | rfl
  · simp only [one_smul] at ha
    have h : w.2 = q.2 := by exact_mod_cast (by simpa using hk : (w.2 : ℝ) = (q.2 : ℝ))
    simp [shiWall, ha, h, hp, q.1.property]
  · simp only [neg_one_smul] at ha
    have h : w.2 = -q.2 := by exact_mod_cast (by simpa using hk : (w.2 : ℝ) = ((-q.2 : ℤ) : ℝ))
    simp [shiWall, ha, h, hp, q.1.property]

private lemma image_inward_floor_iff (g : AffineWeyl Φ) (p : WallIndex Φ) (b : V)
    {x : V} (hx : x ∈ baseAlcove Φ) :
    nonShiFloor Φ b (wallImage Φ g (inwardPair Φ p)).1 (wallImage Φ g (inwardPair Φ p)).2 ↔
      moveWall Φ g p ∈ crossingWalls Φ b (affineApply Φ g x) ∧
        (moveWall Φ g p).2 ≠ 0 ∧ (moveWall Φ g p).2 ≠ 1 := by
  let w := wallImage Φ g (inwardPair Φ p)
  let q := moveWall Φ g p
  obtain ⟨ε, hε, he⟩ := image_inward_sign Φ g p
  have hs := not_congr (shiWall_of_signed_height Φ w q hε he)
  rw [not_or] at hs
  have hp : 0 < affineHeight w.1 w.2 (affineApply Φ g x) := by
    rw [wallImage_height Φ g _ (inwardPair_root Φ p)]
    exact inwardPair_pos Φ p hx
  change (_ ∧ ¬ shiWall Φ w.1 w.2) ↔
    wallHeight Φ q b * wallHeight Φ q (affineApply Φ g x) < 0 ∧ _
  rw [hs]
  apply and_congr_left
  intro _
  have hneg : inner ℝ b w.1 < (w.2 : ℝ) ↔ affineHeight w.1 w.2 b < 0 := sub_neg.symm
  change inner ℝ b w.1 < (w.2 : ℝ) ↔ _
  rw [hneg, he]
  rw [he] at hp
  rcases hε with rfl | rfl
  · simp only [one_mul] at hp ⊢
    exact ⟨fun h => mul_neg_of_neg_of_pos h hp, fun h => (mul_neg_iff.mp h).resolve_left
      (fun hh => hp.not_gt hh.2) |>.1⟩
  · simp only [neg_one_mul, neg_pos, neg_lt_zero] at hp ⊢
    exact ⟨fun h => mul_neg_of_pos_of_neg h hp, fun h => (mul_neg_iff.mp h).resolve_right
      (fun hh => hp.not_gt hh.2) |>.1⟩

private lemma within_point (R : ShiRegion Φ) (A : Within Φ R) :
    ∃ y, ∃ hy : y ∈ arrangementComplement Φ Set.univ, ∃ hyR : y ∈ (R : Set V),
      withinAt Φ R y hy hyR = A := by
  obtain ⟨y, hy, he⟩ := A.val.property
  have hyA : y ∈ (A.val : Set V) := he ▸ mem_connectedComponentIn hy
  exact ⟨y, hy, A.property hyA, Subtype.ext (alcove_eq_at Φ A.val hy hyA)⟩

private lemma tile_at_base (g : AffineWeyl Φ) {x : V} (hx : x ∈ baseAlcove Φ) :
    tileAlcove Φ g = alcoveAt Φ (affineApply Φ g x)
      (affineApply_complement Φ g (mem_baseAlcove_complement Φ hx)) :=
  (alcove_eq_at Φ (tileAlcove Φ g) _ ⟨x, hx, rfl⟩).symm

private lemma affineInv_involutive (g : AffineWeyl Φ) : affineInv Φ (affineInv Φ g) = g := by
  apply affine_ext Φ
  intro z
  rw [affineApply_inv]
  apply (Function.LeftInverse.injective (affine_unapply_apply Φ (affineInv Φ g)))
  rw [affine_apply_unapply, affineApply_inv, affine_unapply_apply]

private lemma descent_facet_of_single {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (R : ShiRegion Φ) (g : AffineWeyl Φ) {b x y : V}
    (hx : x ∈ baseAlcove Φ) (hxR : affineApply Φ g x ∈ (R : Set V))
    (hy : y ∈ arrangementComplement Φ Set.univ) (hyR : y ∈ (R : Set V))
    (p : WallIndex Φ) (hp : p ∈ crossingWalls Φ b (affineApply Φ g x))
    (hxy : crossingWalls Φ (affineApply Φ g x) y = {p}) :
    ∃ i, p = moveWall Φ g (facetIndex Φ hθ i) ∧
      nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val i)).1
        (wallImage Φ g (facetPair Φ θ.val i)).2 := by
  have hx' := affineApply_complement Φ g (mem_baseAlcove_complement Φ hx)
  have hbase := (baseWall_cover_step Φ hx' hy hxy g (tile_at_base Φ g hx)).1
  obtain ⟨i, hi⟩ := baseWall_facet Φ hθ hhigh _ hbase
  have hpi := moveWall_inv Φ (affineInv Φ g) p
  rw [affineInv_involutive Φ g, hi] at hpi
  have hpi := hpi.symm
  have hnon := nonShi_of_crossing_within Φ hx' hxR hyR (p := p) (by rw [hxy]; rfl)
  rw [hpi] at hp hnon
  refine ⟨i, hpi, ?_⟩
  rw [← inwardPair_facet Φ hθ]
  exact (image_inward_floor_iff Φ g _ b hx).2 ⟨hp, hnon⟩

private lemma facet_wall_descent {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    {b : V} (hb : b ∈ baseAlcove Φ) (R : ShiRegion Φ) (g : AffineWeyl Φ)
    (hg : (tileAlcove Φ g : Set V) ⊆ R) :
    (∃ B : Within Φ R, descent Φ R ⟨tileAlcove Φ g, hg⟩ B) ↔
      ∃ w ∈ facetWalls Φ θ.val, nonShiFloor Φ b (wallImage Φ g w).1 (wallImage Φ g w).2 := by
  obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
  let v := affineApply Φ g x
  have hv := affineApply_complement Φ g (mem_baseAlcove_complement Φ hx)
  have hvR : v ∈ (R : Set V) := hg ⟨x, hx, rfl⟩
  have hvA : withinAt Φ R v hv hvR = ⟨tileAlcove Φ g, hg⟩ :=
    Subtype.ext (tile_at_base Φ g hx).symm
  rw [← hvA]
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨y, hy, hyR, rfl⟩ := within_point Φ R B
    obtain ⟨p, hp, hxy⟩ := (descent_iff_single Φ hb hv hvR hy hyR).1 hB
    obtain ⟨i, _, hi⟩ := descent_facet_of_single Φ hθ hhigh R g hx hvR hy hyR p hp hxy
    exact ⟨facetPair Φ θ.val i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    let p := facetIndex Φ hθ i
    have hp := facet_baseWall Φ hθ hd hhigh i
    let y := affineApply Φ (wallReflection Φ p) x
    have hy := affineApply_complement Φ (wallReflection Φ p) (mem_baseAlcove_complement Φ hx)
    have hxy : crossingWalls Φ x y = {p} := crossing_baseReflection Φ hx hp
    have hz := affineApply_complement Φ g hy
    have hcross := crossingWalls_move_single Φ g hxy
    rw [← inwardPair_facet Φ hθ] at hi
    obtain ⟨hsep, hnon⟩ := (image_inward_floor_iff Φ g p b hx).1 hi
    have hzR := same_region_of_nonShi_crossing Φ hv hvR hz (fun q hq => by
      rw [hcross] at hq
      have hq' : q = moveWall Φ g p := hq
      exact hq'.symm ▸ hnon)
    exact ⟨withinAt Φ R _ hz hzR, (descent_iff_single Φ hb hv hvR hz hzR).2 ⟨_, hsep, hcross⟩⟩

private lemma face_wall_floor {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (g : AffineWeyl Φ) {b u : V} (hb : b ∈ baseAlcove Φ) {i j : Facet Φ} (hij : i ≠ j)
    (hzero : ∀ k, k = i ∨ k = j → facetHeight Φ θ.val u k = 0)
    (hpos : ∀ k, k ≠ i → k ≠ j → 0 < facetHeight Φ θ.val u k)
    (hi : nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val i)).1
      (wallImage Φ g (facetPair Φ θ.val i)).2)
    (hj : nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val j)).1
      (wallImage Φ g (facetPair Φ θ.val j)).2)
    (p : WallIndex Φ) (hp : wallHeight Φ p u = 0) :
    nonShiFloor Φ b (wallImage Φ g (inwardPair Φ p)).1 (wallImage Φ g (inwardPair Φ p)).2 := by
  classical
  let P := inwardPair Φ p
  let I := facetPair Φ θ.val i
  let J := facetPair Φ θ.val j
  let c := facetCoeff Φ θ.val P.1 P.2
  have hP := inwardPair_root Φ p
  obtain ⟨hnonneg, hs⟩ := wall_facet_support Φ hθ hd hhigh {i, j} p
    (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hzero)
    (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or, and_imp] using hpos) hp
  have hn (k : Facet Φ) : ∃ n : ℕ, c k = (n : ℝ) := by
    obtain ⟨z, hz⟩ := facetCoeff_integral Φ θ.property hP P.2 k
    change c k = (z : ℝ) at hz
    have hz' : (0 : ℝ) ≤ (z : ℝ) := hz ▸ hnonneg k
    have hz₀ : 0 ≤ z := by exact_mod_cast hz'
    exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz₀]⟩
  obtain ⟨m, hm⟩ := hn i
  obtain ⟨n, hn'⟩ := hn j
  have hsum (x : V) : affineHeight P.1 P.2 x =
      (m : ℝ) * facetHeight Φ θ.val x i + (n : ℝ) * facetHeight Φ θ.val x j := by
    have hx := hs x
    rw [Finset.sum_pair hij] at hx
    change affineHeight P.1 P.2 x = c i * facetHeight Φ θ.val x i + c j * facetHeight Φ θ.val x j at hx
    rwa [hm, hn'] at hx
  by_cases h₀ : m = 0
  · have he := wall_of_single_facet Φ hθ p j (c := (n : ℝ)) (by simpa [h₀] using hsum)
    rwa [he, inwardPair_facet Φ hθ]
  by_cases h₁ : n = 0
  · have he := wall_of_single_facet Φ hθ p i (c := (m : ℝ)) (by simpa [h₁] using hsum)
    rwa [he, inwardPair_facet Φ hθ]
  let a := wallImage Φ g I
  let e := wallImage Φ g J
  have he : wallImage Φ g P =
      (m • a.1 + n • e.1, (m : ℤ) * a.2 + (n : ℤ) * e.2) := by
    apply affineHeight_injective
    intro z
    let x := affineUnapply Φ g z
    have hx : affineApply Φ g x = z := affine_apply_unapply Φ g z
    rw [← hx, affineHeight_nat_add a e]
    change affineHeight (wallImage Φ g P).1 (wallImage Φ g P).2 (affineApply Φ g x) =
      (m : ℝ) * affineHeight (wallImage Φ g I).1 (wallImage Φ g I).2 (affineApply Φ g x) +
      (n : ℝ) * affineHeight (wallImage Φ g J).1 (wallImage Φ g J).2 (affineApply Φ g x)
    rw [wallImage_height Φ g P hP, wallImage_height Φ g I (facetPair_root Φ θ.property i),
      wallImage_height Φ g J (facetPair_root Φ θ.property j)]
    exact hsum x
  change nonShiFloor Φ b (wallImage Φ g P).1 (wallImage Φ g P).2
  rw [he]
  exact intermediate_not_shi Φ b hb
    (weyl_roots Φ g.1 (facetPair_root Φ θ.property i))
    (weyl_roots Φ g.1 (facetPair_root Φ θ.property j)) hi hj m n h₀ h₁

private lemma opposite_of_descending_facets {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (g : AffineWeyl Φ) {b x : V} (hb : b ∈ baseAlcove Φ) (hx : x ∈ baseAlcove Φ)
    {i j : Facet Φ} (hij : i ≠ j)
    (hi : nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val i)).1
      (wallImage Φ g (facetPair Φ θ.val i)).2)
    (hj : nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val j)).1
      (wallImage Φ g (facetPair Φ θ.val j)).2) :
    ∃ z ∈ arrangementComplement Φ Set.univ,
      moveWall Φ g (facetIndex Φ hθ i) ∈ crossingWalls Φ (affineApply Φ g x) z ∧
      moveWall Φ g (facetIndex Φ hθ j) ∈ crossingWalls Φ (affineApply Φ g x) z ∧
      ∀ q ∈ crossingWalls Φ (affineApply Φ g x) z,
        q ∈ crossingWalls Φ b (affineApply Φ g x) ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 := by
  classical
  let S : Finset (Facet Φ) := {i, j}
  have hS : (S : Set (Facet Φ)) ≠ Set.univ := by
    intro h
    let v := affineUnapply Φ g b
    have hneg (k : Facet Φ)
        (hk : nonShiFloor Φ b (wallImage Φ g (facetPair Φ θ.val k)).1
          (wallImage Φ g (facetPair Φ θ.val k)).2) : facetHeight Φ θ.val v k ≤ 0 := by
      change affineHeight (facetPair Φ θ.val k).1 (facetPair Φ θ.val k).2 v ≤ 0
      rw [← wallImage_height Φ g _ (facetPair_root Φ θ.property k), affine_apply_unapply]
      exact (sub_neg.mpr hk.1).le
    have hsum : ∑ k, facetWeight Φ θ.val k * facetHeight Φ θ.val v k ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      have hk : k ∈ (S : Set (Facet Φ)) := h.symm ▸ Set.mem_univ k
      change k ∈ S at hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact mul_nonpos_of_nonneg_of_nonpos (facetWeight_pos Φ hθ hd _).le (hneg _ hi)
      · have hh := Finset.mem_singleton.mp hk
        subst k
        exact mul_nonpos_of_nonneg_of_nonpos (facetWeight_pos Φ hθ hd _).le (hneg _ hj)
    rw [facetWeight_sum] at hsum
    exact zero_lt_one.not_ge hsum
  obtain ⟨u, hzero, hpos⟩ := exists_facePoint Φ hθ hd (S : Set (Facet Φ)) hS
  have hu := facetClosure Φ hθ hhigh (x := u) (fun k => by
    by_cases hk : k ∈ S
    · rw [hzero k hk]
    · exact (hpos k hk).le)
  obtain ⟨y, hy, hcross⟩ := exists_opposite_at_face Φ hx hu
  have hfacet (k : Facet Φ) (hk : k ∈ S) :
      moveWall Φ g (facetIndex Φ hθ k) ∈ crossingWalls Φ (affineApply Φ g x) (affineApply Φ g y) := by
    rw [crossing_moveWall, hcross]
    obtain ⟨ε, hε, he⟩ := inwardPair_sign Φ (facetIndex Φ hθ k)
    have hs := he u
    rw [inwardPair_facet Φ hθ] at hs
    change facetHeight Φ θ.val u k = _ at hs
    rw [hzero k hk] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by rcases hε with rfl | rfl <;> norm_num)
  refine ⟨affineApply Φ g y, affineApply_complement Φ g hy, hfacet i (by simp [S]),
    hfacet j (by simp [S]), fun q hq => ?_⟩
  let p := moveWall Φ (affineInv Φ g) q
  have he : moveWall Φ g p = q := by
    have he := moveWall_inv Φ (affineInv Φ g) q
    rwa [affineInv_involutive Φ g] at he
  rw [← he] at hq ⊢
  rw [crossing_moveWall, hcross] at hq
  exact (image_inward_floor_iff Φ g p b hx).1
    (face_wall_floor Φ hθ hd hhigh g hb hij
      (by simpa only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hzero)
      (by simpa only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp]
        using hpos) hi hj p hq)

private lemma fork_branch_downward {b v y z : V}
    (hb : b ∈ arrangementComplement Φ Set.univ)
    (hv : v ∈ arrangementComplement Φ Set.univ)
    (hy : y ∈ arrangementComplement Φ Set.univ)
    (hz : z ∈ arrangementComplement Φ Set.univ)
    {p : WallIndex Φ} (hp : p ∈ crossingWalls Φ v z)
    (hvy : crossingWalls Φ v y = {p}) (hvz : crossingWalls Φ v z ⊆ crossingWalls Φ b v) :
    crossingWalls Φ y z ⊆ crossingWalls Φ b y := by
  intro q hq
  have he := (crossing_xor Φ hv hy hz q).1 hq
  have hh : q ∉ crossingWalls Φ v y ∧ q ∈ crossingWalls Φ v z := by
    refine he.resolve_left (fun hh => ?_)
    have hq' := hh.1
    rw [hvy] at hq'
    have hq'' : q = p := hq'
    exact hh.2 (hq''.symm ▸ hp)
  have hqv := hvz hh.2
  by_contra hqy
  exact hh.1 ((crossing_xor Φ hb hv hy q).2 (Or.inl ⟨hqv, hqy⟩))

private lemma facet_diamond {θ : (Φ.roots : Set V)} (hθ : θ.val ∈ positiveRoots Φ)
    (hd : Dominant Φ θ.val)
    (hhigh : ∀ a ∈ positiveRoots Φ, ∀ i, simpleCoord Φ a i ≤ simpleCoord Φ θ.val i)
    (R : ShiRegion Φ) {A B C : Within Φ R}
    (hAB : descent Φ R A B) (hAC : descent Φ R A C) :
    ∃ t, Relation.ReflTransGen (descent Φ R) B t ∧ Relation.ReflTransGen (descent Φ R) C t := by
  obtain ⟨g, hg⟩ := tileAlcove_surjective Φ A.val
  obtain ⟨b, hb⟩ := baseAlcove_nonempty Φ
  obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
  let v := affineApply Φ g x
  have hv := affineApply_complement Φ g (mem_baseAlcove_complement Φ hx)
  have hvR : v ∈ (R : Set V) := A.property (hg ▸ (show v ∈ (tileAlcove Φ g : Set V) from ⟨x, hx, rfl⟩))
  have hvA : withinAt Φ R v hv hvR = A := Subtype.ext ((tile_at_base Φ g hx).symm.trans hg)
  obtain ⟨y, hy, hyR, rfl⟩ := within_point Φ R B
  obtain ⟨y', hy', hy'R, rfl⟩ := within_point Φ R C
  rw [← hvA] at hAB hAC
  obtain ⟨p, hp, hvy⟩ := (descent_iff_single Φ hb hv hvR hy hyR).1 hAB
  obtain ⟨q, hq, hvy'⟩ := (descent_iff_single Φ hb hv hvR hy' hy'R).1 hAC
  obtain ⟨i, hi, hfi⟩ := descent_facet_of_single Φ hθ hhigh R g hx hvR hy hyR p hp hvy
  obtain ⟨j, hj, hfj⟩ := descent_facet_of_single Φ hθ hhigh R g hx hvR hy' hy'R q hq hvy'
  by_cases h : p = q
  · have he : crossingWalls Φ y y' = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      rw [crossing_xor Φ hv hy hy', hvy, hvy', h] at hs
      tauto
    have he' : withinAt Φ R y hy hyR = withinAt Φ R y' hy' hy'R :=
      Subtype.ext ((crossingWalls_empty_iff Φ hy hy').1 he)
    rw [he']
    exact ⟨_, .refl, .refl⟩
  · have hij : i ≠ j := fun hh => h (hi.trans (hh ▸ hj.symm))
    obtain ⟨z, hz, hzi, hzj, hzw⟩ := opposite_of_descending_facets Φ hθ hd hhigh g hb hx hij hfi hfj
    have hzR := same_region_of_nonShi_crossing Φ hv hvR hz (fun s hs => (hzw s hs).2)
    have hdown : crossingWalls Φ v z ⊆ crossingWalls Φ b v := fun s hs => (hzw s hs).1
    have h₁ := fork_branch_downward Φ (mem_baseAlcove_complement Φ hb) hv hy hz (hi.symm ▸ hzi) hvy hdown
    have h₂ := fork_branch_downward Φ (mem_baseAlcove_complement Φ hb) hv hy' hz (hj.symm ▸ hzj) hvy' hdown
    exact ⟨withinAt Φ R z hz hzR, downward_gallery Φ R hb hy hyR hz hzR h₁,
      downward_gallery Φ R hb hy' hy'R hz hzR h₂⟩

private lemma stableElements_to_region_bijective
    (x : V) (walls : Set (V × ℤ))
    (tile_bijective : Function.Bijective (tileAlcove Φ))
    (minimal_iff : ∀ (g : AffineWeyl Φ) (R : ShiRegion Φ),
      (tileAlcove Φ g : Set V) ⊆ R →
      (IsMinimalAlcove Φ R (tileAlcove Φ g) ↔ affineUnapply Φ g x ∈ sommers walls))
    (minimal_unique : ∀ (R : ShiRegion Φ) (A B : Alcove Φ),
      IsMinimalAlcove Φ R A → IsMinimalAlcove Φ R B → A = B) :
    Function.Bijective (fun g : StableElements Φ x walls =>
      (alcove_shiRegion Φ (tileAlcove Φ g.val)).choose) := by
  have hmin (g : StableElements Φ x walls) :
      IsMinimalAlcove Φ (alcove_shiRegion Φ (tileAlcove Φ g.val)).choose
        (tileAlcove Φ g.val) :=
    (minimal_iff _ _ (alcove_shiRegion Φ (tileAlcove Φ g.val)).choose_spec.1).2 g.2
  constructor
  · intro g h he
    apply Subtype.ext
    have he' : (alcove_shiRegion Φ (tileAlcove Φ g.val)).choose =
        (alcove_shiRegion Φ (tileAlcove Φ h.val)).choose := he
    exact tile_bijective.1 (minimal_unique _ _ _ (hmin g) (he'.symm ▸ hmin h))
  · intro R
    obtain ⟨A, hA⟩ := exists_minimal Φ R
    obtain ⟨g, rfl⟩ := tile_bijective.2 A
    refine ⟨⟨g, (minimal_iff g R hA.1).1 hA⟩, ?_⟩
    exact ((alcove_shiRegion Φ (tileAlcove Φ g)).choose_spec.2 R hA.1).symm

private structure ShiGeometry where
  walls : Set (V × ℤ)
  wall_root : ∀ wall ∈ walls, wall.1 ∈ Φ.roots
  diamond : ∀ (R : ShiRegion Φ) {a b c : Within Φ R},
    descent Φ R a b → descent Φ R a c →
    ∃ t, Relation.ReflTransGen (descent Φ R) b t ∧ Relation.ReflTransGen (descent Φ R) c t
  wall_descent : ∀ {x}, x ∈ baseAlcove Φ → ∀ (R : ShiRegion Φ) (g : AffineWeyl Φ)
    (hg : (tileAlcove Φ g : Set V) ⊆ R),
    (∃ b : Within Φ R, descent Φ R ⟨tileAlcove Φ g, hg⟩ b) ↔
      ∃ wall ∈ walls, nonShiFloor Φ x (wallImage Φ g wall).1 (wallImage Φ g wall).2
  shift : AffineWeyl Φ
  shift_spec : ∀ y, y ∈ sommers walls ↔
    affineApply Φ shift y ∈ scaled (shiModulus Φ) (baseAlcove Φ)
  scale : ℝ
  scale_ne : scale ≠ 0
  scale_mem : ∀ t ∈ corootLattice Φ, scale • t ∈ rootLattice Φ
  lacing : ℤ
  bezout : ∃ a b : ℤ, a * lacing + b * shiModulus Φ = 1
  scale_range : ∀ q : rootLattice Φ, lacing • q ∈ LinearMap.range (corootToRoot Φ scale scale_mem)

private theorem shiGeometry_exists : Nonempty (ShiGeometry Φ) := by
  obtain ⟨θ, hθ, hd, hhigh, hmax⟩ := exists_highest_root Φ
  let walls := facetWalls Φ θ.val
  obtain ⟨shift, hshift⟩ := facet_shift_exists Φ hθ hd hmax hhigh
  obtain ⟨d, hlen, ⟨m, hm⟩⟩ :
      ∃ d : ℤ, (∀ a ∈ Φ.roots, inner ℝ θ.val θ.val = inner ℝ a a ∨
        inner ℝ θ.val θ.val = (d : ℝ) * inner ℝ a a) ∧
        d ∣ (coxeterNumber Φ : ℤ) := by
    rcases root_lengths Φ hmax with h | ⟨b, d, hdratio, hdb, ht⟩
    · exact ⟨1, fun a ha => Or.inl (h a ha).symm, one_dvd _⟩
    · refine ⟨d, ?_, lacing_dvd_coxeter Φ hθ hd hmax b d hdratio hdb ht⟩
      intro a ha
      rcases ht a ha with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; exact hdb)
  obtain ⟨hs, hrange⟩ := scale_lattices Φ d hlen
  refine ⟨{ walls := walls
            wall_root := facetWalls_root Φ θ.property
            diamond := facet_diamond Φ hθ hd hhigh
            wall_descent := fun hx => facet_wall_descent Φ hθ hd hhigh hx
            shift := shift
            shift_spec := hshift
            scale := inner ℝ θ.val θ.val / 2
            scale_ne := div_ne_zero (real_inner_self_pos.mpr
              (Φ.root_ne_zero _ θ.property)).ne' (by norm_num)
            scale_mem := hs
            lacing := d
            bezout := ⟨-m, 1, ?_⟩
            scale_range := hrange }⟩
  simp only [shiModulus, Nat.cast_add, Nat.cast_one, one_mul, hm]
  ring

private lemma ShiGeometry.minimal_iff_stable (G : ShiGeometry Φ)
    {x : V} (hx : x ∈ baseAlcove Φ) (g : AffineWeyl Φ) (R : ShiRegion Φ)
    (hg : (tileAlcove Φ g : Set V) ⊆ R) :
    IsMinimalAlcove Φ R (tileAlcove Φ g) ↔ affineUnapply Φ g x ∈ sommers G.walls := by
  rw [minimal_iff_no_descent Φ R (G.diamond R) (gallery_connected Φ R) ⟨_, hg⟩,
    ← no_nonShi_floors_iff Φ G.walls G.wall_root hx g]
  have h := not_congr (G.wall_descent hx R g hg)
  push_neg at h
  exact h

private lemma ShiGeometry.minimal_unique (G : ShiGeometry Φ) (R : ShiRegion Φ)
    (A B : Alcove Φ) (ha : IsMinimalAlcove Φ R A) (hb : IsMinimalAlcove Φ R B) : A = B := by
  let a : Within Φ R := ⟨A, ha.1⟩
  let b : Within Φ R := ⟨B, hb.1⟩
  have ha' := (minimal_iff_no_descent Φ R (G.diamond R) (gallery_connected Φ R) a).1 ha
  have hb' := (minimal_iff_no_descent Φ R (G.diamond R) (gallery_connected Φ R) b).1 hb
  have he := normalForm_eq_of_connected (fun a : Within Φ R => alcoveLength Φ a.val)
    (descent Φ R) (descent_decreases Φ) (G.diamond R) ha' hb' (gallery_connected Φ R a b)
  exact congrArg Subtype.val he

end OMA.ShiProof

open OMA.S_mo_370892 OMA.ShiProof in
theorem OMA.solution : type_of% @OMA.S_mo_370892.main := by
  classical
  intro V _ _ _ Φ
  obtain ⟨G⟩ := shiGeometry_exists Φ
  obtain ⟨x, hx⟩ := baseAlcove_nonempty Φ
  let p := shiModulus Φ
  have ht := tileAlcove_bijective Φ (tile_fundamental Φ)
  let f : StableElements Φ x G.walls ≃ ShiRegion Φ :=
    Equiv.ofBijective _ (stableElements_to_region_bijective Φ x G.walls ht
      (ShiGeometry.minimal_iff_stable Φ G hx) (ShiGeometry.minimal_unique Φ G))
  let q : StableElements Φ x G.walls ≃ CorootTorus Φ p :=
    Equiv.ofBijective _ (andersonMark_bijective Φ hx G.walls G.shift
      (shiModulus_ne_zero Φ) (tile_fundamental Φ) G.shift_spec)
  obtain ⟨a, b, hab⟩ := G.bezout
  let j : CorootTorus Φ p ≃ RootTorus Φ :=
    Equiv.ofBijective (corootTorusToRoot Φ G.scale_mem) (modulo_bijective_of_bezout
      (corootToRoot Φ G.scale G.scale_mem) (corootToRoot_injective Φ G.scale_ne G.scale_mem)
      p G.lacing a b hab G.scale_range)
  let e := f.symm.trans (q.trans j)
  refine ⟨transportAction Φ e, e, ?_, ?_⟩
  · intro w R R' A A' hA hA' hw
    obtain ⟨g, rfl⟩ := ht.2 A
    obtain ⟨g', rfl⟩ := ht.2 A'
    have hgg' : affineLeft Φ w g = g' := by
      apply ht.1
      apply Subtype.ext
      exact (affineTile_left Φ (baseAlcove Φ) w g).trans hw
    let a : StableElements Φ x G.walls := ⟨g, (ShiGeometry.minimal_iff_stable Φ G hx g R hA.1).1 hA⟩
    let a' : StableElements Φ x G.walls := ⟨g', (ShiGeometry.minimal_iff_stable Φ G hx g' R' hA'.1).1 hA'⟩
    have hfa : f a = R := ((alcove_shiRegion Φ (tileAlcove Φ g)).choose_spec.2 R hA.1).symm
    have hfa' : f a' = R' := ((alcove_shiRegion Φ (tileAlcove Φ g')).choose_spec.2 R' hA'.1).symm
    have hp : e R = corootTorusToRoot Φ G.scale_mem (andersonMark Φ (p := p) G.shift g) := by
      rw [← hfa]
      change j (q (f.symm (f a))) = _
      rw [f.symm_apply_apply]
      rfl
    have hp' : e R' = corootTorusToRoot Φ G.scale_mem (andersonMark Φ (p := p) G.shift g') := by
      rw [← hfa']
      change j (q (f.symm (f a'))) = _
      rw [f.symm_apply_apply]
      rfl
    change e.symm (torusTranslate Φ w (e R)) = R'
    apply e.injective
    rw [e.apply_symm_apply, hp, hp', ← hgg', andersonMark_left, corootTorusToRoot_equivariant]
  · intro w R
    exact e.apply_symm_apply _
