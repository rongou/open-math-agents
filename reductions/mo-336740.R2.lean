import OMAStatements.S_mo_336740

-- Reduction mo-336740.R2 of Almost disjoint families on ω₁
-- Credit: @shalunov
-- Source: https://mathoverflow.net/questions/336740
-- PR #255630 also uses the division by the size of the continuum.
-- The continuum-ℵ₂ argument is the successor-cardinal case of Jech,
-- Set Theory, Lemma 29.12, following Baumgartner (1976).
-- Here a cover-free family is equivalent to a positive antichain for some
-- countably complete ideal. This gives an exact obstruction by separating
-- two saturation properties. The model realizing this obstruction is
-- external: Baumgartner and Taylor, Saturation properties of ideals in
-- generic extensions I (1982), Corollary 2.3(a) and Theorem 6.2(a).
namespace OMA.R_mo_336740_R2

open Set

open Cardinal in
private theorem codes_of_CH :
    Cardinal.continuum.{0} = Cardinal.aleph 1 →
    ∀ (X : Type), Cardinal.mk X = Cardinal.aleph 1 →
      Nonempty ((X × {s : Set X // s.Countable}) ↪ X) := by
  classical
  intro hCH X hX
  change (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 1 at hCH
  let enumerate : Option (ℕ → X) → {s : Set X // s.Countable}
    | none => ⟨∅, Set.countable_empty⟩
    | some f => ⟨Set.range f, Set.countable_range f⟩
  have hs : Function.Surjective enumerate := by
    intro s
    rcases s.val.eq_empty_or_nonempty with h | h
    · exact ⟨none, Subtype.ext h.symm⟩
    · obtain ⟨f, hf⟩ := s.property.exists_eq_range h
      exact ⟨some f, Subtype.ext hf.symm⟩
  have hpower : (aleph 1 : Cardinal) ^ aleph0 = aleph 1 := by
    rw [← hCH, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hsets : Cardinal.mk {s : Set X // s.Countable} ≤ aleph 1 := by
    refine (mk_le_of_surjective hs).trans_eq ?_
    simp only [mk_option, mk_arrow, lift_id, mk_nat, hX, hpower, add_one_eq (aleph0_le_aleph 1)]
  apply (le_def _ _).mp
  rw [mk_prod, lift_id, lift_id, hX]
  exact (mul_le_mul_right hsets _).trans_eq (mul_eq_self (aleph0_le_aleph 1))

/-- Distinct subsets have different restrictions at every level beyond a point
of disagreement. Their coded branches therefore have countable intersection. -/
private theorem branch_of_small_initial_segments {X : Type} [LinearOrder X]
    (small : ∀ x : X, (Set.Iic x).Countable) (hX : Cardinal.mk X = Cardinal.aleph 1)
    (code : (X × {s : Set X // s.Countable}) ↪ X)
    (F : Set (Set X)) (hF : Cardinal.mk ↥F = Cardinal.aleph 3) :
    ∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
      (∀ A ∈ G, ¬ A.Countable) ∧ (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable) := by
  classical
  let row (A : Set X) (x : X) := code (x, ⟨A ∩ Set.Iic x, (small x).mono Set.inter_subset_right⟩)
  let branch (A : Set X) := Set.range (row A)
  have hi (A : Set X) : Function.Injective (row A) := fun _ _ h => congrArg Prod.fst (code.injective h)
  have big (A : Set X) : ¬ (branch A).Countable := by
    intro h
    have hh := Cardinal.le_aleph0_iff_set_countable.mpr h
    change Cardinal.mk ↥(Set.range (row A)) ≤ Cardinal.aleph0 at hh
    have heq := (Cardinal.mk_congr (Equiv.ofInjective (row A) (hi A))).symm
    rw [heq, hX] at hh
    exact Cardinal.aleph0_lt_aleph_one.not_ge hh
  have cross {A B : Set X} (hne : A ≠ B) : (branch A ∩ branch B).Countable := by
    obtain ⟨d, hd⟩ := not_forall.mp (show ¬ ∀ x, x ∈ A ↔ x ∈ B from fun h => hne (Set.ext h))
    apply ((small d).image (row A)).mono
    rintro z ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have exy : y = x := congrArg Prod.fst (code.injective hy)
    subst y
    refine ⟨x, ?_, rfl⟩
    change x ≤ d
    by_contra hxd
    have hdx : d ≤ x := (lt_of_not_ge hxd).le
    have same : B ∩ Set.Iic x = A ∩ Set.Iic x :=
      congrArg (fun z : X × {s : Set X // s.Countable} => z.2.val) (code.injective hy)
    have e := Set.ext_iff.mp same.symm d
    exact hd (by simpa only [Set.mem_inter_iff, Set.mem_Iic, and_iff_left hdx] using e)
  have hinj : Function.Injective branch := by
    intro A B h
    by_contra ne
    have hc := cross ne
    rw [← h, Set.inter_self] at hc
    exact big A hc
  let fam : F → Set X := fun A => branch A.val
  have hfam : Function.Injective fam := hinj.comp Subtype.val_injective
  refine ⟨Set.range fam, (Cardinal.mk_congr (Equiv.ofInjective fam hfam)).symm.trans hF, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    exact big A.val
  · rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hne
    exact cross (fun eq => hne (congrArg branch eq))
private theorem countable_initial_chart {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 1) :
    ∃ o : LinearOrder X, ∀ x : X, ({y | o.le y x} : Set X).Countable := by
  classical
  let J := (Cardinal.aleph.{0} 1).ord.ToType
  have hj : Cardinal.mk J = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans hj.symm)
  refine ⟨LinearOrder.lift' e e.injective, fun x => ?_⟩
  have hs : Cardinal.mk (Set.Iio (e x)) < Cardinal.aleph 1 := by
    simpa [J] using Cardinal.mk_Iio_lt (e x)
  have hc : (Set.Iio (e x)).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hs)
  have hc' : (Set.Iic (e x)).Countable := by
    rw [← Set.Iio_insert]
    exact hc.insert _
  exact hc'.preimage e.injective
private theorem branch_of_countable_codes {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 1)
    (code : (X × {s : Set X // s.Countable}) ↪ X)
    (F : Set (Set X)) (hF : Cardinal.mk ↥F = Cardinal.aleph 3) :
    ∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
      (∀ A ∈ G, ¬ A.Countable) ∧ (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable) := by
  obtain ⟨ord, hsmall⟩ := countable_initial_chart hX
  let _ : LinearOrder X := ord
  exact branch_of_small_initial_segments hsmall hX code F hF

/-- Replace each point of the carrier by an uncountable fiber. Distinct
cylinders have small intersection in the generated ideal, and the cover
hypothesis leaves a whole fiber over a private point. -/
private theorem privateFiberLift {X : Type} (family : Set (Set X))
    (hX : Cardinal.mk X = Cardinal.aleph 1) (hF : Cardinal.mk ↥family = Cardinal.aleph 3)
    (hfree : ∀ A ∈ family, ∀ cover : Set (Set X), cover ⊆ family \ {A} →
      cover.Countable → ¬ (A ⊆ ⋃₀ cover)) :
    ∃ I F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧ Set.univ ∉ I ∧
      (∀ S : Set X, S.Countable → S ∈ I) ∧
      (∀ S T : Set X, S ⊆ T → T ∈ I → S ∈ I) ∧
      (∀ C : Set (Set X), C.Countable → C ⊆ I → ⋃₀ C ∈ I) ∧
      (∀ A ∈ F, A ∉ I) ∧ (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ∈ I) := by
  classical
  have big : Cardinal.aleph0 < Cardinal.mk X := hX ▸ Cardinal.aleph0_lt_aleph_one
  let : Uncountable X := Cardinal.aleph0_lt_mk_iff.mp big
  obtain ⟨e⟩ : Nonempty (X × X ≃ X) := Cardinal.eq.mp (by
    simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mul_eq_self big.le)
  let cyl (i : family) : Set X := (fun t : X => (e.symm t).1) ⁻¹' i.val
  let I : Set (Set X) := {S | ∃ D : Set (family × family), D.Countable ∧
      (∀ z ∈ D, z.1 ≠ z.2) ∧ ∃ C : Set X, C.Countable ∧
      S ⊆ C ∪ ⋃ z ∈ D, cyl z.1 ∩ cyl z.2}
  have hsubset (S T : Set X) (h : S ⊆ T) (ht : T ∈ I) : S ∈ I := by
    obtain ⟨D, hd, hne, C, hc, bound⟩ := ht
    exact ⟨D, hd, hne, C, hc, h.trans bound⟩
  have hcount (S : Set X) (h : S.Countable) : S ∈ I :=
    ⟨∅, countable_empty, by simp, S, h, subset_union_left⟩
  have hclosed (U : Set (Set X)) (hU : U.Countable) (small : U ⊆ I) : ⋃₀ U ∈ I := by
    let : Countable U := hU
    choose D hd hne C hc cov using fun u : U => (small u.property :
      ∃ D : Set (family × family), D.Countable ∧ (∀ z ∈ D, z.1 ≠ z.2) ∧
        ∃ C : Set X, C.Countable ∧ u.val ⊆ C ∪ ⋃ z ∈ D, cyl z.1 ∩ cyl z.2)
    refine ⟨⋃ u, D u, countable_iUnion hd, ?_, ⋃ u, C u, countable_iUnion hc, ?_⟩
    · intro z hz
      obtain ⟨u, hu⟩ := mem_iUnion.mp hz
      exact hne u z hu
    · rintro x ⟨u, hu, hxu⟩
      rcases cov ⟨u,hu⟩ hxu with hh | hh
      · exact Or.inl (mem_iUnion.mpr ⟨⟨u, hu⟩, hh⟩)
      · obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hh
        exact Or.inr (mem_iUnion₂.mpr ⟨z, mem_iUnion.mpr ⟨⟨u,hu⟩, hz⟩, hx⟩)
  have hpos (i : family) : cyl i ∉ I := by
    rintro ⟨D, hd, hne, C, hc, cov⟩
    let other (z : family × family) : family := if z.1 = i then z.2 else z.1
    have hout : i ∉ other '' D := by
      rintro ⟨z, hz, hi⟩
      by_cases hh : z.1 = i
      · exact hne z hz (hh.trans (by simpa [other, hh] using hi.symm))
      · simp [other, hh] at hi
    let K := Subtype.val '' (other '' D)
    have hK : K ⊆ family \ {i.val} := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.property, fun he => hout ((Subtype.ext (mem_singleton_iff.mp he) : j = i) ▸ hj)⟩
    obtain ⟨x, hx, havoid⟩ := Set.not_subset.mp
      (hfree i.val i.property K hK ((hd.image other).image Subtype.val))
    apply not_countable_univ (α := X)
    apply (hc.image (fun t : X => (e.symm t).2)).mono
    intro y _
    have hxy : e (x,y) ∈ cyl i := by simpa [cyl] using hx
    rcases cov hxy with inside | inside
    · exact ⟨e (x,y), inside, by simp⟩
    · obtain ⟨z, hz, hleft, hright⟩ := mem_iUnion₂.mp inside
      apply False.elim (havoid ⟨(other z).val, ⟨other z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩)
      by_cases hh : z.1 = i
      · simpa [other, hh, cyl] using hright
      · simpa [other, hh, cyl] using hleft
  have hinter (i j : family) (ne : i ≠ j) : cyl i ∩ cyl j ∈ I := by
    refine ⟨{(i,j)}, countable_singleton _, ?_, ∅, countable_empty, ?_⟩
    · intro z hz
      obtain rfl := mem_singleton_iff.mp hz
      exact ne
    · intro x hx
      exact Or.inr (mem_iUnion₂.mpr ⟨(i,j), mem_singleton _, hx⟩)
  have hinj : Function.Injective cyl := by
    intro i j he
    by_contra ne
    exact hpos i (by simpa [← he] using hinter i j ne)
  obtain ⟨i⟩ : Nonempty family := Cardinal.mk_ne_zero_iff.mp (hF ▸ (Cardinal.aleph_pos _).ne')
  refine ⟨I, Set.range cyl, (Cardinal.mk_range_eq cyl hinj).trans hF,
    fun hu => hpos i (hsubset _ _ (subset_univ _) hu), hcount, hsubset, hclosed, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hpos j
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ h
    exact hinter j k (fun hh => h (congrArg cyl hh))

/-- At fixed carrier and cardinality, a family avoiding countable covers
exists precisely when some proper σ-ideal extending the countable sets
has a positive antichain of that cardinality. -/
theorem coverFree_iff_unsaturated {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 1) :
    (∃ F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
      (∀ A ∈ F, ¬ A.Countable) ∧
      (∀ A ∈ F, ∀ C : Set (Set X), C ⊆ F \ {A} → C.Countable → ¬ A ⊆ ⋃₀ C)) ↔
    ∃ I F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
      Set.univ ∉ I ∧
      (∀ S : Set X, S.Countable → S ∈ I) ∧
      (∀ S T : Set X, S ⊆ T → T ∈ I → S ∈ I) ∧
      (∀ C : Set (Set X), C.Countable → C ⊆ I → ⋃₀ C ∈ I) ∧
      (∀ A ∈ F, A ∉ I) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ∈ I) := by
  constructor
  · rintro ⟨F, hF, _, h⟩
    exact privateFiberLift F hX hF h
  · rintro ⟨I, F, hF, _, small, down, sigma, positive, inter⟩
    refine ⟨F, hF, fun A hA h => positive A hA (small _ h), ?_⟩
    intro A hA C sub hc cover
    let pieces := (fun B : Set X => A ∩ B) '' C
    have allSmall : pieces ⊆ I := by
      rintro _ ⟨B, hB, rfl⟩
      exact inter A hA B (sub hB).1 (fun e => (sub hB).2 e.symm)
    apply positive A hA
    apply down _ _ _ (sigma pieces (hc.image _) allSmall)
    intro x hx
    obtain ⟨B, hB, hxB⟩ := cover hx
    exact ⟨A ∩ B, ⟨B, hB, rfl⟩, hx, hxB⟩

/-- The registered implication fails exactly when the countable-set ideal is
ℵ₃-saturated on some ℵ₁-sized carrier and another proper σ-ideal extending
it is not ℵ₃-saturated there. -/
theorem failure_iff_saturation_separation :
    (¬ (type_of% @OMA.S_mo_336740.main)) ↔
    ∃ X : Type, Cardinal.mk X = Cardinal.aleph 1 ∧
      (¬ (∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
        (∀ A ∈ G, ¬ A.Countable) ∧
        (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable))) ∧
      (∃ I F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
        Set.univ ∉ I ∧
        (∀ S : Set X, S.Countable → S ∈ I) ∧
        (∀ S T : Set X, S ⊆ T → T ∈ I → S ∈ I) ∧
        (∀ C : Set (Set X), C.Countable → C ⊆ I → ⋃₀ C ∈ I) ∧
        (∀ A ∈ F, A ∉ I) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ∈ I)) := by
  classical
  constructor
  · intro failed
    by_contra none
    apply failed
    intro X F hX hF pos free
    by_contra saturated
    exact none ⟨X, hX, saturated, (coverFree_iff_unsaturated hX).mp ⟨F, hF, pos, free⟩⟩
  · rintro ⟨X, hX, saturated, witness⟩ claimed
    obtain ⟨F, hF, pos, free⟩ := (coverFree_iff_unsaturated hX).mpr witness
    exact saturated (claimed X F hX hF pos free)

private theorem continuum_cases : Cardinal.continuum.{0} = Cardinal.aleph 1 ∨
    Cardinal.continuum.{0} = Cardinal.aleph 2 ∨ Cardinal.aleph 3 ≤ Cardinal.continuum.{0} := by
  have step (o : Ordinal.{0}) (h : Cardinal.aleph o < Cardinal.continuum) :
      Cardinal.aleph (o + 1) ≤ Cardinal.continuum := by
    rw [← Cardinal.succ_aleph, Order.succ_le_iff]
    exact h
  rcases Cardinal.aleph_one_le_continuum.eq_or_lt with h | h
  · exact Or.inl h.symm
  · have h₂ : Cardinal.aleph 2 ≤ Cardinal.continuum.{0} := by
      simpa only [one_add_one_eq_two] using step 1 h
    rcases h₂.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (by simpa only [show (2 : Ordinal) + 1 = 3 from rfl] using step 2 h))

open Cardinal in
private theorem largeFiberThree {I J : Type} (hI : Cardinal.mk I = Cardinal.aleph 3)
    (hJ : Cardinal.mk J ≤ Cardinal.aleph 2) (f : I → J) :
    ∃ j, Cardinal.mk {i : I // f i = j} = Cardinal.aleph 3 := by
  classical
  by_contra! h
  have hsucc : Order.succ (aleph.{0} 2) = aleph 3 := by
    simpa only [show (2 : Ordinal) + 1 = 3 from rfl] using succ_aleph (2 : Ordinal.{0})
  have hf (j : J) : Cardinal.mk {i : I // f i = j} ≤ aleph 2 := by
    apply Order.le_of_lt_succ
    rw [hsucc]
    exact lt_of_le_of_ne ((mk_le_of_injective Subtype.val_injective).trans_eq hI) (h j)
  have bound : aleph.{0} 3 ≤ aleph 2 := calc
    aleph 3 = Cardinal.mk I := hI.symm
    _ = Cardinal.mk (Σ j : J, {i : I // f i = j}) := (mk_congr (Equiv.sigmaFiberEquiv f)).symm
    _ = Cardinal.sum (fun j : J => Cardinal.mk {i : I // f i = j}) := mk_sigma _
    _ ≤ Cardinal.sum (fun _ : J => aleph 2) := sum_le_sum _ _ hf
    _ = Cardinal.mk J * aleph 2 := sum_const' J _
    _ ≤ aleph 2 * aleph 2 := mul_le_mul_left hJ _
    _ = aleph 2 := mul_eq_self (aleph0_le_aleph 2)
  exact (Order.lt_succ (aleph.{0} 2)).not_ge (hsucc.symm ▸ bound)

open Cardinal in
private theorem countable_codes_le_two {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 1)
    (h : Cardinal.continuum.{0} = Cardinal.aleph 2) :
    Cardinal.mk (X × {s : Set X // s.Countable}) ≤ Cardinal.aleph 2 := by
  classical
  let enumerate : Option (ℕ → X) → {s : Set X // s.Countable}
    | none => ⟨∅, Set.countable_empty⟩
    | some f => ⟨Set.range f, Set.countable_range f⟩
  have hs : Function.Surjective enumerate := by
    intro s
    rcases s.val.eq_empty_or_nonempty with he | hn
    · exact ⟨none, Subtype.ext he.symm⟩
    · obtain ⟨f, hf⟩ := s.property.exists_eq_range hn
      exact ⟨some f, Subtype.ext hf.symm⟩
  have hle : Cardinal.mk X ≤ continuum := hX.trans_le aleph_one_le_continuum
  have harr : Cardinal.mk (ℕ → X) ≤ continuum := calc
    Cardinal.mk (ℕ → X) = Cardinal.mk X ^ aleph0 := by simp only [mk_arrow, lift_id, mk_nat]
    _ ≤ continuum ^ aleph0 := power_le_power_right hle
    _ = continuum := continuum_power_aleph0
  have hsets : Cardinal.mk {s : Set X // s.Countable} ≤ continuum := calc
    _ ≤ Cardinal.mk (Option (ℕ → X)) := mk_le_of_surjective hs
    _ = Cardinal.mk (ℕ → X) + 1 := mk_option
    _ ≤ continuum + 1 := add_le_add harr le_rfl
    _ = continuum := add_one_eq aleph0_le_continuum
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hle hsets).trans_eq ((mul_eq_self aleph0_le_continuum).trans h)

/-- Each subset of size at most ℵ₁ is contained in one of ℵ₂ small initial segments. -/
private theorem boundSupportTwo {U : Type} (hU : Cardinal.mk U ≤ Cardinal.aleph 2) :
    ∃ B : (Cardinal.aleph.{0} 2).ord.ToType → Set U,
      (∀ t, Cardinal.mk (B t) ≤ Cardinal.aleph 1) ∧
      ∀ S : Set U, Cardinal.mk S ≤ Cardinal.aleph 1 → ∃ t, S ⊆ B t := by
  classical
  let K := (Cardinal.aleph.{0} 2).ord.ToType
  have hK : Cardinal.mk K = Cardinal.aleph 2 := Cardinal.mk_ord_toType _
  obtain ⟨e⟩ := (Cardinal.le_def U K).mp (hU.trans_eq hK.symm)
  have hsucc : Order.succ (Cardinal.aleph.{0} 1) = Cardinal.aleph 2 := by
    simpa only [one_add_one_eq_two] using Cardinal.succ_aleph.{0} 1
  refine ⟨fun t => e ⁻¹' Set.Iio t, ?_, ?_⟩
  · intro t
    apply (Cardinal.mk_preimage_of_injective e _ e.injective).trans
    apply Order.lt_succ_iff.mp
    have low : Cardinal.mk (Set.Iio t) < Cardinal.mk K :=
      Cardinal.mk_Iio_lt t (by simp)
    exact low.trans_eq (hK.trans hsucc.symm)
  · intro S hS
    have hreg : Cardinal.IsRegular (Cardinal.aleph.{0} 2) := by
      simpa only [one_add_one_eq_two] using Cardinal.isRegular_aleph_add_one.{0} 1
    have hcof : Order.cof K = Cardinal.aleph 2 := Ordinal.cof_toType _ |>.trans hreg.cof_ord
    have hsmall : Cardinal.mk (e '' S) < Order.cof K := by
      rw [hcof, ← hsucc, Order.lt_succ_iff]
      exact Cardinal.mk_image_le.trans hS
    have hnot : ¬ IsCofinal (e '' S) := fun h => hsmall.not_ge (Order.cof_le h)
    obtain ⟨t, ht⟩ := not_isCofinal_iff.mp hnot
    exact ⟨t, fun x hx => ht (e x) ⟨x, hx, rfl⟩⟩

/-- Coding the tagged initial segments that occur in a selected family suffices
to make its members into pairwise almost disjoint uncountable branches. -/
private theorem branches_from_bounded_codes {X : Type} [LinearOrder X]
    (small : ∀ x : X, (Set.Iic x).Countable) (hX : Cardinal.mk X = Cardinal.aleph 1)
    (G : Set (Set X)) (hG : Cardinal.mk ↥G = Cardinal.aleph 3)
    (B : Set (X × {s : Set X // s.Countable})) (code : B ↪ X)
    (ok : ∀ A ∈ G, ∀ x : X,
      (x, ⟨A ∩ Set.Iic x, (small x).mono Set.inter_subset_right⟩) ∈ B) :
    ∃ F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
      (∀ A ∈ F, ¬ A.Countable) ∧
      (∀ A ∈ F, ∀ C ∈ F, A ≠ C → (A ∩ C).Countable) := by
  classical
  let node (A : G) (x : X) : B :=
    ⟨(x, ⟨A.val ∩ Set.Iic x, (small x).mono Set.inter_subset_right⟩), ok A A.property x⟩
  let row (A : G) (x : X) : X := code (node A x)
  let branch (A : G) := Set.range (row A)
  have hi (A : G) : Function.Injective (row A) := by
    intro x y he
    exact congrArg (fun z : B => z.val.1) (code.injective he)
  have big (A : G) : ¬ (branch A).Countable := by
    intro h
    have hh := Cardinal.le_aleph0_iff_set_countable.mpr h
    change Cardinal.mk ↥(Set.range (row A)) ≤ Cardinal.aleph0 at hh
    have heq := (Cardinal.mk_congr (Equiv.ofInjective (row A) (hi A))).symm
    rw [heq, hX] at hh
    exact Cardinal.aleph0_lt_aleph_one.not_ge hh
  have cross {A C : G} (hne : A ≠ C) : (branch A ∩ branch C).Countable := by
    obtain ⟨d, hd⟩ := not_forall.mp
      (show ¬ ∀ x, x ∈ A.val ↔ x ∈ C.val from fun h => hne (Subtype.ext (Set.ext h)))
    apply ((small d).image (row A)).mono
    rintro z ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have exy : y = x := congrArg (fun z : B => z.val.1) (code.injective hy)
    subst y
    refine ⟨x, ?_, rfl⟩
    change x ≤ d
    by_contra hxd
    have hdx : d ≤ x := (lt_of_not_ge hxd).le
    have same : C.val ∩ Set.Iic x = A.val ∩ Set.Iic x :=
      congrArg (fun z : B => z.val.2.val) (code.injective hy)
    have e := Set.ext_iff.mp same.symm d
    exact hd (by simpa only [Set.mem_inter_iff, Set.mem_Iic, and_iff_left hdx] using e)
  have hinj : Function.Injective branch := by
    intro A C h
    by_contra ne
    have hc := cross ne
    rw [← h, Set.inter_self] at hc
    exact big A hc
  refine ⟨Set.range branch, (Cardinal.mk_congr (Equiv.ofInjective branch hinj)).symm.trans hG, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    exact big A
  · rintro _ ⟨A, rfl⟩ _ ⟨C, rfl⟩ hne
    exact cross (fun eq => hne (congrArg branch eq))

/-- At continuum ℵ₂ each branch uses at most ℵ₁ tagged prefixes. Its codes
are bounded below ω₂. One common bound hence captures ℵ₃ branches, whose
prefixes can now be injected into the original carrier. This is the
successor-cardinal step of Jech, Set Theory, Lemma 29.12. -/
private theorem branches_at_continuum_two {X : Type} (hX : Cardinal.mk X = Cardinal.aleph 1)
    (two : Cardinal.continuum.{0} = Cardinal.aleph 2)
    (F : Set (Set X)) (hF : Cardinal.mk ↥F = Cardinal.aleph 3) :
    ∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
      (∀ A ∈ G, ¬ A.Countable) ∧
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable) := by
  classical
  obtain ⟨ord, small⟩ := countable_initial_chart hX
  let _ : LinearOrder X := ord
  let U := X × {s : Set X // s.Countable}
  let node (A : F) (x : X) : U := (x, ⟨A.val ∩ Set.Iic x, (small x).mono Set.inter_subset_right⟩)
  obtain ⟨B, hB, bound⟩ := boundSupportTwo (U := U) (countable_codes_le_two hX two)
  have hb (A : F) : ∃ t, Set.range (node A) ⊆ B t :=
    bound (Set.range (node A)) ((Cardinal.mk_range_le (f := node A)).trans_eq hX)
  choose index hindex using hb
  have hJ : Cardinal.mk (Cardinal.aleph.{0} 2).ord.ToType ≤ Cardinal.aleph 2 := by
    rw [Cardinal.mk_ord_toType]
  obtain ⟨t, ht⟩ := largeFiberThree hF hJ index
  let J := {A : F // index A = t}
  let val (j : J) : Set X := j.val.val
  have inj : Function.Injective val := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hrange : Cardinal.mk (Set.range val) = Cardinal.aleph 3 :=
    (Cardinal.mk_congr (Equiv.ofInjective val inj)).symm.trans ht
  obtain ⟨code⟩ := (Cardinal.le_def (B t) X).mp ((hB t).trans_eq hX.symm)
  apply branches_from_bounded_codes small hX (Set.range val) hrange (B t) code
  rintro _ ⟨j, rfl⟩ x
  exact j.property ▸ hindex j.val (Set.mem_range_self x)

/-- When the continuum is ℵ₃, saturation of the countable-set ideal transfers
to every proper σ-ideal extending it on a carrier of size ℵ₁. -/
def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 3 →
    ∀ (X : Type), Cardinal.mk X = Cardinal.aleph 1 →
      (¬ (∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
        (∀ A ∈ G, ¬ A.Countable) ∧
        (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable))) →
      ¬ (∃ I F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
        Set.univ ∉ I ∧
        (∀ S : Set X, S.Countable → S ∈ I) ∧
        (∀ S T : Set X, S ⊆ T → T ∈ I → S ∈ I) ∧
        (∀ C : Set (Set X), C.Countable → C ⊆ I → ⋃₀ C ∈ I) ∧
        (∀ A ∈ F, A ∉ I) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ∈ I))

/-- When the continuum is greater than ℵ₃, saturation of the countable-set ideal transfers
to every proper σ-ideal extending it on a carrier of size ℵ₁. -/
def H2 : Prop :=
  Cardinal.aleph 3 < Cardinal.continuum.{0} →
    ∀ (X : Type), Cardinal.mk X = Cardinal.aleph 1 →
      (¬ (∃ G : Set (Set X), Cardinal.mk ↥G = Cardinal.aleph 3 ∧
        (∀ A ∈ G, ¬ A.Countable) ∧
        (∀ A ∈ G, ∀ B ∈ G, A ≠ B → (A ∩ B).Countable))) →
      ¬ (∃ I F : Set (Set X), Cardinal.mk ↥F = Cardinal.aleph 3 ∧
        Set.univ ∉ I ∧
        (∀ S : Set X, S.Countable → S ∈ I) ∧
        (∀ S T : Set X, S ⊆ T → T ∈ I → S ∈ I) ∧
        (∀ C : Set (Set X), C.Countable → C ⊆ I → ⋃₀ C ∈ I) ∧
        (∀ A ∈ F, A ∉ I) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → A ∩ B ∈ I))

theorem main : H1 → H2 → type_of% @OMA.S_mo_336740.main := by
  intro atThree aboveThree
  classical
  by_contra failed
  obtain ⟨X, hX, saturated, witness⟩ := failure_iff_saturation_separation.mp failed
  rcases continuum_cases with ch | two | three
  · obtain ⟨F, hF, _, _⟩ := (coverFree_iff_unsaturated hX).mpr witness
    obtain ⟨code⟩ := codes_of_CH ch X hX
    exact saturated (branch_of_countable_codes hX code F hF)
  · obtain ⟨F, hF, _, _⟩ := (coverFree_iff_unsaturated hX).mpr witness
    exact saturated (branches_at_continuum_two hX two F hF)
  · rcases three.eq_or_lt with eq | gt
    · exact atThree eq.symm X hX saturated witness
    · exact aboveThree gt X hX saturated witness

end OMA.R_mo_336740_R2
