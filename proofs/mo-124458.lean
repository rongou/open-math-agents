/-
SPDX-License-Identifier: Apache-2.0
Formal statement by jeremyfo (upstream commit 72c929e304680ad99e2bec8814ffb7e7b051ae69).
Proof from @UlteriorAI (PR #193514, commit fdaa95dc943a050293b675e63b90bb3f0da850c2).
Source: https://github.com/lefttosolve2/open-math-agents/blob/fdaa95dc943a050293b675e63b90bb3f0da850c2/proofs/mo-124458.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_124458

/-!
# A normal space of bounded ordinal cuts

The ambient compact space uses the finite-zero patterns of Bell's total-ideal
construction (M. G. Bell, *Spaces of ideals of partial functions*, Example 1).
The normality proof separates closures using the ordinal fibers of the projection
to the countable Cantor cube.
-/

open Set Filter Topology TopologicalSpace Cardinal

namespace OMA.S_mo_124458

noncomputable section
open scoped Classical Function

private abbrev Level := (Ordinal.omega 1 : Ordinal.{0}).ToType
private abbrev D := ℕ × ℕ

private abbrev ordinalVal (a : Level) : Ordinal.{0} := a.toOrd.1

private theorem countable_lt_level (a : Level) : (Iio a).Countable := by
  have h : Cardinal.mk (Iio (ordinalVal a)) ≤ ℵ₀ := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0, ← Cardinal.lt_aleph_one_iff]
    have h := a.toOrd.2
    change ordinalVal a < Ordinal.omega 1 at h
    rwa [← Cardinal.ord_aleph, Cardinal.lt_ord] at h
  change Countable (Iio a)
  have : Countable (Iio (ordinalVal a)) := Cardinal.mk_le_aleph0_iff.mp h
  exact Function.Injective.countable
    (f := fun b : Iio a ↦ (⟨ordinalVal b.1, Ordinal.ToType.mk.symm.strictMono b.2⟩ :
      Iio (ordinalVal a)))
    (fun _ _ e ↦ Subtype.ext (Ordinal.ToType.mk.symm.injective
      (Subtype.ext (congrArg (fun x : Iio (ordinalVal a) ↦ x.1) e))))

private def supLevel (f : ℕ → Level) : Level :=
  Ordinal.ToType.mk ⟨⨆ n, ordinalVal (f n), Ordinal.iSup_lt_omega_one fun n ↦ (f n).toOrd.2⟩

private theorem le_supLevel (f : ℕ → Level) (n : ℕ) : f n ≤ supLevel f := by
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  change ordinalVal (f n) ≤ ordinalVal (supLevel f)
  unfold supLevel
  simp only [ordinalVal, OrderIso.symm_apply_apply]
  exact Ordinal.le_iSup (fun n ↦ ordinalVal (f n)) n

private def nextLevel (a : Level) : Level :=
  Ordinal.ToType.mk ⟨Order.succ (ordinalVal a), by
    change Order.succ (ordinalVal a) < Ordinal.omega 1
    exact (Cardinal.isSuccLimit_omega 1).succ_lt (show ordinalVal a < Ordinal.omega 1 from a.toOrd.2)⟩

private theorem lt_nextLevel (a : Level) : a < nextLevel a := by
  apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
  change ordinalVal a < ordinalVal (nextLevel a)
  unfold nextLevel
  simp only [ordinalVal, OrderIso.symm_apply_apply]
  exact Order.lt_succ_of_not_isMax (not_isMax (ordinalVal a))

/-- A countable list of earlier functions gives a function eventually strictly above each. -/
private def ladderStep (a : Level) (prev : ∀ b : Level, b < a → ℕ → ℕ) : ℕ → ℕ :=
  letI : Countable (Iio a) := countable_lt_level a
  let e := Classical.choose (exists_injective_nat (Iio a))
  fun n ↦ (Finset.range (n + 1)).sup (fun k ↦
    if h : ∃ b : Iio a, e b = k then prev (Classical.choose h).1 (Classical.choose h).2 n
    else 0) + 1

private def ladder : Level → ℕ → ℕ :=
  (inferInstance : WellFoundedLT Level).wf.fix ladderStep

private theorem ladder_lt_eventually {a b : Level} (hab : a < b) :
    ∃ k : ℕ, ∀ n ≥ k, ladder a n < ladder b n := by
  let : Countable (Iio b) := countable_lt_level b
  let e := Classical.choose (exists_injective_nat (Iio b))
  have he : Function.Injective e := Classical.choose_spec (exists_injective_nat (Iio b))
  let x : Iio b := ⟨a, hab⟩
  refine ⟨e x, fun n hn ↦ ?_⟩
  conv_rhs => rw [ladder, WellFounded.fix_eq]
  unfold ladderStep
  change ladder a n < (Finset.range (n + 1)).sup (fun k ↦
    if h : ∃ z : Iio b, e z = k then ladder (Classical.choose h).1 n else 0) + 1
  have hex : ∃ z : Iio b, e z = e x := ⟨x, rfl⟩
  have hchoice : Classical.choose hex = x := he (Classical.choose_spec hex)
  have hsup := Finset.le_sup (f := fun k ↦
    if h : ∃ z : Iio b, e z = k then ladder (Classical.choose h).1 n else 0)
    (b := e x) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  rw [dif_pos hex, hchoice] at hsup
  exact Nat.lt_succ_of_le hsup

private def domainAt (a : Level) : Set D := {d | d.2 < ladder a d.1}

private theorem domain_diff_finite {a b : Level} (h : a < b) :
    (domainAt a \ domainAt b).Finite := by
  obtain ⟨k, hk⟩ := ladder_lt_eventually h
  refine ((finite_lt_nat k).prod
      (finite_lt_nat ((Finset.range k).sup (ladder a)))).subset ?_
  rintro ⟨n, m⟩ ⟨hm, hm'⟩
  change m < ladder a n at hm
  change ¬ m < ladder b n at hm'
  have hn : n < k := lt_of_not_ge fun hn ↦ hm' (hm.trans (hk n hn))
  exact ⟨hn, hm.trans_le (Finset.le_sup (Finset.mem_range.mpr hn))⟩

private theorem domain_diff_infinite {a b : Level} (h : a < b) :
    (domainAt b \ domainAt a).Infinite := by
  obtain ⟨k, hk⟩ := ladder_lt_eventually h
  let g : ℕ → D := fun n ↦ (k + n, ladder a (k + n))
  have hg : Function.Injective g := fun n m e ↦ Nat.add_left_cancel (congrArg Prod.fst e)
  refine (Set.infinite_range_of_injective hg).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨hk _ (Nat.le_add_right _ _), (show ¬ ladder a (k + n) < ladder a (k + n) from lt_irrefl _)⟩

private abbrev Index := D ⊕ (Level × Finset D)
private abbrev Cube := Index → Bool

private def projection (y : Cube) : D → Bool := fun d ↦ y (.inl d)

private def positive (y : Cube) (a : Level) (s : Finset D) : Prop :=
  y (.inr (a, s)) = true

private def agreesPattern (f : D → Bool) (a : Level) (s : Finset D) : Prop :=
  ∀ d ∈ domainAt a, f d = decide (d ∉ s)

/-- Encode a cofinite binary sequence with every level active. -/
private def graph (s : Finset D) : Cube
  | .inl d => decide (d ∉ s)
  | .inr (a, t) => decide (agreesPattern (fun d ↦ decide (d ∉ s)) a t)

private def K : Set Cube := closure (range graph)

private def bounded (y : Cube) (a : Level) : Prop :=
  ∀ b ≥ a, ∀ s : Finset D, ¬ positive y b s

private def space : Set Cube := K ∩ {y | ∃ a, bounded y a}

private def cylinder {ι : Type*} (x : ι → Bool) (F : Finset ι) : Set (ι → Bool) :=
  {y | ∀ i ∈ F, y i = x i}

private theorem isOpen_cylinder {ι : Type*} (x : ι → Bool) (F : Finset ι) :
    IsOpen (cylinder x F) := by
  unfold cylinder
  have e : {y | ∀ i ∈ F, y i = x i} = ⋂ i ∈ F, (fun y : ι → Bool ↦ y i) ⁻¹' {x i} := by
    ext y
    simp
  rw [e]
  exact F.finite_toSet.isOpen_biInter fun i _ ↦
    (isOpen_discrete _).preimage (continuous_apply i)

private theorem mem_cylinder_nhds {ι : Type*} (x : ι → Bool) (F : Finset ι) :
    cylinder x F ∈ 𝓝 x :=
  (isOpen_cylinder x F).mem_nhds (fun _ _ ↦ rfl)

private theorem exists_cylinder_subset {ι : Type*} {x : ι → Bool} {U : Set (ι → Bool)}
    (hU : U ∈ 𝓝 x) : ∃ F : Finset ι, cylinder x F ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨F, V, hV, hVU⟩ := hU
  exact ⟨F, fun y hy ↦ hVU fun i hi ↦ by
    rw [hy i hi]
    exact mem_of_mem_nhds (hV i)⟩

private theorem mem_closure_iff_agree {ι : Type*} {S : Set (ι → Bool)} {x : ι → Bool} :
    x ∈ closure S ↔ ∀ F : Finset ι, ∃ y ∈ S, ∀ i ∈ F, y i = x i := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h F
    obtain ⟨y, hy, hyS⟩ := h (cylinder x F) (mem_cylinder_nhds x F)
    exact ⟨y, hyS, hy⟩
  · intro h U hU
    obtain ⟨F, hF⟩ := exists_cylinder_subset hU
    obtain ⟨y, hy, he⟩ := h F
    exact ⟨y, hF he, hy⟩

private theorem agree_graph {y : Cube} (hy : y ∈ K) (F : Finset Index) :
    ∃ s : Finset D, ∀ i ∈ F, graph s i = y i := by
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := mem_closure_iff_agree.mp hy F
  exact ⟨s, hs⟩

private theorem graph_positive (s : Finset D) (a : Level) (t : Finset D) :
    positive (graph s) a t ↔ agreesPattern (fun d ↦ decide (d ∉ s)) a t := by
  simp [positive, graph]

private theorem agreesPattern_of_positive {y : Cube} (hy : y ∈ K) {a : Level} {s : Finset D}
    (hp : positive y a s) : agreesPattern (projection y) a s := by
  intro d hd
  obtain ⟨t, h⟩ := agree_graph hy {.inl d, .inr (a, s)}
  have ht : positive (graph t) a s := (h _ (by simp)).trans hp
  exact (h (.inl d) (by simp)).symm.trans ((graph_positive t a s).mp ht d hd)

private theorem positive_of_lower_pattern {y : Cube} (hy : y ∈ K) {a b : Level}
    {s t : Finset D} (hab : a ≤ b) (hb : positive y b t)
    (ha : agreesPattern (projection y) a s) : positive y a s := by
  have hfin : (domainAt a \ domainAt b).Finite := by
    rcases hab.lt_or_eq with h | rfl
    · exact domain_diff_finite h
    · simp
  let F : Finset Index := insert (.inr (a, s)) (insert (.inr (b, t)) (hfin.toFinset.image Sum.inl))
  obtain ⟨u, he⟩ := agree_graph hy F
  have hu : positive (graph u) b t := (he _ (by simp [F])).trans hb
  have hv := agreesPattern_of_positive hy hb
  have hm : agreesPattern (fun d ↦ decide (d ∉ u)) a s := by
    intro d hd
    by_cases hd' : d ∈ domainAt b
    · exact ((graph_positive u b t).mp hu d hd').trans ((hv d hd').symm.trans (ha d hd))
    · have hh := he (.inl d) (by simp [F, hfin.mem_toFinset, hd, hd'])
      exact hh.trans (ha d hd)
  exact (he _ (by simp [F])).symm.trans ((graph_positive u a s).mpr hm)

private theorem agreesPattern_at_lower {f : D → Bool} {a b : Level} {t : Finset D}
    (hab : a ≤ b) (hb : agreesPattern f b t) : ∃ s : Finset D, agreesPattern f a s := by
  have hfin : (domainAt a \ domainAt b).Finite := by
    rcases hab.lt_or_eq with h | rfl
    · exact domain_diff_finite h
    · simp
  let s := t ∪ hfin.toFinset
  let v := s.filter (fun d ↦ f d = false)
  refine ⟨v, fun d hd ↦ ?_⟩
  have hds : f d = false → d ∈ s := by
    intro h
    by_cases hdb : d ∈ domainAt b
    · have ht := hb d hdb
      simp [h] at ht
      exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr ⟨hd, hdb⟩)
  cases hf : f d <;> simp [v, hf, hds]

private theorem domain_infinite (a : Level) : (domainAt a).Infinite := by
  have hpos (n : ℕ) : 0 < ladder a n := by
    unfold ladder
    rw [WellFounded.fix_eq]
    exact Nat.zero_lt_succ _
  let g : ℕ → D := fun n ↦ (n, 0)
  exact (Set.infinite_range_of_injective (f := g) (fun _ _ h ↦ congrArg Prod.fst h)).mono
    (by rintro _ ⟨n, rfl⟩; exact hpos n)

private theorem domain_avoids {a : Level} (R : Finset Level) (hR : ∀ r ∈ R, r < a)
    (T : Finset D) : ∃ d ∈ domainAt a, d ∉ T ∧ ∀ r ∈ R, d ∉ domainAt r := by
  by_cases hne : R.Nonempty
  · let m := R.max' hne
    have hm : m ∈ R := R.max'_mem hne
    have hfin : (⋃ r ∈ R, domainAt r \ domainAt m).Finite := by
      apply R.finite_toSet.biUnion
      intro r hr
      have hle : r ≤ m := R.le_max' r hr
      rcases hle.lt_or_eq with h | h
      · exact domain_diff_finite h
      · rw [h, sdiff_self]; exact finite_empty
    obtain ⟨d, hd, hn⟩ := ((domain_diff_infinite (hR m hm)).sdiff
      (T.finite_toSet.union hfin)).nonempty
    refine ⟨d, hd.1, fun ht ↦ hn (Or.inl ht), fun r hr hdr ↦ ?_⟩
    exact hn (Or.inr (mem_iUnion₂.mpr ⟨r, hr, hdr, hd.2⟩))
  · obtain ⟨d, hd, ht⟩ := ((domain_infinite a).sdiff T.finite_toSet).nonempty
    exact ⟨d, hd, ht, by simp [Finset.not_nonempty_iff_eq_empty.mp hne]⟩

private def cut (y : Cube) (a : Level) : Cube
  | .inl d => y (.inl d)
  | .inr (b, s) => if b < a then y (.inr (b, s)) else false

/-- A truncation can be approximated by adding finitely many zeros to a graph point.
Each tested coordinate above the cut has a fresh position outside the lower domains. -/
private theorem cut_mem_K {y : Cube} (hy : y ∈ K) (a : Level) : cut y a ∈ K := by
  apply mem_closure_iff_agree.mpr
  intro F
  let R := F.biUnion (fun
    | .inl _ => ∅
    | .inr (b, _) => if b < a then {b} else ∅)
  let T := F.biUnion (fun
    | .inl d => {d}
    | .inr (_, s) => s)
  have hR : ∀ b ∈ R, b < a := by
    intro b hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    cases i with
    | inl => simp at hi
    | inr p =>
      obtain ⟨c, t⟩ := p
      by_cases hc : c < a
      · have hbc : b = c := by simpa [hc] using hi
        exact hbc.symm ▸ hc
      · simp [hc] at hi
  obtain ⟨s, hs⟩ := agree_graph hy F
  have hnew : ∀ i : {i // i ∈ F}, ∃ d : D,
      (∀ b t, i.1 = .inr (b, t) → a ≤ b → d ∈ domainAt b) ∧
      d ∉ T ∧ (∀ b ∈ R, d ∉ domainAt b) := by
    rintro ⟨i, hi⟩
    cases i with
    | inl d =>
      obtain ⟨e, _, he, he'⟩ := domain_avoids R hR T
      exact ⟨e, by simp, he, he'⟩
    | inr p =>
      obtain ⟨b, t⟩ := p
      by_cases hb : a ≤ b
      · obtain ⟨e, he, he', he''⟩ := domain_avoids R (fun r hr ↦ (hR r hr).trans_le hb) T
        exact ⟨e, by simpa [hb] using he, he', he''⟩
      · obtain ⟨e, _, he, he'⟩ := domain_avoids R hR T
        exact ⟨e, by simp [hb], he, he'⟩
  choose new hnew using hnew
  let E := F.attach.image new
  let s' := s ∪ E
  have hET : Disjoint E T := by
    apply Finset.disjoint_left.mpr
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hnew i).2.1
  have hER : ∀ b ∈ R, ∀ d ∈ E, d ∉ domainAt b := by
    intro b hb d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hnew i).2.2 b hb
  refine ⟨graph s', mem_range_self _, fun i hi ↦ ?_⟩
  cases i with
  | inl d =>
    have hd : d ∈ T := Finset.mem_biUnion.mpr ⟨_, hi, by simp⟩
    have hn : d ∉ E := fun h ↦ Finset.disjoint_left.mp hET h hd
    change decide (d ∉ s') = y (.inl d)
    simpa [s', hn, graph] using hs (.inl d) hi
  | inr p =>
    obtain ⟨b, t⟩ := p
    by_cases hb : b < a
    · have hbR : b ∈ R := Finset.mem_biUnion.mpr ⟨.inr (b, t), hi, by simp [hb]⟩
      have heq : ∀ d ∈ domainAt b, decide (d ∉ s') = decide (d ∉ s) := by
        intro d hd
        have hn : d ∉ E := fun h ↦ hER b hbR d h hd
        simp [s', hn]
      have hiff : agreesPattern (fun d ↦ decide (d ∉ s')) b t ↔
          agreesPattern (fun d ↦ decide (d ∉ s)) b t := by
        unfold agreesPattern
        exact forall_congr' fun d ↦ forall_congr' fun hd ↦ by simp only [heq d hd]
      rw [cut, if_pos hb, ← hs (.inr (b, t)) hi]
      exact congrArg (fun P : Prop ↦ @decide P (Classical.propDecidable P)) (propext hiff)
    · let i : {i // i ∈ F} := ⟨.inr (b, t), hi⟩
      have hd : new i ∈ domainAt b := (hnew i).1 b t rfl (le_of_not_gt hb)
      have hd' : new i ∉ t := fun ht ↦
        (hnew i).2.1 (Finset.mem_biUnion.mpr ⟨.inr (b, t), hi, ht⟩)
      have he : new i ∈ s' := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [i], rfl⟩)
      have hn : ¬ agreesPattern (fun d ↦ decide (d ∉ s')) b t := by
        intro h
        simpa [he, hd'] using h (new i) hd
      rw [cut, if_neg hb]
      change decide (agreesPattern (fun d ↦ decide (d ∉ s')) b t) = false
      exact decide_eq_false hn

private theorem cut_mem_space {y : Cube} (hy : y ∈ K) (a : Level) : cut y a ∈ space :=
  ⟨cut_mem_K hy a, a, fun b hb s ↦ by simp [positive, cut, not_lt_of_ge hb]⟩

private theorem closure_space : closure space = K := by
  apply le_antisymm (closure_minimal inter_subset_left isClosed_closure)
  intro y hy
  apply mem_closure_iff_agree.mpr
  intro F
  let R := F.biUnion (fun
    | .inl _ => ∅
    | .inr (b, _) => {b})
  by_cases he : R.Nonempty
  · let a := nextLevel (R.max' he)
    refine ⟨cut y a, cut_mem_space hy a, ?_⟩
    rintro (d | ⟨b,s⟩) h
    · rfl
    · have hb : b ∈ R := Finset.mem_biUnion.mpr ⟨.inr (b, s), h, by simp⟩
      have hlt : b < a := (R.le_max' b hb).trans_lt (lt_nextLevel _)
      simp [cut, hlt]
  · let a : Level := Ordinal.ToType.mk ⟨0, (Ordinal.omega_pos 1)⟩
    refine ⟨cut y a, cut_mem_space hy a, ?_⟩
    rintro (d | ⟨b,s⟩) h
    · rfl
    · have hb : b ∈ R := Finset.mem_biUnion.mpr ⟨.inr (b, s), h, by simp⟩
      exact (he ⟨b, hb⟩).elim

private def zeroLevel : Level := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩

private theorem isClosed_bounded (a : Level) : IsClosed {y : Cube | bounded y a} := by
  have heq : {y : Cube | bounded y a} =
      ⋂ (b : Ici a) (s : Finset D), (fun y : Cube ↦ y (.inr (b, s))) ⁻¹' {false} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    exact ⟨fun h b hb s ↦ Bool.eq_false_iff.mpr (h b hb s),
      fun h b hb s ↦ Bool.eq_false_iff.mp (h b hb s)⟩
  rw [heq]
  exact isClosed_iInter fun b ↦ isClosed_iInter fun s ↦
    isClosed_singleton.preimage (continuous_apply (Sum.inr (b.1, s) : Index))

private theorem countablyCompact_space : IsCountablyCompact space := by
  apply IsCountablyCompact.of_seq_clusterPt
  intro f hf
  have h (n : ℕ) : ∃ a, f n ∈ space → bounded (f n) a := by
    by_cases hn : f n ∈ space
    · obtain ⟨a, ha⟩ := hn.2
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨zeroLevel, fun hh ↦ (hn hh).elim⟩
  choose a ha using h
  let c := supLevel a
  have hc : IsCompact (K ∩ {y | bounded y c}) :=
    (isClosed_closure.inter (isClosed_bounded c)).isCompact
  have he : ∀ᶠ n in atTop, f n ∈ K ∩ {y | bounded y c} := hf.mono fun n hn ↦
    ⟨hn.1, fun b hb ↦ ha n hn b ((le_supLevel a n).trans hb)⟩
  obtain ⟨y, hy, hfy⟩ := hc.isCountablyCompact.seq_clusterPt f he
  exact ⟨y, ⟨hy.1, c, hy.2⟩, hfy⟩

private theorem exact_countablyCompact_space : CountablyCompact space := by
  intro U hU ho hcover
  have hcc : IsCountablyCompact (univ : Set space) :=
    isCountablyCompact_iff_isCountablyCompact_univ.mp countablyCompact_space
  obtain ⟨V, hV, hfin, hcov⟩ := hcc.elim_finite_subcover_image hU (U := id) ho (by
    rw [← hcover, sUnion_eq_biUnion]; exact subset_rfl)
  exact ⟨V, hV, hfin, eq_univ_of_univ_subset (by simpa [sUnion_eq_biUnion] using hcov)⟩

private theorem not_compact_space : ¬ CompactSpace space := by
  intro h
  have heq : K = space := closure_space ▸ (isCompact_iff_compactSpace.mpr h).isClosed.closure_eq
  have hg : graph ∅ ∈ K := subset_closure (mem_range_self _)
  rw [heq] at hg
  obtain ⟨a, ha⟩ := hg.2
  apply ha a le_rfl ∅
  exact (graph_positive ∅ a ∅).mpr fun _ _ ↦ rfl

private theorem separable_K : SeparableSpace K := by
  let g : Finset D → K := fun s ↦ ⟨graph s, subset_closure (mem_range_self s)⟩
  have hg : DenseRange g := by
    intro y
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change y.1 ∈ closure ((Subtype.val : K → Cube) '' range g)
    rw [← range_comp]
    exact y.2
  exact SeparableSpace.of_denseRange g hg

private theorem ccc_space : CCC space := by
  let := separable_K
  let incl : space → K := fun x ↦ ⟨x.1, x.2.1⟩
  have hi : DenseRange incl := by
    intro y
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change y.1 ∈ closure ((Subtype.val : K → Cube) '' range incl)
    rw [← range_comp]
    change y.1 ∈ closure (range (Subtype.val : space → Cube))
    rw [Subtype.range_coe, closure_space]
    exact y.2
  intro U hU hd
  have hex (u : U) : ∃ V : Set K, IsOpen V ∧ incl ⁻¹' V = u.1 := by
    obtain ⟨W, hW, he⟩ := isOpen_induced_iff.mp (hU u.1 u.2).1
    exact ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtype_val, he⟩
  choose V ho he using hex
  have hV (u : U) : (V u).Nonempty := by
    obtain ⟨x, hx⟩ := (hU u.1 u.2).2
    exact ⟨incl x, by change x ∈ incl ⁻¹' V u; rwa [he]⟩
  have hD : Pairwise (Disjoint on V) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have hDense : Dense (range incl) := hi
    obtain ⟨_, ⟨x, rfl⟩, hx, hx'⟩ := hDense.exists_mem_open
      ((ho u).inter (ho v)) ⟨y, hy, hy'⟩
    have hxu : x ∈ incl ⁻¹' V u := hx
    have hxv : x ∈ incl ⁻¹' V v := hx'
    rw [he u] at hxu
    rw [he v] at hxv
    exact Set.disjoint_left.mp (hd u.2 v.2 (fun h ↦ huv (Subtype.ext h))) hxu hxv
  exact hD.countable_of_isOpen_disjoint ho hV

private def lowIndices (a : Level) : Set Index := Sum.inl '' univ ∪
  Sum.inr '' (Iic a ×ˢ (univ : Set (Finset D)))

private theorem countable_lowIndices (a : Level) : (lowIndices a).Countable := by
  have h : (Iic a).Countable := (countable_lt_level (nextLevel a)).mono fun x hx ↦
    hx.trans_lt (lt_nextLevel a)
  exact (countable_univ.image _).union ((h.prod countable_univ).image _)

private theorem low_inl (a : Level) (d : D) : Sum.inl d ∈ lowIndices a :=
  Or.inl ⟨d, mem_univ _, rfl⟩

private theorem low_inr (a b : Level) (s : Finset D) (h : b ≤ a) :
    Sum.inr (b, s) ∈ lowIndices a :=
  Or.inr ⟨(b, s), ⟨h, mem_univ _⟩, rfl⟩

private theorem high_bit_control {y : Cube} {a b : Level} (ha : bounded y a)
    (hab : a < b) (t : Finset D) :
    ∃ F : Finset (lowIndices a), ∀ z ∈ space,
      (∀ j ∈ F, z j.1 = y j.1) → z (.inr (b, t)) = y (.inr (b, t)) := by
  have hfin := domain_diff_finite hab
  let f : D → Bool := fun d ↦ if d ∈ domainAt b then decide (d ∉ t) else projection y d
  have hf : agreesPattern f b t := fun d hd ↦ if_pos hd
  obtain ⟨s, hs⟩ := agreesPattern_at_lower hab.le hf
  let e : D ↪ lowIndices a := ⟨fun d ↦ ⟨.inl d, low_inl a d⟩,
    fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩
  let i : lowIndices a := ⟨.inr (a, s), low_inr a a s le_rfl⟩
  let F : Finset (lowIndices a) := insert i (hfin.toFinset.map e)
  refine ⟨F, fun z hz he ↦ ?_⟩
  have hyb : y (.inr (b, t)) = false := Bool.eq_false_iff.mpr (ha b hab.le t)
  rw [hyb]
  apply Bool.eq_false_iff.mpr
  intro hp
  have hzmatch := agreesPattern_of_positive hz.1 (show positive z b t from hp)
  have hza : agreesPattern (projection z) a s := by
    intro d hd
    have heq : projection z d = f d := by
      by_cases hdb : d ∈ domainAt b
      · exact (hzmatch d hdb).trans (if_pos hdb).symm
      · exact (he (e d) (Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨d, hfin.mem_toFinset.mpr ⟨hd, hdb⟩, rfl⟩))).trans (if_neg hdb).symm
    exact heq.trans (hs d hd)
  exact ha a le_rfl s ((he i (Finset.mem_insert_self _ _)).symm.trans
    (positive_of_lower_pattern hz.1 hab.le hp hza))

/-- The binary sequence and the coordinates through a bound on the height
determine a countable neighborhood basis. -/
private theorem firstCountable_space : FirstCountableTopology space := by
  constructor
  intro y
  obtain ⟨a, ha⟩ := y.2.2
  have : Countable (lowIndices a) := countable_lowIndices a
  let V (F : Finset (lowIndices a)) : Set space := {z | ∀ i ∈ F, z.1 i.1 = y.1 i.1}
  have hV : ∀ F, V F ∈ 𝓝 y := by
    intro F
    have h := (continuous_subtype_val (p := fun y : Cube ↦ y ∈ space)).continuousAt
      (x := y)
    have he : (Subtype.val : space → Cube) ⁻¹' cylinder y.1 (F.image Subtype.val) = V F := by
      ext z
      simp [V, cylinder]
    rw [← he]
    exact h (mem_cylinder_nhds y.1 (F.image Subtype.val))
  refine Filter.HasBasis.isCountablyGenerated (p := fun _ : Finset (lowIndices a) ↦ True)
    (s := V) ⟨fun U ↦ ⟨?_, ?_⟩⟩
  · intro hU
    rw [nhds_subtype, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨F, hF⟩ := exists_cylinder_subset hW
    have hcoord (j : Index) : ∃ E : Finset (lowIndices a), ∀ z : space,
        z ∈ V E → z.1 j = y.1 j := by
      have single (hj : j ∈ lowIndices a) : ∃ E : Finset (lowIndices a), ∀ z : space,
          z ∈ V E → z.1 j = y.1 j :=
        ⟨{⟨j, hj⟩}, fun z hz ↦ hz ⟨j, hj⟩ (Finset.mem_singleton_self _)⟩
      cases j with
      | inl d => exact single (low_inl a d)
      | inr p =>
        obtain ⟨b,s⟩ := p
        rcases le_or_gt b a with h | h
        · exact single (low_inr a b s h)
        · obtain ⟨E, hE⟩ := high_bit_control ha h s
          exact ⟨E, fun z hz ↦ hE z.1 z.2 hz⟩
    choose E hE using hcoord
    refine ⟨F.biUnion E, trivial, fun z hz ↦ hWU (hF ?_)⟩
    intro i hi
    exact hE i z fun j hj ↦ hz j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
  · rintro ⟨F, _, hFU⟩
    exact mem_of_superset (hV F) hFU

private def active (y : Cube) (a : Level) : Prop :=
  ∃ s, positive y a s

private theorem active_of_le {y : Cube} (hy : y ∈ K) {a b : Level}
    (hab : a ≤ b) (hb : active y b) : active y a := by
  obtain ⟨t, ht⟩ := hb
  obtain ⟨s, hs⟩ := agreesPattern_at_lower hab (agreesPattern_of_positive hy ht)
  exact ⟨s, positive_of_lower_pattern hy hab ht hs⟩

private theorem active_of_outside {y : Cube} (hy : y ∈ K) (ho : y ∉ space) :
    ∀ a, active y a := by
  intro a
  by_contra h
  exact ho ⟨hy, a, fun b hb s hs ↦ h (active_of_le hy hb ⟨s, hs⟩)⟩

private theorem eq_cut_of_same_projection {y z : Cube} (hy : y ∈ K) (ho : y ∉ space)
    (hz : z ∈ space) (he : projection z = projection y) :
    ∃ a, z = cut y a := by
  obtain ⟨b, hb⟩ := hz.2
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min {a | ¬ active z a}
    ⟨b, fun ⟨s, hs⟩ ↦ hb b le_rfl s hs⟩
  refine ⟨a, ?_⟩
  funext i
  cases i with
  | inl d => exact congrFun he d
  | inr p =>
    obtain ⟨b,s⟩ := p
    by_cases hba : b < a
    · rw [cut, if_pos hba]
      have hza : active z b := by
        by_contra h
        exact hmin b h hba
      apply Bool.eq_iff_iff.mpr
      change positive z b s ↔ positive y b s
      constructor
      · intro hp
        exact positive_of_lower_pattern hy le_rfl (active_of_outside hy ho b).choose_spec
          (he ▸ agreesPattern_of_positive hz.1 hp)
      · intro hp
        exact positive_of_lower_pattern hz.1 le_rfl hza.choose_spec
          (he.symm ▸ agreesPattern_of_positive hy hp)
    · rw [cut, if_neg hba]
      exact Bool.eq_false_iff.mpr fun hp ↦ ha (active_of_le hz.1 (le_of_not_gt hba) ⟨s, hp⟩)

private theorem continuous_projection : Continuous projection :=
  continuous_pi fun d ↦ continuous_apply (Sum.inl d : Index)

private theorem closed_image_description {F : Set space} (hF : IsClosed F) :
    (Subtype.val : space → Cube) '' F = space ∩ closure ((Subtype.val : space → Cube) '' F) := by
  have he := IsEmbedding.subtypeVal.closure_eq_preimage_closure_image F
  rw [hF.closure_eq] at he
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, subset_closure ⟨x, hx, rfl⟩⟩
  · rintro ⟨hy, hc⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [he]
    exact hc

private theorem isClosed_positive (a : Level) (s : Finset D) :
    IsClosed {y | positive y a s} :=
  isClosed_singleton.preimage (continuous_apply (Sum.inr (a,s) : Index))

private theorem isOpen_positive (a : Level) (s : Finset D) :
    IsOpen {y | positive y a s} := by
  change IsOpen ((fun y : Cube ↦ y (.inr (a, s))) ⁻¹' ({true} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply (Sum.inr (a, s) : Index))

/-- The closed set reaches arbitrarily high in the fiber of any removed point
in its ambient closure. Use closedness of the Cantor projection after restricting
to a clopen pattern at the prescribed level. -/
private theorem exists_cut_in_closed {y : Cube} (hy : y ∈ K) (ho : y ∉ space)
    {F : Set space} (hF : IsClosed F) (hyF : y ∈ closure ((Subtype.val : space → Cube) '' F))
    (b : Level) : ∃ a > b, cut y a ∈ (Subtype.val : space → Cube) '' F := by
  obtain ⟨s, hs⟩ := active_of_outside hy ho b
  let C := (Subtype.val : space → Cube) '' F ∩ {z | positive z b s}
  have hcc : IsCountablyCompact C := by
    have := isCountablyCompact_iff_countablyCompactSpace.mp countablyCompact_space
    have hclosed : IsClosed (F ∩ (Subtype.val : space → Cube) ⁻¹' {z | positive z b s}) :=
      hF.inter ((isClosed_positive b s).preimage continuous_subtype_val)
    unfold C
    rw [← image_inter_preimage]
    exact hclosed.isCountablyCompact.image continuous_subtype_val
  have hcl : IsClosed (projection '' C) :=
    ((hcc.image continuous_projection).isSeqCompact.isCompact).isClosed
  have hyC : y ∈ closure C := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z, hz, hzF⟩ :=
      mem_closure_iff_nhds.mp hyF (U ∩ {z | positive z b s})
        (inter_mem hU ((isOpen_positive b s).mem_nhds hs))
    exact ⟨z, hz.1, hzF, hz.2⟩
  have hpr : projection y ∈ projection '' C :=
    hcl.closure_eq ▸ mem_closure_image continuous_projection.continuousAt hyC
  obtain ⟨z, ⟨hzF, hzpos⟩, hzpr⟩ := hpr
  have hz : z ∈ space := (closed_image_description hF ▸ hzF).1
  obtain ⟨a, ha⟩ := eq_cut_of_same_projection hy ho hz hzpr
  rw [ha] at hzF hzpos
  have hba : b < a := by
    by_contra h
    simp [positive, cut, h] at hzpos
  exact ⟨a, hba, hzF⟩

private theorem supLevel_le {f : ℕ → Level} {a : Level} (h : ∀ n, f n ≤ a) :
    supLevel f ≤ a := by
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  change ordinalVal (supLevel f) ≤ ordinalVal a
  unfold supLevel
  simp only [ordinalVal, OrderIso.symm_apply_apply]
  exact ciSup_le fun n ↦ Ordinal.ToType.mk.symm.monotone (h n)

private theorem tendsto_cut (y : Cube) {a : ℕ → Level} (ha : Monotone a) :
    Tendsto (fun n ↦ cut y (a n)) atTop (𝓝 (cut y (supLevel a))) := by
  apply tendsto_pi_nhds.mpr
  rintro (d | ⟨b,s⟩)
  · exact tendsto_const_nhds
  · apply tendsto_nhds_of_eventually_eq
    by_cases h : b < supLevel a
    · obtain ⟨n, hn⟩ : ∃ n, b < a n := by
        by_contra! hn
        exact (not_lt_of_ge (supLevel_le hn)) h
      exact eventually_atTop.mpr ⟨n, fun k hk ↦ by simp [cut, h, hn.trans_le (ha hk)]⟩
    · exact Eventually.of_forall fun n ↦ by
        have hn : ¬ b < a n := fun hn ↦ h (hn.trans_le (le_supLevel a n))
        simp [cut, h, hn]

/-- If both sets approach the same removed point, alternating cuts in its fiber
gives a common limit at a countable ordinal. -/
private theorem disjoint_closure_images {F G : Set space} (hF : IsClosed F) (hG : IsClosed G)
    (hd : Disjoint F G) : Disjoint (closure ((Subtype.val : space → Cube) '' F))
      (closure ((Subtype.val : space → Cube) '' G)) := by
  let val : space → Cube := Subtype.val
  have hd' : Disjoint (val '' F) (val '' G) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have he : x = z := Subtype.val_injective (hxy.trans hzy.symm)
    exact Set.disjoint_left.mp hd hx (he.symm ▸ hz)
  apply Set.disjoint_left.mpr
  intro y hyF hyG
  have no_common (z : Cube) (hz : z ∈ space) (hF' : z ∈ closure (val '' F))
      (hG' : z ∈ closure (val '' G)) : False := by
    apply Set.disjoint_left.mp hd'
    · rw [closed_image_description hF]
      exact ⟨hz, hF'⟩
    · rw [closed_image_description hG]
      exact ⟨hz, hG'⟩
  have hyK : y ∈ K := closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact x.2.1)
    isClosed_closure hyF
  have hyo : y ∉ space := fun h ↦ no_common y h hyF hyG
  choose f hf hfF using exists_cut_in_closed hyK hyo hF hyF
  choose g hg hgG using exists_cut_in_closed hyK hyo hG hyG
  let a : ℕ → Level := fun n ↦ Nat.rec (f zeroLevel) (fun _ b ↦ f (g b)) n
  let b : ℕ → Level := fun n ↦ g (a n)
  have hab (n : ℕ) : a n < b n := hg _
  have hba (n : ℕ) : b n < a (n+1) := hf _
  have ha : Monotone a := monotone_nat_of_le_succ fun n ↦ ((hab n).trans (hba n)).le
  have hb : Monotone b := monotone_nat_of_le_succ fun n ↦ ((hba n).trans (hab (n+1))).le
  have heq : supLevel a = supLevel b := le_antisymm
    (supLevel_le fun n ↦ (hab n).le.trans (le_supLevel b n))
    (supLevel_le fun n ↦ (hba n).le.trans (le_supLevel a (n+1)))
  have ham (n : ℕ) : cut y (a n) ∈ val '' F := by
    cases n with
    | zero => exact hfF _
    | succ n => exact hfF _
  have hbm (n : ℕ) : cut y (b n) ∈ val '' G := hgG _
  apply no_common (cut y (supLevel a)) (cut_mem_space hyK _)
  · exact isClosed_closure.mem_of_tendsto (tendsto_cut y ha)
      (Eventually.of_forall fun n ↦ subset_closure (ham n))
  · rw [heq]
    exact isClosed_closure.mem_of_tendsto (tendsto_cut y hb)
      (Eventually.of_forall fun n ↦ subset_closure (hbm n))

private theorem normal_space : NormalSpace space := by
  constructor
  intro F G hF hG hd
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := normal_separation
    (X := Cube) isClosed_closure isClosed_closure (disjoint_closure_images hF hG hd)
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hU.preimage continuous_subtype_val,
    hV.preimage continuous_subtype_val, ?_, ?_, hUV.preimage _⟩
  · exact fun x hx ↦ hFU (subset_closure ⟨x, hx, rfl⟩)
  · exact fun x hx ↦ hGV (subset_closure ⟨x, hx, rfl⟩)

end

end OMA.S_mo_124458

-- Credit: @UlteriorAI
theorem OMA.solution : type_of% @OMA.S_mo_124458.main := by
  open OMA.S_mo_124458 in
  let := normal_space
  exact ⟨space, inferInstance, inferInstance, ccc_space, exact_countablyCompact_space,
    firstCountable_space, not_compact_space⟩
