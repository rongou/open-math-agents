import OMAStatements.S_opg_exact_colorings_of_graphs

/-!
Reduction of Erickson's exact-coloring conjecture.

A marked vertex represents an infinite monochromatic tail. Starting with any
finite selection of witnesses for the colors, the hyperfilter gives such a
tail with constant cross-colors to the witnesses. This reduces the infinite
problem for each pair of parameters to an equivalent finite problem on
at most twice the number of colors plus one marked vertex.

The converse replaces the marked vertex by infinitely many twins. The finite
check also verifies all nontrivial pairs with at most ten colors by explicit
edge tables. The two remaining ranges distinguish whether the total color
count is at most twice the requested count. For prior work on the larger
ranges see Ranđelović, https://arxiv.org/abs/2512.04233.
-/

open Filter
open scoped Sym2
namespace OMA.R_opg_exact_colorings_of_graphs_R2

lemma stableTail {c : ℕ} (col : Sym2 ℕ → Fin c) (A : Finset ℕ) :
    ∃ (d : Fin c) (label : ℕ → Fin c) (T : Set ℕ), T.Infinite ∧ Disjoint (A : Set ℕ) T ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x, y) = d) ∧
      (∀ x ∈ A, ∀ y ∈ T, col s(x, y) = label x) := by
  classical
  have hrow (x : ℕ) : ∃ k : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, col s(x,y) = k :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose label hlabel using hrow
  obtain ⟨d, hd⟩ : ∃ d : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, label y = d :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  let P (y : ℕ) := label y = d ∧ y ∉ A ∧ ∀ x ∈ A, col s(x,y) = label x
  have hP : ∀ᶠ y in (hyperfilter ℕ).toFilter, P y :=
    hd.and ((show ∀ᶠ y in (hyperfilter ℕ).toFilter, y ∉ A from A.finite_toSet.compl_mem_hyperfilter).and
      ((eventually_all_finset A).mpr (fun x _ => hlabel x)))
  have hNext (B : Finset ℕ) (hB : ∀ x ∈ B, P x) :
      ∃ y, P y ∧ ∀ x ∈ B, x < y ∧ col s(x,y) = d := by
    have ev (x : ℕ) (hx : x ∈ B) :
        ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y ∧ col s(x,y) = d :=
      (show ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y from
        Nat.hyperfilter_le_atTop (eventually_gt_atTop x)).and
        ((hB x hx).1 ▸ hlabel x)
    exact (hP.and ((eventually_all_finset B).mpr ev)).exists
  obtain ⟨f, hf, hrel⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => x < y ∧ col s(x,y) = d) hNext
  have hmono : StrictMono f := fun _ _ hij => (hrel _ _ hij).1
  refine ⟨d, label, Set.range f, Set.infinite_range_of_injective hmono.injective, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hx ⟨i, hi⟩ => (hf i).2.1 (hi ▸ hx))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg f h)) with hij | hji
    · exact (hrel _ _ hij).2
    · rw [Sym2.eq_swap]
      exact (hrel _ _ hji).2
  · rintro x hx _ ⟨i,rfl⟩
    exact (hf i).2.2 x hx


/-- A finite set adjoined to a stabilized infinite set sees the marked-base, cross,
and internal colours. -/
lemma colors_union {c : ℕ} (col : Sym2 ℕ → Fin c) (T : Set ℕ) (A : Set ℕ)
    (d : Fin c) (lab : ℕ → Fin c) (hT : T.Infinite) (hdis : Disjoint A T)
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x,y) = d)
    (hcross : ∀ x ∈ A, ∀ y ∈ T, col s(x,y) = lab x) :
    {k | ∃ x ∈ A ∪ T, ∃ y ∈ A ∪ T, x ≠ y ∧ col s(x,y) = k} =
      ({d} : Set (Fin c)) ∪ (lab '' A) ∪ {k | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ col s(x,y) = k} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    rcases hx with hxa | hxt <;> rcases hy with hya | hyt
    · exact Or.inr ⟨x, hxa, y, hya, hne, rfl⟩
    · exact Or.inl (Or.inr ⟨x,hxa,(hcross x hxa y hyt).symm⟩)
    · exact Or.inl (Or.inr ⟨y,hya,by rw [Sym2.eq_swap, hcross y hya x hxt]⟩)
    · exact Or.inl (Or.inl (hmono x hxt y hyt hne))
  · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, y, hy, hne, hcol⟩)
    · obtain ⟨x, hx⟩ := hT.nonempty
      obtain ⟨y,hy,hyx⟩ := hT.nontrivial.exists_ne x
      exact ⟨x,Or.inr hx,y,Or.inr hy,Ne.symm hyx,hmono x hx y hy (Ne.symm hyx)⟩
    · obtain ⟨y,hy⟩ := hT.nonempty
      exact ⟨x,Or.inl hx,y,Or.inr hy,fun e => Set.disjoint_left.mp hdis hx (e ▸ hy),hcross x hx y hy⟩
    · exact ⟨x,Or.inl hx,y,Or.inl hy,hne,hcol⟩


open OMA.S_opg_exact_colorings_of_graphs

lemma twoColorsFromTail {c : ℕ} (hc : 2 ≤ c) : P c 2 := by
  classical
  intro col hcol
  choose x hx y hy hne hedge using (fun k : Fin c => show k ∈ colorsOn col Set.univ by rw [hcol]; trivial)
  let A : Finset ℕ := Finset.univ.image x ∪ Finset.univ.image y
  obtain ⟨d, lab, T, hT, hd, hm, hl⟩ := stableTail col A
  have hsub (B : Set ℕ) (hB : B ⊆ A) :
      colorsOn col (B ∪ T) = ({d} : Set (Fin c)) ∪ lab '' B ∪ colorsOn col B :=
    colors_union col T B d lab hT (hd.mono_left hB) hm (fun z h => hl z (hB h))
  have one_pair (k : Fin c) (hk : k ≠ d) :
      ({d,k} : Set (Fin c)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hk]), Set.ncard_singleton]
  by_cases h : ∃ z ∈ A, lab z ≠ d
  · obtain ⟨z,hz,hne⟩ := h
    refine ⟨{z} ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub {z} (Set.singleton_subset_iff.mpr hz)]
    have he : colorsOn col {z} = ∅ := by simp [colorsOn]
    simpa [he, Set.union_comm ({d} : Set (Fin c))] using one_pair (lab z) hne
  · push Not at h
    obtain ⟨k,hk⟩ : ∃ k : Fin c, k ≠ d := by
      let : Nontrivial (Fin c) := Fin.nontrivial_iff_two_le.mpr hc
      exact exists_ne d
    have hxA : x k ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hyA : y k ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    let B : Set ℕ := {x k,y k}
    have hBA : B ⊆ A := by
      intro z hz
      simp [B] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcolB : colorsOn col B = {k} := by
      ext u
      simp only [colorsOn, Set.mem_ofPred_eq, B, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu | hu, v, hv | hv, huv, he⟩ <;> subst u <;> subst v
        · exact (huv rfl).elim
        · exact he.symm.trans (hedge k)
        · rw [Sym2.eq_swap, hedge k] at he
          exact he.symm
        · exact (huv rfl).elim
      · intro heq
        subst u
        exact ⟨x k, Or.inl rfl, y k, Or.inr rfl, hne k, hedge k⟩
    have hlB : lab '' B = {d} := by simp [B, Set.image_insert_eq, h _ hxA, h _ hyA]
    refine ⟨B ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub B hBA, hcolB, hlB, Set.union_self]
    simpa [Set.union_comm ({d} : Set (Fin c))] using one_pair k hk


lemma pullback_colors {V : Type} {c : ℕ} (p : ℕ → V) (a : V) (code : Sym2 V → Fin c)
    (S : Set ℕ) (hS : S.Infinite)
    (hp : ∀ x y, p x = p y → x ≠ y → p x = a)
    (hcore : {x | p x ≠ a}.Finite) :
    colorsOn (code ∘ Sym2.map p) S =
      {code s(a,a)} ∪ {k | ∃ u ∈ p '' S, ∃ v ∈ p '' S, u ≠ v ∧ code s(u,v) = k} := by
  ext k
  simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    change code s(p x,p y) = code s(a,a) ∨ _
    by_cases he : p x = p y
    · left
      rw [← he, hp x y he hxy]
    · exact Or.inr ⟨p x,⟨x,hx,rfl⟩,p y,⟨y,hy,rfl⟩,he,rfl⟩
  · rintro (rfl | ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy,rfl⟩)
    · have hi : (S \ {x | p x ≠ a}).Infinite := hS.sdiff hcore
      have ⟨x,hx,y,hy,hne⟩ := hi.nontrivial
      have hxa : p x = a := by simpa using hx.2
      have hya : p y = a := by simpa using hy.2
      refine ⟨x,hx.1,y,hy.1,hne,?_⟩
      change code s(p x,p y) = _
      rw [hxa,hya]
    · exact ⟨x,hx,y,hy,fun h => hxy (congrArg p h),rfl⟩

lemma finite_exact_implies {c m : ℕ}
    (H : ∀ n ≤ 2*c, ∀ code : Sym2 (Option (Fin n)) → Fin c,
      ({code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k}) = Set.univ →
      ∃ U : Set (Option (Fin n)), none ∈ U ∧
        ({code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v)=k}).ncard = m) :
    P c m := by
  classical
  intro col exactCol
  choose x hx y hy hne hedge using (fun k : Fin c => show k ∈ colorsOn col Set.univ by rw [exactCol]; trivial)
  let A : Finset ℕ := Finset.univ.image x ∪ Finset.univ.image y
  have hn : A.card ≤ 2*c := by
    have hxB : (Finset.univ.image x).card ≤ c := by simpa using Finset.card_image_le (s := Finset.univ) (f := x)
    have hyB : (Finset.univ.image y).card ≤ c := by simpa using Finset.card_image_le (s := Finset.univ) (f := y)
    have h := Finset.card_union_le (Finset.univ.image x) (Finset.univ.image y)
    change _ ≤ _ at h
    dsimp [A]
    omega
  obtain ⟨d, lab, T, hT, hdis, hm, hl⟩ := stableTail col A
  obtain ⟨t, ht⟩ := hT.nonempty
  let e : Fin A.card ≃ A := A.equivFin.symm
  let f : Option (Fin A.card) → ℕ := fun i => i.elim t (fun j => (e j).val)
  let code : Sym2 (Option (Fin A.card)) → Fin c := fun i =>
    if i = s(none,none) then d else col (Sym2.map f i)
  have hsome (i : Fin A.card) : f (some i) ∈ A := (e i).property
  have hfne (i : Fin A.card) : f (some i) ≠ t := fun he =>
    Set.disjoint_left.mp hdis (hsome i) (he ▸ ht)
  have hfi : Function.Injective f := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (hfne j h.symm).elim
    | some i =>
      cases j with
      | none => exact (hfne i h).elim
      | some j => exact congrArg some (e.injective (Subtype.ext h))
  have hcode (i j : Option (Fin A.card)) (hij : i ≠ j) :
      code s(i,j) = col s(f i,f j) := by
    have hn : s(i,j) ≠ s(none,none) := by
      intro he
      have hn : i = none ∧ j = none := by simpa [Sym2.mk_eq_mk_iff] using he
      exact hij (hn.1.trans hn.2.symm)
    simp [code, hn]
  have hxA (k : Fin c) : x k ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hyA (k : Fin c) : y k ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hexact : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    let i := e.symm ⟨x k,hxA k⟩
    let j := e.symm ⟨y k,hyA k⟩
    have hix : f (some i) = x k := by simp [f,i]
    have hjy : f (some j) = y k := by simp [f,j]
    have hne' : (some i : Option (Fin A.card)) ≠ some j := by
      intro hh
      exact hne k (hix.symm.trans ((congrArg f hh).trans hjy))
    exact Or.inr ⟨some i,some j,hne',by rw [hcode _ _ hne',hix,hjy,hedge]⟩
  obtain ⟨U, hU, hncard⟩ := H _ hn code hexact
  let B : Set ℕ := f '' (U \ {none})
  have hBA : B ⊆ A := by
    rintro _ ⟨i,hi,rfl⟩
    cases i with
    | none => exact (hi.2 rfl).elim
    | some i => exact hsome i
  refine ⟨B ∪ T, hT.mono Set.subset_union_right, ?_⟩
  have hcu : colorsOn col (B ∪ T) = {d} ∪ lab '' B ∪ colorsOn col B :=
    colors_union col T B d lab hT (hdis.mono_left hBA) hm (fun z hz => hl z (hBA hz))
  rw [hcu]
  rw [← hncard]
  congr 1
  ext k
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_image, colorsOn]
  have hbase : code s(none,none) = d := by simp [code]
  have himage (u : Option (Fin A.card)) (hu : u ∈ U) (hn : u ≠ none) : f u ∈ B :=
    ⟨u,⟨hu,hn⟩,rfl⟩
  have hcross (u : Option (Fin A.card)) (hu : u ∈ U) (hn : u ≠ none) :
      code s(u,none) = lab (f u) :=
    (hcode _ _ hn).trans (hl _ (hBA (himage u hu hn)) t ht)
  constructor
  · rintro ((rfl | ⟨b,hb,rfl⟩) | ⟨b,hb,z,hz,hbz,rfl⟩)
    · exact Or.inl hbase.symm
    · obtain ⟨u,⟨hu,hn⟩,rfl⟩ := hb
      exact Or.inr ⟨u,hu,none,hU,hn,hcross u hu hn⟩
    · obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := hb
      obtain ⟨v,⟨hv,hv'⟩,rfl⟩ := hz
      have huv : u ≠ v := fun e => hbz (congrArg f e)
      exact Or.inr ⟨u,hu,v,hv,huv,hcode u v huv⟩
  · rintro (he | ⟨u,hu,v,hv,huv,rfl⟩)
    · exact Or.inl (Or.inl (he.trans hbase))
    · by_cases hn : u = none
      · subst u
        rw [Sym2.eq_swap, hcross v hv huv.symm]
        exact Or.inl (Or.inr ⟨f v,himage v hv huv.symm,rfl⟩)
      · by_cases hvn : v = none
        · subst v
          rw [hcross u hu hn]
          exact Or.inl (Or.inr ⟨f u,himage u hu hn,rfl⟩)
        · rw [hcode u v huv]
          exact Or.inr ⟨f u,himage u hu hn,f v,himage v hv hvn,fun h => huv (hfi h),rfl⟩


lemma P_implies_finite {c m : ℕ} (hP : P c m) (n : ℕ)
    (code : Sym2 (Option (Fin n)) → Fin c)
    (hexact : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ) :
    ∃ U : Set (Option (Fin n)), none ∈ U ∧
      ({code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v)=k}).ncard = m := by
  let p (i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i,h⟩ else none
  have hps : Function.Surjective p := by
    intro u
    cases u with
    | none => exact ⟨n, by simp [p]⟩
    | some v => exact ⟨v.val, by simp [p, v.isLt]⟩
  have hpeq (x y : ℕ) (he : p x = p y) (hne : x ≠ y) : p x = none := by
    by_cases hx : x < n
    · by_cases hy : y < n
      · simp [p,hx,hy,Fin.ext_iff] at he
        exact (hne he).elim
      · simp [p,hx,hy] at he
    · simp [p,hx]
  have hpfinite : {x | p x ≠ none}.Finite :=
    (Set.finite_lt_nat n).subset (fun x hx => by
      by_contra hn
      change ¬ x < n at hn
      exact hx (by simp [p, hn]))
  have huniv : p '' (Set.univ : Set ℕ) = Set.univ := Set.image_univ_of_surjective hps
  have hcol : colorsOn (code ∘ Sym2.map p) Set.univ = Set.univ := by
    rw [pullback_colors p none code _ Set.infinite_univ hpeq hpfinite, huniv, ← hexact]
    simp
  obtain ⟨S, hS, hcolors⟩ := hP _ hcol
  refine ⟨p '' S, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := (hS.sdiff hpfinite).nonempty
    exact ⟨x,hx.1,by simpa using hx.2⟩
  · rwa [pullback_colors p none code S hS hpeq hpfinite] at hcolors


/-- Computes the colors on a finite marked graph by enumerating ordered pairs. -/
lemma finite_color_check {n c : ℕ} (code : Sym2 (Option (Fin n)) → Fin c)
    (U : Finset (Option (Fin n))) :
    (↑(insert (code s(none,none))
      (((U ×ˢ U).filter (fun p => p.1 ≠ p.2)).image (fun p => code s(p.1,p.2)))) :
        Set (Fin c)) =
    {code s(none,none)} ∪
      {k | ∃ u ∈ (U : Set _), ∃ v ∈ (U : Set _), u ≠ v ∧ code s(u,v)=k} := by
  ext k
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  exact ⟨
    fun ⟨⟨u,v⟩,⟨⟨hu,hv⟩,hne⟩,hcol⟩ => ⟨u,hu,v,hv,hne,hcol⟩,
    fun ⟨u,hu,v,hv,hne,hcol⟩ => ⟨(u,v),⟨⟨hu,hv⟩,hne⟩,hcol⟩⟩

lemma explicitPattern_avoids {n c m : ℕ} (code : Sym2 (Option (Fin n)) → Fin c)
    (all :
      (let U := (Finset.univ : Finset (Option (Fin n)))
       insert (code s(none,none))
         (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))) =
        Finset.univ)
    (avoid : ∀ U : Finset (Option (Fin n)), none ∈ U →
      (insert (code s(none,none))
        (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))).card ≠ m) :
    ¬ P c m := by
  classical
  intro hp
  have h : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ := by
    have hf := finite_color_check code Finset.univ
    simp only [Finset.univ_product_univ] at hf all
    rw [all] at hf
    simpa using hf.symm
  obtain ⟨U, hU, hcol⟩ := P_implies_finite hp n code h
  let F := (Set.toFinite U).toFinset
  have hFU : (F : Set (Option (Fin n))) = U := Set.Finite.coe_toFinset _
  have hnone : none ∈ F := by simpa only [← Finset.mem_coe, hFU] using hU
  have hF := finite_color_check code F
  rw [hFU] at hF
  exact avoid F hnone (by rw [← Set.ncard_coe_finset, hF, hcol])


lemma table_avoids {n c m : ℕ} (table : ℕ → ℕ → Fin c)
    (check :
      let code : Sym2 (Option (Fin n)) → Fin c :=
        Sym2.lift ⟨fun a b =>
          let i := a.elim n Fin.val
          let j := b.elim n Fin.val
          table (min i j) (max i j), fun a b => by simp only [min_comm, max_comm]⟩
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none,none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color Finset.univ = Finset.univ ∧
        ∀ U ∈ (Finset.univ : Finset (Finset (Option (Fin n)))), none ∈ U → (color U).card ≠ m) :
    ¬ P c m :=
  explicitPattern_avoids _ check.1 (fun U hU => check.2 U (Finset.mem_univ U) hU)


set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
/-- Checked finite certificates for all nontrivial pairs with at most 10 colors. -/
lemma small_avoid (c m : ℕ) (hm : 3 ≤ m) (hmc : m < c) (hc : c ≤ 10) : ¬ P c m := by
  have hc4 : 4 ≤ c := by omega
  interval_cases c
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 4) := [((0,1), 1), ((0,2), 2), ((1,2), 3)]
      apply table_avoids (n := 2) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 5) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 4), ((2,3), 4)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 5) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 3), ((2,3), 3)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 6) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 5), ((2,3), 1)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 6) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 5), ((1,4), 4), ((2,3), 5), ((2,4), 4), ((3,4), 4)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 6) := [((0,2), 1), ((0,3), 2), ((1,2), 3), ((1,3), 4), ((2,3), 5)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 7) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 5), ((2,3), 6)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 7) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 3), ((1,2), 4), ((1,3), 5), ((2,3), 1), ((3,4), 6)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 7) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 5), ((2,3), 6)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 7) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 5), ((2,3), 6)]
      apply table_avoids (n := 3) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 8) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 7), ((2,4), 6), ((3,4), 5)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 8) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((1,2), 4), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((3,4), 6)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 8) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 7), ((2,4), 7), ((3,4), 6)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 8) := [((0,4), 1), ((1,2), 2), ((1,3), 3), ((1,4), 4), ((2,3), 5), ((2,4), 6), ((3,4), 7)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 8) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 7), ((2,4), 7), ((3,4), 7)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 8), ((2,4), 8), ((3,4), 8)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 2), ((0,5), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 8), ((3,4), 8), ((3,5), 3)]
      apply table_avoids (n := 5) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,2), 1), ((0,3), 2), ((0,4), 3), ((1,2), 4), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((2,4), 7), ((3,4), 8)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 8), ((2,4), 8), ((3,4), 8)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 8), ((2,4), 7), ((3,4), 7)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 9) := [((0,3), 1), ((0,4), 2), ((1,2), 3), ((1,3), 4), ((1,4), 5), ((2,3), 6), ((2,4), 7), ((3,4), 8)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
  · interval_cases m
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 5), ((1,3), 6), ((1,4), 7), ((2,3), 8), ((2,4), 9), ((3,4), 1)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,5), 4), ((1,2), 5), ((1,3), 6), ((1,4), 4), ((1,5), 1), ((2,3), 7), ((2,4), 8), ((3,4), 9), ((4,5), 1)]
      apply table_avoids (n := 5) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,2), 1), ((0,3), 2), ((0,4), 3), ((1,2), 4), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((2,4), 8), ((3,4), 9)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((1,2), 3), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((2,4), 8), ((3,4), 9)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,1), 1), ((0,2), 2), ((0,3), 3), ((0,4), 4), ((0,5), 5), ((1,2), 6), ((1,3), 7), ((1,4), 8), ((1,5), 9), ((2,3), 9), ((2,4), 9), ((2,5), 9), ((3,4), 9), ((3,5), 9), ((4,5), 9)]
      apply table_avoids (n := 5) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,2), 1), ((0,3), 2), ((0,4), 3), ((1,2), 4), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((2,4), 8), ((3,4), 9)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide
    · let entries : List ((ℕ × ℕ) × Fin 10) := [((0,2), 1), ((0,3), 2), ((0,4), 3), ((1,2), 4), ((1,3), 5), ((1,4), 6), ((2,3), 7), ((2,4), 8), ((3,4), 9)]
      apply table_avoids (n := 4) (fun i j => (entries.lookup (i,j)).getD 0)
      decide

/-- The bounded marked-graph formulation is equivalent to the infinite one. The
mark stands for the infinite monochromatic tail, including its internal color. -/
lemma avoid_iff_finite {c m : ℕ} :
    (¬ P c m) ↔
      ∃ n ≤ 2 * c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
        (let color := fun U : Finset (Option (Fin n)) =>
           insert (code s(none,none))
             (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
         color Finset.univ = Finset.univ ∧
           ∀ U, none ∈ U → (color U).card ≠ m) := by
  classical
  constructor
  · intro h
    have hf : ¬ (∀ n ≤ 2*c, ∀ code : Sym2 (Option (Fin n)) → Fin c,
      ({code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k}) = Set.univ →
      ∃ U : Set (Option (Fin n)), none ∈ U ∧
        ({code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v)=k}).ncard = m) :=
      fun given => h (finite_exact_implies given)
    push Not at hf
    obtain ⟨n, hn, code, hall, hav⟩ := hf
    refine ⟨n, hn, code, ?_, ?_⟩
    · apply Finset.coe_injective
      rw [finite_color_check, Finset.coe_univ]
      simpa using hall
    · intro U hU hcard
      refine hav (U : Set _) hU ?_
      rw [← finite_color_check, Set.ncard_coe_finset]
      exact hcard
  · rintro ⟨n, hn, code, h, ha⟩
    exact explicitPattern_avoids code h ha

/-- Construct a finite certificate when m < c ≤ 2m. -/
def H1 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → m < c → c ≤ 2*m →
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none,none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ m

/-- Construct a finite certificate when 2m < c. -/
def H2 : Prop :=
  ∀ c m : ℕ, 10 < c → 3 ≤ m → 2*m < c →
    ∃ n ≤ 2*c, ∃ code : Sym2 (Option (Fin n)) → Fin c,
      let color := fun U : Finset (Option (Fin n)) =>
        insert (code s(none,none))
          (((U ×ˢ U).filter fun p => p.1 ≠ p.2).image fun p => code s(p.1,p.2))
      color Finset.univ = Finset.univ ∧ ∀ U, none ∈ U → (color U).card ≠ m

theorem main : H1 → H2 → type_of% @OMA.S_opg_exact_colorings_of_graphs.main := by
  intro h1 h2 c m hm hmc
  constructor
  · intro hp
    by_contra! h
    have hm3 : 3 ≤ m := by omega
    have hlt : m < c := by omega
    by_cases hc : c ≤ 10
    · exact small_avoid c m hm3 hlt hc hp
    · by_cases hnear : c ≤ 2*m
      · exact avoid_iff_finite.mpr (h1 c m (by omega) hm3 hlt hnear) hp
      · exact avoid_iff_finite.mpr (h2 c m (by omega) hm3 (by omega)) hp
  · rintro (rfl | rfl | rfl)
    · intro col _
      obtain ⟨d, _, T, hT, _, hmono, _⟩ := stableTail col ∅
      refine ⟨T, hT, ?_⟩
      have h : colorsOn col T = {d} := by
        ext k
        simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, y, hy, hne, rfl⟩
          exact hmono x hx y hy hne
        · intro hk
          subst k
          obtain ⟨x,hx,y,hy,hne⟩ := hT.nontrivial
          exact ⟨x,hx,y,hy,hne,hmono x hx y hy hne⟩
      rw [h, Set.ncard_singleton]
    · exact twoColorsFromTail hmc
    · intro col hcol
      refine ⟨Set.univ, Set.infinite_univ, ?_⟩
      rw [hcol, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.R_opg_exact_colorings_of_graphs_R2
