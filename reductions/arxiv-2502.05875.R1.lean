import OMAStatements.S_arxiv_2502_05875

/-!
Reduction of the extended weak order conjecture (arXiv:2502.05875, Section 1) to:
* `H1`: abelian Coxeter groups (`∀ i j, i ≠ j → M i j = 2`, i.e., `W ≅ (ℤ/2ℤ)^⊕I` of arbitrary
  finite or infinite rank `I`, provable via power-set Boolean algebras `Set I`), and
* `H2`: irreducible non-abelian Coxeter groups (connected Coxeter diagram with an edge `M i j ≠ 2`).

We prove that for any Coxeter matrix `M` on an arbitrary index type `I`, decomposing `I` into
connected components of the Coxeter graph `M i j ≠ 2` induces a disjoint decomposition of
`positiveRoots M` and an order isomorphism between `Biclosed M` and the direct product of
`Biclosed M_c` over all connected components `c`. We further prove that arbitrary direct products
and order isomorphisms preserve complete semidistributivity and separating finite quotients.

Credit: @bigdegenenergy
-/

namespace OMA.R_arxiv_2502_05875_R1

lemma simpleRoot_eq_single {I : Type*} (i : I) :
    OMA.S_arxiv_2502_05875.simpleRoot i = Finsupp.single i (1 : ℝ) := by
  unfold OMA.S_arxiv_2502_05875.simpleRoot
  congr

lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    OMA.S_arxiv_2502_05875.cartan M i i = 2 := by
  simp [OMA.S_arxiv_2502_05875.cartan]

lemma cartan_eq_zero_of_eq_two {I : Type*} (M : CoxeterMatrix I) {i j : I} (h : M i j = 2) :
    OMA.S_arxiv_2502_05875.cartan M i j = 0 := by
  simp [OMA.S_arxiv_2502_05875.cartan, h, Real.cos_pi_div_two]

lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I)
    (v : OMA.S_arxiv_2502_05875.RootSpace I) (i : I) :
    OMA.S_arxiv_2502_05875.reflect M (OMA.S_arxiv_2502_05875.reflect M v i) i = v := by
  set s : ℝ := v.sum fun j z => z * OMA.S_arxiv_2502_05875.cartan M j i
  have hsingle : s • OMA.S_arxiv_2502_05875.simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum :
      (OMA.S_arxiv_2502_05875.reflect M v i).sum
        (fun j z => z * OMA.S_arxiv_2502_05875.cartan M j i) = -s := by
    change (v - s • OMA.S_arxiv_2502_05875.simpleRoot i).sum
      (fun j z => z * OMA.S_arxiv_2502_05875.cartan M j i) = -s
    rw [hsingle, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
      Finsupp.sum_single_index (by simp), cartan_diag]
    ring
  change OMA.S_arxiv_2502_05875.reflect M v i -
    ((OMA.S_arxiv_2502_05875.reflect M v i).sum
      fun j z => z * OMA.S_arxiv_2502_05875.cartan M j i) •
      OMA.S_arxiv_2502_05875.simpleRoot i = v
  rw [hsum]
  change (v - s • OMA.S_arxiv_2502_05875.simpleRoot i) -
    (-s) • OMA.S_arxiv_2502_05875.simpleRoot i = v
  simp [neg_smul, sub_eq_add_neg, add_assoc]

lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    OMA.S_arxiv_2502_05875.reflect M 0 i = 0 := by
  simp [OMA.S_arxiv_2502_05875.reflect]

lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : OMA.S_arxiv_2502_05875.RootSpace I),
      v ≠ 0 → w.foldl (OMA.S_arxiv_2502_05875.reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congr_arg (fun u => OMA.S_arxiv_2502_05875.reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this

lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : OMA.S_arxiv_2502_05875.RootSpace I}
    (hv : v ∈ OMA.S_arxiv_2502_05875.positiveRoots M) : v ≠ 0 := by
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 : (OMA.S_arxiv_2502_05875.simpleRoot i) i = 0 := by rw [h0]; rfl
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

lemma mapDomain_simpleRoot {I : Type*} {P : I → Prop} (x : Subtype P) :
    Finsupp.mapDomain Subtype.val (OMA.S_arxiv_2502_05875.simpleRoot x) =
      OMA.S_arxiv_2502_05875.simpleRoot x.1 := by
  rw [simpleRoot_eq_single, simpleRoot_eq_single, Finsupp.mapDomain_single]

lemma mapDomain_linear_comb {I : Type*} {P : I → Prop} (a b : ℝ)
    (u v : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)) :
    Finsupp.mapDomain Subtype.val (a • u + b • v) =
      a • Finsupp.mapDomain Subtype.val u + b • Finsupp.mapDomain Subtype.val v := by
  simpa using (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_add (a • u) (b • v) |>.trans
    (by simp [Finsupp.lmapDomain_apply])

lemma reflect_mapDomain_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1)
    (u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)) (y : Subtype P) :
    OMA.S_arxiv_2502_05875.reflect M (Finsupp.mapDomain Subtype.val u) y.1 =
      Finsupp.mapDomain Subtype.val (OMA.S_arxiv_2502_05875.reflect N u y) := by
  have hcart : ∀ x : Subtype P,
      OMA.S_arxiv_2502_05875.cartan M x.1 y.1 = OMA.S_arxiv_2502_05875.cartan N x y := by
    intro x
    simp [OMA.S_arxiv_2502_05875.cartan, hMN x y]
  have hsum :
      (Finsupp.mapDomain Subtype.val u).sum
        (fun k z => z * OMA.S_arxiv_2502_05875.cartan M k y.1) =
      u.sum (fun x z => z * OMA.S_arxiv_2502_05875.cartan N x y) := by
    rw [Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [hcart x]
  unfold OMA.S_arxiv_2502_05875.reflect
  rw [hsum]
  have hlin := (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_sub u
    ((u.sum fun x z => z * OMA.S_arxiv_2502_05875.cartan N x y) •
      OMA.S_arxiv_2502_05875.simpleRoot y)
  have hsmul := (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_smul
    (u.sum fun x z => z * OMA.S_arxiv_2502_05875.cartan N x y)
    (OMA.S_arxiv_2502_05875.simpleRoot y)
  simp only [Finsupp.lmapDomain_apply] at hlin hsmul
  rw [hlin, hsmul, mapDomain_simpleRoot]

lemma reflect_mapDomain_not_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (hP : ∀ i j : I, P i → M i j ≠ 2 → P j)
    (u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)) {j : I} (hj : ¬ P j) :
    OMA.S_arxiv_2502_05875.reflect M (Finsupp.mapDomain Subtype.val u) j =
      Finsupp.mapDomain Subtype.val u := by
  have hsum :
      (Finsupp.mapDomain Subtype.val u).sum
        (fun k z => z * OMA.S_arxiv_2502_05875.cartan M k j) = 0 := by
    rw [Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hM2 : M x.1 j = 2 := by
      by_contra hne
      exact hj (hP x.1 j x.2 hne)
    rw [cartan_eq_zero_of_eq_two M hM2, mul_zero]
  unfold OMA.S_arxiv_2502_05875.reflect
  rw [hsum, zero_smul, sub_zero]

lemma foldl_reflect_mapDomain_exists {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (hP : ∀ i j : I, P i → M i j ≠ 2 → P j)
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1) :
    ∀ (w : List I) (u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)),
      ∃ w' : List (Subtype P),
        w.foldl (OMA.S_arxiv_2502_05875.reflect M) (Finsupp.mapDomain Subtype.val u) =
          Finsupp.mapDomain Subtype.val (w'.foldl (OMA.S_arxiv_2502_05875.reflect N) u)
  | [], u => ⟨[], rfl⟩
  | j :: w, u => by
      by_cases hj : P j
      · rw [List.foldl_cons, reflect_mapDomain_mem M N hMN u ⟨j, hj⟩]
        rcases foldl_reflect_mapDomain_exists M hP N hMN w
          (OMA.S_arxiv_2502_05875.reflect N u ⟨j, hj⟩) with ⟨w', hw'⟩
        exact ⟨⟨j, hj⟩ :: w', hw'⟩
      · rw [List.foldl_cons, reflect_mapDomain_not_mem M hP u hj]
        exact foldl_reflect_mapDomain_exists M hP N hMN w u

lemma foldl_reflect_map_val {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1) :
    ∀ (w' : List (Subtype P)) (u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)),
      (w'.map Subtype.val).foldl (OMA.S_arxiv_2502_05875.reflect M)
        (Finsupp.mapDomain Subtype.val u) =
        Finsupp.mapDomain Subtype.val (w'.foldl (OMA.S_arxiv_2502_05875.reflect N) u)
  | [], _ => rfl
  | y :: w', u => by
      simp only [List.map_cons, List.foldl_cons, reflect_mapDomain_mem M N hMN u y]
      exact foldl_reflect_map_val M N hMN w' _

lemma mapDomain_nonneg_iff {I : Type*} {P : I → Prop}
    (u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)) :
    (∀ k : I, 0 ≤ (Finsupp.mapDomain Subtype.val u) k) ↔ ∀ x : Subtype P, 0 ≤ u x := by
  constructor
  · intro h x
    simpa [Finsupp.mapDomain_apply Subtype.val_injective] using h x.1
  · intro h k
    by_cases hk : P k
    · change 0 ≤ (Finsupp.mapDomain Subtype.val u) (Subtype.val ⟨k, hk⟩)
      rw [Finsupp.mapDomain_apply Subtype.val_injective]
      exact h ⟨k, hk⟩
    · rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, rfl⟩
      exact hk x.2

lemma mapDomain_mem_positiveRoots_of_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1)
    {u : OMA.S_arxiv_2502_05875.RootSpace (Subtype P)}
    (hu : u ∈ OMA.S_arxiv_2502_05875.positiveRoots N) :
    Finsupp.mapDomain Subtype.val u ∈ OMA.S_arxiv_2502_05875.positiveRoots M := by
  refine ⟨(mapDomain_nonneg_iff u).mpr hu.1, ?_⟩
  rcases hu.2 with ⟨x, w', rfl⟩
  refine ⟨x.1, w'.map Subtype.val, ?_⟩
  rw [← mapDomain_simpleRoot x, foldl_reflect_map_val M N hMN]

lemma exists_comp_of_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    {v : OMA.S_arxiv_2502_05875.RootSpace I}
    (hv : v ∈ OMA.S_arxiv_2502_05875.positiveRoots M) :
    ∃ (c : Quot (fun a b : I => M a b ≠ 2))
      (u : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      u ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c) ∧
        Finsupp.mapDomain Subtype.val u = v := by
  rcases hv with ⟨hpos, i, w, rfl⟩
  let c : Quot (fun a b : I => M a b ≠ 2) := Quot.mk _ i
  have hP : ∀ a b : I, Quot.mk (fun x y : I => M x y ≠ 2) a = c → M a b ≠ 2 →
      Quot.mk (fun x y : I => M x y ≠ 2) b = c := by
    intro a b ha hab
    exact (@Quot.sound I (fun x y : I => M x y ≠ 2) a b hab).symm.trans ha
  have hi : Quot.mk (fun a b : I => M a b ≠ 2) i = c := rfl
  rw [← mapDomain_simpleRoot (⟨i, hi⟩ : {k : I // Quot.mk _ k = c})] at hpos ⊢
  rcases foldl_reflect_mapDomain_exists M hP (N c) (hMN c) w
    (OMA.S_arxiv_2502_05875.simpleRoot ⟨i, hi⟩) with ⟨w', hw'⟩
  rw [hw'] at hpos ⊢
  refine ⟨c, w'.foldl (OMA.S_arxiv_2502_05875.reflect (N c))
    (OMA.S_arxiv_2502_05875.simpleRoot ⟨i, hi⟩), ?_, rfl⟩
  exact ⟨(mapDomain_nonneg_iff _).mp hpos, ⟨⟨i, hi⟩, w', rfl⟩⟩

lemma comp_eq_of_mapDomain_apply_ne_zero {I : Type*} {r : I → I → Prop}
    {c₁ c₂ : Quot r}
    {u₂ : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk r k = c₂}}
    (x : {k : I // Quot.mk r k = c₁})
    (hne : (Finsupp.mapDomain Subtype.val u₂) x.1 ≠ 0) : c₁ = c₂ := by
  have hx : x.1 ∈ Set.range (Subtype.val : {k : I // Quot.mk r k = c₂} → I) := by
    by_contra hnot
    exact hne (Finsupp.mapDomain_of_notMem_range u₂ x.1 hnot)
  rcases hx with ⟨y, hy⟩
  calc
    c₁ = Quot.mk r x.1 := x.2.symm
    _ = Quot.mk r y.1 := by rw [hy]
    _ = c₂ := y.2

lemma comp_unique_of_mapDomain_eq {I : Type*} {r : I → I → Prop}
    {c₁ c₂ : Quot r}
    {u₁ : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk r k = c₁}}
    {u₂ : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk r k = c₂}}
    (hu₁ : u₁ ≠ 0)
    (heq : Finsupp.mapDomain Subtype.val u₁ = Finsupp.mapDomain Subtype.val u₂) :
    c₁ = c₂ := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hu₁
  have hx0 : u₁ x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hne : (Finsupp.mapDomain Subtype.val u₂) x.1 ≠ 0 := by
    rw [← heq, Finsupp.mapDomain_apply Subtype.val_injective]
    exact hx0
  exact comp_eq_of_mapDomain_apply_ne_zero x hne

lemma mapDomain_mem_positiveRoots_iff {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    (c : Quot (fun a b : I => M a b ≠ 2))
    (u : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}) :
    Finsupp.mapDomain Subtype.val u ∈ OMA.S_arxiv_2502_05875.positiveRoots M ↔
      u ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c) := by
  constructor
  · intro hm
    rcases exists_comp_of_mem_positiveRoots M N hMN hm with ⟨c', u', hu', heq⟩
    have hu'0 : u' ≠ 0 := ne_zero_of_mem_positiveRoots hu'
    have hc : c' = c := comp_unique_of_mapDomain_eq hu'0 heq
    subst hc
    have hu_eq : u' = u := Finsupp.mapDomain_injective Subtype.val_injective heq
    rwa [← hu_eq]
  · exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c)

lemma mem_iUnion_image_iff {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (T : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      Set (OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}))
    {c : Quot (fun a b : I => M a b ≠ 2)}
    {u : OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}}
    (hu : u ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c)) :
    Finsupp.mapDomain Subtype.val u ∈
      (⋃ c', (Finsupp.mapDomain Subtype.val) '' (T c')) ↔ u ∈ T c := by
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨c', u', hu', heq⟩
    have hc : c = c' := comp_unique_of_mapDomain_eq (ne_zero_of_mem_positiveRoots hu) heq.symm
    subst hc
    have hu_eq : u' = u := Finsupp.mapDomain_injective Subtype.val_injective heq
    rwa [← hu_eq]
  · intro huT
    exact Set.mem_iUnion.mpr ⟨c, u, huT, rfl⟩

lemma closedInRoots_iUnion_image {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    (T : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      Set (OMA.S_arxiv_2502_05875.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}))
    (hT_sub : ∀ c, T c ⊆ OMA.S_arxiv_2502_05875.positiveRoots (N c))
    (hT_cl : ∀ c, OMA.S_arxiv_2502_05875.ClosedInRoots
      (OMA.S_arxiv_2502_05875.positiveRoots (N c)) (T c)) :
    OMA.S_arxiv_2502_05875.ClosedInRoots (OMA.S_arxiv_2502_05875.positiveRoots M)
      (⋃ c, (Finsupp.mapDomain Subtype.val) '' (T c)) := by
  intro v₁ v₂ hv₁ hv₂ a b ha hb hw
  rcases Set.mem_iUnion.mp hv₁ with ⟨c₁, u₁, hu₁, rfl⟩
  rcases Set.mem_iUnion.mp hv₂ with ⟨c₂, u₂, hu₂, rfl⟩
  by_cases ha0 : a = 0
  · subst ha0
    have heq : (0 : ℝ) • Finsupp.mapDomain Subtype.val u₁ +
        b • Finsupp.mapDomain Subtype.val u₂ =
        Finsupp.mapDomain Subtype.val ((0 : ℝ) • u₂ + b • u₂) := by
      rw [mapDomain_linear_comb, zero_smul, zero_smul]
    rw [heq] at hw ⊢
    have hw' : (0 : ℝ) • u₂ + b • u₂ ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c₂) :=
      (mapDomain_mem_positiveRoots_iff M N hMN c₂ _).mp hw
    exact Set.mem_iUnion.mpr ⟨c₂, _, hT_cl c₂ u₂ u₂ hu₂ hu₂ 0 b le_rfl hb hw', rfl⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have heq : a • Finsupp.mapDomain Subtype.val u₁ +
          (0 : ℝ) • Finsupp.mapDomain Subtype.val u₂ =
          Finsupp.mapDomain Subtype.val (a • u₁ + (0 : ℝ) • u₁) := by
        rw [mapDomain_linear_comb, zero_smul, zero_smul]
      rw [heq] at hw ⊢
      have hw' : a • u₁ + (0 : ℝ) • u₁ ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c₁) :=
        (mapDomain_mem_positiveRoots_iff M N hMN c₁ _).mp hw
      exact Set.mem_iUnion.mpr ⟨c₁, _, hT_cl c₁ u₁ u₁ hu₁ hu₁ a 0 ha le_rfl hw', rfl⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      rcases exists_comp_of_mem_positiveRoots M N hMN hw with ⟨c, uw, _, huw_eq⟩
      have hu₁R : u₁ ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c₁) := hT_sub c₁ hu₁
      have hu₂R : u₂ ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c₂) := hT_sub c₂ hu₂
      have hv₁R : Finsupp.mapDomain Subtype.val u₁ ∈ OMA.S_arxiv_2502_05875.positiveRoots M :=
        mapDomain_mem_positiveRoots_of_mem M (N c₁) (hMN c₁) hu₁R
      have hv₂R : Finsupp.mapDomain Subtype.val u₂ ∈ OMA.S_arxiv_2502_05875.positiveRoots M :=
        mapDomain_mem_positiveRoots_of_mem M (N c₂) (hMN c₂) hu₂R
      have hc₁ : c₁ = c := by
        obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hu₁R)
        have hx_pos : 0 < u₁ x :=
          lt_of_le_of_ne (hu₁R.1 x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
        have hwx_pos : 0 < (Finsupp.mapDomain Subtype.val uw) x.1 := by
          rw [huw_eq]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : (Finsupp.mapDomain Subtype.val u₁) x.1 = u₁ x :=
            Finsupp.mapDomain_apply Subtype.val_injective u₁ x
          rw [h1]
          exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_pos)
            (mul_nonneg hb (hv₂R.1 x.1))
        exact comp_eq_of_mapDomain_apply_ne_zero x (ne_of_gt hwx_pos)
      have hc₂ : c₂ = c := by
        obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hu₂R)
        have hy_pos : 0 < u₂ y :=
          lt_of_le_of_ne (hu₂R.1 y) (Ne.symm (Finsupp.mem_support_iff.mp hy))
        have hwy_pos : 0 < (Finsupp.mapDomain Subtype.val uw) y.1 := by
          rw [huw_eq]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (Finsupp.mapDomain Subtype.val u₂) y.1 = u₂ y :=
            Finsupp.mapDomain_apply Subtype.val_injective u₂ y
          rw [h2]
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hv₁R.1 y.1))
            (mul_pos hb_pos hy_pos)
        exact comp_eq_of_mapDomain_apply_ne_zero y (ne_of_gt hwy_pos)
      subst c₁
      subst c₂
      rw [← mapDomain_linear_comb] at hw ⊢
      have hw' : a • u₁ + b • u₂ ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c) :=
        (mapDomain_mem_positiveRoots_iff M N hMN c _).mp hw
      exact Set.mem_iUnion.mpr ⟨c, _, hT_cl c u₁ u₂ hu₁ hu₂ a b ha hb hw', rfl⟩

lemma reflTransGen_symm_of_symm {α : Type*} {s : α → α → Prop}
    (hs : ∀ a b, s a b → s b a) {x y : α} (h : Relation.ReflTransGen s x y) :
    Relation.ReflTransGen s y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih

lemma eqvGen_to_comp_reflTransGen {I : Type*} (M : CoxeterMatrix I) {a b : I}
    (h : Relation.EqvGen (fun x y : I => M x y ≠ 2) a b) :
    ∀ (c : Quot (fun x y : I => M x y ≠ 2))
      (ha : Quot.mk (fun x y : I => M x y ≠ 2) a = c)
      (hb : Quot.mk (fun x y : I => M x y ≠ 2) b = c),
      Relation.ReflTransGen
        (fun u v : {k : I // Quot.mk (fun x y : I => M x y ≠ 2) k = c} => M u.1 v.1 ≠ 2)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy =>
      intro c hx hy
      exact Relation.ReflTransGen.single hxy
  | refl x =>
      intro c hx _
      exact .refl
  | symm x y _ ih =>
      intro c hx hy
      refine reflTransGen_symm_of_symm ?_ (ih c hy hx)
      intro u v huv
      rwa [M.symmetric v.1 u.1]
  | trans x y z hxy _ ih1 ih2 =>
      intro c hx hz
      have hy : Quot.mk (fun u v : I => M u v ≠ 2) y = c :=
        (Quot.eqvGen_sound hxy).symm.trans hx
      exact (ih1 c hx hy).trans (ih2 c hy hz)

lemma pi_completeLattice_props {C : Type} {X : C → Type}
    (L : ∀ c, CompleteLattice (X c))
    (hsd : ∀ c, @OMA.S_arxiv_2502_05875.IsSemidistributive (X c) (L c).toLattice)
    (hsep : ∀ c, @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients (X c) (L c)) :
    letI : ∀ c, CompleteLattice (X c) := L
    @OMA.S_arxiv_2502_05875.IsSemidistributive (∀ c, X c) inferInstance ∧
      @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients (∀ c, X c) inferInstance := by
  let _ : ∀ c, CompleteLattice (X c) := L
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y z h
    funext c
    exact (hsd c).1 (x c) (y c) (z c) (congr_fun h c)
  · intro x y z h
    funext c
    exact (hsd c).2 (x c) (y c) (z c) (congr_fun h c)
  · intro x y hxy
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hxy
    obtain ⟨k, F, f₀, hf₀_surj, hf₀_ne⟩ := hsep c₀ (x c₀) (y c₀) hc₀
    let _ : CompleteLattice (Fin k) := F
    let proj : CompleteLatticeHom (∀ c, X c) (X c₀) :=
      { toFun := fun g => g c₀
        map_sSup' := fun _ => sSup_apply_eq_sSup_image
        map_sInf' := fun _ => sInf_apply_eq_sInf_image }
    have hproj_surj : Function.Surjective proj := by
      classical
      intro z
      refine ⟨fun c => if h : c = c₀ then h ▸ z else ⊥, ?_⟩
      simp [proj]
    refine ⟨k, F, f₀.comp proj, hf₀_surj.comp hproj_surj, ?_⟩
    simpa [proj] using hf₀_ne

lemma equiv_completeLattice_props {Y Z : Type} (e : Y ≃ Z)
    (LZ : CompleteLattice Z)
    (hsd : @OMA.S_arxiv_2502_05875.IsSemidistributive Z LZ.toLattice)
    (hsep : @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients Z LZ) :
    ∃ LY : CompleteLattice Y,
      (∀ a b : Y, LY.le a b ↔ LZ.le (e a) (e b)) ∧
        @OMA.S_arxiv_2502_05875.IsSemidistributive Y LY.toLattice ∧
        @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients Y LY := by
  let _ : CompleteLattice Z := LZ
  let LY : CompleteLattice Y := e.completeLattice
  let _ : CompleteLattice Y := LY
  let iso : Y ≃o Z := { e with map_rel_iff' := Iff.rfl }
  refine ⟨LY, fun _ _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩
  · intro x y z h
    apply iso.injective
    have h' : iso x ⊔ iso y = iso x ⊔ iso z := by
      simpa [map_sup] using congr_arg iso h
    simpa [map_sup, map_inf] using hsd.1 (iso x) (iso y) (iso z) h'
  · intro x y z h
    apply iso.injective
    have h' : iso x ⊓ iso y = iso x ⊓ iso z := by
      simpa [map_inf] using congr_arg iso h
    simpa [map_sup, map_inf] using hsd.2 (iso x) (iso y) (iso z) h'
  · intro x y hxy
    have hxy' : iso x ≠ iso y := fun h => hxy (iso.injective h)
    obtain ⟨k, F, f, hf_surj, hf_ne⟩ := hsep (iso x) (iso y) hxy'
    let _ : CompleteLattice (Fin k) := F
    let g : CompleteLatticeHom Y Z := CompleteLatticeHom.OrderIso.toCompleteLatticeHom iso
    have hg_surj : Function.Surjective g := iso.surjective
    refine ⟨k, F, f.comp g, hf_surj.comp hg_surj, ?_⟩
    simpa [g] using hf_ne

/-- Abelian Coxeter groups (`M i j = 2` for all `i ≠ j`, i.e., `W ≅ (ℤ/2ℤ)^⊕I` of arbitrary
finite or infinite rank `I`) have profinite semidistributive extended weak order. -/
def H1 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I),
    (∀ i j : I, i ≠ j → M i j = 2) →
      ∃ L : CompleteLattice (OMA.S_arxiv_2502_05875.Biclosed M),
        (∀ a b : OMA.S_arxiv_2502_05875.Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
          @OMA.S_arxiv_2502_05875.IsSemidistributive _ L.toLattice ∧
          @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients _ L

/-- Irreducible non-abelian Coxeter groups (connected Coxeter diagram with at least one edge
`M i j ≠ 2` for `i ≠ j`) have profinite semidistributive extended weak order. -/
def H2 : Prop :=
  ∀ (I : Type) (M : CoxeterMatrix I),
    (∀ i j : I, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j) →
      (∃ i j : I, i ≠ j ∧ M i j ≠ 2) →
        ∃ L : CompleteLattice (OMA.S_arxiv_2502_05875.Biclosed M),
          (∀ a b : OMA.S_arxiv_2502_05875.Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
            @OMA.S_arxiv_2502_05875.IsSemidistributive _ L.toLattice ∧
            @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients _ L

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_05875.main := by
  intro h1 h2 I M
  let N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c} :=
    fun c =>
      { M := Matrix.of fun x y => M x.1 y.1
        isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.1 x.1
        diagonal := fun x => M.diagonal x.1
        off_diagonal := fun x y hxy => M.off_diagonal x.1 y.1 (Subtype.coe_ne_coe.mpr hxy) }
  have hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1 := fun _ _ _ => rfl
  have hcomp : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      ∃ L : CompleteLattice (OMA.S_arxiv_2502_05875.Biclosed (N c)),
        (∀ a b : OMA.S_arxiv_2502_05875.Biclosed (N c), L.le a b ↔ a.val ⊆ b.val) ∧
          @OMA.S_arxiv_2502_05875.IsSemidistributive _ L.toLattice ∧
          @OMA.S_arxiv_2502_05875.HasSeparatingFiniteQuotients _ L := by
    intro c
    by_cases hab : ∀ x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c},
        x ≠ y → N c x y = 2
    · exact h1 _ (N c) hab
    · push Not at hab
      refine h2 _ (N c) ?_ hab
      intro x y
      have heq : Quot.mk (fun a b : I => M a b ≠ 2) x.1 =
          Quot.mk (fun a b : I => M a b ≠ 2) y.1 := x.2.trans y.2.symm
      exact eqvGen_to_comp_reflTransGen M (Quot.eqvGen_exact heq) c x.2 y.2
  choose Lc hLc_le hLc_sd hLc_sep using hcomp
  let toProd : OMA.S_arxiv_2502_05875.Biclosed M →
      ∀ c, OMA.S_arxiv_2502_05875.Biclosed (N c) :=
    fun B c =>
      ⟨(Finsupp.mapDomain Subtype.val) ⁻¹' B.val,
        fun u hu => (mapDomain_mem_positiveRoots_iff M N hMN c u).mp (B.2.1 hu),
        fun u v hu hv a b ha hb hw => by
          have hwM : a • Finsupp.mapDomain Subtype.val u +
              b • Finsupp.mapDomain Subtype.val v ∈ OMA.S_arxiv_2502_05875.positiveRoots M := by
            rw [← mapDomain_linear_comb]
            exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hw
          have hB := B.2.2.1 _ _ hu hv a b ha hb hwM
          rwa [← mapDomain_linear_comb] at hB,
        fun u v hu hv a b ha hb hw => by
          have hwM : a • Finsupp.mapDomain Subtype.val u +
              b • Finsupp.mapDomain Subtype.val v ∈ OMA.S_arxiv_2502_05875.positiveRoots M := by
            rw [← mapDomain_linear_comb]
            exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hw
          have huM : Finsupp.mapDomain Subtype.val u ∈
              OMA.S_arxiv_2502_05875.positiveRoots M \ B.val :=
            ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hu.1, hu.2⟩
          have hvM : Finsupp.mapDomain Subtype.val v ∈
              OMA.S_arxiv_2502_05875.positiveRoots M \ B.val :=
            ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) hv.1, hv.2⟩
          have hB := B.2.2.2 _ _ huM hvM a b ha hb hwM
          exact ⟨hw, by rw [← mapDomain_linear_comb] at hB; exact hB.2⟩⟩
  let fromProd : (∀ c, OMA.S_arxiv_2502_05875.Biclosed (N c)) →
      OMA.S_arxiv_2502_05875.Biclosed M :=
    fun S =>
      ⟨⋃ c, (Finsupp.mapDomain Subtype.val) '' (S c).val,
        by
          rintro v hv
          rcases Set.mem_iUnion.mp hv with ⟨c, u, hu, rfl⟩
          exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) ((S c).2.1 hu),
        closedInRoots_iUnion_image M N hMN (fun c => (S c).val)
          (fun c => (S c).2.1) (fun c => (S c).2.2.1),
        by
          have hdiff : OMA.S_arxiv_2502_05875.positiveRoots M \
              (⋃ c, (Finsupp.mapDomain Subtype.val) '' (S c).val) =
              ⋃ c, (Finsupp.mapDomain Subtype.val) ''
                (OMA.S_arxiv_2502_05875.positiveRoots (N c) \ (S c).val) := by
            ext v
            constructor
            · rintro ⟨hvR, hvnot⟩
              rcases exists_comp_of_mem_positiveRoots M N hMN hvR with ⟨c, u, huR, rfl⟩
              refine Set.mem_iUnion.mpr ⟨c, u, ⟨huR, ?_⟩, rfl⟩
              intro huS
              exact hvnot (Set.mem_iUnion.mpr ⟨c, u, huS, rfl⟩)
            · intro hv
              rcases Set.mem_iUnion.mp hv with ⟨c, u, ⟨huR, huS⟩, rfl⟩
              exact ⟨mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c) huR,
                fun hmem => huS ((mem_iUnion_image_iff M N (fun c' => (S c').val) huR).mp hmem)⟩
          rw [hdiff]
          exact closedInRoots_iUnion_image M N hMN
            (fun c => OMA.S_arxiv_2502_05875.positiveRoots (N c) \ (S c).val)
            (fun _ => Set.sdiff_subset) (fun c => (S c).2.2.2)⟩
  let e : OMA.S_arxiv_2502_05875.Biclosed M ≃
      ∀ c, OMA.S_arxiv_2502_05875.Biclosed (N c) :=
    { toFun := toProd
      invFun := fromProd
      left_inv := fun B => by
        ext v
        constructor
        · intro hv
          rcases Set.mem_iUnion.mp hv with ⟨c, u, hu, rfl⟩
          exact hu
        · intro hv
          rcases exists_comp_of_mem_positiveRoots M N hMN (B.2.1 hv) with ⟨c, u, _, rfl⟩
          exact Set.mem_iUnion.mpr ⟨c, u, hv, rfl⟩
      right_inv := fun S => by
        funext c
        ext u
        constructor
        · intro hu
          have huM : Finsupp.mapDomain Subtype.val u ∈ OMA.S_arxiv_2502_05875.positiveRoots M :=
            (fromProd S).2.1 hu
          have huR : u ∈ OMA.S_arxiv_2502_05875.positiveRoots (N c) :=
            (mapDomain_mem_positiveRoots_iff M N hMN c u).mp huM
          exact (mem_iUnion_image_iff M N (fun c' => (S c').val) huR).mp hu
        · intro hu
          exact Set.mem_iUnion.mpr ⟨c, u, hu, rfl⟩ }
  let _ : ∀ c, CompleteLattice (OMA.S_arxiv_2502_05875.Biclosed (N c)) := Lc
  have hpi := pi_completeLattice_props Lc hLc_sd hLc_sep
  obtain ⟨L, hL_le, hL_sd, hL_sep⟩ :=
    equiv_completeLattice_props e inferInstance hpi.1 hpi.2
  refine ⟨L, ?_, hL_sd, hL_sep⟩
  intro a b
  rw [hL_le]
  change (∀ c, (Lc c).le (e a c) (e b c)) ↔ a.val ⊆ b.val
  simp_rw [hLc_le]
  constructor
  · intro h v hv
    rcases exists_comp_of_mem_positiveRoots M N hMN (a.2.1 hv) with ⟨c, u, _, rfl⟩
    exact h c hv
  · intro h c u hu
    exact h hu

end OMA.R_arxiv_2502_05875_R1
