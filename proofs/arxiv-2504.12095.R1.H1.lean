import OMAReductions.R_arxiv_2504_12095_R1

/-!
Proof of `H1` for the reduction of Conjecture 1.1 of Abreu, Goedgebeur,
Jooken, Romaniello and Van den Eede (arXiv:2504.12095):
no `k`-regular (`k ≥ 3`) bipartite graph on `Fin n` with `n % 4 ≠ 2` is
two-factor Hamiltonian (Funk–Jackson–Labbate–Sheehan 2003).

Credit: @bigdegenenergy
-/

open Classical in
lemma SimpleGraph.IsBipartiteWith.univ_eq_union_of_pos_degree {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    s ∪ t = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hne : (H.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos, hreg v]
    omega
  obtain ⟨w, hw⟩ := hne
  rcases hbip.mem_of_adj hw with ⟨hvs, _⟩ | ⟨hvt, _⟩
  · exact Or.inl hvs
  · exact Or.inr hvt

open Classical in
lemma SimpleGraph.IsBipartiteWith.card_eq_of_regular {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    s.toFinset.card = t.toFinset.card ∧ n = 2 * s.toFinset.card := by
  have huniv := hbip.univ_eq_union_of_pos_degree hd hreg
  have hdisj : Disjoint s.toFinset t.toFinset := by
    rw [Set.disjoint_toFinset]
    exact hbip.disjoint
  have hST_univ : s.toFinset ∪ t.toFinset = Finset.univ := by
    ext v
    simp [← Set.mem_union, huniv]
  have hsum_card : s.toFinset.card + t.toFinset.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hST_univ, Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ v, (H.neighborFinset v).card = d := by
    intro v
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset, hreg v]
  have hleft : ∑ v ∈ s.toFinset, (H.neighborFinset v).card =
      ∑ v ∈ s.toFinset, ∑ w ∈ t.toFinset, if H.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_s : v ∈ s := Set.mem_toFinset.mp hv
    have hfilt : t.toFinset.filter (fun w => H.Adj v w) = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => h.2, fun hw => ⟨?_, hw⟩⟩
      rcases hbip.mem_of_adj hw with ⟨_, hwt⟩ | ⟨hvt, _⟩
      · exact hwt
      · exact absurd hvt (Set.disjoint_left.mp hbip.disjoint hv_s)
    rw [← hfilt, Finset.card_filter]
  have hright : ∑ w ∈ t.toFinset, (H.neighborFinset w).card =
      ∑ w ∈ t.toFinset, ∑ v ∈ s.toFinset, if H.Adj w v then 1 else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_t : w ∈ t := Set.mem_toFinset.mp hw
    have hfilt : s.toFinset.filter (fun v => H.Adj w v) = H.neighborFinset w := by
      ext v
      simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => h.2, fun hv => ⟨?_, hv⟩⟩
      rcases hbip.mem_of_adj hv with ⟨hws, _⟩ | ⟨_, hvs⟩
      · exact absurd hws (Set.disjoint_right.mp hbip.disjoint hw_t)
      · exact hvs
    rw [← hfilt, Finset.card_filter]
  have hswap : (∑ v ∈ s.toFinset, ∑ w ∈ t.toFinset, if H.Adj v w then 1 else 0) =
      ∑ w ∈ t.toFinset, ∑ v ∈ s.toFinset, if H.Adj w v then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp [H.adj_comm]
  have hmul : s.toFinset.card * d = t.toFinset.card * d := by
    calc
      s.toFinset.card * d = ∑ _ ∈ s.toFinset, d := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ v ∈ s.toFinset, (H.neighborFinset v).card := by simp [hdeg]
      _ = ∑ w ∈ t.toFinset, (H.neighborFinset w).card := by rw [hleft, hswap, ← hright]
      _ = ∑ _ ∈ t.toFinset, d := by simp [hdeg]
      _ = t.toFinset.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_eq : s.toFinset.card = t.toFinset.card :=
    Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact ⟨hcard_eq, by omega⟩

open Classical in
lemma hall_subset_side {n d : ℕ} {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d)
    (U : Finset (Fin n)) (hU : U ⊆ s.toFinset) :
    U.card ≤ (U.biUnion fun x => H.neighborFinset x).card ∧
      (U.biUnion fun x => H.neighborFinset x) ⊆ t.toFinset := by
  set N := U.biUnion fun x => H.neighborFinset x
  have hN_sub : N ⊆ t.toFinset := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨v, hvU, hvw⟩ := hw
    rw [SimpleGraph.mem_neighborFinset] at hvw
    rw [Set.mem_toFinset]
    have hvs : v ∈ s := Set.mem_toFinset.mp (hU hvU)
    rcases hbip.mem_of_adj hvw with ⟨_, hwt⟩ | ⟨hvt, _⟩
    · exact hwt
    · exact absurd hvt (Set.disjoint_left.mp hbip.disjoint hvs)
  have hdeg : ∀ v, (H.neighborFinset v).card = d := fun v => by
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset, hreg v]
  have hU_sum : U.card * d = ∑ x ∈ U, ∑ y ∈ N, if H.Adj x y then 1 else 0 := by
    calc
      U.card * d = ∑ _ ∈ U, d := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ U, (H.neighborFinset x).card := by simp [hdeg]
      _ = ∑ x ∈ U, ∑ y ∈ N, if H.Adj x y then 1 else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsub : H.neighborFinset x ⊆ N :=
          Finset.subset_biUnion_of_mem (fun x => H.neighborFinset x) hx
        have hfilt : N.filter (fun y => H.Adj x y) = H.neighborFinset x := by
          ext y
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.2, fun hy => ⟨hsub (by simpa using hy), hy⟩⟩
        rw [← hfilt, Finset.card_filter]
  have hN_le : ∑ x ∈ U, ∑ y ∈ N, (if H.Adj x y then 1 else 0) ≤ N.card * d := by
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ N, ∑ x ∈ U, (if H.Adj x y then 1 else 0)
          ≤ ∑ y ∈ N, (H.neighborFinset y).card := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.card_filter]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rw [SimpleGraph.mem_neighborFinset]
        exact hx.2.symm
      _ = ∑ _ ∈ N, d := by simp [hdeg]
      _ = N.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hle : U.card ≤ N.card := Nat.le_of_mul_le_mul_right (hU_sum ▸ hN_le) (by omega)
  exact ⟨hle, hN_sub⟩

open Classical in
lemma exists_perfectMatching_of_regular_bipartite {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  refine SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hbip ?_
  intro u
  have huniv := hbip.univ_eq_union_of_pos_degree hd hreg
  have hdisj : Disjoint s.toFinset t.toFinset := by
    rw [Set.disjoint_toFinset]
    exact hbip.disjoint
  set U := u.toFinset
  set U₁ := U ∩ s.toFinset
  set U₂ := U ∩ t.toFinset
  have hU_eq : U = U₁ ∪ U₂ := by
    ext x
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_inter, Set.mem_toFinset]
    constructor
    · intro hx
      have hx_st : x ∈ s ∪ t := huniv ▸ Set.mem_univ x
      rcases hx_st with hxs | hxt
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr ⟨hx, hxt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hU_disj : Disjoint U₁ U₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have h1 := hall_subset_side hbip hd hreg U₁ Finset.inter_subset_right
  have h2 := hall_subset_side hbip.symm hd hreg U₂ Finset.inter_subset_right
  have hN_disj : Disjoint (U₁.biUnion fun x => H.neighborFinset x)
      (U₂.biUnion fun x => H.neighborFinset x) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_right.mp hdisj (h1.2 hx1) (h2.2 hx2)
  have hN_eq : (⋃ x ∈ u, H.neighborSet x).toFinset =
      (U₁.biUnion fun x => H.neighborFinset x) ∪ (U₂.biUnion fun x => H.neighborFinset x) := by
    ext y
    simp only [Set.mem_toFinset, Set.mem_iUnion, SimpleGraph.mem_neighborSet,
      Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, U₁, U₂, U,
      Finset.mem_inter]
    constructor
    · rintro ⟨x, hxu, hxy⟩
      have hx_st : x ∈ s ∪ t := huniv ▸ Set.mem_univ x
      rcases hx_st with hxs | hxt
      · exact Or.inl ⟨x, ⟨hxu, hxs⟩, hxy⟩
      · exact Or.inr ⟨x, ⟨hxu, hxt⟩, hxy⟩
    · rintro (⟨x, ⟨hxu, _⟩, hxy⟩ | ⟨x, ⟨hxu, _⟩, hxy⟩)
      · exact ⟨x, hxu, hxy⟩
      · exact ⟨x, hxu, hxy⟩
  calc
    u.ncard = U.card := by rw [← Set.ncard_coe_finset]; simp [U]
    _ = U₁.card + U₂.card := by rw [hU_eq, Finset.card_union_of_disjoint hU_disj]
    _ ≤ (U₁.biUnion fun x => H.neighborFinset x).card +
          (U₂.biUnion fun x => H.neighborFinset x).card :=
      Nat.add_le_add h1.1 h2.1
    _ = ((U₁.biUnion fun x => H.neighborFinset x) ∪
          (U₂.biUnion fun x => H.neighborFinset x)).card :=
      (Finset.card_union_of_disjoint hN_disj).symm
    _ = (⋃ x ∈ u, H.neighborSet x).toFinset.card := by rw [hN_eq]
    _ = (⋃ x ∈ u, H.neighborSet x).ncard := by rw [← Set.ncard_coe_finset]; simp

open Classical in
lemma delete_matching_regular {n d : ℕ}
    {H : SimpleGraph (Fin n)} (M : H.Subgraph) (hM : M.IsPerfectMatching)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    let H' : SimpleGraph (Fin n) :=
      { Adj := fun u v => H.Adj u v ∧ ¬ M.Adj u v
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
    H' ≤ H ∧ (∀ v, (H'.neighborSet v).ncard = d - 1) ∧ (∀ u v, ¬ (M.Adj u v ∧ H'.Adj u v)) := by
  intro H'
  refine ⟨fun _ _ h => h.1, ?_, fun _ _ ⟨hm, hh⟩ => hh.2 hm⟩
  intro v
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨w, hvw, hw_uniq⟩ := hM v
  have hw_mem : w ∈ H.neighborSet v := M.adj_sub hvw
  have hset : H'.neighborSet v = H.neighborSet v \ {w} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, H']
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1, fun hzw => hz2 (hzw ▸ hvw)⟩
    · rintro ⟨hz1, hzw⟩
      exact ⟨hz1, fun hm => hzw (hw_uniq z hm)⟩
  rw [hset, Set.ncard_sdiff_singleton_of_mem hw_mem, hreg v]

open Classical in
noncomputable def matchingEquiv {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w) :
    {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} where
  toFun x :=
    let w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    have hwt : w ∈ t := by
      rcases hbip.mem_of_adj (hPG hw) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
    ⟨w, hwt⟩
  invFun y :=
    let v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    have hvs : v ∈ s := by
      rcases hbip.mem_of_adj (hPG hv) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Set.disjoint_right.mp hbip.disjoint y.2)
      · exact h
    ⟨v, hvs⟩
  left_inv x := by
    apply Subtype.ext
    set w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    exact ((Classical.choose_spec (hP w)).2 x.1 hw.symm).symm
  right_inv y := by
    apply Subtype.ext
    set v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    exact ((Classical.choose_spec (hP v)).2 y.1 hv.symm).symm

lemma matchingEquiv_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) :
    P.Adj x.1 (matchingEquiv hbip hPG hP x).1 :=
  (Classical.choose_spec (hP x.1)).1

lemma matchingEquiv_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) (y : {y : Fin n // y ∈ t}) :
    matchingEquiv hbip hPG hP x = y ↔ P.Adj x.1 y.1 := by
  constructor
  · rintro rfl
    exact matchingEquiv_adj hbip hPG hP x
  · intro hxy
    apply Subtype.ext
    have hadj := matchingEquiv_adj hbip hPG hP x
    exact (hP x.1).unique hadj hxy

lemma sup_matchings_isRegularOfDegree_two {n : ℕ}
    {P₁ P₂ : SimpleGraph (Fin n)}
    [∀ v, Fintype ((P₁ ⊔ P₂).neighborSet v)]
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v)) :
    (P₁ ⊔ P₂).IsRegularOfDegree 2 := by
  intro v
  obtain ⟨w₁, hw₁, hw₁u⟩ := hP₁ v
  obtain ⟨w₂, hw₂, hw₂u⟩ := hP₂ v
  have hne : w₁ ≠ w₂ := fun h => hdisj v w₁ ⟨hw₁, h ▸ hw₂⟩
  have hset : (P₁ ⊔ P₂).neighborFinset v = {w₁, w₂} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (hw₁u z hz)
      · exact Or.inr (hw₂u z hz)
    · rintro (rfl | rfl)
      · exact Or.inl hw₁
      · exact Or.inr hw₂
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne]

open Classical in
lemma perm_sign_neg_one_of_connected {n : ℕ}
    {G P₁ P₂ : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t)
    (hP₁G : P₁ ≤ G) (hP₂G : P₂ ≤ G)
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v))
    (hconn : (P₁ ⊔ P₂).Connected)
    (heven : Even (Fintype.card {x : Fin n // x ∈ s})) :
    let f₁ := matchingEquiv hbip hP₁G hP₁
    let f₂ := matchingEquiv hbip hP₂G hP₂
    let τ : Equiv.Perm {x : Fin n // x ∈ s} := f₁.trans f₂.symm
    Equiv.Perm.sign τ = -1 := by
  intro f₁ f₂ τ
  have hno_fix : ∀ x : {x : Fin n // x ∈ s}, τ x ≠ x := by
    intro x hfix
    have hfx : f₁ x = f₂ x := by
      have := congrArg f₂ hfix
      simpa [τ] using this
    have hadj₁ : P₁.Adj x.1 (f₁ x).1 := matchingEquiv_adj hbip hP₁G hP₁ x
    have hadj₂ : P₂.Adj x.1 (f₂ x).1 := matchingEquiv_adj hbip hP₂G hP₂ x
    exact hdisj x.1 (f₁ x).1 ⟨hadj₁, hfx ▸ hadj₂⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_ne : Nonempty {x : Fin n // x ∈ s} := by
    obtain ⟨w, hw, _⟩ := hP₁ v₀
    rcases hbip.mem_of_adj (hP₁G hw) with ⟨hvs, _⟩ | ⟨_, hws⟩
    · exact ⟨⟨v₀, hvs⟩⟩
    · exact ⟨⟨w, hws⟩⟩
  obtain ⟨x₀⟩ := hs_ne
  set A : Set {x : Fin n // x ∈ s} := {x | τ.SameCycle x₀ x}
  set B : Set {y : Fin n // y ∈ t} := f₁ '' A
  set C : Set (Fin n) := (Subtype.val '' A) ∪ (Subtype.val '' B)
  have hx₀_C : x₀.1 ∈ C := Or.inl ⟨x₀, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  have hclosed : ∀ u v : Fin n, u ∈ C → (P₁ ⊔ P₂).Adj u v → v ∈ C := by
    intro u v hu hadj
    rcases hu with ⟨x, hxA, rfl⟩ | ⟨y, ⟨x, hxA, rfl⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₁ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₁G hP₁ x ⟨v, hvt⟩).mpr h1
        exact Or.inr ⟨⟨v, hvt⟩, ⟨x, hxA, hfx⟩, rfl⟩
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₂ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₂G hP₂ x ⟨v, hvt⟩).mpr h2
        have hinv_eq : f₁ (τ⁻¹ x) = ⟨v, hvt⟩ := by
          have : τ⁻¹ x = f₁.symm (f₂ x) := rfl
          rw [this, Equiv.apply_symm_apply, hfx]
        have hx'_A : τ⁻¹ x ∈ A := by
          have hsc : τ.SameCycle x (τ⁻¹ x) := ⟨-1, by simp⟩
          exact hxA.trans hsc
        exact Or.inr ⟨⟨v, hvt⟩, ⟨τ⁻¹ x, hx'_A, hinv_eq⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₁ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₁G hP₁ ⟨v, hvs⟩ (f₁ x)).mpr h1.symm
        have hvx : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = x := f₁.injective hfx
        exact Or.inl ⟨⟨v, hvs⟩, hvx ▸ hxA, rfl⟩
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₂ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₂G hP₂ ⟨v, hvs⟩ (f₁ x)).mpr h2.symm
        have hv_eq : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = τ x := by
          have := congrArg f₂.symm hfx
          simpa [τ] using this
        have hτx_A : τ x ∈ A := by
          have hsc : τ.SameCycle x (τ x) := ⟨1, by simp⟩
          exact hxA.trans hsc
        exact Or.inl ⟨⟨v, hvs⟩, hv_eq ▸ hτx_A, rfl⟩
  have hall_C : ∀ u : Fin n, u ∈ C := by
    intro u
    obtain ⟨w⟩ := hconn x₀.1 u
    have hwalk : ∀ {a b : Fin n} (p : (P₁ ⊔ P₂).Walk a b), a ∈ C → b ∈ C := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)
    exact hwalk w hx₀_C
  have hsame : ∀ y : {x : Fin n // x ∈ s}, τ.SameCycle x₀ y := by
    intro y
    rcases hall_C y.1 with ⟨x, hxA, hxy⟩ | ⟨z, _, hzy⟩
    · have : y = x := Subtype.ext hxy.symm
      exact this ▸ hxA
    · exact absurd (hzy ▸ z.2) (Set.disjoint_left.mp hbip.disjoint y.2)
  have hcyc : τ.IsCycle := by
    rw [Equiv.Perm.isCycle_iff_sameCycle (hno_fix x₀)]
    intro y
    exact ⟨fun _ => hno_fix y, fun _ => hsame y⟩
  have hsupp : τ.support = Finset.univ := by
    ext y
    simp [Equiv.Perm.mem_support, hno_fix y]
  rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, Finset.card_univ]
  obtain ⟨r, hr⟩ := heven
  rw [hr, ← two_mul, pow_mul]
  simp

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1.H1 := by
  classical
  intro n k G hmod hk3 hbip_ex hreg hTFH
  obtain ⟨s, t, hbip⟩ := hbip_ex.exists_isBipartiteWith
  have hk1 : 1 ≤ k := by omega
  have hcard_st := hbip.card_eq_of_regular hk1 hreg
  have heven_s : Even (Fintype.card {x : Fin n // x ∈ s}) := by
    have hcard_eq : Fintype.card {x : Fin n // x ∈ s} = s.toFinset.card := by
      simp
    rw [hcard_eq]
    have h2 : n = 2 * s.toFinset.card := hcard_st.2
    have hne_mod : s.toFinset.card % 2 = 0 := by omega
    exact Nat.even_iff.mpr hne_mod
  obtain ⟨M₁, hM₁⟩ := exists_perfectMatching_of_regular_bipartite hbip hk1 hreg
  have hdel₁ := delete_matching_regular M₁ hM₁ hreg
  set G₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ M₁.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hG₁G : G₁ ≤ G := hdel₁.1
  have hG₁reg : ∀ v, (G₁.neighborSet v).ncard = k - 1 := hdel₁.2.1
  have hdisj₁ : ∀ u v, ¬ (M₁.Adj u v ∧ G₁.Adj u v) := hdel₁.2.2
  have hG₁bip : G₁.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (hG₁G hadj)⟩
  obtain ⟨M₂, hM₂⟩ := exists_perfectMatching_of_regular_bipartite hG₁bip (by omega) hG₁reg
  have hdel₂ := delete_matching_regular M₂ hM₂ hG₁reg
  set G₂ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G₁.Adj u v ∧ ¬ M₂.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G₁.loopless.irrefl _ h.1⟩ }
  have hG₂G₁ : G₂ ≤ G₁ := hdel₂.1
  have hG₂reg : ∀ v, (G₂.neighborSet v).ncard = k - 2 := hdel₂.2.1
  have hdisj₂ : ∀ u v, ¬ (M₂.Adj u v ∧ G₂.Adj u v) := hdel₂.2.2
  have hG₂bip : G₂.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hG₁bip.mem_of_adj (hG₂G₁ hadj)⟩
  obtain ⟨M₃, hM₃⟩ := exists_perfectMatching_of_regular_bipartite hG₂bip (by omega) hG₂reg
  let P₁ := M₁.spanningCoe
  let P₂ := M₂.spanningCoe
  let P₃ := M₃.spanningCoe
  have hP₁G : P₁ ≤ G := fun _ _ h => M₁.adj_sub h
  have hP₂G : P₂ ≤ G := fun _ _ h => hG₁G (M₂.adj_sub h)
  have hP₃G : P₃ ≤ G := fun _ _ h => hG₁G (hG₂G₁ (M₃.adj_sub h))
  have hP₁ : ∀ v, ∃! w, P₁.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₁
  have hP₂ : ∀ v, ∃! w, P₂.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₂
  have hP₃ : ∀ v, ∃! w, P₃.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₃
  have hd₁₂ : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v) :=
    fun u v ⟨h1, h2⟩ => hdisj₁ u v ⟨h1, M₂.adj_sub h2⟩
  have hd₂₃ : ∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h2, h3⟩ => hdisj₂ u v ⟨h2, M₃.adj_sub h3⟩
  have hd₁₃ : ∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h1, h3⟩ => hdisj₁ u v ⟨h1, hG₂G₁ (M₃.adj_sub h3)⟩
  have hconn₁₂ : (P₁ ⊔ P₂).Connected :=
    hTFH.2 (P₁ ⊔ P₂) (sup_le hP₁G hP₂G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₂ hd₁₂)
  have hconn₂₃ : (P₂ ⊔ P₃).Connected :=
    hTFH.2 (P₂ ⊔ P₃) (sup_le hP₂G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₂ hP₃ hd₂₃)
  have hconn₁₃ : (P₁ ⊔ P₃).Connected :=
    hTFH.2 (P₁ ⊔ P₃) (sup_le hP₁G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₃ hd₁₃)
  have hs₁₂ := perm_sign_neg_one_of_connected hbip hP₁G hP₂G hP₁ hP₂ hd₁₂ hconn₁₂ heven_s
  have hs₂₃ := perm_sign_neg_one_of_connected hbip hP₂G hP₃G hP₂ hP₃ hd₂₃ hconn₂₃ heven_s
  have hs₁₃ := perm_sign_neg_one_of_connected hbip hP₁G hP₃G hP₁ hP₃ hd₁₃ hconn₁₃ heven_s
  dsimp only at hs₁₂ hs₂₃ hs₁₃
  set f₁ := matchingEquiv hbip hP₁G hP₁
  set f₂ := matchingEquiv hbip hP₂G hP₂
  set f₃ := matchingEquiv hbip hP₃G hP₃
  have hmul_perm : (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
      (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) =
      (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) := by
    ext x
    simp [Equiv.Perm.mul_apply]
  have hcontr : (-1 : ℤˣ) = 1 := by
    calc
      (-1 : ℤˣ) = Equiv.Perm.sign (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        hs₁₃.symm
      _ = Equiv.Perm.sign ((f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s})) := by rw [hmul_perm]
      _ = Equiv.Perm.sign (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            Equiv.Perm.sign (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        Equiv.Perm.sign_mul _ _
      _ = (-1) * (-1) := by rw [hs₂₃, hs₁₂]
      _ = 1 := by norm_num
  exact absurd hcontr (by decide)
