import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

-- Step H2 of reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1
-- Proves Cayley's formula numSpanningTrees (top : SimpleGraph (Fin k)) = k ^ (k - 2)
-- for all k >= 3 via Kirchhoff's Matrix-Tree theorem and triangularization of the
-- reduced Laplacian of the complete graph.

section Proof

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees
open Matrix SimpleGraph

private lemma det_sq_eq_of_equiv {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : Matrix M N ℚ) (g₁ g₂ : M ≃ N) :
    ((A.submatrix id g₁).det) ^ 2 = ((A.submatrix id g₂).det) ^ 2 := by
  have h1 : |(A.submatrix id g₁).det| = |(A.submatrix id g₂).det| := by
    let σ : Equiv.Perm M := g₁.trans g₂.symm
    have hg : (g₁ : M → N) = g₂ ∘ σ := by
      funext i
      simp [σ]
    rw [hg]
    change |((A.submatrix id g₂).submatrix id σ).det| = |(A.submatrix id g₂).det|
    rw [Matrix.det_permute', abs_mul, abs_unit_intCast, one_mul]
  rw [← sq_abs ((A.submatrix id g₁).det), ← sq_abs ((A.submatrix id g₂).det), h1]

private noncomputable def equivInsertZero {α : Type} [DecidableEq α] {d : ℕ}
    (x₀ : α) (e : Fin d ≃ {x : α // x ≠ x₀}) : Fin (d + 1) ≃ α where
  toFun := Fin.cases x₀ (fun j => (e j).val)
  invFun x := if hx : x = x₀ then 0 else (e.symm ⟨x, hx⟩).succ
  left_inv i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hne : (e j).val ≠ x₀ := (e j).property
      simp [hne]
  right_inv x := by
    by_cases hx : x = x₀
    · subst hx; simp
    · simp [hx]

private noncomputable def edgeInc {W : Type} [DecidableEq W]
    (ord : W → ℕ) (e : Sym2 W) (u : W) : ℚ :=
  if hu : u ∈ e then
    if ord u < ord (Sym2.Mem.other hu) then 1
    else if ord (Sym2.Mem.other hu) < ord u then -1
    else 0
  else 0

private lemma edgeInc_eq_zero_of_notMem {W : Type} [DecidableEq W]
    (ord : W → ℕ) {e : Sym2 W} {u : W} (hu : u ∉ e) :
    edgeInc ord e u = 0 := by
  simp [edgeInc, hu]

private lemma edgeInc_mk {W : Type} [DecidableEq W]
    (ord : W → ℕ) (hord : Function.Injective ord) {a b : W} (hab : a ≠ b) (u : W) :
    edgeInc ord s(a, b) u =
      (if ord a < ord b then (1 : ℚ) else -1) *
        ((if u = a then 1 else 0) - (if u = b then 1 else 0)) := by
  have hord_ne : ord a ≠ ord b := hord.ne hab
  by_cases hua : u = a
  · subst hua
    have hmem : u ∈ s(u, b) := Sym2.mem_mk_left u b
    have hother : Sym2.Mem.other hmem = b := by
      have hsp := Sym2.other_spec hmem
      rcases Sym2.eq_iff.mp hsp with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact False.elim (hab h1)
    simp only [edgeInc, dif_pos hmem, hother, if_true, if_neg hab, sub_zero, mul_one]
    by_cases hlt : ord u < ord b
    · simp [hlt]
    · have hgt : ord b < ord u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hord_ne.symm
      simp [hlt, hgt]
  · by_cases hub : u = b
    · subst hub
      have hmem : u ∈ s(a, u) := Sym2.mem_mk_right a u
      have hother : Sym2.Mem.other hmem = a := by
        have hsp := Sym2.other_spec hmem
        rcases Sym2.eq_iff.mp hsp with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact False.elim (hua h1)
        · exact h2
      simp only [edgeInc, dif_pos hmem, hother, if_neg hua, if_true, zero_sub, mul_neg, mul_one]
      by_cases hlt : ord a < ord u
      · have hnot : ¬ord u < ord a := Nat.not_lt.mpr hlt.le
        simp [hlt, hnot]
      · have hgt : ord u < ord a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hord_ne.symm
        simp [hlt, hgt]
    · have hnotmem : u ∉ s(a, b) := by
        rw [Sym2.mem_iff]
        rintro (rfl | rfl)
        · exact hua rfl
        · exact hub rfl
      simp [edgeInc, hnotmem, hua, hub]

private lemma edgeInc_mul_self_or_other {W : Type} [DecidableEq W]
    (ord : W → ℕ) (hord : Function.Injective ord) {a b : W} (hab : a ≠ b) (u w : W) :
    edgeInc ord s(a, b) u * edgeInc ord s(a, b) w =
      (if u = w then (if u ∈ s(a, b) then (1 : ℚ) else 0)
       else -(if s(u, w) = s(a, b) then (1 : ℚ) else 0)) := by
  rw [edgeInc_mk ord hord hab u, edgeInc_mk ord hord hab w]
  have hsgn_sq : (if ord a < ord b then (1 : ℚ) else -1) *
      (if ord a < ord b then (1 : ℚ) else -1) = 1 := by
    split_ifs <;> norm_num
  have hprod : ((if ord a < ord b then (1 : ℚ) else -1) *
        ((if u = a then 1 else 0) - (if u = b then 1 else 0))) *
      ((if ord a < ord b then (1 : ℚ) else -1) *
        ((if w = a then 1 else 0) - (if w = b then 1 else 0))) =
      ((if u = a then 1 else 0) - (if u = b then 1 else 0)) *
        ((if w = a then 1 else 0) - (if w = b then 1 else 0)) := by
    calc _ = ((if ord a < ord b then (1 : ℚ) else -1) *
              (if ord a < ord b then (1 : ℚ) else -1)) *
             (((if u = a then 1 else 0) - (if u = b then 1 else 0)) *
              ((if w = a then 1 else 0) - (if w = b then 1 else 0))) := by ring
      _ = _ := by rw [hsgn_sq, one_mul]
  rw [hprod]
  by_cases huw : u = w
  · subst huw
    rw [if_pos rfl]
    by_cases hua : u = a
    · subst hua
      simp [Sym2.mem_iff, hab]
    · by_cases hub : u = b
      · subst hub
        simp [Sym2.mem_iff, hua]
      · simp [Sym2.mem_iff, hua, hub]
  · rw [if_neg huw]
    by_cases hua : u = a <;> by_cases hub : u = b <;>
      by_cases hwa : w = a <;> by_cases hwb : w = b <;>
      simp_all

private lemma lapMatrix_eq_sum_edgeInc {W : Type} [Fintype W] [DecidableEq W]
    (ord : W → ℕ) (hord : Function.Injective ord)
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    (G.lapMatrix ℚ) u w =
      ∑ e ∈ G.edgeFinset, edgeInc ord e u * edgeInc ord e w := by
  have hterm : ∀ e ∈ G.edgeFinset,
      edgeInc ord e u * edgeInc ord e w =
        (if u = w then (if u ∈ e then (1 : ℚ) else 0)
         else -(if s(u, w) = e then (1 : ℚ) else 0)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using he
      exact edgeInc_mul_self_or_other ord hord (G.ne_of_adj hadj) u w
  rw [Finset.sum_congr rfl hterm]
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases huw : u = w
  · subst huw
    have hnot : ¬G.Adj u u := G.loopless.irrefl u
    simp only [if_true, if_neg hnot, sub_zero, Finset.sum_boole]
    rw [← G.incidenceFinset_eq_filter u, G.card_incidenceFinset_eq_degree u]
  · simp only [if_neg huw, zero_sub, Finset.sum_neg_distrib, neg_inj]
    by_cases hadj : G.Adj u w
    · have hmem : s(u, w) ∈ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
      rw [if_pos hadj]
      have hsum : (∑ x ∈ G.edgeFinset, if s(u, w) = x then (1 : ℚ) else 0) = 1 := by
        rw [Finset.sum_ite_eq G.edgeFinset s(u, w) (fun _ => (1 : ℚ)), if_pos hmem]
      exact hsum.symm
    · have hmem : s(u, w) ∉ G.edgeFinset := by simpa [SimpleGraph.mem_edgeFinset] using hadj
      rw [if_neg hadj]
      have hsum : (∑ x ∈ G.edgeFinset, if s(u, w) = x then (1 : ℚ) else 0) = 0 := by
        rw [Finset.sum_ite_eq G.edgeFinset s(u, w) (fun _ => (1 : ℚ)), if_neg hmem]
      exact hsum.symm

private noncomputable def minorSq {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) (S : Finset N) : ℚ :=
  if h : S.card = Fintype.card M then
    let g₀ : M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, h])
    ((B.submatrix id (fun i : M => (g₀ i).val)).det) ^ 2
  else 0

private lemma minorSq_eq_of_equiv {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) (S : Finset N) (g : M ≃ S) :
    minorSq B S = ((B.submatrix id (fun i : M => (g i).val)).det) ^ 2 := by
  have hcard : S.card = Fintype.card M := by
    have hc := Fintype.card_congr g
    rwa [Fintype.card_coe, eq_comm] at hc
  dsimp only [minorSq]
  rw [dif_pos hcard]
  let g₀ : M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard])
  let B_S : Matrix M S ℚ := fun i e => B i e.val
  change ((B_S.submatrix id g₀).det) ^ 2 = ((B_S.submatrix id g).det) ^ 2
  exact det_sq_eq_of_equiv B_S g₀ g

private lemma det_mul_transpose_eq_sum_powersetCard {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) :
    (B * B.transpose).det =
      ∑ S ∈ (Finset.univ : Finset N).powersetCard (Fintype.card M), minorSq B S := by
  classical
  rw [Matrix.det_apply']
  have hexp (σ : Equiv.Perm M) :
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, (∏ i : M, B i (f i)) *
          (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) := by
    have hprod : (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, ∏ i : M, (B (σ i) (f i) * B i (f i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hps := Finset.prod_univ_sum (fun _ : M => (Finset.univ : Finset N))
        (fun i j => B (σ i) j * B i j)
      simpa using hps
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hsum_step : (∑ σ : Equiv.Perm M, ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, (B * B.transpose) (σ i) i) =
      ∑ σ : Equiv.Perm M, ∑ f : M → N, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) :=
    Finset.sum_congr rfl fun σ _ => hexp σ
  rw [hsum_step, Finset.sum_comm]
  have hinner (f : M → N) :
      (∑ x : Equiv.Perm M, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign x : ℤ) : ℚ) * ∏ i : M, B (x i) (f i))) =
      (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    rw [← Finset.mul_sum, Matrix.det_apply']
    rfl
  simp_rw [hinner]
  let Inj : Finset (M → N) := Finset.univ.filter Function.Injective
  have hfilter : (∑ f : M → N, (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ f ∈ Inj, (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    refine (Finset.sum_subset (Finset.subset_univ Inj) ?_).symm
    intro f _ hf
    have hnot : ¬Function.Injective f := fun hi => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩)
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hnot
    have hdet0 : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hfeq])
    rw [hdet0, mul_zero]
  rw [hfilter]
  let P := (Finset.univ : Finset N).powersetCard (Fintype.card M)
  have hmaps : ∀ f ∈ Inj, Finset.univ.image f ∈ P := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = Fintype.card M := (Finset.mem_powersetCard.mp hS).2
  let g₀ : M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  let B₀ : Matrix M M ℚ := B.submatrix id (fun i : M => (g₀ i).val)
  have hminor : minorSq B S = B₀.det ^ 2 := minorSq_eq_of_equiv B S g₀
  rw [hminor]
  let φ : Equiv.Perm M → (M → N) := fun τ i => (g₀ (τ i)).val
  have hbij : (∑ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
      (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm M)),
        (∏ i : M, B i (φ τ i)) * (B.submatrix id (φ τ)).det := by
    refine (Finset.sum_bij (fun τ _ => φ τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      have hinj_φ : Function.Injective (φ τ) :=
        Subtype.val_injective.comp (g₀.injective.comp τ.injective)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj_φ⟩, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩
        exact (g₀ (τ i)).property
      · intro hy
        exact ⟨τ.symm (g₀.symm ⟨y, hy⟩), by simp⟩
    · intro τ₁ _ τ₂ _ hφ
      ext i
      have h1 : (g₀ (τ₁ i)).val = (g₀ (τ₂ i)).val := congrFun hφ i
      exact g₀.injective (Subtype.ext h1)
    · intro f hf
      obtain ⟨hf_inj_mem, hf_img⟩ := Finset.mem_filter.mp hf
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp hf_inj_mem).2
      let fS : M → S := fun i => ⟨f i, by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hfS_inj : Function.Injective fS := fun i₁ i₂ h => hf_inj (congrArg Subtype.val h)
      have hfS_bij : Function.Bijective fS :=
        (Fintype.bijective_iff_injective_and_card fS).mpr
          ⟨hfS_inj, by rw [Fintype.card_coe, hScard]⟩
      let ef : M ≃ S := Equiv.ofBijective fS hfS_bij
      let τ : Equiv.Perm M := ef.trans g₀.symm
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      funext i
      change (g₀ (g₀.symm (ef i))).val = f i
      rw [Equiv.apply_symm_apply]
      rfl
    · intro τ _
      rfl
  rw [hbij]
  have hperm (τ : Equiv.Perm M) :
      (B.submatrix id (φ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det := by
    have hsub : B.submatrix id (φ τ) = B₀.submatrix id τ := by
      ext i j
      rfl
    rw [hsub, Matrix.det_permute']
  simp_rw [hperm]
  have hpull : (∑ τ : Equiv.Perm M,
      (∏ i : M, B i (φ τ i)) * (((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det)) =
      (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) * B₀.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hp : (∏ i : M, B i (φ τ i)) = ∏ i : M, B₀ᵀ (τ i) i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [B₀, φ, Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [hp]
    ring
  rw [hpull]
  have hdetT : (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) =
      B₀.det := by
    rw [← Matrix.det_transpose B₀, Matrix.det_apply']
  rw [hdetT, sq]

private lemma tree_inc_det_sq :
    ∀ (d : ℕ) {W : Type} [Fintype W] [DecidableEq W]
      (ord : W → ℕ) (_ : Function.Injective ord)
      (T : SimpleGraph W) [DecidableRel T.Adj]
      (_ : T.IsTree) (root : W)
      (_ : Fintype.card {u : W // u ≠ root} = d)
      (g : {u : W // u ≠ root} ≃ {e : Sym2 W // e ∈ T.edgeFinset}),
      ((Matrix.of fun (x y : {u : W // u ≠ root}) =>
          edgeInc ord (g y).val x.val).det) ^ 2 = 1
  | 0, W, _, _, ord, _, T, _, _, root, hd, g => by
      have : IsEmpty {u : W // u ≠ root} := Fintype.card_eq_zero_iff.mp hd
      simp [Matrix.det_isEmpty]
  | d + 1, W, _, _, ord, hord, T, _, hT, root, hd, g => by
      classical
      have hne_sub : Nonempty {u : W // u ≠ root} :=
        Fintype.card_pos_iff.mp (by omega)
      obtain ⟨⟨u_some, hu_some⟩⟩ := hne_sub
      have : Nontrivial W := ⟨⟨u_some, root, hu_some⟩⟩
      obtain ⟨u₁, u₂, hne12, hdeg1, hdeg2⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ leaf : W, leaf ≠ root ∧ T.degree leaf = 1 := by
        by_cases h1 : u₁ = root
        · exact ⟨u₂, fun h2 => hne12 (h1.trans h2.symm), hdeg2⟩
        · exact ⟨u₁, h1, hdeg1⟩
      obtain ⟨leaf, hleaf_ne, hleaf_deg⟩ := hex_leaf
      obtain ⟨nbr, hadj_leaf, huniq_nbr⟩ :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hleaf_deg
      have hleaf_ne_nbr : leaf ≠ nbr := T.ne_of_adj hadj_leaf
      let e_leaf : Sym2 W := s(leaf, nbr)
      have he_leaf : e_leaf ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj_leaf
      have hleaf_mem_iff : ∀ e : {e : Sym2 W // e ∈ T.edgeFinset},
          leaf ∈ e.val ↔ e = ⟨e_leaf, he_leaf⟩ := by
        intro ⟨e, he⟩
        constructor
        · intro hmem
          apply Subtype.ext
          dsimp only [e_leaf]
          induction e using Sym2.ind with
          | _ a b =>
            have hadj : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hmem with rfl | rfl
            · rw [huniq_nbr b hadj]
            · rw [huniq_nbr a hadj.symm, Sym2.eq_swap]
        · intro h
          rw [congrArg Subtype.val h]
          exact Sym2.mem_mk_left leaf nbr
      let V_nr := {u : W // u ≠ root}
      let E_T := {e : Sym2 W // e ∈ T.edgeFinset}
      let x₀ : V_nr := ⟨leaf, hleaf_ne⟩
      let e₀ : E_T := ⟨e_leaf, he_leaf⟩
      let W' := {w : W // w ∈ ({leaf}ᶜ : Set W)}
      let T' : SimpleGraph W' := T.induce ({leaf}ᶜ : Set W)
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf_deg,
         hT.isAcyclic.induce ({leaf}ᶜ : Set W)⟩
      let root' : W' := ⟨root, fun h => hleaf_ne (Set.mem_singleton_iff.mp h).symm⟩
      let V'_nr := {u' : W' // u' ≠ root'}
      let E_T' := {e' : Sym2 W' // e' ∈ T'.edgeFinset}
      let eq_V : V'_nr ≃ {x : V_nr // x ≠ x₀} :=
        { toFun := fun u' =>
            ⟨⟨u'.val.val, fun h => u'.property (Subtype.ext h)⟩,
             fun h => u'.val.property (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))⟩
          invFun := fun x =>
            ⟨⟨x.val.val, fun h => x.property (Subtype.ext (Set.mem_singleton_iff.mp h))⟩,
             fun h => x.val.property (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard_rem_V : Fintype.card {x : V_nr // x ≠ x₀} = d := by
        have hc := Fintype.card_subtype_compl (fun x : V_nr => x = x₀)
        have h1 : Fintype.card {x : V_nr // x = x₀} = 1 := Fintype.card_unique
        change Fintype.card {x : V_nr // ¬x = x₀} = d
        rw [hc, hd, h1]
        omega
      have hcard_V'_nr : Fintype.card V'_nr = d := by
        rw [Fintype.card_congr eq_V, hcard_rem_V]
      have hcard_ET : Fintype.card E_T = d + 1 := by
        rw [← Fintype.card_congr g, hd]
      have hcard_rem_E : Fintype.card {e : E_T // e ≠ e₀} = d := by
        have hc := Fintype.card_subtype_compl (fun e : E_T => e = e₀)
        have h1 : Fintype.card {e : E_T // e = e₀} = 1 := Fintype.card_unique
        change Fintype.card {e : E_T // ¬e = e₀} = d
        rw [hc, hcard_ET, h1]
        omega
      have hcard_W' : Fintype.card W' = d + 1 := by
        have hc := Fintype.card_subtype_compl (fun u' : W' => u' = root')
        have h1 : Fintype.card {u' : W' // u' = root'} = 1 := Fintype.card_unique
        have hpos : 1 ≤ Fintype.card W' := Fintype.card_pos_iff.mpr ⟨root'⟩
        have hc' : Fintype.card {u' : W' // ¬u' = root'} = d := hcard_V'_nr
        rw [hc, h1] at hc'
        omega
      have hcard_ET' : Fintype.card E_T' = d := by
        have hce := hT'_tree.card_edgeFinset
        rw [hcard_W'] at hce
        have hcoe : Fintype.card E_T' = T'.edgeFinset.card := Fintype.card_coe _
        omega
      let mapE : E_T' → {e : E_T // e ≠ e₀} := fun e' =>
        ⟨⟨Sym2.map Subtype.val e'.val, by
            rcases e' with ⟨e'_val, he'_mem⟩
            induction e'_val using Sym2.ind with
            | _ a' b' =>
              have hadj' : T'.Adj a' b' := SimpleGraph.mem_edgeFinset.mp he'_mem
              exact SimpleGraph.mem_edgeFinset.mpr hadj'⟩,
         by
            intro heq
            have hval : Sym2.map Subtype.val e'.val = e_leaf :=
              congrArg (fun z : E_T => z.val) heq
            have hmem : leaf ∈ Sym2.map Subtype.val e'.val := by
              rw [hval]; exact Sym2.mem_mk_left leaf nbr
            rcases e' with ⟨e'_val, _⟩
            induction e'_val using Sym2.ind with
            | _ a' b' =>
              rcases Sym2.mem_iff.mp hmem with h1 | h2
              · exact a'.property (Set.mem_singleton_iff.mpr h1.symm)
              · exact b'.property (Set.mem_singleton_iff.mpr h2.symm)⟩
      have hmapE_inj : Function.Injective mapE := by
        intro e₁ e₂ h
        have hv : Sym2.map Subtype.val e₁.val = Sym2.map Subtype.val e₂.val :=
          congrArg (fun z : {e : E_T // e ≠ e₀} => z.val.val) h
        exact Subtype.ext (Sym2.map.injective Subtype.val_injective hv)
      have hmapE_bij : Function.Bijective mapE :=
        (Fintype.bijective_iff_injective_and_card mapE).mpr
          ⟨hmapE_inj, by rw [hcard_ET', hcard_rem_E]⟩
      let eq_E : E_T' ≃ {e : E_T // e ≠ e₀} := Equiv.ofBijective mapE hmapE_bij
      let e_fin_V : Fin d ≃ V'_nr := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_V'_nr])).symm
      let g' : V'_nr ≃ E_T' :=
        Fintype.equivOfCardEq (by rw [hcard_V'_nr, hcard_ET'])
      let e_row : Fin (d + 1) ≃ V_nr := equivInsertZero x₀ (e_fin_V.trans eq_V)
      let e_col_E : Fin (d + 1) ≃ E_T := equivInsertZero e₀ ((e_fin_V.trans g').trans eq_E)
      let A_raw : Matrix V_nr E_T ℚ := fun x e => edgeInc ord e.val x.val
      have hdet_reroute :
          ((Matrix.of fun x y : V_nr => edgeInc ord (g y).val x.val).det) ^ 2 =
          ((A_raw.submatrix e_row e_col_E).det) ^ 2 := by
        change ((A_raw.submatrix id g).det) ^ 2 = ((A_raw.submatrix e_row e_col_E).det) ^ 2
        have h1 : ((A_raw.submatrix e_row e_col_E).det) ^ 2 =
            ((A_raw.submatrix id (e_row.symm.trans e_col_E)).det) ^ 2 := by
          have heq : A_raw.submatrix e_row e_col_E =
              (A_raw.submatrix id (e_row.symm.trans e_col_E)).submatrix e_row e_row := by
            ext i j
            simp [Matrix.submatrix_apply]
          rw [heq, Matrix.det_submatrix_equiv_self]
        rw [h1]
        exact det_sq_eq_of_equiv A_raw g (e_row.symm.trans e_col_E)
      rw [hdet_reroute]
      let M_fin : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := A_raw.submatrix e_row e_col_E
      change M_fin.det ^ 2 = 1
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hrow0_succ : ∀ j : Fin d, M_fin 0 j.succ = 0 := by
        intro j
        change edgeInc ord (e_col_E j.succ).val (e_row 0).val = 0
        have hr0 : (e_row 0).val = leaf := rfl
        rw [hr0]
        apply edgeInc_eq_zero_of_notMem
        intro hmem
        have heq := (hleaf_mem_iff (e_col_E j.succ)).mp hmem
        exact (((e_fin_V.trans g').trans eq_E) j).property heq
      have hsum_zero : (∑ j : Fin d, (-1 : ℚ) ^ (j.succ : ℕ) * M_fin 0 j.succ *
          (M_fin.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hrow0_succ j, mul_zero, zero_mul]
      rw [hsum_zero, add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have h00_sq : (M_fin 0 0) ^ 2 = 1 := by
        change (edgeInc ord e_leaf leaf) ^ 2 = 1
        dsimp only [e_leaf]
        rw [edgeInc_mk ord hord hleaf_ne_nbr leaf]
        simp only [if_true, if_neg hleaf_ne_nbr, sub_zero, mul_one]
        split_ifs <;> norm_num
      rw [mul_pow, h00_sq, one_mul]
      let ord' : W' → ℕ := fun w' => ord w'.val
      have hord' : Function.Injective ord' := hord.comp Subtype.val_injective
      let M_sub : Matrix V'_nr V'_nr ℚ :=
        Matrix.of fun x' y' => edgeInc ord' (g' y').val x'.val
      have hsub_eq : M_fin.submatrix Fin.succ Fin.succ = M_sub.submatrix e_fin_V e_fin_V := by
        ext i j
        change edgeInc ord ((eq_E (g' (e_fin_V j))).val).val ((eq_V (e_fin_V i)).val).val =
          edgeInc ord' (g' (e_fin_V j)).val (e_fin_V i).val
        let x' := e_fin_V i
        let e' := g' (e_fin_V j)
        change edgeInc ord (Sym2.map Subtype.val e'.val) x'.val.val =
          edgeInc ord' e'.val x'.val
        rcases e' with ⟨e'_val, he'_mem⟩
        induction e'_val using Sym2.ind with
        | _ a' b' =>
          have hadj' : T'.Adj a' b' := SimpleGraph.mem_edgeFinset.mp he'_mem
          have hne' : a' ≠ b' := T'.ne_of_adj hadj'
          have hne_val : a'.val ≠ b'.val := Subtype.val_injective.ne hne'
          rw [Sym2.map_mk]
          rw [edgeInc_mk ord hord hne_val x'.val.val, edgeInc_mk ord' hord' hne' x'.val]
          have h1 : (x'.val.val = a'.val) ↔ (x'.val = a') := Subtype.ext_iff.symm
          have h2 : (x'.val.val = b'.val) ↔ (x'.val = b') := Subtype.ext_iff.symm
          simp only [ord', h1, h2]
      rw [hsub_eq, Matrix.det_submatrix_equiv_self]
      exact tree_inc_det_sq d ord' hord' T' hT'_tree root' hcard_V'_nr g'

private def graphOfEdges {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 W // e ∈ G.edgeFinset}))

private lemma graphOfEdges_adj {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) (a b : W) :
    (graphOfEdges G S).Adj a b ↔ ∃ e ∈ S, e.val = s(a, b) := by
  dsimp only [graphOfEdges]
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨e, heS, heq⟩, _⟩
    exact ⟨e, heS, heq⟩
  · rintro ⟨e, heS, heq⟩
    have hadj : G.Adj a b := by
      have hm := e.property
      rw [heq, SimpleGraph.mem_edgeFinset] at hm
      exact hm
    exact ⟨⟨e, heS, heq⟩, G.ne_of_adj hadj⟩

private lemma graphOfEdges_le {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
    graphOfEdges G S ≤ G := by
  intro a b hadj
  obtain ⟨e, _, heq⟩ := (graphOfEdges_adj G S a b).mp hadj
  have hm := e.property
  rw [heq, SimpleGraph.mem_edgeFinset] at hm
  exact hm

private lemma graphOfEdges_edgeFinset {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    [DecidableRel (graphOfEdges G S).Adj] :
    (graphOfEdges G S).edgeFinset = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e₀
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  induction e₀ using Sym2.ind with
  | _ a b =>
    exact graphOfEdges_adj G S a b

private lemma minorSq_eq_zero_of_not_tree {W : Type} [Fintype W] [DecidableEq W]
    (ord : W → ℕ) (hord : Function.Injective ord)
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W)
    (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    (hScard : S.card = Fintype.card {u : W // u ≠ root})
    (hnot : ¬(graphOfEdges G S).IsTree) :
    minorSq (Matrix.of fun (x : {u : W // u ≠ root}) (e : {e : Sym2 W // e ∈ G.edgeFinset}) =>
      edgeInc ord e.val x.val) S = 0 := by
  classical
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc ord e.val x.val
  let H := graphOfEdges G S
  have hV_card : Fintype.card W = Fintype.card V' + 1 := by
    have hc : Fintype.card {u : W // u ≠ root} = Fintype.card W - Fintype.card {u : W // u = root} :=
      Fintype.card_subtype_compl (fun u : W => u = root)
    have h1 : Fintype.card {u : W // u = root} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨root⟩
    change Fintype.card W = Fintype.card {u : W // u ≠ root} + 1
    rw [hc, h1]
    exact (Nat.sub_add_cancel hpos).symm
  have hH_card : Nat.card H.edgeSet + 1 = Nat.card W := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
      graphOfEdges_edgeFinset G S, Finset.card_map, hScard, hV_card]
  have hnot_conn : ¬H.Connected := by
    intro hconn
    exact hnot (H.isTree_iff_connected_and_card.mpr ⟨hconn, hH_card⟩)
  have hnot_pre : ¬H.Preconnected := by
    intro hpre
    exact hnot_conn { preconnected := hpre, nonempty := ⟨root⟩ }
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨u₁, u₂, hnot_reach12⟩ := hnot_pre
  have hex_unreach : ∃ u₀ : W, ¬H.Reachable u₀ root := by
    by_cases h1 : H.Reachable u₁ root
    · refine ⟨u₂, fun h2 => hnot_reach12 (h1.trans h2.symm)⟩
    · exact ⟨u₁, h1⟩
  obtain ⟨u₀, hu₀_not_root⟩ := hex_unreach
  have hu₀_ne : u₀ ≠ root :=
    fun h => hu₀_not_root (h ▸ SimpleGraph.Reachable.refl (G := H) root)
  let g₀ : V' ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  rw [minorSq_eq_of_equiv B S g₀]
  let M_S : Matrix V' V' ℚ := B.submatrix id (fun i : V' => (g₀ i).val)
  suffices hdet0 : M_S.det = 0 by
    change M_S.det ^ 2 = 0
    rw [hdet0, zero_pow (by norm_num)]
  rw [← Matrix.det_transpose]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let w : V' → ℚ := fun x => if H.Reachable x.val u₀ then 1 else 0
  have hw_ne : w ≠ 0 := by
    intro hz
    have h1 : w ⟨u₀, hu₀_ne⟩ = 0 := congrFun hz ⟨u₀, hu₀_ne⟩
    have h2 : w ⟨u₀, hu₀_ne⟩ = 1 := if_pos (SimpleGraph.Reachable.refl u₀)
    linarith
  refine ⟨w, hw_ne, ?_⟩
  ext y
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_S, B,
    Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  rcases g₀ y with ⟨⟨e_val, he_G⟩, he_S⟩
  dsimp only
  induction e_val using Sym2.ind with
  | _ a b =>
    have hadj_H : H.Adj a b := (graphOfEdges_adj G S a b).mpr ⟨⟨s(a, b), he_G⟩, he_S, rfl⟩
    have hab : a ≠ b := H.ne_of_adj hadj_H
    by_cases hra : H.Reachable a u₀
    · have hrb : H.Reachable b u₀ := hadj_H.symm.reachable.trans hra
      have ha_ne : a ≠ root := fun h => hu₀_not_root (h ▸ hra.symm)
      have hb_ne : b ≠ root := fun h => hu₀_not_root (h ▸ hrb.symm)
      let xa : V' := ⟨a, ha_ne⟩
      let xb : V' := ⟨b, hb_ne⟩
      have hxab : xa ≠ xb := fun h => hab (congrArg Subtype.val h)
      have hterm (x : V') : edgeInc ord s(a, b) x.val * w x =
          (if ord a < ord b then (1 : ℚ) else -1) *
            ((if x = xa then 1 else 0) - (if x = xb then 1 else 0)) := by
        rw [edgeInc_mk ord hord hab x.val]
        by_cases hxa : x = xa
        · subst hxa
          have hwa : w xa = 1 := if_pos hra
          have hxa_b : xa.val ≠ b := hab
          rw [hwa, if_pos (rfl : xa.val = a), if_neg hxa_b, if_pos (rfl : xa = xa), if_neg hxab,
            mul_one]
        · by_cases hxb : x = xb
          · subst hxb
            have hwb : w xb = 1 := if_pos hrb
            have hxb_a : xb.val ≠ a := hab.symm
            rw [hwb, if_neg hxb_a, if_pos (rfl : xb.val = b), if_neg hxa, if_pos (rfl : xb = xb),
              mul_one]
          · have hna : x.val ≠ a := fun h => hxa (Subtype.ext h)
            have hnb : x.val ≠ b := fun h => hxb (Subtype.ext h)
            rw [if_neg hxa, if_neg hxb, if_neg hna, if_neg hnb]
            split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ xa (fun _ => (1 : ℚ)),
        Finset.sum_ite_eq' Finset.univ xb (fun _ => (1 : ℚ)),
        if_pos (Finset.mem_univ xa), if_pos (Finset.mem_univ xb), sub_self, mul_zero]
    · have hrb : ¬H.Reachable b u₀ := fun hb => hra (hadj_H.reachable.trans hb)
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [edgeInc_mk ord hord hab x.val]
      by_cases hxa : x.val = a
      · have hw0 : w x = 0 := if_neg (hxa ▸ hra)
        rw [hw0, mul_zero]
      · by_cases hxb : x.val = b
        · have hw0 : w x = 0 := if_neg (hxb ▸ hrb)
          rw [hw0, mul_zero]
        · simp [hxa, hxb]

private lemma kirchhoff_numSpanningTrees {k : ℕ}
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (root : Fin k) :
    let ι (x : {u : Fin k // u ≠ root}) : Fin k := x.val
    (numSpanningTrees G : ℚ) = ((G.lapMatrix ℚ).submatrix ι ι).det := by
  classical
  intro ι
  let ord : Fin k → ℕ := Fin.val
  have hord : Function.Injective ord := Fin.val_injective
  let V' := {u : Fin k // u ≠ root}
  let E := {e : Sym2 (Fin k) // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc ord e.val x.val
  have hlap : (G.lapMatrix ℚ).submatrix ι ι = B * B.transpose := by
    ext x y
    simp only [Matrix.submatrix_apply, ι, Matrix.mul_apply, Matrix.transpose_apply, B,
      Matrix.of_apply, lapMatrix_eq_sum_edgeInc ord hord G x.val y.val]
    exact (Finset.sum_coe_sort G.edgeFinset
      (fun e => edgeInc ord e x.val * edgeInc ord e y.val)).symm
  rw [hlap, det_mul_transpose_eq_sum_powersetCard B]
  let P := (Finset.univ : Finset E).powersetCard (Fintype.card V')
  have hminor_eval : ∀ S ∈ P,
      minorSq B S = if (graphOfEdges G S).IsTree then 1 else 0 := by
    intro S hS
    have hScard : S.card = Fintype.card V' := (Finset.mem_powersetCard.mp hS).2
    by_cases htree : (graphOfEdges G S).IsTree
    · rw [if_pos htree]
      let H := graphOfEdges G S
      let g₀ : V' ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
      rw [minorSq_eq_of_equiv B S g₀]
      let e_map : S ≃ {e₀ : Sym2 (Fin k) // e₀ ∈ H.edgeFinset} :=
        { toFun := fun s =>
            ⟨s.val.val, by
              have hm : s.val.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩
              exact (graphOfEdges_edgeFinset G S).symm ▸ hm⟩
          invFun := fun e₀ =>
            ⟨⟨e₀.val, by
                have hm : e₀.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  (graphOfEdges_edgeFinset G S) ▸ e₀.property
                obtain ⟨e, _, heq⟩ := Finset.mem_map.mp hm
                exact heq ▸ e.property⟩,
             by
                have hm : e₀.val ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                  (graphOfEdges_edgeFinset G S) ▸ e₀.property
                obtain ⟨e, heS, heq⟩ := Finset.mem_map.mp hm
                have : e = ⟨e₀.val, heq ▸ e.property⟩ := Subtype.ext heq
                rwa [← this]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact tree_inc_det_sq (Fintype.card V') ord hord H htree root rfl (g₀.trans e_map)
    · rw [if_neg htree]
      exact minorSq_eq_zero_of_not_tree ord hord G root S hScard htree
  rw [Finset.sum_congr rfl hminor_eval, Finset.sum_boole]
  congr 1
  have hV_card : Fintype.card (Fin k) = Fintype.card V' + 1 := by
    have hc : Fintype.card {u : Fin k // u ≠ root} =
        Fintype.card (Fin k) - Fintype.card {u : Fin k // u = root} :=
      Fintype.card_subtype_compl (fun u : Fin k => u = root)
    have h1 : Fintype.card {u : Fin k // u = root} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card (Fin k) := Fintype.card_pos_iff.mpr ⟨root⟩
    change Fintype.card (Fin k) = Fintype.card {u : Fin k // u ≠ root} + 1
    rw [hc, h1]
    exact (Nat.sub_add_cancel hpos).symm
  let SpanSet : Set (Set (Sym2 (Fin k))) :=
    {T : Set (Sym2 (Fin k)) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TreeSub := {H : SimpleGraph (Fin k) // H ≤ G ∧ H.IsTree}
  have hfrom_edge : ∀ H : SimpleGraph (Fin k), SimpleGraph.fromEdgeSet H.edgeSet = H := by
    intro H
    ext a b
    rw [SimpleGraph.fromEdgeSet_adj, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj h⟩⟩
  have hedge_from : ∀ {T : Set (Sym2 (Fin k))}, T ⊆ G.edgeSet →
      (SimpleGraph.fromEdgeSet T).edgeSet = T := by
    intro T hsub
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      exact ⟨fun h => h.1, fun hT => ⟨hT, G.ne_of_adj (G.mem_edgeSet.mp (hsub hT))⟩⟩
  let eq_span : SpanSet ≃ TreeSub :=
    { toFun := fun ⟨T, hsub, htree⟩ =>
        ⟨SimpleGraph.fromEdgeSet T,
         fun a b hadj => G.mem_edgeSet.mp (hsub hadj.1),
         htree⟩
      invFun := fun ⟨H, hHG, htree⟩ =>
        ⟨H.edgeSet,
         ⟨fun z hz => by
            induction z using Sym2.ind with
            | _ a b => exact G.mem_edgeSet.mpr (hHG (H.mem_edgeSet.mp hz)),
          by rwa [hfrom_edge H]⟩⟩
      left_inv := fun ⟨T, hsub, _⟩ => Subtype.ext (hedge_from hsub)
      right_inv := fun ⟨H, _, _⟩ => Subtype.ext (hfrom_edge H) }
  let edgesOf (H : SimpleGraph (Fin k)) : Finset E :=
    Finset.univ.filter (fun e : E => e.val ∈ H.edgeSet)
  have hgraph_edgesOf (H : SimpleGraph (Fin k)) (hHG : H ≤ G) :
      graphOfEdges G (edgesOf H) = H := by
    ext a b
    rw [graphOfEdges_adj]
    constructor
    · rintro ⟨e, he, heq⟩
      have hm : e.val ∈ H.edgeSet := (Finset.mem_filter.mp he).2
      rw [heq] at hm
      simpa using hm
    · intro hadj
      have heG : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hHG hadj)
      refine ⟨⟨s(a, b), heG⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hadj⟩
  have hedgesOf_graph (S : Finset E) : edgesOf (graphOfEdges G S) = S := by
    ext e
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases e with ⟨e_val, heG⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, graphOfEdges_adj]
      constructor
      · rintro ⟨e', he'S, heq⟩
        have : e' = ⟨s(a, b), heG⟩ := Subtype.ext heq
        rwa [← this]
      · intro hmem
        exact ⟨⟨s(a, b), heG⟩, hmem, rfl⟩
  let eq_trees : TreeSub ≃ {S : Finset E // S ∈ P ∧ (graphOfEdges G S).IsTree} :=
    { toFun := fun ⟨H, hHG, hH⟩ =>
        ⟨edgesOf H,
         ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have h1 : ((graphOfEdges G (edgesOf H)).edgeFinset).card = (edgesOf H).card := by
              rw [graphOfEdges_edgeFinset G (edgesOf H), Finset.card_map]
            rw [hgraph_edgesOf H hHG] at h1
            have h2 := hH.card_edgeFinset
            omega⟩,
          by rwa [hgraph_edgesOf H hHG]⟩⟩
      invFun := fun ⟨S, _, hS_tree⟩ =>
        ⟨graphOfEdges G S, graphOfEdges_le G S, hS_tree⟩
      left_inv := fun ⟨H, hHG, _⟩ => Subtype.ext (hgraph_edgesOf H hHG)
      right_inv := fun ⟨S, _, _⟩ => Subtype.ext (hedgesOf_graph S) }
  change SpanSet.ncard = (P.filter (fun S => (graphOfEdges G S).IsTree)).card
  rw [← Nat.card_coe_set_eq, Nat.card_congr (eq_span.trans eq_trees), Nat.card_eq_fintype_card,
      ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr x.property⟩
      invFun := fun x => ⟨x.val, Finset.mem_filter.mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Determinant of the reduced Laplacian of the complete graph -/

private lemma det_complete_reduced_laplacian (d : ℕ) :
    (Matrix.of fun (i j : Fin (d + 1)) =>
      (if i = j then ((d + 2 : ℕ) : ℚ) else 0) - 1).det = ((d + 2 : ℕ) : ℚ) ^ d := by
  let x : ℚ := ((d + 2 : ℕ) : ℚ)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun i j => (if i = j then x else 0) - 1
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun i k =>
      (if k = i then (1 : ℚ) else 0) - (if i = 0 then 0 else if k = 0 then 1 else 0)
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun k j => if j = 0 then 1 else if k = j then 1 else 0
  have hP_low : P.IsLowerTriangular := by
    intro i k hik
    have hki : k ≠ i := ne_of_gt hik
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      exact (Fin.not_lt_zero i) hik
    dsimp only [P, Matrix.of_apply]
    rw [if_neg hki]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp [hi0, hk0]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hP_low]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [P, Matrix.of_apply]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp [hi0]
  have hQ_low : Q.IsLowerTriangular := by
    intro k j hkj
    have hne : k ≠ j := ne_of_lt hkj
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact (Fin.not_lt_zero k) hkj
    dsimp only [Q, Matrix.of_apply]
    simp [hj0, hne]
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Q hQ_low]
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp only [Q, Matrix.of_apply]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp [hj0]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := P * A
  have hB_zero : ∀ l : Fin (d + 1), B 0 l = (if (0 : Fin (d + 1)) = l then x else 0) - 1 := by
    intro l
    dsimp only [B, Matrix.mul_apply, P, A, Matrix.of_apply]
    simp only [if_true, sub_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin (d + 1))
      (fun k => (if k = l then x else 0) - 1), if_pos (Finset.mem_univ _)]
  have hB_ne : ∀ {i : Fin (d + 1)}, i ≠ 0 → ∀ l : Fin (d + 1),
      B i l = (if i = l then x else 0) - (if (0 : Fin (d + 1)) = l then x else 0) := by
    intro i hi0 l
    dsimp only [B, Matrix.mul_apply, P, A, Matrix.of_apply]
    simp only [if_neg hi0, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ i (fun k => (if k = l then x else 0) - 1),
        Finset.sum_ite_eq' Finset.univ (0 : Fin (d + 1)) (fun k => (if k = l then x else 0) - 1),
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    ring
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := B * Q
  have hU_col0_row0 : U 0 0 = 1 := by
    dsimp only [U, Matrix.mul_apply, Q, Matrix.of_apply]
    simp only [if_true, mul_one, hB_zero, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq Finset.univ (0 : Fin (d + 1)) (fun _ => x),
        if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [x]
    push_cast
    ring
  have hU_col0_ne : ∀ {i : Fin (d + 1)}, i ≠ 0 → U i 0 = 0 := by
    intro i hi0
    dsimp only [U, Matrix.mul_apply, Q, Matrix.of_apply]
    simp only [if_true, mul_one, hB_ne hi0, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq Finset.univ i (fun _ => x),
        Finset.sum_ite_eq Finset.univ (0 : Fin (d + 1)) (fun _ => x),
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_self]
  have hU_col_ne : ∀ (i : Fin (d + 1)) {j : Fin (d + 1)}, j ≠ 0 → U i j = B i j := by
    intro i j hj0
    dsimp only [U, Matrix.mul_apply, Q, Matrix.of_apply]
    simp only [if_neg hj0, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ j (fun l => B i l), if_pos (Finset.mem_univ _)]
  have hU_up : U.IsUpperTriangular := by
    intro i j hji
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      exact (Fin.not_lt_zero j) hji
    by_cases hj0 : j = 0
    · subst hj0
      exact hU_col0_ne hi0
    · have hij : i ≠ j := ne_of_gt (show j < i from hji)
      rw [hU_col_ne i hj0, hB_ne hi0 j, if_neg hij, if_neg (Ne.symm hj0), sub_self]
  have hU_diag_succ : ∀ t : Fin d, U t.succ t.succ = x := by
    intro t
    have hne : t.succ ≠ 0 := Fin.succ_ne_zero t
    rw [hU_col_ne t.succ hne, hB_ne hne t.succ, if_pos rfl, if_neg (Ne.symm hne), sub_zero]
  have hU_det : U.det = x ^ d := by
    rw [Matrix.det_of_isUpperTriangular hU_up, Fin.prod_univ_succ, hU_col0_row0, one_mul]
    simp_rw [hU_diag_succ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdet_mul : U.det = A.det := by
    dsimp only [U, B]
    rw [Matrix.det_mul, Matrix.det_mul, hP_det, hQ_det, one_mul, mul_one]
  exact hdet_mul.symm.trans hU_det

private lemma cayley_complete (k : ℕ) (hk : 3 ≤ k) :
    numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  let G : SimpleGraph (Fin (d + 2)) := ⊤
  let root : Fin (d + 2) := 0
  let ι : {u : Fin (d + 2) // u ≠ root} → Fin (d + 2) := Subtype.val
  have hkirch := kirchhoff_numSpanningTrees G root
  dsimp only at hkirch
  let e_succ : Fin (d + 1) ≃ {u : Fin (d + 2) // u ≠ root} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun u => u.val.pred u.property
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun u => Subtype.ext (Fin.succ_pred u.val u.property) }
  have hreindex : ((G.lapMatrix ℚ).submatrix ι ι).det =
      ((G.lapMatrix ℚ).submatrix Fin.succ Fin.succ).det := by
    have hsub : (G.lapMatrix ℚ).submatrix Fin.succ Fin.succ =
        ((G.lapMatrix ℚ).submatrix ι ι).submatrix e_succ e_succ := by
      ext i j
      rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hdeg_top : ∀ v : Fin (d + 2), G.degree v = d + 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [G, eq_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  have hmat_eq : (G.lapMatrix ℚ).submatrix Fin.succ Fin.succ =
      Matrix.of (fun (i j : Fin (d + 1)) =>
        (if i = j then ((d + 2 : ℕ) : ℚ) else 0) - 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬G.Adj i.succ i.succ := G.loopless.irrefl i.succ
      simp only [if_true, if_neg hnot, sub_zero, hdeg_top i.succ]
      push_cast
      ring
    · have hne : i.succ ≠ j.succ := (Fin.succ_injective _).ne hij
      have hadj : G.Adj i.succ j.succ := hne
      simp only [if_neg hij, if_neg hne, if_pos hadj, zero_sub]
  have hq : (numSpanningTrees G : ℚ) = (((d + 2) ^ d : ℕ) : ℚ) := by
    rw [hkirch, hreindex, hmat_eq, det_complete_reduced_laplacian d]
    push_cast
    rfl
  have hnat : numSpanningTrees G = (d + 2) ^ d := by exact_mod_cast hq
  simpa using hnat

end Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H2 := by
  intro k hk
  exact cayley_complete k hk
