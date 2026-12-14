import OMAReductions.R_mo_512496_R1

namespace OMA.P_mo_512496_R1_H2

open OMA.S_mo_512496 Matrix SimpleGraph

private lemma det_sq_submatrix_equiv {M₁ M₂ N₁ N₂ : Type}
    [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]
    [Fintype N₁] [DecidableEq N₁] [Fintype N₂] [DecidableEq N₂]
    (e₁ : M₁ ≃ M₂) (e₂ : N₁ ≃ N₂) (A : Matrix M₂ N₂ ℚ) (f : M₁ ≃ N₁) :
    ((A.submatrix e₁ (e₂ ∘ f)).det) ^ 2 =
      ((A.submatrix id (e₂ ∘ f ∘ e₁.symm)).det) ^ 2 := by
  have heq : A.submatrix e₁ (e₂ ∘ f) =
      (A.submatrix id (e₂ ∘ f ∘ e₁.symm)).submatrix e₁ e₁ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [heq, Matrix.det_submatrix_equiv_self]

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

private lemma equivInsertZero_zero {α : Type} [DecidableEq α] {d : ℕ}
    (x₀ : α) (e : Fin d ≃ {x : α // x ≠ x₀}) :
    equivInsertZero x₀ e 0 = x₀ := rfl

private lemma equivInsertZero_succ {α : Type} [DecidableEq α] {d : ℕ}
    (x₀ : α) (e : Fin d ≃ {x : α // x ≠ x₀}) (j : Fin d) :
    equivInsertZero x₀ e j.succ = (e j).val := rfl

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

theorem kirchhoff_general {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (trees G : ℚ) = ((G.lapMatrix ℚ).submatrix ι ι).det := by
  classical
  intro ι
  let ord : W → ℕ := fun w => ((Fintype.equivFin W) w).val
  have hord : Function.Injective ord :=
    Fin.val_injective.comp (Fintype.equivFin W).injective
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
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
      let e_map : S ≃ {e₀ : Sym2 W // e₀ ∈ H.edgeFinset} :=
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
  unfold trees
  rw [Nat.card_eq_fintype_card]
  have hV_card : Fintype.card W = Fintype.card V' + 1 := by
    have hc : Fintype.card {u : W // u ≠ root} = Fintype.card W - Fintype.card {u : W // u = root} :=
      Fintype.card_subtype_compl (fun u : W => u = root)
    have h1 : Fintype.card {u : W // u = root} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨root⟩
    change Fintype.card W = Fintype.card {u : W // u ≠ root} + 1
    rw [hc, h1]
    exact (Nat.sub_add_cancel hpos).symm
  let TreeSub := {T : SimpleGraph W // T ≤ G ∧ T.IsTree}
  let edgesOf (T : SimpleGraph W) : Finset E :=
    Finset.univ.filter (fun e : E => e.val ∈ T.edgeSet)
  have hgraph_edgesOf (T : SimpleGraph W) (hTG : T ≤ G) :
      graphOfEdges G (edgesOf T) = T := by
    ext a b
    rw [graphOfEdges_adj]
    constructor
    · rintro ⟨e, he, heq⟩
      have hm : e.val ∈ T.edgeSet := (Finset.mem_filter.mp he).2
      rw [heq] at hm
      simpa using hm
    · intro hadj
      have heG : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hTG hadj)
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
    { toFun := fun ⟨T, hTG, hT⟩ =>
        ⟨edgesOf T,
         ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have h1 : ((graphOfEdges G (edgesOf T)).edgeFinset).card = (edgesOf T).card := by
              rw [graphOfEdges_edgeFinset G (edgesOf T), Finset.card_map]
            rw [hgraph_edgesOf T hTG] at h1
            have h2 := hT.card_edgeFinset
            omega⟩,
          by rwa [hgraph_edgesOf T hTG]⟩⟩
      invFun := fun ⟨S, _, hS_tree⟩ =>
        ⟨graphOfEdges G S, graphOfEdges_le G S, hS_tree⟩
      left_inv := fun ⟨T, hTG, _⟩ => Subtype.ext (hgraph_edgesOf T hTG)
      right_inv := fun ⟨S, _, _⟩ => Subtype.ext (hedgesOf_graph S) }
  rw [Fintype.card_congr eq_trees]
  have hcoe_card : Fintype.card {S : Finset E // S ∈ P ∧ (graphOfEdges G S).IsTree} =
      (P.filter (fun S => (graphOfEdges G S).IsTree)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr x.property⟩
        invFun := fun x => ⟨x.val, Finset.mem_filter.mp x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hcoe_card


private def pathAdj (m : ℕ) (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private lemma pathAdj_irrefl (m : ℕ) (a : Fin m) : ¬pathAdj m a a := by
  unfold pathAdj
  omega

private lemma pathAdj_symm (m : ℕ) {a b : Fin m} (h : pathAdj m a b) : pathAdj m b a :=
  h.symm


private lemma exists_fin_swap_of_pathAdj {k : ℕ} {x y : Fin (k + 2)}
    (h : pathAdj (k + 2) x y) :
    ∃ i : Fin (k + 1), Equiv.swap i.castSucc i.succ = Equiv.swap x y := by
  rcases h with hxy | hyx
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    have hx : (⟨x.val, by omega⟩ : Fin (k + 1)).castSucc = x := Fin.ext rfl
    have hy : (⟨x.val, by omega⟩ : Fin (k + 1)).succ = y := Fin.ext (by simpa using hxy)
    rw [hx, hy]
  · refine ⟨⟨y.val, by omega⟩, ?_⟩
    have hy : (⟨y.val, by omega⟩ : Fin (k + 1)).castSucc = y := Fin.ext rfl
    have hx : (⟨y.val, by omega⟩ : Fin (k + 1)).succ = x := Fin.ext (by simpa using hyx)
    rw [hy, hx, Equiv.swap_comm]

private lemma swap_pair_adj_iff (k : ℕ) {a b c d : Fin (k + 2)}
    (hab : a ≠ b) (hcd : c ≠ d) (hne : (a, b) ≠ (c, d)) :
    (∃ i : Fin (k + 1),
      (Equiv.swap i.castSucc i.succ a, Equiv.swap i.castSucc i.succ b) = (c, d)) ↔
    ((pathAdj (k + 2) a c ∧ b = d) ∨ (a = c ∧ pathAdj (k + 2) b d) ∨
      (pathAdj (k + 2) a b ∧ c = b ∧ d = a)) := by
  constructor
  · rintro ⟨i, hpair⟩
    have ha : Equiv.swap i.castSucc i.succ a = c := (Prod.mk.inj hpair).1
    have hb : Equiv.swap i.castSucc i.succ b = d := (Prod.mk.inj hpair).2
    let p₀ := i.castSucc
    let p₁ := i.succ
    have hp01 : pathAdj (k + 2) p₀ p₁ := Or.inl (by simp [p₀, p₁])
    have hp_ne : p₀ ≠ p₁ := fun h => pathAdj_irrefl (k + 2) p₀ (h ▸ hp01)
    by_cases ha_in : a = p₀ ∨ a = p₁
    · by_cases hb_in : b = p₀ ∨ b = p₁
      · right; right
        rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
        · exact False.elim (hab rfl)
        · refine ⟨hp01, ?_, ?_⟩
          · rw [← ha]; exact Equiv.swap_apply_left p₀ p₁
          · rw [← hb]; exact Equiv.swap_apply_right p₀ p₁
        · refine ⟨pathAdj_symm (k + 2) hp01, ?_, ?_⟩
          · rw [← ha]; exact Equiv.swap_apply_right p₀ p₁
          · rw [← hb]; exact Equiv.swap_apply_left p₀ p₁
        · exact False.elim (hab rfl)
      · push Not at hb_in
        left
        have hbd : b = d := by
          rw [← hb, Equiv.swap_apply_of_ne_of_ne hb_in.1 hb_in.2]
        rcases ha_in with rfl | rfl
        · have hc : c = p₁ := by rw [← ha]; exact Equiv.swap_apply_left p₀ p₁
          rw [hc]; exact ⟨hp01, hbd⟩
        · have hc : c = p₀ := by rw [← ha]; exact Equiv.swap_apply_right p₀ p₁
          rw [hc]; exact ⟨pathAdj_symm (k + 2) hp01, hbd⟩
    · push Not at ha_in
      have hac : a = c := by
        rw [← ha, Equiv.swap_apply_of_ne_of_ne ha_in.1 ha_in.2]
      by_cases hb_in : b = p₀ ∨ b = p₁
      · right; left
        rcases hb_in with rfl | rfl
        · have hd : d = p₁ := by rw [← hb]; exact Equiv.swap_apply_left p₀ p₁
          rw [hd]; exact ⟨hac, hp01⟩
        · have hd : d = p₀ := by rw [← hb]; exact Equiv.swap_apply_right p₀ p₁
          rw [hd]; exact ⟨hac, pathAdj_symm (k + 2) hp01⟩
      · push Not at hb_in
        have hbd : b = d := by
          rw [← hb, Equiv.swap_apply_of_ne_of_ne hb_in.1 hb_in.2]
        exact False.elim (hne (Prod.ext hac hbd))
  · rintro (⟨hac, rfl⟩ | ⟨rfl, hbd⟩ | ⟨hab_adj, hcb, hda⟩)
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hac
      refine ⟨i, ?_⟩
      rw [hi, Equiv.swap_apply_left a c, Equiv.swap_apply_of_ne_of_ne hab.symm hcd.symm]
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hbd
      refine ⟨i, ?_⟩
      rw [hi, Equiv.swap_apply_of_ne_of_ne hab hcd, Equiv.swap_apply_left b d]
    · obtain ⟨i, hi⟩ := exists_fin_swap_of_pathAdj hab_adj
      refine ⟨i, ?_⟩
      rw [hi, hcb, hda, Equiv.swap_apply_left a b, Equiv.swap_apply_right a b]

private abbrev VOrd (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2}
private abbrev VU (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2}

private def UGraph (k : ℕ) : SimpleGraph (VU k) :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ adjacent k,
    let g := Equiv.swap e.1 e.2
    (g x.val.1, g x.val.2) = y.val ∨ (g x.val.2, g x.val.1) = y.val

private lemma ordinary_adj_iff (k : ℕ) (u v : VOrd k) :
    (ordinary k).Adj u v ↔
      ((pathAdj (k + 2) u.val.1 v.val.1 ∧ u.val.2 = v.val.2) ∨
       (u.val.1 = v.val.1 ∧ pathAdj (k + 2) u.val.2 v.val.2) ∨
       (pathAdj (k + 2) u.val.1 u.val.2 ∧ v.val.1 = u.val.2 ∧ v.val.2 = u.val.1)) := by
  simp only [ordinary, pairGraph, SimpleGraph.fromRel_adj, List.mem_map, adjacent, List.mem_ofFn]
  have hrel (x y : VOrd k) (hxy : x ≠ y) :
      (∃ g, (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
        (Equiv.swap e.1 e.2 : Fin (k + 2) → Fin (k + 2)) = g) ∧
        (g x.val.1, g x.val.2) = y.val) ↔
      ((pathAdj (k + 2) x.val.1 y.val.1 ∧ x.val.2 = y.val.2) ∨
       (x.val.1 = y.val.1 ∧ pathAdj (k + 2) x.val.2 y.val.2) ∨
       (pathAdj (k + 2) x.val.1 x.val.2 ∧ y.val.1 = x.val.2 ∧ y.val.2 = x.val.1)) := by
    rw [← swap_pair_adj_iff k x.property y.property (fun h => hxy (Subtype.ext h))]
    constructor
    · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, h⟩
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, ⟨(i.castSucc, i.succ), ⟨i, rfl⟩, rfl⟩, h⟩
  by_cases huv : u = v
  · subst huv
    simp [pathAdj_irrefl, u.property]
  · rw [and_iff_right huv, hrel u v huv, hrel v u (Ne.symm huv)]
    constructor
    · rintro (h | h)
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨pathAdj_symm (k + 2) h1, h2.symm⟩
        · exact Or.inr (Or.inl ⟨h1.symm, pathAdj_symm (k + 2) h2⟩)
        · refine Or.inr (Or.inr ⟨?_, h3.symm, h2.symm⟩)
          rw [h2, h3]
          exact pathAdj_symm (k + 2) h1
    · intro h
      exact Or.inl h

private lemma UGraph_adj_iff (k : ℕ) (p q : VU k) :
    (UGraph k).Adj p q ↔
      ((pathAdj (k + 2) p.val.1 q.val.1 ∧ p.val.2 = q.val.2) ∨
       (p.val.1 = q.val.1 ∧ pathAdj (k + 2) p.val.2 q.val.2)) := by
  simp only [UGraph, SimpleGraph.fromRel_adj, adjacent, List.mem_ofFn]
  have hrel (x y : VU k) (hxy : x ≠ y) :
      (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
        ((Equiv.swap e.1 e.2 x.val.1, Equiv.swap e.1 e.2 x.val.2) = y.val ∨
         (Equiv.swap e.1 e.2 x.val.2, Equiv.swap e.1 e.2 x.val.1) = y.val)) ↔
      ((pathAdj (k + 2) x.val.1 y.val.1 ∧ x.val.2 = y.val.2) ∨
       (x.val.1 = y.val.1 ∧ pathAdj (k + 2) x.val.2 y.val.2)) := by
    have hx_lt : x.val.1.val < x.val.2.val := x.property
    have hy_lt : y.val.1.val < y.val.2.val := y.property
    have hx_ne : x.val.1 ≠ x.val.2 := ne_of_lt x.property
    have hy_ne : y.val.1 ≠ y.val.2 := ne_of_lt y.property
    have hne1 : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    have hne2 : (x.val.2, x.val.1) ≠ y.val := by
      intro h
      have h1 : x.val.2.val = y.val.1.val := congrArg Fin.val (Prod.mk.inj h).1
      have h2 : x.val.1.val = y.val.2.val := congrArg Fin.val (Prod.mk.inj h).2
      omega
    have hex :
        (∃ e, (∃ i : Fin (k + 1), (i.castSucc, i.succ) = e) ∧
          ((Equiv.swap e.1 e.2 x.val.1, Equiv.swap e.1 e.2 x.val.2) = y.val ∨
           (Equiv.swap e.1 e.2 x.val.2, Equiv.swap e.1 e.2 x.val.1) = y.val)) ↔
        ((∃ i : Fin (k + 1),
            (Equiv.swap i.castSucc i.succ x.val.1, Equiv.swap i.castSucc i.succ x.val.2) = y.val) ∨
         (∃ i : Fin (k + 1),
            (Equiv.swap i.castSucc i.succ x.val.2, Equiv.swap i.castSucc i.succ x.val.1) = y.val)) := by
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, h | h⟩
        · exact Or.inl ⟨i, h⟩
        · exact Or.inr ⟨i, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨_, ⟨i, rfl⟩, Or.inl h⟩
        · exact ⟨_, ⟨i, rfl⟩, Or.inr h⟩
    rw [hex, swap_pair_adj_iff k hx_ne hy_ne hne1, swap_pair_adj_iff k hx_ne.symm hy_ne hne2]
    constructor
    · rintro ((h | h | ⟨_, h2, h3⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, h3⟩))
      · exact Or.inl h
      · exact Or.inr h
      · have v2 := congrArg Fin.val h2
        have v3 := congrArg Fin.val h3
        omega
      · unfold pathAdj at h1
        have v2 := congrArg Fin.val h2
        omega
      · unfold pathAdj at h2
        have v1 := congrArg Fin.val h1
        omega
      · exact False.elim (hne1 (Prod.ext h2.symm h3.symm))
    · intro h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
  by_cases hpq : p = q
  · subst hpq
    simp [pathAdj_irrefl]
  · rw [and_iff_right hpq, hrel p q hpq, hrel q p (Ne.symm hpq)]
    constructor
    · rintro (h | h)
      · exact h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨pathAdj_symm (k + 2) h1, h2.symm⟩
        · exact Or.inr ⟨h1.symm, pathAdj_symm (k + 2) h2⟩
    · intro h
      exact Or.inl h


private abbrev Face (k : ℕ) := {f : Fin k × Fin k // f.1 < f.2}
private abbrev HorizParam (k : ℕ) := {p : Fin (k + 2) × Fin (k + 2) // p.1.val + 1 < p.2.val}
private abbrev VertParam (k : ℕ) :=
  {p : Fin (k + 2) × Fin (k + 2) // p.1.val < p.2.val ∧ p.2.val + 1 < k + 2}
private abbrev EdgeParam (k : ℕ) := HorizParam k ⊕ VertParam k

private def rootU (k : ℕ) : VU k := ⟨(0, 1), by simp⟩

private def ordU (k : ℕ) (u : VU k) : ℕ :=
  u.val.1.val * (k + 2) + u.val.2.val

private lemma ordU_injective (k : ℕ) : Function.Injective (ordU k) := by
  intro u v huv
  dsimp only [ordU] at huv
  have hu2 : u.val.2.val < k + 2 := u.val.2.isLt
  have hv2 : v.val.2.val < k + 2 := v.val.2.isLt
  have h1 : u.val.1.val = v.val.1.val := by
    by_cases hlt : u.val.1.val < v.val.1.val
    · nlinarith
    · by_cases hgt : v.val.1.val < u.val.1.val
      · nlinarith
      · omega
  have h2 : u.val.2.val = v.val.2.val := by rw [h1] at huv; omega
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

private def epTail (k : ℕ) (ep : EdgeParam k) : VU k :=
  match ep with
  | .inl p => ⟨p.val, Nat.lt_of_succ_lt p.property⟩
  | .inr p => ⟨p.val, p.property.1⟩

private def epHead (k : ℕ) (ep : EdgeParam k) : VU k :=
  match ep with
  | .inl p => ⟨(⟨p.val.1.val + 1, Nat.lt_trans p.property p.val.2.isLt⟩, p.val.2), p.property⟩
  | .inr p => ⟨(p.val.1, ⟨p.val.2.val + 1, p.property.2⟩), Nat.lt_succ_of_lt p.property.1⟩

private lemma ordU_epTail_lt_epHead (k : ℕ) (ep : EdgeParam k) :
    ordU k (epTail k ep) < ordU k (epHead k ep) := by
  rcases ep with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, ⟨hab, hbm⟩⟩)
  · dsimp only [ordU, epTail, epHead]
    nlinarith
  · dsimp only [ordU, epTail, epHead]
    omega

private lemma UGraph_adj_epTail_epHead (k : ℕ) (ep : EdgeParam k) :
    (UGraph k).Adj (epTail k ep) (epHead k ep) := by
  rw [UGraph_adj_iff]
  rcases ep with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, ⟨hab, hbm⟩⟩)
  · left
    exact ⟨Or.inl rfl, rfl⟩
  · right
    exact ⟨rfl, Or.inl rfl⟩

private noncomputable def epToEdgeU (k : ℕ) :
    letI := Classical.decRel (UGraph k).Adj
    EdgeParam k → {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset} :=
  letI := Classical.decRel (UGraph k).Adj
  fun ep => ⟨s(epTail k ep, epHead k ep),
    SimpleGraph.mem_edgeFinset.mpr (UGraph_adj_epTail_epHead k ep)⟩

private lemma epToEdgeU_bijective (k : ℕ) :
    letI := Classical.decRel (UGraph k).Adj
    Function.Bijective (epToEdgeU k) := by
  classical
  constructor
  · intro ep₁ ep₂ heq
    have hs : s(epTail k ep₁, epHead k ep₁) = s(epTail k ep₂, epHead k ep₂) :=
      congrArg Subtype.val heq
    have hlt₁ := ordU_epTail_lt_epHead k ep₁
    have hlt₂ := ordU_epTail_lt_epHead k ep₂
    have hpair : epTail k ep₁ = epTail k ep₂ ∧ epHead k ep₁ = epHead k ep₂ := by
      rcases Sym2.eq_iff.mp hs with h | ⟨h1, h2⟩
      · exact h
      · rw [h1, h2] at hlt₁
        exact False.elim (lt_asymm hlt₁ hlt₂)
    rcases ep₁ with (⟨⟨a₁, b₁⟩, h₁⟩ | ⟨⟨a₁, b₁⟩, h₁⟩) <;>
      rcases ep₂ with (⟨⟨a₂, b₂⟩, h₂⟩ | ⟨⟨a₂, b₂⟩, h₂⟩)
    · have ht := congrArg Subtype.val hpair.1
      dsimp only [epTail] at ht
      exact congrArg Sum.inl (Subtype.ext ht)
    · have hh := congrArg (fun u : VU k => u.val.1.val) hpair.2
      have ht := congrArg (fun u : VU k => u.val.1.val) hpair.1
      dsimp only [epTail, epHead] at hh ht
      omega
    · have hh := congrArg (fun u : VU k => u.val.1.val) hpair.2
      have ht := congrArg (fun u : VU k => u.val.1.val) hpair.1
      dsimp only [epTail, epHead] at hh ht
      omega
    · have ht := congrArg Subtype.val hpair.1
      dsimp only [epTail] at ht
      exact congrArg Sum.inr (Subtype.ext ht)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (UGraph k).Adj u v := by
        simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      rw [UGraph_adj_iff] at hadj
      rcases hadj with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
      · have hp : u.val.1.val + 1 < u.val.2.val := by
          have hv : v.val.1.val < v.val.2.val := v.property
          have hv2 := congrArg Fin.val h2
          omega
        refine ⟨.inl ⟨u.val, hp⟩, Subtype.ext ?_⟩
        dsimp only [epToEdgeU, epTail, epHead]
        rw [Sym2.eq_iff]
        left
        refine ⟨Subtype.ext rfl, Subtype.ext (Prod.ext (Fin.ext h1) h2)⟩
      · have hp : v.val.1.val + 1 < v.val.2.val := by
          have hu : u.val.1.val < u.val.2.val := u.property
          have hv2 := congrArg Fin.val h2
          omega
        refine ⟨.inl ⟨v.val, hp⟩, Subtype.ext ?_⟩
        dsimp only [epToEdgeU, epTail, epHead]
        rw [Sym2.eq_iff]
        right
        refine ⟨Subtype.ext rfl, Subtype.ext (Prod.ext (Fin.ext h1) h2.symm)⟩
      · have hp1 : u.val.1.val < u.val.2.val := u.property
        have hp2 : u.val.2.val + 1 < k + 2 := by
          have hv2 := v.val.2.isLt
          omega
        refine ⟨.inr ⟨u.val, ⟨hp1, hp2⟩⟩, Subtype.ext ?_⟩
        dsimp only [epToEdgeU, epTail, epHead]
        rw [Sym2.eq_iff]
        left
        refine ⟨Subtype.ext rfl, Subtype.ext (Prod.ext h1 (Fin.ext h2))⟩
      · have hp1 : v.val.1.val < v.val.2.val := v.property
        have hp2 : v.val.2.val + 1 < k + 2 := by
          have hu2 := u.val.2.isLt
          omega
        refine ⟨.inr ⟨v.val, ⟨hp1, hp2⟩⟩, Subtype.ext ?_⟩
        dsimp only [epToEdgeU, epTail, epHead]
        rw [Sym2.eq_iff]
        right
        refine ⟨Subtype.ext rfl, Subtype.ext (Prod.ext h1.symm (Fin.ext h2))⟩

private noncomputable def equivEdgeU (k : ℕ) :
    letI := Classical.decRel (UGraph k).Adj
    EdgeParam k ≃ {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset} :=
  letI := Classical.decRel (UGraph k).Adj
  Equiv.ofBijective (epToEdgeU k) (epToEdgeU_bijective k)

private lemma edgeInc_epToEdgeU (k : ℕ) (ep : EdgeParam k) (u : VU k) :
    edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u =
      (if u = epTail k ep then 1 else 0) - (if u = epHead k ep then 1 else 0) := by
  have hlt := ordU_epTail_lt_epHead k ep
  have hne : epTail k ep ≠ epHead k ep := fun h => lt_irrefl _ (h ▸ hlt)
  rw [edgeInc_mk (ordU k) (ordU_injective k) hne u, if_pos hlt, one_mul]

private def eBotP (k : ℕ) (f : Face k) : EdgeParam k :=
  .inl ⟨(⟨f.val.1.val, by omega⟩, ⟨f.val.2.val + 1, by omega⟩), by
    have hf : f.val.1.val < f.val.2.val := f.property; dsimp; omega⟩

private def eTopP (k : ℕ) (f : Face k) : EdgeParam k :=
  .inl ⟨(⟨f.val.1.val, by omega⟩, ⟨f.val.2.val + 2, by omega⟩), by
    have hf : f.val.1.val < f.val.2.val := f.property; dsimp; omega⟩

private def eLeftP (k : ℕ) (f : Face k) : EdgeParam k :=
  .inr ⟨(⟨f.val.1.val, by omega⟩, ⟨f.val.2.val + 1, by omega⟩), by
    have hf : f.val.1.val < f.val.2.val := f.property
    have hb : f.val.2.val < k := f.val.2.isLt
    dsimp; omega⟩

private def eRightP (k : ℕ) (f : Face k) : EdgeParam k :=
  .inr ⟨(⟨f.val.1.val + 1, by omega⟩, ⟨f.val.2.val + 1, by omega⟩), by
    have hf : f.val.1.val < f.val.2.val := f.property
    have hb : f.val.2.val < k := f.val.2.isLt
    dsimp; omega⟩

private def faceIncP (k : ℕ) (f : Face k) (ep : EdgeParam k) : ℚ :=
  (if ep = eBotP k f then 1 else 0) + (if ep = eRightP k f then 1 else 0) -
  (if ep = eTopP k f then 1 else 0) - (if ep = eLeftP k f then 1 else 0)

private lemma inc_mul_faceIncP_sum_zero (k : ℕ) (u : VU k) (f : Face k) :
    (∑ ep : EdgeParam k,
      edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * faceIncP k f ep) = 0 := by
  simp only [faceIncP]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, edgeInc_epToEdgeU]
  have h1 : epTail k (eBotP k f) = epTail k (eLeftP k f) := rfl
  have h2 : epHead k (eBotP k f) = epTail k (eRightP k f) := rfl
  have h3 : epHead k (eLeftP k f) = epTail k (eTopP k f) := rfl
  have h4 : epHead k (eRightP k f) = epHead k (eTopP k f) := rfl
  rw [h1, h2, h3, h4]
  ring

private def splitToEdgeParam (k : ℕ) :
    {u : VU k // u ≠ rootU k} ⊕ Face k → EdgeParam k
  | .inl ⟨⟨(x, y), hxy⟩, hne⟩ =>
      if h : x.val + 1 < y.val then
        .inr ⟨(x, ⟨y.val - 1, by have := y.isLt; omega⟩), by
          have := y.isLt; dsimp; omega⟩
      else
        have hu_lt : x.val < y.val := hxy
        have hy_eq : y.val = x.val + 1 := by omega
        have hx_pos : 0 < x.val := by
          by_contra hx0
          have hx_z : x = 0 := Fin.ext (by change x.val = 0; omega)
          have hy_o : y = 1 := Fin.ext (by change y.val = 1; omega)
          exact hne (Subtype.ext (Prod.ext hx_z hy_o))
        .inl ⟨(⟨x.val - 1, by have := y.isLt; omega⟩,
               ⟨k + 1, by omega⟩), by
          have := y.isLt; dsimp; omega⟩
  | .inr f => eBotP k f

private lemma splitToEdgeParam_bijective (k : ℕ) :
    Function.Bijective (splitToEdgeParam k) := by
  constructor
  · intro s₁ s₂ heq
    rcases s₁ with (⟨⟨⟨x₁, y₁⟩, hxy₁⟩, hne₁⟩ | f₁) <;>
      rcases s₂ with (⟨⟨⟨x₂, y₂⟩, hxy₂⟩, hne₂⟩ | f₂)
    · dsimp only [splitToEdgeParam] at heq
      split_ifs at heq with h₁ h₂ h₂
      · injection heq with heq'
        injection heq' with hp
        have hfst : x₁ = x₂ := (Prod.mk.inj hp).1
        have hsnd_m := congrArg Fin.val (Prod.mk.inj hp).2
        dsimp only at hsnd_m
        have hu1 : x₁.val < y₁.val := hxy₁
        have hu2 : x₂.val < y₂.val := hxy₂
        have hsnd : y₁ = y₂ := Fin.ext (by omega)
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Prod.ext hfst hsnd)))
      · injection heq with heq'
        injection heq' with hp
        have hfst_m := congrArg Fin.val (Prod.mk.inj hp).1
        dsimp only at hfst_m
        have hu1_lt : x₁.val < y₁.val := hxy₁
        have hu2_lt : x₂.val < y₂.val := hxy₂
        have hx1_pos : 0 < x₁.val := by
          by_contra hx0
          have hx_z : x₁ = 0 := Fin.ext (by change x₁.val = 0; omega)
          have hy_o : y₁ = 1 := Fin.ext (by change y₁.val = 1; omega)
          exact hne₁ (Subtype.ext (Prod.ext hx_z hy_o))
        have hx2_pos : 0 < x₂.val := by
          by_contra hx0
          have hx_z : x₂ = 0 := Fin.ext (by change x₂.val = 0; omega)
          have hy_o : y₂ = 1 := Fin.ext (by change y₂.val = 1; omega)
          exact hne₂ (Subtype.ext (Prod.ext hx_z hy_o))
        have hfst : x₁ = x₂ := Fin.ext (by omega)
        have hsnd : y₁ = y₂ := Fin.ext (by omega)
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Prod.ext hfst hsnd)))
    · dsimp only [splitToEdgeParam, eBotP] at heq
      split_ifs at heq with h₁
      injection heq with heq'
      injection heq' with hp
      have hsnd := congrArg Fin.val (Prod.mk.inj hp).2
      dsimp only at hsnd
      have hfb : f₂.val.2.val < k := f₂.val.2.isLt
      omega
    · dsimp only [splitToEdgeParam, eBotP] at heq
      split_ifs at heq with h₂
      injection heq with heq'
      injection heq' with hp
      have hsnd := congrArg Fin.val (Prod.mk.inj hp).2
      dsimp only at hsnd
      have hfb : f₁.val.2.val < k := f₁.val.2.isLt
      omega
    · dsimp only [splitToEdgeParam, eBotP] at heq
      injection heq with heq'
      injection heq' with hp
      have hfst := congrArg Fin.val (Prod.mk.inj hp).1
      have hsnd := congrArg Fin.val (Prod.mk.inj hp).2
      dsimp only at hfst hsnd
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext hfst) (Fin.ext (by omega))))
  · intro ep
    rcases ep with (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, ⟨hab, hbm⟩⟩)
    · dsimp only at hab
      by_cases htop : b.val = k + 1
      · let x₀ : Fin (k + 2) := ⟨a.val + 1, by have := b.isLt; omega⟩
        let y₀ : Fin (k + 2) := ⟨a.val + 2, by have := b.isLt; omega⟩
        have hxy₀ : x₀ < y₀ := by show a.val + 1 < a.val + 2; omega
        let u₀ : VU k := ⟨(x₀, y₀), hxy₀⟩
        have hne : u₀ ≠ rootU k := by
          intro h
          have hv : (a.val + 1) = 0 := congrArg (fun x : VU k => x.val.1.val) h
          omega
        refine ⟨.inl ⟨u₀, hne⟩, ?_⟩
        have hnot : ¬(x₀.val + 1 < y₀.val) := by dsimp only [x₀, y₀]; omega
        dsimp only [splitToEdgeParam, u₀]
        rw [dif_neg hnot]
        congr 1
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext (by dsimp only [x₀]; omega)
        · exact Fin.ext htop.symm
      · have hbk : b.val < k + 1 := by have := b.isLt; omega
        have hb_pos : 1 ≤ b.val := by omega
        let f₀ : Face k := ⟨(⟨a.val, by omega⟩, ⟨b.val - 1, by omega⟩), by
          show a.val < b.val - 1; omega⟩
        refine ⟨.inr f₀, ?_⟩
        dsimp only [splitToEdgeParam, eBotP, f₀]
        congr 1
        apply Subtype.ext
        apply Prod.ext
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp; omega)
    · dsimp only at hab hbm
      let y₀ : Fin (k + 2) := ⟨b.val + 1, hbm⟩
      have hxy₀ : a < y₀ := by show a.val < b.val + 1; omega
      let u₀ : VU k := ⟨(a, y₀), hxy₀⟩
      have hne : u₀ ≠ rootU k := by
        intro h
        have hv : b.val + 1 = 1 := congrArg (fun x : VU k => x.val.2.val) h
        omega
      refine ⟨.inl ⟨u₀, hne⟩, ?_⟩
      have hlt : a.val + 1 < y₀.val := by dsimp only [y₀]; omega
      dsimp only [splitToEdgeParam, u₀]
      rw [dif_pos hlt]
      congr 1

private lemma card_EdgeParam_eq (k : ℕ) :
    Fintype.card (EdgeParam k) =
      Fintype.card {u : VU k // u ≠ rootU k} + Fintype.card (Face k) := by
  rw [← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.ofBijective _ (splitToEdgeParam_bijective k))).symm

private lemma combTree_isTree (k : ℕ) :
    letI := Classical.decRel (UGraph k).Adj
    let T₀ : Finset {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset} :=
      (Finset.univ : Finset {u : VU k // u ≠ rootU k}).image
        (fun u => epToEdgeU k (splitToEdgeParam k (.inl u)))
    (graphOfEdges (UGraph k) T₀).IsTree := by
  classical
  intro T₀
  let H := graphOfEdges (UGraph k) T₀
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hinj : Function.Injective (fun u : {u : VU k // u ≠ rootU k} =>
      epToEdgeU k (splitToEdgeParam k (.inl u))) :=
    (epToEdgeU_bijective k).1.comp ((splitToEdgeParam_bijective k).1.comp Sum.inl_injective)
  have hT₀_card : T₀.card = Fintype.card {u : VU k // u ≠ rootU k} := by
    dsimp only [T₀]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hV_card : Fintype.card (VU k) = Fintype.card {u : VU k // u ≠ rootU k} + 1 := by
    have hc : Fintype.card {u : VU k // u ≠ rootU k} =
        Fintype.card (VU k) - Fintype.card {u : VU k // u = rootU k} :=
      Fintype.card_subtype_compl (fun u : VU k => u = rootU k)
    have h1 : Fintype.card {u : VU k // u = rootU k} = 1 := Fintype.card_unique
    have hpos : 1 ≤ Fintype.card (VU k) := Fintype.card_pos_iff.mpr ⟨rootU k⟩
    rw [hc, h1]
    exact (Nat.sub_add_cancel hpos).symm
  have hcard_H : Nat.card H.edgeSet + 1 = Nat.card (VU k) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
      graphOfEdges_edgeFinset (UGraph k) T₀, Finset.card_map, hT₀_card, hV_card]
  let topRoot : VU k := ⟨(0, ⟨k + 1, by omega⟩), by show 0 < k + 1; omega⟩
  have hmem_comb_vert (a b : Fin (k + 2)) (hab : a.val < b.val) (hbm : b.val + 1 < k + 2) :
      H.Adj ⟨(a, b), hab⟩ ⟨(a, ⟨b.val + 1, hbm⟩), by show a.val < b.val + 1; omega⟩ := by
    rw [graphOfEdges_adj]
    let ep : EdgeParam k := .inr ⟨(a, b), ⟨hab, hbm⟩⟩
    let y₀ : Fin (k + 2) := ⟨b.val + 1, hbm⟩
    have hxy₀ : a < y₀ := by show a.val < b.val + 1; omega
    let u₀ : VU k := ⟨(a, y₀), hxy₀⟩
    have hne : u₀ ≠ rootU k := by
      intro h
      have hv : b.val + 1 = 1 := congrArg (fun x : VU k => x.val.2.val) h
      omega
    have hsplit : splitToEdgeParam k (.inl ⟨u₀, hne⟩) = ep := by
      have hlt : a.val + 1 < y₀.val := by dsimp only [y₀]; omega
      dsimp only [splitToEdgeParam, u₀]
      rw [dif_pos hlt]
      congr 1
    refine ⟨epToEdgeU k ep, ?_, rfl⟩
    dsimp only [T₀]
    exact Finset.mem_image.mpr ⟨⟨u₀, hne⟩, Finset.mem_univ _, by rw [hsplit]⟩
  have hmem_comb_top (x : ℕ) (hxk : x < k) :
      H.Adj ⟨(⟨x, by omega⟩, ⟨k + 1, by omega⟩), by show x < k + 1; omega⟩
            ⟨(⟨x + 1, by omega⟩, ⟨k + 1, by omega⟩), by show x + 1 < k + 1; omega⟩ := by
    rw [graphOfEdges_adj]
    let ep : EdgeParam k := .inl ⟨(⟨x, by omega⟩, ⟨k + 1, by omega⟩), by dsimp; omega⟩
    let x₀ : Fin (k + 2) := ⟨x + 1, by omega⟩
    let y₀ : Fin (k + 2) := ⟨x + 2, by omega⟩
    have hxy₀ : x₀ < y₀ := by show x + 1 < x + 2; omega
    let u₀ : VU k := ⟨(x₀, y₀), hxy₀⟩
    have hne : u₀ ≠ rootU k := by
      intro h
      have hv : x + 1 = 0 := congrArg (fun z : VU k => z.val.1.val) h
      omega
    have hsplit : splitToEdgeParam k (.inl ⟨u₀, hne⟩) = ep := by
      have hnot : ¬(x₀.val + 1 < y₀.val) := by dsimp only [x₀, y₀]; omega
      dsimp only [splitToEdgeParam, u₀]
      rw [dif_neg hnot]
      congr 1
    refine ⟨epToEdgeU k ep, ?_, rfl⟩
    dsimp only [T₀]
    exact Finset.mem_image.mpr ⟨⟨u₀, hne⟩, Finset.mem_univ _, by rw [hsplit]⟩
  have hclimb (d : ℕ) : ∀ (a b : Fin (k + 2)) (hab : a.val < b.val),
      k + 1 - b.val = d →
      H.Reachable ⟨(a, b), hab⟩
        ⟨(a, ⟨k + 1, by omega⟩), by have := b.isLt; show a.val < k + 1; omega⟩ := by
    induction d with
    | zero =>
      intro a b hab hd
      have hb_val : b.val = k + 1 := by have := b.isLt; omega
      have hb_eq : b = ⟨k + 1, by omega⟩ := Fin.ext hb_val
      have hu_eq : (⟨(a, b), hab⟩ : VU k) =
          ⟨(a, ⟨k + 1, by omega⟩), by have := b.isLt; show a.val < k + 1; omega⟩ :=
        Subtype.ext (Prod.ext rfl hb_eq)
      rw [hu_eq]
    | succ d ih =>
      intro a b hab hd
      have hbm : b.val + 1 < k + 2 := by omega
      let b' : Fin (k + 2) := ⟨b.val + 1, hbm⟩
      have hab' : a.val < b'.val := by dsimp only [b']; omega
      have hadj := hmem_comb_vert a b hab hbm
      have hih := ih a b' hab' (by dsimp only [b']; omega)
      exact hadj.reachable.trans hih
  have hspine (x : ℕ) : ∀ (hx : x ≤ k),
      H.Reachable ⟨(⟨x, by omega⟩, ⟨k + 1, by omega⟩), by show x < k + 1; omega⟩ topRoot := by
    induction x with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl topRoot
    | succ x ih =>
      intro hx
      exact (hmem_comb_top x (by omega)).symm.reachable.trans (ih (by omega))
  have hreach (u : VU k) : H.Reachable u topRoot := by
    rcases u with ⟨⟨a, b⟩, hab⟩
    have ha_le : a.val ≤ k := by have := b.isLt; have : a.val < b.val := hab; omega
    exact (hclimb (k + 1 - b.val) a b hab rfl).trans (hspine a.val ha_le)
  exact ⟨{ preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨topRoot⟩ },
    hcard_H⟩

private lemma ker_B_eq_range_C (k : ℕ) (z : EdgeParam k → ℚ)
    (hz : ∀ u : VU k,
      ∑ ep : EdgeParam k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * z ep = 0) :
    ∃ w : Face k → ℚ, ∀ ep : EdgeParam k, (∑ f : Face k, faceIncP k f ep * w f) = z ep := by
  classical
  let w : Face k → ℚ := fun f =>
    ∑ g : Face k, if g.val.1 = f.val.1 ∧ g.val.2 ≤ f.val.2 then z (eBotP k g) else 0
  refine ⟨w, ?_⟩
  have hw_bot (f₀ : Face k) : (∑ f : Face k, faceIncP k f (eBotP k f₀) * w f) = z (eBotP k f₀) := by
    have hbot_eq (f : Face k) : eBotP k f₀ = eBotP k f ↔ f = f₀ := by
      constructor
      · intro h
        have hp := Subtype.mk.inj (Sum.inl.inj h)
        have h1 := congrArg Fin.val (Prod.mk.inj hp).1
        have h2 := congrArg Fin.val (Prod.mk.inj hp).2
        dsimp only [eBotP] at h1 h2
        exact Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext (by omega)))
      · rintro rfl; rfl
    have hno_right (f : Face k) : eBotP k f₀ ≠ eRightP k f := fun h => by cases h
    have hno_left (f : Face k) : eBotP k f₀ ≠ eLeftP k f := fun h => by cases h
    simp only [faceIncP, hbot_eq, if_neg (hno_right _), if_neg (hno_left _), add_zero, sub_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    have hfirst : (∑ f : Face k, if f = f₀ then w f else 0) = w f₀ := by
      rw [Finset.sum_ite_eq' Finset.univ f₀, if_pos (Finset.mem_univ f₀)]
    rw [hfirst]
    rcases f₀ with ⟨⟨i₀, b₀⟩, hib₀⟩
    have hib₀_val : i₀.val < b₀.val := hib₀
    by_cases hstep : i₀.val + 1 < b₀.val
    · let b₁ : Fin k := ⟨b₀.val - 1, by have := b₀.isLt; omega⟩
      let f₁ : Face k := ⟨(i₀, b₁), by show i₀.val < b₀.val - 1; omega⟩
      have htop_eq (f : Face k) : eBotP k ⟨(i₀, b₀), hib₀⟩ = eTopP k f ↔ f = f₁ := by
        constructor
        · intro h
          have hp := Subtype.mk.inj (Sum.inl.inj h)
          have h1 := congrArg Fin.val (Prod.mk.inj hp).1
          have h2 := congrArg Fin.val (Prod.mk.inj hp).2
          dsimp only [eBotP, eTopP] at h1 h2
          exact Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext (by
            change f.val.2.val = b₀.val - 1; omega)))
        · rintro rfl
          dsimp only [eBotP, eTopP, f₁, b₁]
          congr 1
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact Fin.ext (by dsimp; omega)
      simp_rw [htop_eq]
      rw [Finset.sum_ite_eq' Finset.univ f₁, if_pos (Finset.mem_univ f₁)]
      dsimp only [w]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨(i₀, b₀), hib₀⟩]
      · have hnot_le : ¬(b₀ ≤ b₁) := by
          rw [Fin.le_iff_val_le_val]
          change ¬(b₀.val ≤ b₀.val - 1)
          omega
        simp [f₁, hnot_le]
      · intro g _ hg
        by_cases hgi : g.val.1 = i₀
        · by_cases hgb : g.val.2 ≤ b₀
          · have hne_b : g.val.2 ≠ b₀ := fun hb => hg (Subtype.ext (Prod.ext hgi hb))
            have hlt_b : g.val.2.val < b₀.val :=
              lt_of_le_of_ne (Fin.le_iff_val_le_val.mp hgb) (fun hv => hne_b (Fin.ext hv))
            have hgb₁ : g.val.2 ≤ b₁ := by
              rw [Fin.le_iff_val_le_val]
              dsimp only [b₁]
              omega
            simp [f₁, hgi, hgb, hgb₁]
          · have hnot₁ : ¬(g.val.2 ≤ b₁) := by
              intro hle₁
              apply hgb
              rw [Fin.le_iff_val_le_val] at hle₁ ⊢
              dsimp only [b₁] at hle₁
              omega
            simp [f₁, hgi, hgb, hnot₁]
        · simp [f₁, hgi]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
    · have hno_top (f : Face k) : eBotP k ⟨(i₀, b₀), hib₀⟩ ≠ eTopP k f := by
        intro h
        have hp := Subtype.mk.inj (Sum.inl.inj h)
        have h1 := congrArg Fin.val (Prod.mk.inj hp).1
        have h2 := congrArg Fin.val (Prod.mk.inj hp).2
        dsimp only [eBotP, eTopP] at h1 h2
        have hf : f.val.1.val < f.val.2.val := f.property
        omega
      simp_rw [if_neg (hno_top _)]
      rw [Finset.sum_const_zero, sub_zero]
      dsimp only [w]
      rw [Finset.sum_eq_single ⟨(i₀, b₀), hib₀⟩]
      · simp
      · intro g _ hg
        have hg_lt : g.val.1.val < g.val.2.val := g.property
        have hnot : ¬(g.val.1 = i₀ ∧ g.val.2 ≤ b₀) := by
          rintro ⟨h1, h2⟩
          rw [Fin.le_iff_val_le_val] at h2
          have hv1 := congrArg Fin.val h1
          have hb_eq : g.val.2 = b₀ := Fin.ext (by omega)
          exact hg (Subtype.ext (Prod.ext h1 hb_eq))
        rw [if_neg hnot]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
  let r : EdgeParam k → ℚ := fun ep => (∑ f : Face k, faceIncP k f ep * w f) - z ep
  suffices hr0 : ∀ ep : EdgeParam k, r ep = 0 by
    intro ep
    linarith [hr0 ep]
  have hr_ker (u : VU k) :
      ∑ ep : EdgeParam k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * r ep = 0 := by
    dsimp only [r]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hz u, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hmul : (∑ x : EdgeParam k,
        edgeInc (ordU k) (s(epTail k x, epHead k x)) u * (faceIncP k f x * w f)) =
        (∑ x : EdgeParam k,
          edgeInc (ordU k) (s(epTail k x, epHead k x)) u * faceIncP k f x) * w f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hmul, inc_mul_faceIncP_sum_zero k u f, zero_mul]
  let V' := {u : VU k // u ≠ rootU k}
  let T₀ : Finset {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset} :=
    (Finset.univ : Finset V').image (fun u => epToEdgeU k (splitToEdgeParam k (.inl u)))
  let H₀ := graphOfEdges (UGraph k) T₀
  have hH₀_tree : H₀.IsTree := combTree_isTree k
  have hinj_comb : Function.Injective (fun u : V' =>
      epToEdgeU k (splitToEdgeParam k (.inl u))) :=
    (epToEdgeU_bijective k).1.comp ((splitToEdgeParam_bijective k).1.comp Sum.inl_injective)
  let f_comb : V' → {e₀ : Sym2 (VU k) // e₀ ∈ H₀.edgeFinset} := fun u =>
    ⟨(epToEdgeU k (splitToEdgeParam k (.inl u))).val, by
      have hmT : epToEdgeU k (splitToEdgeParam k (.inl u)) ∈ T₀ :=
        Finset.mem_image_of_mem _ (Finset.mem_univ u)
      have hm : (epToEdgeU k (splitToEdgeParam k (.inl u))).val ∈
          T₀.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨_, hmT, rfl⟩
      exact (graphOfEdges_edgeFinset (UGraph k) T₀).symm ▸ hm⟩
  have hf_comb_bij : Function.Bijective f_comb := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u₁ u₂ h => ?_, ?_⟩
    · have hv : (epToEdgeU k (splitToEdgeParam k (.inl u₁))).val =
          (epToEdgeU k (splitToEdgeParam k (.inl u₂))).val :=
        congrArg (fun z : {e₀ : Sym2 (VU k) // e₀ ∈ H₀.edgeFinset} => z.val) h
      exact hinj_comb (Subtype.ext hv)
    · rw [Fintype.card_coe, graphOfEdges_edgeFinset (UGraph k) T₀, Finset.card_map]
      dsimp only [T₀]
      rw [Finset.card_image_of_injective _ hinj_comb, Finset.card_univ]
  let g_comb : V' ≃ {e₀ : Sym2 (VU k) // e₀ ∈ H₀.edgeFinset} :=
    Equiv.ofBijective f_comb hf_comb_bij
  let M_comb : Matrix V' V' ℚ :=
    Matrix.of fun x y => edgeInc (ordU k) (g_comb y).val x.val
  have hdet_sq : M_comb.det ^ 2 = 1 :=
    tree_inc_det_sq (Fintype.card V') (ordU k) (ordU_injective k) H₀ hH₀_tree (rootU k) rfl g_comb
  have hdet_ne : M_comb.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hdet_sq
    norm_num at hdet_sq
  let r_comb : V' → ℚ := fun y => r (splitToEdgeParam k (.inl y))
  have hmul_zero : M_comb *ᵥ r_comb = 0 := by
    ext x
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, M_comb, Matrix.of_apply, g_comb,
      Equiv.ofBijective_apply, f_comb, epToEdgeU, r_comb]
    have hfull := hr_ker x.val
    rw [← Equiv.sum_comp (Equiv.ofBijective _ (splitToEdgeParam_bijective k)),
      Fintype.sum_sum_type] at hfull
    simp only [Equiv.ofBijective_apply] at hfull
    have hright0 : (∑ f : Face k,
        edgeInc (ordU k) (s(epTail k (splitToEdgeParam k (.inr f)),
          epHead k (splitToEdgeParam k (.inr f)))) x.val *
          r (splitToEdgeParam k (.inr f))) = 0 := by
      refine Finset.sum_eq_zero fun f _ => ?_
      have hrf : r (splitToEdgeParam k (.inr f)) = 0 := by
        dsimp only [r, splitToEdgeParam]
        rw [hw_bot f, sub_self]
      rw [hrf, mul_zero]
    rw [hright0, add_zero] at hfull
    exact hfull
  have hr_comb0 : r_comb = 0 := by
    by_contra hne
    have h0 : M_comb.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨r_comb, hne, hmul_zero⟩
    exact hdet_ne h0
  intro ep
  obtain ⟨s, hs⟩ := (splitToEdgeParam_bijective k).2 ep
  rw [← hs]
  rcases s with (y | f)
  · exact congrFun hr_comb0 y
  · dsimp only [r, splitToEdgeParam]
    rw [hw_bot f, sub_self]

private lemma faceIncP_four_distinct (k : ℕ) (f : Face k) :
    eBotP k f ≠ eRightP k f ∧ eBotP k f ≠ eTopP k f ∧ eBotP k f ≠ eLeftP k f ∧
    eRightP k f ≠ eTopP k f ∧ eRightP k f ≠ eLeftP k f ∧ eTopP k f ≠ eLeftP k f := by
  refine ⟨fun h => Bool.noConfusion (congrArg Sum.isLeft h),
          ?_,
          fun h => Bool.noConfusion (congrArg Sum.isLeft h),
          fun h => Bool.noConfusion (congrArg Sum.isLeft h),
          ?_,
          fun h => Bool.noConfusion (congrArg Sum.isLeft h)⟩
  · intro h
    have hp := Subtype.mk.inj (Sum.inl.inj h)
    have h2 := congrArg Fin.val (Prod.mk.inj hp).2
    dsimp only [eBotP, eTopP] at h2
    omega
  · intro h
    have hp := Subtype.mk.inj (Sum.inr.inj h)
    have h1 := congrArg Fin.val (Prod.mk.inj hp).1
    dsimp only [eRightP, eLeftP] at h1
    omega

private lemma faceIncP_unique_of_sum_ne_zero (k : ℕ) (F' : Finset (Face k)) (ep : EdgeParam k)
    (hsum : (∑ f ∈ F', faceIncP k f ep) ≠ 0) :
    ∃ f₁ ∈ F', (faceIncP k f₁ ep = 1 ∨ faceIncP k f₁ ep = -1) ∧
      ∀ f ∈ F', f ≠ f₁ → faceIncP k f ep = 0 := by
  have hbot_inj : Function.Injective (eBotP k) := fun f₁ f₂ h =>
    Sum.inr.inj ((splitToEdgeParam_bijective k).1 h)
  have htop_inj : Function.Injective (eTopP k) := by
    intro f₁ f₂ h
    have hp := Subtype.mk.inj (Sum.inl.inj h)
    have h1 := congrArg Fin.val (Prod.mk.inj hp).1
    have h2 := congrArg Fin.val (Prod.mk.inj hp).2
    dsimp only [eTopP] at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
  have hleft_inj : Function.Injective (eLeftP k) := by
    intro f₁ f₂ h
    have hp := Subtype.mk.inj (Sum.inr.inj h)
    have h1 := congrArg Fin.val (Prod.mk.inj hp).1
    have h2 := congrArg Fin.val (Prod.mk.inj hp).2
    dsimp only [eLeftP] at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
  have hright_inj : Function.Injective (eRightP k) := by
    intro f₁ f₂ h
    have hp := Subtype.mk.inj (Sum.inr.inj h)
    have h1 := congrArg Fin.val (Prod.mk.inj hp).1
    have h2 := congrArg Fin.val (Prod.mk.inj hp).2
    dsimp only [eRightP] at h1 h2
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  rcases ep with (p | p)
  · have hval (f : Face k) :
        faceIncP k f (.inl p) =
          (if .inl p = eBotP k f then 1 else 0) - (if .inl p = eTopP k f then 1 else 0) := by
      have hnr : (.inl p : EdgeParam k) ≠ eRightP k f := fun h => by cases h
      have hnl : (.inl p : EdgeParam k) ≠ eLeftP k f := fun h => by cases h
      simp only [faceIncP, if_neg hnr, if_neg hnl, add_zero, sub_zero]
    by_cases h1 : ∃ f_a ∈ F', (.inl p : EdgeParam k) = eBotP k f_a
    · obtain ⟨f_a, hfa_mem, hfa_eq⟩ := h1
      by_cases h2 : ∃ f_b ∈ F', (.inl p : EdgeParam k) = eTopP k f_b
      · obtain ⟨f_b, hfb_mem, hfb_eq⟩ := h2
        exfalso
        apply hsum
        simp_rw [hval, Finset.sum_sub_distrib]
        have hs1 : (∑ f ∈ F', if (.inl p : EdgeParam k) = eBotP k f then (1 : ℚ) else 0) = 1 := by
          rw [Finset.sum_eq_single f_a]
          · rw [if_pos hfa_eq]
          · intro f _ hne
            have : (.inl p : EdgeParam k) ≠ eBotP k f := fun h => hne (hbot_inj (h.symm.trans hfa_eq))
            rw [if_neg this]
          · intro hm; exact False.elim (hm hfa_mem)
        have hs2 : (∑ f ∈ F', if (.inl p : EdgeParam k) = eTopP k f then (1 : ℚ) else 0) = 1 := by
          rw [Finset.sum_eq_single f_b]
          · rw [if_pos hfb_eq]
          · intro f _ hne
            have : (.inl p : EdgeParam k) ≠ eTopP k f := fun h => hne (htop_inj (h.symm.trans hfb_eq))
            rw [if_neg this]
          · intro hm; exact False.elim (hm hfb_mem)
        rw [hs1, hs2, sub_self]
      · refine ⟨f_a, hfa_mem, ?_, ?_⟩
        · left
          have hnot_top : (.inl p : EdgeParam k) ≠ eTopP k f_a := fun h => h2 ⟨f_a, hfa_mem, h⟩
          rw [hval, if_pos hfa_eq, if_neg hnot_top, sub_zero]
        · intro f hf hne
          have hnot_bot : (.inl p : EdgeParam k) ≠ eBotP k f :=
            fun h => hne (hbot_inj (h.symm.trans hfa_eq))
          have hnot_top : (.inl p : EdgeParam k) ≠ eTopP k f := fun h => h2 ⟨f, hf, h⟩
          rw [hval, if_neg hnot_bot, if_neg hnot_top, sub_self]
    · by_cases h2 : ∃ f_b ∈ F', (.inl p : EdgeParam k) = eTopP k f_b
      · obtain ⟨f_b, hfb_mem, hfb_eq⟩ := h2
        refine ⟨f_b, hfb_mem, ?_, ?_⟩
        · right
          have hnot_bot : (.inl p : EdgeParam k) ≠ eBotP k f_b := fun h => h1 ⟨f_b, hfb_mem, h⟩
          rw [hval, if_neg hnot_bot, if_pos hfb_eq, zero_sub]
        · intro f hf hne
          have hnot_bot : (.inl p : EdgeParam k) ≠ eBotP k f := fun h => h1 ⟨f, hf, h⟩
          have hnot_top : (.inl p : EdgeParam k) ≠ eTopP k f :=
            fun h => hne (htop_inj (h.symm.trans hfb_eq))
          rw [hval, if_neg hnot_bot, if_neg hnot_top, sub_self]
      · exfalso
        apply hsum
        refine Finset.sum_eq_zero fun f hf => ?_
        have hnot_bot : (.inl p : EdgeParam k) ≠ eBotP k f := fun h => h1 ⟨f, hf, h⟩
        have hnot_top : (.inl p : EdgeParam k) ≠ eTopP k f := fun h => h2 ⟨f, hf, h⟩
        rw [hval, if_neg hnot_bot, if_neg hnot_top, sub_self]
  · have hval (f : Face k) :
        faceIncP k f (.inr p) =
          (if .inr p = eRightP k f then 1 else 0) - (if .inr p = eLeftP k f then 1 else 0) := by
      have hnb : (.inr p : EdgeParam k) ≠ eBotP k f := fun h => by cases h
      have hnt : (.inr p : EdgeParam k) ≠ eTopP k f := fun h => by cases h
      simp only [faceIncP, if_neg hnb, if_neg hnt, zero_add, sub_zero]
    by_cases h1 : ∃ f_a ∈ F', (.inr p : EdgeParam k) = eRightP k f_a
    · obtain ⟨f_a, hfa_mem, hfa_eq⟩ := h1
      by_cases h2 : ∃ f_b ∈ F', (.inr p : EdgeParam k) = eLeftP k f_b
      · obtain ⟨f_b, hfb_mem, hfb_eq⟩ := h2
        exfalso
        apply hsum
        simp_rw [hval, Finset.sum_sub_distrib]
        have hs1 : (∑ f ∈ F', if (.inr p : EdgeParam k) = eRightP k f then (1 : ℚ) else 0) = 1 := by
          rw [Finset.sum_eq_single f_a]
          · rw [if_pos hfa_eq]
          · intro f _ hne
            have : (.inr p : EdgeParam k) ≠ eRightP k f :=
              fun h => hne (hright_inj (h.symm.trans hfa_eq))
            rw [if_neg this]
          · intro hm; exact False.elim (hm hfa_mem)
        have hs2 : (∑ f ∈ F', if (.inr p : EdgeParam k) = eLeftP k f then (1 : ℚ) else 0) = 1 := by
          rw [Finset.sum_eq_single f_b]
          · rw [if_pos hfb_eq]
          · intro f _ hne
            have : (.inr p : EdgeParam k) ≠ eLeftP k f :=
              fun h => hne (hleft_inj (h.symm.trans hfb_eq))
            rw [if_neg this]
          · intro hm; exact False.elim (hm hfb_mem)
        rw [hs1, hs2, sub_self]
      · refine ⟨f_a, hfa_mem, ?_, ?_⟩
        · left
          have hnot_left : (.inr p : EdgeParam k) ≠ eLeftP k f_a := fun h => h2 ⟨f_a, hfa_mem, h⟩
          rw [hval, if_pos hfa_eq, if_neg hnot_left, sub_zero]
        · intro f hf hne
          have hnot_right : (.inr p : EdgeParam k) ≠ eRightP k f :=
            fun h => hne (hright_inj (h.symm.trans hfa_eq))
          have hnot_left : (.inr p : EdgeParam k) ≠ eLeftP k f := fun h => h2 ⟨f, hf, h⟩
          rw [hval, if_neg hnot_right, if_neg hnot_left, sub_self]
    · by_cases h2 : ∃ f_b ∈ F', (.inr p : EdgeParam k) = eLeftP k f_b
      · obtain ⟨f_b, hfb_mem, hfb_eq⟩ := h2
        refine ⟨f_b, hfb_mem, ?_, ?_⟩
        · right
          have hnot_right : (.inr p : EdgeParam k) ≠ eRightP k f_b := fun h => h1 ⟨f_b, hfb_mem, h⟩
          rw [hval, if_neg hnot_right, if_pos hfb_eq, zero_sub]
        · intro f hf hne
          have hnot_right : (.inr p : EdgeParam k) ≠ eRightP k f := fun h => h1 ⟨f, hf, h⟩
          have hnot_left : (.inr p : EdgeParam k) ≠ eLeftP k f :=
            fun h => hne (hleft_inj (h.symm.trans hfb_eq))
          rw [hval, if_neg hnot_right, if_neg hnot_left, sub_self]
      · exfalso
        apply hsum
        refine Finset.sum_eq_zero fun f hf => ?_
        have hnot_right : (.inr p : EdgeParam k) ≠ eRightP k f := fun h => h1 ⟨f, hf, h⟩
        have hnot_left : (.inr p : EdgeParam k) ≠ eLeftP k f := fun h => h2 ⟨f, hf, h⟩
        rw [hval, if_neg hnot_right, if_neg hnot_left, sub_self]

private lemma sum_faceIncP_nonempty_ne_zero (k : ℕ) {F' : Finset (Face k)}
    (hF' : F'.Nonempty) :
    ∃ ep₀ : EdgeParam k, (∑ f ∈ F', faceIncP k f ep₀) ≠ 0 := by
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := Finset.exists_min_image F' (fun f : Face k => f.val.1.val) hF'
  refine ⟨eLeftP k f₀, ?_⟩
  have heval : (∑ f ∈ F', faceIncP k f (eLeftP k f₀)) = -1 := by
    rw [Finset.sum_eq_single f₀]
    · obtain ⟨_, _, _, _, hrl, _⟩ := faceIncP_four_distinct k f₀
      have hnb : eLeftP k f₀ ≠ eBotP k f₀ := fun h => by cases h
      have hnt : eLeftP k f₀ ≠ eTopP k f₀ := fun h => by cases h
      simp only [faceIncP, if_neg hnb, if_neg hrl.symm, if_neg hnt, ↓reduceIte]
      norm_num
    · intro f hf hne
      have hnb : eLeftP k f₀ ≠ eBotP k f := fun h => by cases h
      have hnt : eLeftP k f₀ ≠ eTopP k f := fun h => by cases h
      have hnr : eLeftP k f₀ ≠ eRightP k f := by
        intro h
        have hp := Subtype.mk.inj (Sum.inr.inj h)
        have h1 := congrArg Fin.val (Prod.mk.inj hp).1
        dsimp only [eLeftP, eRightP] at h1
        have hmin := hf₀_min f hf
        omega
      have hnl : eLeftP k f₀ ≠ eLeftP k f := by
        intro h
        have hp := Subtype.mk.inj (Sum.inr.inj h)
        have h1 := congrArg Fin.val (Prod.mk.inj hp).1
        have h2 := congrArg Fin.val (Prod.mk.inj hp).2
        dsimp only [eLeftP] at h1 h2
        exact hne (Subtype.ext (Prod.ext (Fin.ext h1.symm) (Fin.ext (by omega))))
      simp only [faceIncP, if_neg hnb, if_neg hnr, if_neg hnt, if_neg hnl]
      norm_num
    · intro hm
      exact False.elim (hm hf₀_mem)
  rw [heval]
  norm_num

private lemma dual_peel_det_sq (k : ℕ) (S : Finset (EdgeParam k))
    (hker : ∀ z : EdgeParam k → ℚ,
      (∀ ep ∈ S, z ep = 0) →
      (∀ u : VU k,
        ∑ ep : EdgeParam k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * z ep = 0) →
      ∀ ep : EdgeParam k, z ep = 0) :
    ∀ (d : ℕ) (F' : Finset (Face k)) (S' : Finset (EdgeParam k)),
      F'.card = d →
      S' ⊆ S →
      (∀ ep ∈ S, ep ∉ S' → ∀ f ∈ F', faceIncP k f ep = 0) →
      ∀ (g : F' ≃ S'),
        ((Matrix.of fun (f : F') (y : F') => faceIncP k f.val (g y).val).det) ^ 2 = 1
  | 0, F', _, hd, _, _, _ => by
      have : IsEmpty F' := by
        rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]
        exact hd
      simp [Matrix.det_isEmpty]
  | d + 1, F', S', hd, hS'_sub, hinv, g => by
      classical
      have hF'_ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨ep₀, hep₀⟩ := sum_faceIncP_nonempty_ne_zero k hF'_ne
      let z : EdgeParam k → ℚ := fun ep => ∑ f ∈ F', faceIncP k f ep
      have hz_ker (u : VU k) :
          ∑ ep : EdgeParam k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * z ep = 0 := by
        dsimp only [z]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun f _ => inc_mul_faceIncP_sum_zero k u f
      have hex_S : ∃ ep₁ ∈ S, z ep₁ ≠ 0 := by
        by_contra hnot
        push Not at hnot
        exact hep₀ (hker z hnot hz_ker ep₀)
      obtain ⟨ep₁, hep₁_S, hep₁_nz⟩ := hex_S
      have hep₁_S' : ep₁ ∈ S' := by
        by_contra hnot_S'
        apply hep₁_nz
        dsimp only [z]
        exact Finset.sum_eq_zero fun f hf => hinv ep₁ hep₁_S hnot_S' f hf
      obtain ⟨f₁, hf₁_F', hf₁_pm, hf₁_unique⟩ :=
        faceIncP_unique_of_sum_ne_zero k F' ep₁ hep₁_nz
      let f₁_sub : F' := ⟨f₁, hf₁_F'⟩
      let ep₁_sub : S' := ⟨ep₁, hep₁_S'⟩
      let y₁ : F' := g.symm ep₁_sub
      have hgy₁ : g y₁ = ep₁_sub := g.apply_symm_apply ep₁_sub
      let F'' := F'.erase f₁
      let S'' := S'.erase ep₁
      have hF''_card : F''.card = d := by
        dsimp only [F'']
        rw [Finset.card_erase_of_mem hf₁_F', hd]
        rfl
      have hS''_sub : S'' ⊆ S := (Finset.erase_subset ep₁ S').trans hS'_sub
      have hinv'' : ∀ ep ∈ S, ep ∉ S'' → ∀ f ∈ F'', faceIncP k f ep = 0 := by
        intro ep hep_S hep_not_S'' f hf_F''
        have hf_ne : f ≠ f₁ := (Finset.mem_erase.mp hf_F'').1
        have hf_F' : f ∈ F' := (Finset.mem_erase.mp hf_F'').2
        by_cases hep_eq : ep = ep₁
        · subst hep_eq
          exact hf₁_unique f hf_F' hf_ne
        · have hep_not_S' : ep ∉ S' := fun hs' => hep_not_S'' (Finset.mem_erase.mpr ⟨hep_eq, hs'⟩)
          exact hinv ep hep_S hep_not_S' f hf_F'
      let e_F : {x : F' // x ≠ f₁_sub} ≃ F'' :=
        { toFun := fun ⟨⟨f, hf⟩, hne⟩ =>
            ⟨f, Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hf⟩⟩
          invFun := fun ⟨f, hf⟩ =>
            ⟨⟨f, (Finset.mem_erase.mp hf).2⟩,
             fun h => (Finset.mem_erase.mp hf).1 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e_S : {x : F' // x ≠ y₁} ≃ S'' :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨(g x).val, Finset.mem_erase.mpr ⟨fun h => hx (g.injective (by
              rw [hgy₁]; exact Subtype.ext h)), (g x).property⟩⟩
          invFun := fun ⟨ep, hep⟩ =>
            ⟨g.symm ⟨ep, (Finset.mem_erase.mp hep).2⟩, fun h => by
              have h1 := congrArg (fun z : S' => z.val) (congrArg g h)
              simp only [Equiv.apply_symm_apply, hgy₁, ep₁_sub] at h1
              exact (Finset.mem_erase.mp hep).1 h1⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (g.symm_apply_apply x)
          right_inv := fun ⟨ep, hep⟩ =>
            Subtype.ext (congrArg (fun z : S' => z.val)
              (g.apply_symm_apply ⟨ep, (Finset.mem_erase.mp hep).2⟩)) }
      let g'' : F'' ≃ S'' := e_F.symm.trans ((Fintype.equivOfCardEq (by
        have h1 := Fintype.card_congr e_F
        have h2 := Fintype.card_congr e_S
        have hcF : Fintype.card F'' = Fintype.card S'' := by
          rw [Fintype.card_coe, Fintype.card_coe, hF''_card]
          have hSc : S'.card = F'.card := by
            have hc := Fintype.card_congr g
            rwa [Fintype.card_coe, Fintype.card_coe, eq_comm] at hc
          dsimp only [S'']
          rw [Finset.card_erase_of_mem hep₁_S', hSc, hd]
          rfl
        omega)).trans e_S)
      let M : Matrix F' F' ℚ := Matrix.of fun f y => faceIncP k f.val (g y).val
      change M.det ^ 2 = 1
      rw [← Matrix.det_transpose M]
      let er_sub : Fin d ≃ {x : F' // x ≠ y₁} :=
        (Fintype.equivFinOfCardEq (by
          have h1 := Fintype.card_congr e_S
          have hSc : S'.card = F'.card := by
            have hc := Fintype.card_congr g
            rwa [Fintype.card_coe, Fintype.card_coe, eq_comm] at hc
          have hcS : Fintype.card S'' = d := by
            rw [Fintype.card_coe]; dsimp only [S'']
            rw [Finset.card_erase_of_mem hep₁_S', hSc, hd]; rfl
          rwa [hcS] at h1)).symm
      let ec_sub : Fin d ≃ {x : F' // x ≠ f₁_sub} :=
        (Fintype.equivFinOfCardEq (by
          have h1 := Fintype.card_congr e_F
          rwa [Fintype.card_coe, hF''_card] at h1)).symm
      let e_row : Fin (d + 1) ≃ F' := equivInsertZero y₁ er_sub
      let e_col : Fin (d + 1) ≃ F' := equivInsertZero f₁_sub ec_sub
      have hsq_reidx : (Mᵀ.det) ^ 2 = ((Mᵀ.submatrix e_row e_col).det) ^ 2 := by
        have h1 : ((Mᵀ.submatrix e_row e_col).det) ^ 2 =
            ((Mᵀ.submatrix id (e_row.symm.trans e_col)).det) ^ 2 := by
          have heq : Mᵀ.submatrix e_row e_col =
              (Mᵀ.submatrix id (e_row.symm.trans e_col)).submatrix e_row e_row := by
            ext i j
            simp [Matrix.submatrix_apply]
          rw [heq, Matrix.det_submatrix_equiv_self]
        rw [h1]
        exact det_sq_eq_of_equiv Mᵀ (Equiv.refl F') (e_row.symm.trans e_col)
      rw [hsq_reidx]
      let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := Mᵀ.submatrix e_row e_col
      change A.det ^ 2 = 1
      have hrow0 : ∀ j : Fin d, A 0 j.succ = 0 := by
        intro j
        dsimp only [A, Matrix.submatrix_apply, Matrix.transpose_apply, M, Matrix.of_apply,
          e_row, e_col]
        rw [equivInsertZero_zero, equivInsertZero_succ, hgy₁]
        let x_col := ec_sub j
        exact hf₁_unique x_col.val.val x_col.val.property
          (fun h => x_col.property (Subtype.ext h))
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hsum_zero : (∑ j : Fin d, (-1 : ℚ) ^ (j.succ : ℕ) * A 0 j.succ *
          (A.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hrow0 j, mul_zero, zero_mul]
      rw [hsum_zero, add_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, mul_pow]
      have hA00_sq : (A 0 0) ^ 2 = 1 := by
        dsimp only [A, Matrix.submatrix_apply, Matrix.transpose_apply, M, Matrix.of_apply,
          e_row, e_col]
        rw [equivInsertZero_zero, equivInsertZero_zero, hgy₁]
        rcases hf₁_pm with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hA00_sq, one_mul]
      let M''_base : Matrix F'' S'' ℚ := Matrix.of fun f s => faceIncP k f.val s.val
      have hsub_eq : A.submatrix Fin.succ Fin.succ =
          (M''_base.submatrix id g'').transpose.submatrix
            (er_sub.trans (e_S.trans g''.symm)) (ec_sub.trans e_F) := by
        ext i j
        dsimp only [A, M''_base, Matrix.submatrix_apply, Matrix.transpose_apply, M,
          Matrix.of_apply, e_row, e_col, id_eq]
        rw [equivInsertZero_succ, equivInsertZero_succ]
        simp only [Equiv.trans_apply, g''.apply_symm_apply]
        rfl
      rw [hsub_eq]
      let ρ₁ : Fin d ≃ F'' := er_sub.trans (e_S.trans g''.symm)
      let ρ₂ : Fin d ≃ F'' := ec_sub.trans e_F
      let N'' := (M''_base.submatrix id g'').transpose
      have hsq2 : ((N''.submatrix ρ₁ ρ₂).det) ^ 2 = (N''.det) ^ 2 := by
        have h1 : ((N''.submatrix ρ₁ ρ₂).det) ^ 2 =
            ((N''.submatrix id (ρ₁.symm.trans ρ₂)).det) ^ 2 := by
          have heq : N''.submatrix ρ₁ ρ₂ =
              (N''.submatrix id (ρ₁.symm.trans ρ₂)).submatrix ρ₁ ρ₁ := by
            ext i j
            simp [Matrix.submatrix_apply]
          rw [heq, Matrix.det_submatrix_equiv_self]
        rw [h1]
        exact det_sq_eq_of_equiv N'' (ρ₁.symm.trans ρ₂) (Equiv.refl F'')
      rw [hsq2, Matrix.det_transpose]
      exact dual_peel_det_sq k S hker d F'' S'' hF''_card hS''_sub hinv'' g''

private noncomputable def dualLapℚ (k : ℕ) : Matrix (Face k) (Face k) ℚ :=
  let CT : Matrix (Face k) (EdgeParam k) ℚ := Matrix.of (faceIncP k)
  CT * CT.transpose

open Classical in
private lemma minorSq_B_UGraph (k : ℕ) :
    let V' := {u : VU k // u ≠ rootU k}
    let E := {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset}
    let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc (ordU k) e.val x.val
    ∀ (T : Finset E), T.card = Fintype.card V' →
      minorSq B T = if (graphOfEdges (UGraph k) T).IsTree then 1 else 0 := by
  classical
  intro V' E B T hTc
  by_cases htree : (graphOfEdges (UGraph k) T).IsTree
  · rw [if_pos htree]
    let H := graphOfEdges (UGraph k) T
    let g₀ : V' ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTc])
    rw [minorSq_eq_of_equiv B T g₀]
    let f_map : T → {e₀ : Sym2 (VU k) // e₀ ∈ H.edgeFinset} := fun s =>
      ⟨s.val.val, by
        have hm : s.val.val ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩ :=
          Finset.mem_map.mpr ⟨s.val, s.property, rfl⟩
        exact (graphOfEdges_edgeFinset (UGraph k) T).symm ▸ hm⟩
    have hf_bij : Function.Bijective f_map := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun s₁ s₂ h => ?_, ?_⟩
      · have hv : s₁.val.val = s₂.val.val :=
          congrArg (fun z : {e₀ : Sym2 (VU k) // e₀ ∈ H.edgeFinset} => z.val) h
        exact Subtype.ext (Subtype.ext hv)
      · rw [Fintype.card_coe, Fintype.card_coe, graphOfEdges_edgeFinset (UGraph k) T,
          Finset.card_map]
    let e_map : T ≃ {e₀ : Sym2 (VU k) // e₀ ∈ H.edgeFinset} :=
      Equiv.ofBijective f_map hf_bij
    have hmat_eq : B.submatrix id (fun i : V' => (g₀ i).val) =
        Matrix.of (fun (x y : V') => edgeInc (ordU k) ((g₀.trans e_map) y).val x.val) := by
      ext x y
      rfl
    rw [hmat_eq]
    exact tree_inc_det_sq (Fintype.card V') (ordU k) (ordU_injective k) H htree (rootU k) rfl
      (g₀.trans e_map)
  · rw [if_neg htree]
    exact minorSq_eq_zero_of_not_tree (ordU k) (ordU_injective k) (UGraph k) (rootU k) T hTc htree

set_option maxHeartbeats 400000 in
private lemma trees_UGraph_eq_dualLapℚ_det (k : ℕ) :
    (trees (UGraph k) : ℚ) = (dualLapℚ k).det := by
  classical
  let CT : Matrix (Face k) (EdgeParam k) ℚ := Matrix.of (faceIncP k)
  change (trees (UGraph k) : ℚ) = (CT * CT.transpose).det
  rw [det_mul_transpose_eq_sum_powersetCard CT]
  let V' := {u : VU k // u ≠ rootU k}
  let E := {e : Sym2 (VU k) // e ∈ (UGraph k).edgeFinset}
  let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc (ordU k) e.val x.val
  have hkirch := kirchhoff_general (UGraph k) (rootU k)
  dsimp only at hkirch
  have hlap : ((UGraph k).lapMatrix ℚ).submatrix (fun x : V' => x.val) (fun x : V' => x.val) =
      B * B.transpose := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, B,
      Matrix.of_apply, lapMatrix_eq_sum_edgeInc (ordU k) (ordU_injective k) (UGraph k) x.val y.val]
    exact (Finset.sum_coe_sort (UGraph k).edgeFinset
      (fun e => edgeInc (ordU k) e x.val * edgeInc (ordU k) e y.val)).symm
  rw [hkirch, hlap, det_mul_transpose_eq_sum_powersetCard B]
  let eU := equivEdgeU k
  let PF := (Finset.univ : Finset (EdgeParam k)).powersetCard (Fintype.card (Face k))
  let PV := (Finset.univ : Finset E).powersetCard (Fintype.card V')
  have hcard_EP : Fintype.card (EdgeParam k) = Fintype.card V' + Fintype.card (Face k) :=
    card_EdgeParam_eq k
  let complMap (S : Finset (EdgeParam k)) : Finset E :=
    (Finset.univ \ S).map eU.toEmbedding
  have hcompl_card {S : Finset (EdgeParam k)} (hS : S ∈ PF) :
      (complMap S).card = Fintype.card V' := by
    have hSc : S.card = Fintype.card (Face k) := (Finset.mem_powersetCard.mp hS).2
    dsimp only [complMap]
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      hcard_EP, hSc, Nat.add_sub_cancel]
  have hminor_CT (S : Finset (EdgeParam k)) (hS : S ∈ PF) :
      minorSq CT S = minorSq B (complMap S) := by
    have hTc : (complMap S).card = Fintype.card V' := hcompl_card hS
    rw [minorSq_B_UGraph k (complMap S) hTc]
    have hSc : S.card = Fintype.card (Face k) := (Finset.mem_powersetCard.mp hS).2
    let gS : Face k ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSc])
    let gT : V' ≃ complMap S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTc])
    by_cases htree : (graphOfEdges (UGraph k) (complMap S)).IsTree
    · rw [if_pos htree, minorSq_eq_of_equiv CT S gS]
      have hB_sq : ((B.submatrix id (fun i : V' => (gT i).val)).det) ^ 2 = 1 := by
        rw [← minorSq_eq_of_equiv B (complMap S) gT, minorSq_B_UGraph k (complMap S) hTc,
          if_pos htree]
      have hB_ne : (B.submatrix id (fun i : V' => (gT i).val)).det ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hB_sq; norm_num at hB_sq
      have hker : ∀ z : EdgeParam k → ℚ,
          (∀ ep ∈ S, z ep = 0) →
          (∀ u : VU k,
            ∑ ep : EdgeParam k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * z ep = 0) →
          ∀ ep : EdgeParam k, z ep = 0 := by
        intro z hzS hz_all
        let zT : V' → ℚ := fun j => z (eU.symm (gT j).val)
        have hmul0 : (B.submatrix id (fun i : V' => (gT i).val)) *ᵥ zT = 0 := by
          ext x
          simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, B,
            Matrix.of_apply, zT]
          have hall := hz_all x.val
          have hsub_sum :
              (∑ j : V', edgeInc (ordU k) (gT j).val.val x.val * z (eU.symm (gT j).val)) =
              ∑ ep ∈ Finset.univ \ S,
                edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val * z ep := by
            let bij : V' ≃ {ep : EdgeParam k // ep ∈ Finset.univ \ S} :=
              gT.trans
                { toFun := fun t =>
                    ⟨eU.symm t.val, by
                      obtain ⟨ep, hep, heq⟩ := Finset.mem_map.mp t.property
                      have : eU.symm t.val = ep := by
                        rw [← heq]; exact eU.symm_apply_apply ep
                      rwa [this]⟩
                  invFun := fun ep =>
                    ⟨eU ep.val, Finset.mem_map.mpr ⟨ep.val, ep.property, rfl⟩⟩
                  left_inv := fun t => Subtype.ext (eU.apply_symm_apply t.val)
                  right_inv := fun ep => Subtype.ext (eU.symm_apply_apply ep.val) }
            rw [← Finset.sum_coe_sort (Finset.univ \ S), ← Equiv.sum_comp bij]
            refine Finset.sum_congr rfl fun j _ => ?_
            have heU_eq : (gT j).val = epToEdgeU k (bij j).val := by
              change (gT j).val = eU (eU.symm (gT j).val)
              exact (eU.apply_symm_apply (gT j).val).symm
            have hsymm : eU.symm (epToEdgeU k (bij j).val) = (bij j).val :=
              eU.symm_apply_apply (bij j).val
            rw [heU_eq, hsymm]
            rfl
          rw [hsub_sum]
          rw [← Finset.sum_sdiff (Finset.subset_univ S)] at hall
          have hS0 : (∑ ep ∈ S,
              edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val * z ep) = 0 :=
            Finset.sum_eq_zero fun ep hep => by rw [hzS ep hep, mul_zero]
          rw [hS0, add_zero] at hall
          exact hall
        have hzT0 : zT = 0 := by
          by_contra hne
          exact hB_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨zT, hne, hmul0⟩)
        intro ep
        by_cases hep : ep ∈ S
        · exact hzS ep hep
        · have hmem_compl : eU ep ∈ complMap S :=
            Finset.mem_map.mpr ⟨ep, Finset.mem_sdiff.mpr ⟨Finset.mem_univ ep, hep⟩, rfl⟩
          let j₀ : V' := gT.symm ⟨eU ep, hmem_compl⟩
          have hj₀ := congrFun hzT0 j₀
          simp only [zT, j₀, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Pi.zero_apply] at hj₀
          exact hj₀
      let e_univ : {f : Face k // f ∈ (Finset.univ : Finset (Face k))} ≃ Face k :=
        Equiv.subtypeUnivEquiv Finset.mem_univ
      have hpeel := dual_peel_det_sq k S hker (Fintype.card (Face k)) Finset.univ S
        Finset.card_univ (Finset.Subset.refl S) (fun _ _ hnot => False.elim (hnot ‹_›))
        (e_univ.trans gS)
      let M_peel : Matrix {f : Face k // f ∈ (Finset.univ : Finset (Face k))}
          {f : Face k // f ∈ (Finset.univ : Finset (Face k))} ℚ :=
        Matrix.of fun f y => faceIncP k f.val ((e_univ.trans gS) y).val
      have hsub_eq : CT.submatrix id (fun i : Face k => (gS i).val) =
          M_peel.submatrix e_univ.symm e_univ.symm := by
        ext f y
        rfl
      rw [hsub_eq, Matrix.det_submatrix_equiv_self]
      exact hpeel
    · rw [if_neg htree, minorSq_eq_of_equiv CT S gS]
      have hB_sq : ((B.submatrix id (fun i : V' => (gT i).val)).det) ^ 2 = 0 := by
        rw [← minorSq_eq_of_equiv B (complMap S) gT, minorSq_B_UGraph k (complMap S) hTc,
          if_neg htree]
      have hB_det0 : (B.submatrix id (fun i : V' => (gT i).val)).det = 0 :=
        eq_zero_of_pow_eq_zero hB_sq
      obtain ⟨zT, hzT_ne, hzT_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB_det0
      let z : EdgeParam k → ℚ := fun ep =>
        if h : eU ep ∈ complMap S then zT (gT.symm ⟨eU ep, h⟩) else 0
      have hz_S : ∀ ep ∈ S, z ep = 0 := by
        intro ep hep
        have hnot : eU ep ∉ complMap S := by
          intro hm
          obtain ⟨ep', hep', heq⟩ := Finset.mem_map.mp hm
          have : ep' = ep := eU.injective heq
          subst this
          exact (Finset.mem_sdiff.mp hep').2 hep
        simp only [z, dif_neg hnot]
      have hz_ne : ∃ ep₀ : EdgeParam k, z ep₀ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        apply hzT_ne
        ext j
        have hmem : (gT j).val ∈ complMap S := (gT j).property
        let ep₀ := eU.symm (gT j).val
        have hz0 := hall0 ep₀
        have heU0 : eU ep₀ = (gT j).val := eU.apply_symm_apply _
        simp only [z, heU0, dif_pos hmem, Pi.zero_apply] at hz0 ⊢
        have hgt_eq : gT.symm ⟨(gT j).val, hmem⟩ = j := gT.symm_apply_apply j
        rwa [hgt_eq] at hz0
      have hz_V' (x : V') :
          ∑ ep : EdgeParam k,
            edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val * z ep = 0 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ S)]
        have hS0 : (∑ ep ∈ S,
            edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val * z ep) = 0 :=
          Finset.sum_eq_zero fun ep hep => by rw [hz_S ep hep, mul_zero]
        rw [hS0, add_zero]
        have hrow := congrFun hzT_mul x
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, B,
          Matrix.of_apply] at hrow
        let bij : V' ≃ {ep : EdgeParam k // ep ∈ Finset.univ \ S} :=
          gT.trans
            { toFun := fun t =>
                ⟨eU.symm t.val, by
                  obtain ⟨ep, hep, heq⟩ := Finset.mem_map.mp t.property
                  have : eU.symm t.val = ep := by rw [← heq]; exact eU.symm_apply_apply ep
                  rwa [this]⟩
              invFun := fun ep =>
                ⟨eU ep.val, Finset.mem_map.mpr ⟨ep.val, ep.property, rfl⟩⟩
              left_inv := fun t => Subtype.ext (eU.apply_symm_apply t.val)
              right_inv := fun ep => Subtype.ext (eU.symm_apply_apply ep.val) }
        rw [← Finset.sum_coe_sort (Finset.univ \ S), ← Equiv.sum_comp bij, ← hrow]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heU_eq : (gT j).val = epToEdgeU k (bij j).val := by
          change (gT j).val = eU (eU.symm (gT j).val)
          exact (eU.apply_symm_apply (gT j).val).symm
        have hmem_j : eU (bij j).val ∈ complMap S := by
          change eU (eU.symm (gT j).val) ∈ complMap S
          rw [eU.apply_symm_apply]
          exact (gT j).property
        have hz_eval : z (bij j).val = zT j := by
          simp only [z, dif_pos hmem_j]
          congr 1
          apply gT.injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          change eU (eU.symm (gT j).val) = (gT j).val
          exact eU.apply_symm_apply _
        rw [hz_eval, heU_eq]
        rfl
      have hz_all (u : VU k) :
          ∑ ep : EdgeParam k,
            edgeInc (ordU k) (s(epTail k ep, epHead k ep)) u * z ep = 0 := by
        by_cases hu : u = rootU k
        · subst hu
          have hcol_zero (ep : EdgeParam k) :
              edgeInc (ordU k) (s(epTail k ep, epHead k ep)) (rootU k) =
                -(∑ x : V', edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val) := by
            have htot : (∑ v : VU k, edgeInc (ordU k) (s(epTail k ep, epHead k ep)) v) = 0 := by
              simp_rw [edgeInc_epToEdgeU, Finset.sum_sub_distrib, Finset.sum_ite_eq',
                Finset.mem_univ, if_true, sub_self]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (rootU k))] at htot
            have herase : (∑ v ∈ Finset.univ.erase (rootU k),
                edgeInc (ordU k) (s(epTail k ep, epHead k ep)) v) =
                ∑ x : V', edgeInc (ordU k) (s(epTail k ep, epHead k ep)) x.val := by
              rw [← Finset.sum_subtype (Finset.univ.erase (rootU k))
                (fun v => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ v)))
                (fun v => edgeInc (ordU k) (s(epTail k ep, epHead k ep)) v)]
            rw [herase] at htot
            linarith
          simp_rw [hcol_zero, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [hz_V', Finset.sum_const_zero, neg_zero]
        · exact hz_V' ⟨u, hu⟩
      obtain ⟨w, hw⟩ := ker_B_eq_range_C k z hz_all
      have hw_ne : w ≠ 0 := by
        intro hw0
        obtain ⟨ep₀, hep₀⟩ := hz_ne
        have h0 := hw ep₀
        rw [hw0] at h0
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
        exact hep₀ h0.symm
      let M_S := CT.submatrix id (fun i : Face k => (gS i).val)
      suffices hdet0 : M_S.det = 0 by
        change M_S.det ^ 2 = 0
        rw [hdet0, zero_pow (by norm_num)]
      rw [← Matrix.det_transpose]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨w, hw_ne, ?_⟩
      ext y
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_S,
        Matrix.submatrix_apply, id_eq, CT, Matrix.of_apply]
      rw [hw (gS y).val]
      exact hz_S (gS y).val (gS y).property
  symm
  refine Finset.sum_bij (fun S _ => complMap S) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcompl_card hS⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hmap : Finset.univ \ S₁ = Finset.univ \ S₂ := by
      ext ep
      have hm : eU ep ∈ complMap S₁ ↔ eU ep ∈ complMap S₂ := by rw [heq]
      simpa only [complMap, Finset.mem_map_equiv, Equiv.symm_apply_apply] using hm
    ext ep
    have hm : ep ∈ Finset.univ \ S₁ ↔ ep ∈ Finset.univ \ S₂ := by rw [hmap]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_iff_not] at hm
    exact hm
  · intro T hT
    have hTc : T.card = Fintype.card V' := (Finset.mem_powersetCard.mp hT).2
    let T_ep : Finset (EdgeParam k) := T.map eU.symm.toEmbedding
    let S : Finset (EdgeParam k) := Finset.univ \ T_ep
    have hS_mem : S ∈ PF := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      dsimp only [S, T_ep]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
        hcard_EP, hTc, Nat.add_sub_cancel_left]
    refine ⟨S, hS_mem, ?_⟩
    ext e
    simp only [complMap, S, T_ep, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨ep, hep, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hep
      obtain ⟨e', he'T, rfl⟩ := Finset.mem_map.mp hep
      simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using he'T
    · intro heT
      refine ⟨eU.symm e, ?_, eU.apply_symm_apply e⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact Finset.mem_map.mpr ⟨e, heT, rfl⟩
  · intro S hS
    exact hminor_CT S hS

private noncomputable def dirLap (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  letI := Classical.decRel (pathAdj k)
  Matrix.of fun x y => if x = y then 2 else if pathAdj k x y then -1 else 0

private lemma dualLapℚ_cast_eq_kron_dirLap (k : ℕ) (p q : Face k) :
    ((dualLapℚ k p q : ℚ) : ℝ) =
      dirLap k p.val.1 q.val.1 * (if p.val.2 = q.val.2 then 1 else 0) +
      (if p.val.1 = q.val.1 then 1 else 0) * dirLap k p.val.2 q.val.2 := by
  classical
  have hsum : dualLapℚ k p q =
      faceIncP k q (eBotP k p) + faceIncP k q (eRightP k p) -
      faceIncP k q (eTopP k p) - faceIncP k q (eLeftP k p) := by
    simp only [dualLapℚ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    conv_lhs =>
      arg 2; ext ep
      rw [faceIncP]
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsum]
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨hbr, hbt, hbl, hrt, hrl, htl⟩ := faceIncP_four_distinct k p
    have h1 : faceIncP k p (eBotP k p) = 1 := by
      simp [faceIncP, hbr, hbt, hbl]
    have h2 : faceIncP k p (eRightP k p) = 1 := by
      simp [faceIncP, hbr.symm, hrt, hrl]
    have h3 : faceIncP k p (eTopP k p) = -1 := by
      simp [faceIncP, hbt.symm, hrt.symm, htl]
    have h4 : faceIncP k p (eLeftP k p) = -1 := by
      simp [faceIncP, hbl.symm, hrl.symm, htl.symm]
    rw [h1, h2, h3, h4]
    simp [dirLap]
    norm_num
  · have hbot_ne : eBotP k p ≠ eBotP k q := fun h =>
      hpq (Sum.inr.inj ((splitToEdgeParam_bijective k).1 h))
    have htop_ne : eTopP k p ≠ eTopP k q := by
      intro h
      have hp0 := Subtype.mk.inj (Sum.inl.inj h)
      have h1 := congrArg Fin.val (Prod.mk.inj hp0).1
      have h2 := congrArg Fin.val (Prod.mk.inj hp0).2
      dsimp only [eTopP] at h1 h2
      exact hpq (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega))))
    have hleft_ne : eLeftP k p ≠ eLeftP k q := by
      intro h
      have hp0 := Subtype.mk.inj (Sum.inr.inj h)
      have h1 := congrArg Fin.val (Prod.mk.inj hp0).1
      have h2 := congrArg Fin.val (Prod.mk.inj hp0).2
      dsimp only [eLeftP] at h1 h2
      exact hpq (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (by omega))))
    have hright_ne : eRightP k p ≠ eRightP k q := by
      intro h
      have hp0 := Subtype.mk.inj (Sum.inr.inj h)
      have h1 := congrArg Fin.val (Prod.mk.inj hp0).1
      have h2 := congrArg Fin.val (Prod.mk.inj hp0).2
      dsimp only [eRightP] at h1 h2
      exact hpq (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    have h1 : faceIncP k q (eBotP k p) = if eBotP k p = eTopP k q then -1 else 0 := by
      have hnr : eBotP k p ≠ eRightP k q := fun h => by cases h
      have hnl : eBotP k p ≠ eLeftP k q := fun h => by cases h
      simp only [faceIncP, if_neg hbot_ne, if_neg hnr, if_neg hnl]
      split_ifs <;> norm_num
    have h2 : faceIncP k q (eRightP k p) = if eRightP k p = eLeftP k q then -1 else 0 := by
      have hnb : eRightP k p ≠ eBotP k q := fun h => by cases h
      have hnt : eRightP k p ≠ eTopP k q := fun h => by cases h
      simp only [faceIncP, if_neg hnb, if_neg hright_ne, if_neg hnt]
      split_ifs <;> norm_num
    have h3 : faceIncP k q (eTopP k p) = if eTopP k p = eBotP k q then 1 else 0 := by
      have hnr : eTopP k p ≠ eRightP k q := fun h => by cases h
      have hnl : eTopP k p ≠ eLeftP k q := fun h => by cases h
      simp only [faceIncP, if_neg hnr, if_neg htop_ne, if_neg hnl]
      split_ifs <;> norm_num
    have h4 : faceIncP k q (eLeftP k p) = if eLeftP k p = eRightP k q then 1 else 0 := by
      have hnb : eLeftP k p ≠ eBotP k q := fun h => by cases h
      have hnt : eLeftP k p ≠ eTopP k q := fun h => by cases h
      simp only [faceIncP, if_neg hnb, if_neg hnt, if_neg hleft_ne]
      split_ifs <;> norm_num
    rw [h1, h2, h3, h4]
    have hbt_iff (p' q' : Face k) :
        eBotP k p' = eTopP k q' ↔ p'.val.1 = q'.val.1 ∧ q'.val.2.val + 1 = p'.val.2.val := by
      constructor
      · intro h
        have hp0 := Subtype.mk.inj (Sum.inl.inj h)
        have v1 := congrArg Fin.val (Prod.mk.inj hp0).1
        have v2 := congrArg Fin.val (Prod.mk.inj hp0).2
        dsimp only [eBotP, eTopP] at v1 v2
        exact ⟨Fin.ext v1, by omega⟩
      · rintro ⟨h1, h2⟩
        have hv1 : p'.val.1.val = q'.val.1.val := congrArg Fin.val h1
        dsimp only [eBotP, eTopP]
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact Fin.ext hv1
        · exact Fin.ext (by dsimp; omega)
    have htb_iff : eTopP k p = eBotP k q ↔ p.val.1 = q.val.1 ∧ p.val.2.val + 1 = q.val.2.val := by
      rw [eq_comm, hbt_iff q p, and_congr_left_iff]
      intro _; exact eq_comm
    have hrl_iff (p' q' : Face k) :
        eRightP k p' = eLeftP k q' ↔ p'.val.1.val + 1 = q'.val.1.val ∧ p'.val.2 = q'.val.2 := by
      constructor
      · intro h
        have hp0 := Subtype.mk.inj (Sum.inr.inj h)
        have v1 := congrArg Fin.val (Prod.mk.inj hp0).1
        have v2 := congrArg Fin.val (Prod.mk.inj hp0).2
        dsimp only [eRightP, eLeftP] at v1 v2
        exact ⟨v1, Fin.ext (by omega)⟩
      · rintro ⟨h1, h2⟩
        have hv2 : p'.val.2.val = q'.val.2.val := congrArg Fin.val h2
        dsimp only [eRightP, eLeftP]
        congr 1; apply Subtype.ext; apply Prod.ext
        · exact Fin.ext h1
        · exact Fin.ext (by dsimp; omega)
    have hlr_iff : eLeftP k p = eRightP k q ↔ q.val.1.val + 1 = p.val.1.val ∧ p.val.2 = q.val.2 := by
      rw [eq_comm, hrl_iff q p, and_congr_right_iff]
      intro _; exact eq_comm
    simp only [hbt_iff p q, htb_iff, hrl_iff p q, hlr_iff, dirLap, Matrix.of_apply, pathAdj]
    by_cases hfst : p.val.1 = q.val.1
    · have hsnd : p.val.2 ≠ q.val.2 := fun hs => hpq (Subtype.ext (Prod.ext hfst hs))
      simp only [hfst, hsnd, true_and, ↓reduceIte, mul_zero, one_mul, zero_add]
      by_cases hb1 : p.val.2.val + 1 = q.val.2.val
      · have hb2 : ¬(q.val.2.val + 1 = p.val.2.val) := by omega
        simp [hb1, hb2]
      · by_cases hb2 : q.val.2.val + 1 = p.val.2.val
        · simp [hb1, hb2]
        · simp [hb1, hb2]
    · by_cases hsnd : p.val.2 = q.val.2
      · simp only [hfst, hsnd, and_true, false_and, ↓reduceIte, mul_one, zero_mul, add_zero]
        by_cases ha1 : p.val.1.val + 1 = q.val.1.val
        · have ha2 : ¬(q.val.1.val + 1 = p.val.1.val) := by omega
          simp [ha1, ha2]
        · by_cases ha2 : q.val.1.val + 1 = p.val.1.val
          · simp [ha1, ha2]
          · simp [ha1, ha2]
      · simp [hfst, hsnd]

private lemma sum_cos_dir_grid {k q : ℕ} (hq0 : 0 < q) (hq2 : q < 2 * (k + 1)) :
    ∑ x : Fin k,
      Real.cos (Real.pi * (q : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      -(((-1 : ℝ) ^ q + 1) / 2) := by
  let m₁ := k + 1
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by dsimp only [m₁]; positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  let β : ℝ := Real.pi * (q : ℝ) / (2 * (m₁ : ℝ))
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_lt : β < Real.pi := by
    dsimp only [β, m₁] at *
    rw [div_lt_iff₀ (by positivity)]
    have hlt : (q : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hq2
    nlinarith [Real.pi_pos]
  have hsin_ne : 2 * Real.sin β ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt).ne'
  have htele (n : ℕ) :
      2 * Real.sin β *
        Real.cos (Real.pi * (q : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      Real.sin (β * (2 * ((n + 1 : ℕ) : ℝ) + 1)) - Real.sin (β * (2 * (n : ℝ) + 1)) := by
    have h1 : β * (2 * ((n + 1 : ℕ) : ℝ) + 1) =
        (Real.pi * (q : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + β := by
      dsimp only [β, m₁]
      have hm1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hm1_ne ⊢
      field_simp [hm1_ne]
    have h2 : β * (2 * (n : ℝ) + 1) =
        (Real.pi * (q : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) - β := by
      dsimp only [β, m₁]
      have hm1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hm1_ne ⊢
      field_simp [hm1_ne]
      ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  suffices hmul :
      2 * Real.sin β *
        (∑ x : Fin k,
          Real.cos (Real.pi * (q : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
      2 * Real.sin β * (-(((-1 : ℝ) ^ q + 1) / 2)) from
    mul_left_cancel₀ hsin_ne hmul
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    Real.cos (Real.pi * (q : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) k]
  rw [Finset.mul_sum]
  simp_rw [htele]
  rw [Finset.sum_range_sub (fun n : ℕ => Real.sin (β * (2 * (n : ℝ) + 1))) k]
  have h0 : β * (2 * ((0 : ℕ) : ℝ) + 1) = β := by push_cast; ring
  have hend : β * (2 * (k : ℝ) + 1) = (q : ℝ) * Real.pi - β := by
    dsimp only [β, m₁]
    have hm1_eq : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1_eq ⊢
    field_simp [hm1_eq]
    ring
  rw [h0, hend, Real.sin_nat_mul_pi_sub]
  ring

private noncomputable def uDst (k : ℕ) (r x : Fin k) : ℝ :=
  Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) *
    Real.sin (Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))

private noncomputable def muDir (k : ℕ) (r : Fin k) : ℝ :=
  2 - 2 * Real.cos (Real.pi * ((r.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))

private lemma uDst_orthonormal (k : ℕ) (r s : Fin k) :
    (∑ x : Fin k, uDst k r x * uDst k s x) = if r = s then 1 else 0 := by
  let qDiff : ℕ := if s.val ≤ r.val then r.val - s.val else s.val - r.val
  let qSum : ℕ := r.val + s.val + 2
  have hprod_sin (x : Fin k) :
      Real.sin (Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((s.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) =
      (Real.cos (Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) -
       Real.cos (Real.pi * (qSum : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) / 2 := by
    let A := Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    let B := Real.pi * ((s.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hAB : Real.sin A * Real.sin B = (Real.cos (A - B) - Real.cos (A + B)) / 2 := by
      rw [Real.cos_sub, Real.cos_add]; ring
    change Real.sin A * Real.sin B = _
    rw [hAB]
    have hplus : A + B =
        Real.pi * (qSum : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      dsimp only [A, B, qSum]; push_cast; ring
    have hminus : Real.cos (A - B) =
        Real.cos (Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      by_cases hle : s.val ≤ r.val
      · have hq : (qDiff : ℝ) = (r.val : ℝ) - (s.val : ℝ) := by
          dsimp only [qDiff]; rw [if_pos hle, Nat.cast_sub hle]
        have harg : A - B =
            Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          dsimp only [A, B]; rw [hq]; push_cast; ring
        rw [harg]
      · have hle' : r.val ≤ s.val := Nat.le_of_not_le hle
        have hq : (qDiff : ℝ) = (s.val : ℝ) - (r.val : ℝ) := by
          dsimp only [qDiff]; rw [if_neg hle, Nat.cast_sub hle']
        have harg : A - B =
            -(Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          dsimp only [A, B]; rw [hq]; push_cast; ring
        rw [harg, Real.cos_neg]
    rw [hplus, hminus]
  have hsq : Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) =
      2 / ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hpull : (∑ x : Fin k, uDst k r x * uDst k s x) =
      (1 / ((k + 1 : ℕ) : ℝ)) *
        ((∑ x : Fin k,
            Real.cos (Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) -
         (∑ x : Fin k,
            Real.cos (Real.pi * (qSum : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [uDst]
    have hmul :
        Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) *
          Real.sin (Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
        (Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) *
          Real.sin (Real.pi * ((s.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
        (Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((k + 1 : ℕ) : ℝ))) *
          (Real.sin (Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
           Real.sin (Real.pi * ((s.val + 1 : ℕ) : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
      ring
    rw [hmul, hsq, hprod_sin x]
    have hm1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1_ne]
  rw [hpull]
  have hr_lt : r.val < k := r.isLt
  have hs_lt : s.val < k := s.isLt
  have hqs_pos : 0 < qSum := by dsimp only [qSum]; omega
  have hqs_lt : qSum < 2 * (k + 1) := by dsimp only [qSum]; omega
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl]
    have hqd0 : qDiff = 0 := by dsimp only [qDiff]; simp
    have hsum_d : (∑ x : Fin k,
        Real.cos (Real.pi * (qDiff : ℝ) * ((x.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
        (k : ℝ) := by
      rw [hqd0]; simp
    have hqs_even : (-1 : ℝ) ^ qSum = 1 := by
      have h2 : qSum = 2 * (r.val + 1) := by dsimp only [qSum]; omega
      rw [h2, pow_mul]
      norm_num
    rw [hsum_d, sum_cos_dir_grid hqs_pos hqs_lt, hqs_even]
    have hm1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hm1_ne ⊢
    field_simp [hm1_ne]
    ring
  · rw [if_neg hrs]
    have hne_val : r.val ≠ s.val := fun h => hrs (Fin.ext h)
    have hqd_pos : 0 < qDiff := by dsimp only [qDiff]; split_ifs <;> omega
    have hqd_lt : qDiff < 2 * (k + 1) := by dsimp only [qDiff]; split_ifs <;> omega
    have hpar : ∃ t : ℕ, qSum = qDiff + 2 * t := by
      by_cases hle : s.val ≤ r.val
      · exact ⟨s.val + 1, by dsimp only [qSum, qDiff]; rw [if_pos hle]; omega⟩
      · exact ⟨r.val + 1, by dsimp only [qSum, qDiff]; rw [if_neg hle]; omega⟩
    obtain ⟨t, ht⟩ := hpar
    have hpow_eq : (-1 : ℝ) ^ qSum = (-1 : ℝ) ^ qDiff := by
      rw [ht, pow_add, pow_mul]
      norm_num
    rw [sum_cos_dir_grid hqd_pos hqd_lt, sum_cos_dir_grid hqs_pos hqs_lt, hpow_eq,
      sub_self, mul_zero]

private lemma dirLap_mulVec_uDst (k : ℕ) (r x : Fin k) :
    (∑ y : Fin k, dirLap k x y * uDst k r y) = muDir k r * uDst k r x := by
  classical
  have hk_pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _) x.isLt
  let uExt (t : ℕ) : ℝ :=
    Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) *
      Real.sin (Real.pi * ((r.val + 1 : ℕ) : ℝ) * (t : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hu_eq (y : Fin k) : uDst k r y = uExt (y.val + 1) := rfl
  have hu0 : uExt 0 = 0 := by simp [uExt]
  have huk1 : uExt (k + 1) = 0 := by
    dsimp only [uExt]
    have hm1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have harg : Real.pi * ((r.val + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
        ((r.val + 1 : ℕ) : ℝ) * Real.pi := by
      field_simp [hm1_ne]
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  have hsplit_adj (y : Fin k) :
      dirLap k x y =
        (if x = y then 2 else 0) -
        (if y.val + 1 = x.val then 1 else 0) -
        (if x.val + 1 = y.val then 1 else 0) := by
    dsimp only [dirLap, Matrix.of_apply, pathAdj]
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [if_neg hxy, if_neg hxy]
      by_cases h1 : y.val + 1 = x.val
      · have h2 : ¬(x.val + 1 = y.val) := by omega
        simp [h1, h2]
      · by_cases h2 : x.val + 1 = y.val
        · simp [h1, h2]
        · simp [h1, h2]
  simp_rw [hsplit_adj, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  have hs0 : (∑ y : Fin k, if x = y then 2 * uDst k r y else 0) = 2 * uExt (x.val + 1) := by
    rw [Finset.sum_ite_eq Finset.univ x (fun y => 2 * uDst k r y), if_pos (Finset.mem_univ x)]
    rfl
  have hs1 : (∑ y : Fin k, if y.val + 1 = x.val then uDst k r y else 0) = uExt x.val := by
    by_cases hx0 : x.val = 0
    · rw [hx0, hu0]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hn : ¬(y.val + 1 = 0) := by omega
      rw [if_neg hn]
    · let y₀ : Fin k := ⟨x.val - 1, by have := x.isLt; omega⟩
      rw [Finset.sum_eq_single y₀]
      · have hy0 : y₀.val + 1 = x.val := by dsimp only [y₀]; omega
        rw [if_pos hy0, hu_eq y₀, hy0]
      · intro y _ hne
        have hn : ¬(y.val + 1 = x.val) := fun h => hne (Fin.ext (by dsimp only [y₀]; omega))
        rw [if_neg hn]
      · intro hm; exact False.elim (hm (Finset.mem_univ y₀))
  have hs2 : (∑ y : Fin k, if x.val + 1 = y.val then uDst k r y else 0) = uExt (x.val + 2) := by
    by_cases hxk : x.val + 1 < k
    · let y₂ : Fin k := ⟨x.val + 1, hxk⟩
      rw [Finset.sum_eq_single y₂]
      · have hy2 : x.val + 1 = y₂.val := rfl
        rw [if_pos hy2, hu_eq y₂]
      · intro y _ hne
        have hn : ¬(x.val + 1 = y.val) := fun h => hne (Fin.ext h.symm)
        rw [if_neg hn]
      · intro hm; exact False.elim (hm (Finset.mem_univ y₂))
    · have hx_last : x.val + 1 = k := by have := x.isLt; omega
      have hx2 : x.val + 2 = k + 1 := by omega
      rw [hx2, huk1]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hn : ¬(x.val + 1 = y.val) := by have := y.isLt; omega
      rw [if_neg hn]
  rw [hs0, hs1, hs2, hu_eq x]
  let φ : ℝ := Real.pi * ((r.val + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
  let A : ℝ := φ * ((x.val + 1 : ℕ) : ℝ)
  have hmu : muDir k r = 2 - 2 * Real.cos φ := rfl
  have he1 : uExt (x.val + 1) = Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) * Real.sin A := by
    dsimp only [uExt, A, φ]; congr 2; ring
  have he0 : uExt x.val = Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) * Real.sin (A - φ) := by
    dsimp only [uExt, A, φ]; congr 2; push_cast; ring
  have he2 : uExt (x.val + 2) = Real.sqrt (2 / ((k + 1 : ℕ) : ℝ)) * Real.sin (A + φ) := by
    dsimp only [uExt, A, φ]; congr 2
    have h2 : ((x.val + 2 : ℕ) : ℝ) = ((x.val + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h2]; ring
  rw [hmu, he1, he0, he2, Real.sin_sub, Real.sin_add]
  ring

private noncomputable def wedgeDir (k : ℕ) (q : Face k) (x y : Fin k) : ℝ :=
  uDst k q.val.1 x * uDst k q.val.2 y - uDst k q.val.1 y * uDst k q.val.2 x

private lemma wedgeDir_orthonormal (k : ℕ) :
    let W : Matrix (Face k) (Face k) ℝ := Matrix.of fun p q => wedgeDir k q p.val.1 p.val.2
    W.transpose * W = 1 := by
  classical
  intro W
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply, Matrix.one_apply]
  have hdouble :
      2 * (∑ p : Face k, wedgeDir k q₁ p.val.1 p.val.2 * wedgeDir k q₂ p.val.1 p.val.2) =
        ∑ x : Fin k, ∑ y : Fin k, wedgeDir k q₁ x y * wedgeDir k q₂ x y := by
    have hsum_sub :
        (∑ p : Face k, wedgeDir k q₁ p.val.1 p.val.2 * wedgeDir k q₂ p.val.1 p.val.2) =
          ∑ x : Fin k, ∑ y : Fin k,
            if x < y then wedgeDir k q₁ x y * wedgeDir k q₂ x y else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
        (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun p => wedgeDir k q₁ p.1 p.2 * wedgeDir k q₂ p.1 p.2)]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hswap :
        (∑ x : Fin k, ∑ y : Fin k,
          if x < y then wedgeDir k q₁ x y * wedgeDir k q₂ x y else 0) =
        (∑ x : Fin k, ∑ y : Fin k,
          if y < x then wedgeDir k q₁ x y * wedgeDir k q₂ x y else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : y < x
      · rw [if_pos hxy, if_pos hxy]; dsimp only [wedgeDir]; ring
      · rw [if_neg hxy, if_neg hxy]
    rw [two_mul, hsum_sub]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hlt : x < y
    · have hnot : ¬y < x := not_lt.mpr hlt.le
      rw [if_pos hlt, if_neg hnot, add_zero]
    · by_cases hgt : y < x
      · rw [if_neg hlt, if_pos hgt, zero_add]
      · have heq : x = y := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst heq
        rw [if_neg hlt, add_zero]
        dsimp only [wedgeDir]; ring
  have hfull :
      (∑ x : Fin k, ∑ y : Fin k, wedgeDir k q₁ x y * wedgeDir k q₂ x y) =
        2 * (if q₁ = q₂ then 1 else 0) := by
    let r₁ := q₁.val.1; let s₁ := q₁.val.2
    let r₂ := q₂.val.1; let s₂ := q₂.val.2
    have hexp (x y : Fin k) :
        wedgeDir k q₁ x y * wedgeDir k q₂ x y =
          (uDst k r₁ x * uDst k r₂ x) * (uDst k s₁ y * uDst k s₂ y) -
          (uDst k r₁ x * uDst k s₂ x) * (uDst k s₁ y * uDst k r₂ y) -
          (uDst k s₁ x * uDst k r₂ x) * (uDst k r₁ y * uDst k s₂ y) +
          (uDst k s₁ x * uDst k s₂ x) * (uDst k r₁ y * uDst k r₂ y) := by
      dsimp only [wedgeDir, r₁, s₁, r₂, s₂]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, uDst_orthonormal k]
    have hq1 : r₁.val < s₁.val := q₁.property
    have hq2 : r₂.val < s₂.val := q₂.property
    have hcross0 : (if r₁ = s₂ then (1 : ℝ) else 0) * (if s₁ = r₂ then 1 else 0) = 0 := by
      by_cases hrs : r₁ = s₂
      · have hsr : s₁ ≠ r₂ := by
          intro hsr
          have vr := congrArg Fin.val hrs
          have vs := congrArg Fin.val hsr
          omega
        rw [if_neg hsr, mul_zero]
      · rw [if_neg hrs, zero_mul]
    have hcross0' : (if s₁ = r₂ then (1 : ℝ) else 0) * (if r₁ = s₂ then 1 else 0) = 0 := by
      rw [mul_comm, hcross0]
    rw [hcross0, hcross0', sub_zero, sub_zero]
    have hdiag_eq : (if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0) =
        if q₁ = q₂ then 1 else 0 := by
      by_cases hq : q₁ = q₂
      · subst hq
        rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg hq]
        by_cases hrr : r₁ = r₂
        · have hss : s₁ ≠ s₂ := fun hss => hq (Subtype.ext (Prod.ext hrr hss))
          rw [if_neg hss, mul_zero]
        · rw [if_neg hrr, zero_mul]
    calc (if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0) +
         (if s₁ = s₂ then (1 : ℝ) else 0) * (if r₁ = r₂ then 1 else 0)
        = 2 * ((if r₁ = r₂ then (1 : ℝ) else 0) * (if s₁ = s₂ then 1 else 0)) := by ring
      _ = 2 * (if q₁ = q₂ then 1 else 0) := by rw [hdiag_eq]
  linarith

private noncomputable def dualLapℝ (k : ℕ) : Matrix (Face k) (Face k) ℝ :=
  (Rat.castHom ℝ).mapMatrix (dualLapℚ k)

private lemma dualLapℝ_mul_wedgeDir (k : ℕ) :
    let W : Matrix (Face k) (Face k) ℝ := Matrix.of fun p q => wedgeDir k q p.val.1 p.val.2
    let D : Matrix (Face k) (Face k) ℝ :=
      Matrix.diagonal fun q : Face k => muDir k q.val.1 + muDir k q.val.2
    dualLapℝ k * W = W * D := by
  classical
  intro W D
  ext p q
  dsimp only [D]
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, dualLapℝ, RingHom.mapMatrix_apply, Matrix.map_apply,
    Rat.coe_castHom, W, Matrix.of_apply]
  simp_rw [dualLapℚ_cast_eq_kron_dirLap k p, add_mul, Finset.sum_add_distrib]
  rcases p with ⟨⟨i, j⟩, hij⟩
  have hij_val : i.val < j.val := hij
  have hfirst :
      (∑ a_p : Face k, dirLap k i a_p.val.1 *
        (if j = a_p.val.2 then 1 else 0) * wedgeDir k q a_p.val.1 a_p.val.2) =
      ∑ a : Fin k, dirLap k i a * wedgeDir k q a j := by
    have hlhs :
        (∑ a_p : Face k, dirLap k i a_p.val.1 *
          (if j = a_p.val.2 then 1 else 0) * wedgeDir k q a_p.val.1 a_p.val.2) =
        ∑ x : Fin k, ∑ y : Fin k,
          if x < y then dirLap k i x * (if j = y then 1 else 0) * wedgeDir k q x y else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin k × Fin k => r.1 < r.2))
        (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun r => dirLap k i r.1 * (if j = r.2 then 1 else 0) * wedgeDir k q r.1 r.2)]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [hlhs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]
      by_cases haj : a < j
      · rw [if_pos haj]
      · rw [if_neg haj]
        by_cases ha_eq : a = j
        · subst ha_eq
          have hw0 : wedgeDir k q a a = 0 := by dsimp only [wedgeDir]; ring
          rw [hw0, mul_zero]
        · have hgt : j.val < a.val :=
            lt_of_le_of_ne (not_lt.mp haj) (fun h => ha_eq (Fin.ext h.symm))
          have hne_ia : i ≠ a := fun h => by have hv := congrArg Fin.val h; omega
          have hno_adj : ¬pathAdj k i a := by unfold pathAdj; omega
          have hlap0 : dirLap k i a = 0 := by simp [dirLap, hne_ia, hno_adj]
          rw [hlap0, zero_mul]
    · intro y _ hyj
      have hjy : j ≠ y := hyj.symm
      simp [hjy]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hsecond :
      (∑ b_p : Face k, (if i = b_p.val.1 then 1 else 0) *
        dirLap k j b_p.val.2 * wedgeDir k q b_p.val.1 b_p.val.2) =
      ∑ b : Fin k, dirLap k j b * wedgeDir k q i b := by
    have hlhs :
        (∑ b_p : Face k, (if i = b_p.val.1 then 1 else 0) *
          dirLap k j b_p.val.2 * wedgeDir k q b_p.val.1 b_p.val.2) =
        ∑ y : Fin k, ∑ x : Fin k,
          if x < y then (if i = x then 1 else 0) * dirLap k j y * wedgeDir k q x y else 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin k × Fin k => r.1 < r.2))
        (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
        (fun r => (if i = r.1 then 1 else 0) * dirLap k j r.2 * wedgeDir k q r.1 r.2)]
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
    rw [hlhs]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, one_mul]
      by_cases hib : i < b
      · rw [if_pos hib]
      · rw [if_neg hib]
        by_cases hb_eq : b = i
        · subst hb_eq
          have hw0 : wedgeDir k q b b = 0 := by dsimp only [wedgeDir]; ring
          rw [hw0, mul_zero]
        · have hlt : b.val < i.val :=
            lt_of_le_of_ne (not_lt.mp hib) (fun h => hb_eq (Fin.ext h))
          have hne_jb : j ≠ b := fun h => by have hv := congrArg Fin.val h; omega
          have hno_adj : ¬pathAdj k j b := by unfold pathAdj; omega
          have hlap0 : dirLap k j b = 0 := by simp [dirLap, hne_jb, hno_adj]
          rw [hlap0, zero_mul]
    · intro x _ hxi
      have hix : i ≠ x := hxi.symm
      simp [hix]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hfirst, hsecond]
  dsimp only [wedgeDir]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin k, dirLap k i a * (uDst k q.val.1 a * uDst k q.val.2 j)) =
      (muDir k q.val.1 * uDst k q.val.1 i) * uDst k q.val.2 j := by
    rw [← dirLap_mulVec_uDst k q.val.1 i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : (∑ a : Fin k, dirLap k i a * (uDst k q.val.1 j * uDst k q.val.2 a)) =
      uDst k q.val.1 j * (muDir k q.val.2 * uDst k q.val.2 i) := by
    rw [← dirLap_mulVec_uDst k q.val.2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h3 : (∑ b : Fin k, dirLap k j b * (uDst k q.val.1 i * uDst k q.val.2 b)) =
      uDst k q.val.1 i * (muDir k q.val.2 * uDst k q.val.2 j) := by
    rw [← dirLap_mulVec_uDst k q.val.2 j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h4 : (∑ b : Fin k, dirLap k j b * (uDst k q.val.1 b * uDst k q.val.2 i)) =
      (muDir k q.val.1 * uDst k q.val.1 j) * uDst k q.val.2 i := by
    rw [← dirLap_mulVec_uDst k q.val.1 j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, h3, h4]
  ring

theorem trees_UGraph_eq_quarter (k : ℕ) :
    (trees (UGraph k) : ℝ) = quarter (k + 1) := by
  classical
  have hq := trees_UGraph_eq_dualLapℚ_det k
  have hcast : ((trees (UGraph k) : ℚ) : ℝ) = ((dualLapℚ k).det : ℝ) :=
    congrArg (Rat.cast : ℚ → ℝ) hq
  rw [Rat.cast_natCast] at hcast
  rw [hcast]
  have hdet_map := RingHom.map_det (Rat.castHom ℝ) (dualLapℚ k)
  rw [Rat.coe_castHom] at hdet_map
  rw [hdet_map]
  change (dualLapℝ k).det = quarter (k + 1)
  let W : Matrix (Face k) (Face k) ℝ := Matrix.of fun p q => wedgeDir k q p.val.1 p.val.2
  let D : Matrix (Face k) (Face k) ℝ :=
    Matrix.diagonal fun q : Face k => muDir k q.val.1 + muDir k q.val.2
  have hWtW : W.transpose * W = 1 := wedgeDir_orthonormal k
  have hW_det_ne : W.det ≠ 0 := by
    intro h0
    have h1 : (W.transpose * W).det = 1 := by rw [hWtW, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul] at h1
    norm_num at h1
  have hDW : dualLapℝ k * W = W * D := dualLapℝ_mul_wedgeDir k
  have hdet_eq := congrArg Matrix.det hDW
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (dualLapℝ k).det] at hdet_eq
  have hL_det : (dualLapℝ k).det = D.det := mul_left_cancel₀ hW_det_ne hdet_eq
  rw [hL_det, Matrix.det_diagonal]
  have hprod_sub :
      (∏ q : Face k, (muDir k q.val.1 + muDir k q.val.2)) =
        ∏ r : Fin k, ∏ s : Fin k, if r < s then muDir k r + muDir k s else 1 := by
    rw [← Finset.prod_subtype (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2))
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun p => muDir k p.1 + muDir k p.2)]
    rw [Finset.prod_filter, Fintype.prod_prod_type]
  rw [hprod_sub]
  unfold quarter
  rw [Fin.prod_univ_succ (n := k)]
  have h0_outer :
      (∏ s : Fin (k + 1), if 0 < (0 : Fin (k + 1)).val ∧ (0 : Fin (k + 1)) < s then
        4 - 2 * Real.cos (Real.pi * ↑(0 : Fin (k + 1)).val / ↑(k + 1)) -
            2 * Real.cos (Real.pi * ↑s.val / ↑(k + 1))
      else 1) = 1 := by
    refine Finset.prod_eq_one fun s _ => ?_
    simp
  rw [h0_outer, one_mul]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_succ (n := k)]
  have h0_inner :
      (if 0 < r.succ.val ∧ r.succ < (0 : Fin (k + 1)) then
        4 - 2 * Real.cos (Real.pi * ↑r.succ.val / ↑(k + 1)) -
            2 * Real.cos (Real.pi * ↑(0 : Fin (k + 1)).val / ↑(k + 1))
      else 1) = 1 := by
    have hnot : ¬(r.succ < (0 : Fin (k + 1))) := Fin.not_lt_zero r.succ
    simp [hnot]
  rw [h0_inner, one_mul]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hr_pos : 0 < r.succ.val := Fin.succ_pos r
  have hlt_iff : r.succ < s.succ ↔ r < s := Fin.succ_lt_succ_iff
  by_cases hrs : r < s
  · rw [if_pos hrs, if_pos ⟨hr_pos, hlt_iff.mpr hrs⟩]
    dsimp only [muDir]
    simp only [Fin.val_succ]
    ring
  · have hnot : ¬(0 < r.succ.val ∧ r.succ < s.succ) := fun ⟨_, h⟩ => hrs (hlt_iff.mp h)
    rw [if_neg hrs, if_neg hnot]

end OMA.P_mo_512496_R1_H2

theorem OMA.solution : OMA.R_mo_512496_R1.H2 :=
  OMA.P_mo_512496_R1_H2.trees_UGraph_eq_quarter
