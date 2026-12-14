import OMAStatements.S_mo_506164

-- Credit: @AgenticEdge-CA
open OMA.S_mo_506164 Matrix SimpleGraph
noncomputable section
namespace TreeBlocks

section Kirchhoff



set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L19-L31 (via LTS Wiki)
lemma det_sq_eq_of_equiv {M N : Type}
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

def equivInsertZero {W : Type} {d : ℕ} (a : W) (e : Fin d ≃ {x : W // x ≠ a}) :
    Fin (d+1) ≃ W := by
  let f : Fin (d+1) → W := Fin.cons a (fun i => (e i).val)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => False.elim ((e _).property h.symm)
    · exact fun h => False.elim ((e _).property h)
    · exact fun h => congrArg Fin.succ (e.injective (Subtype.ext h))
  · intro x
    by_cases h : x = a
    · exact ⟨0, h.symm⟩
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, h⟩
      exact ⟨i.succ, congrArg Subtype.val hi⟩

def edgeInc {W : Type} [DecidableEq W] (ord : W → ℕ) (e : Sym2 W) (u : W) : ℚ :=
  if h : u ∈ e then if ord u < ord (Sym2.Mem.other h) then 1 else -1 else 0

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L55-L58 (via LTS Wiki)
lemma edgeInc_eq_zero_of_notMem {W : Type} [DecidableEq W]
    (ord : W → ℕ) {e : Sym2 W} {u : W} (hu : u ∉ e) :
    edgeInc ord e u = 0 := by
  simp [edgeInc, hu]

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L60-L98 (via LTS Wiki)
lemma edgeInc_mk {W : Type} [DecidableEq W]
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L100-L134 (via LTS Wiki)
lemma edgeInc_mul_self_or_other {W : Type} [DecidableEq W]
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L136-L169 (via LTS Wiki)
lemma lapMatrix_eq_sum_edgeInc {W : Type} [Fintype W] [DecidableEq W]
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

def minorSq {M N : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) (S : Finset N) : ℚ :=
  if h : S.card = Fintype.card M then
    let e : M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
    (B.submatrix id (fun i => (e i).val)).det ^ 2
  else 0

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L179-L191 (via LTS Wiki)
lemma minorSq_eq_of_equiv {M N : Type}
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L193-L313 (via LTS Wiki)
lemma det_mul_transpose_eq_sum_powersetCard {M N : Type}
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L315-L506 (via LTS Wiki)
lemma tree_inc_det_sq :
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

def graphOfEdges {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 W // e ∈ G.edgeFinset}))

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L512-L526 (via LTS Wiki)
lemma graphOfEdges_adj {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L528-L535 (via LTS Wiki)
lemma graphOfEdges_le {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
    graphOfEdges G S ≤ G := by
  intro a b hadj
  obtain ⟨e, _, heq⟩ := (graphOfEdges_adj G S a b).mp hadj
  have hm := e.property
  rw [heq, SimpleGraph.mem_edgeFinset] at hm
  exact hm

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L537-L546 (via LTS Wiki)
lemma graphOfEdges_edgeFinset {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    [DecidableRel (graphOfEdges G S).Adj] :
    (graphOfEdges G S).edgeFinset = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e₀
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  induction e₀ using Sym2.ind with
  | _ a b =>
    exact graphOfEdges_adj G S a b

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L548-L653 (via LTS Wiki)
lemma minorSq_eq_zero_of_not_tree {W : Type} [Fintype W] [DecidableEq W]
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L655-L771 (via LTS Wiki)
theorem kirchhoff_general {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (treeCount G : ℚ) = ((G.lapMatrix ℚ).submatrix ι ι).det := by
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
  unfold treeCount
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

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L774-L793 (via LTS Wiki)
lemma kirchhoff_real {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (treeCount G : ℝ) = ((G.lapMatrix ℝ).submatrix ι ι).det := by
  intro ι
  have hq := kirchhoff_general G root
  dsimp only at hq
  have hcast : ((treeCount G : ℚ) : ℝ) = (((G.lapMatrix ℚ).submatrix ι ι).det : ℝ) :=
    congrArg (Rat.cast : ℚ → ℝ) hq
  rw [Rat.cast_natCast] at hcast
  rw [hcast]
  have hdet := RingHom.map_det (Rat.castHom ℝ) ((G.lapMatrix ℚ).submatrix ι ι)
  rw [Rat.coe_castHom] at hdet
  rw [hdet]
  congr 1
  ext x y
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
    SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L795-L806 (via LTS Wiki)
lemma lapMatrix_row_sum_zero {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u : W) :
    ∑ w : W, (G.lapMatrix ℝ) u w = 0 := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
  have hdeg : (Finset.univ.filter (fun x => G.Adj u x)).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree u]
    congr 1
    ext x
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, sub_self]

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L808-L815 (via LTS Wiki)
lemma lapMatrix_symm {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    (G.lapMatrix ℝ) u w = (G.lapMatrix ℝ) w u := by
  by_cases h : u = w
  · subst h; rfl
  · have h' : w ≠ u := Ne.symm h
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, h, h', G.adj_comm]

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L817-L821 (via LTS Wiki)
lemma lapMatrix_col_sum_zero {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w : W) :
    ∑ u : W, (G.lapMatrix ℝ) u w = 0 := by
  simp_rw [lapMatrix_symm G _ w]
  exact lapMatrix_row_sum_zero G w

def equivUnitSumCompl {W : Type} (r : W) : (Unit ⊕ {u : W // u ≠ r}) ≃ W := by
  classical
  refine ⟨Sum.elim (fun _ => r) Subtype.val,
    fun x => if h : x = r then Sum.inl () else Sum.inr ⟨x,h⟩, ?_, ?_⟩
  · rintro (⟨⟩ | x)
    · simp
    · simp [x.property]
  · intro x
    by_cases hx : x = r <;> simp [hx]

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L836-L841 (via LTS Wiki)
lemma sum_root_add_compl {W : Type} [Fintype W] [DecidableEq W]
    (root : W) (f : W → ℝ) :
    f root + ∑ x : {u : W // u ≠ root}, f x.val = ∑ w : W, f w := by
  rw [← Equiv.sum_comp (equivUnitSumCompl root) f, Fintype.sum_sum_type]
  congr 1
  exact (Fintype.sum_unique (fun a : Unit => f ((equivUnitSumCompl root) (.inl a)))).symm

set_option maxHeartbeats 1500000 in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/mo-512496.R1.H1.lean#L843-L949 (via LTS Wiki)
lemma lapMatrix_add_const_det {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) (c : ℝ) :
    ((G.lapMatrix ℝ) + Matrix.of (fun _ _ => c)).det =
      c * (Fintype.card W : ℝ) ^ 2 * (treeCount G : ℝ) := by
  let V' := {u : W // u ≠ root}
  let ev : Unit ⊕ V' ≃ W := equivUnitSumCompl root
  let L := G.lapMatrix ℝ
  let N : ℝ := (Fintype.card W : ℝ)
  have hN_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨root⟩
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let M : Matrix W W ℝ := L + Matrix.of (fun _ _ => c)
  rw [← Matrix.det_submatrix_equiv_self ev M]
  let M₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ => L root root + c
  let M₁₂ : Matrix Unit V' ℝ := Matrix.of fun _ y => L root y.val + c
  let M₂₁ : Matrix V' Unit ℝ := Matrix.of fun x _ => L x.val root + c
  let L' : Matrix V' V' ℝ := L.submatrix Subtype.val Subtype.val
  let M₂₂ : Matrix V' V' ℝ := L' + Matrix.of (fun _ _ => c)
  have hM_sub : M.submatrix ev ev = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ := by
    ext (_ | x) (_ | y) <;> rfl
  rw [hM_sub]
  let E_R : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1
  let E_C : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => 1) 1
  let F_R : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ _ => -(1 / N)) 1
  have hdet_ER : E_R.det = 1 := by
    dsimp only [E_R]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hdet_EC : E_C.det = 1 := by
    dsimp only [E_C]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hdet_FR : F_R.det = 1 := by
    dsimp only [F_R]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hcol_sum (w : W) : (L root w + c) + ∑ x : V', (L x.val w + c) = c * N := by
    rw [sum_root_add_compl root (fun u => L u w + c), Finset.sum_add_distrib,
      lapMatrix_col_sum_zero G w, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [N]
    ring
  have hrow_sum (u : W) : (L u root + c) + ∑ y : V', (L u y.val + c) = c * N := by
    rw [sum_root_add_compl root (fun w => L u w + c), Finset.sum_add_distrib,
      lapMatrix_row_sum_zero G u, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [N]
    ring
  let C₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ => c * N
  let C₁₁_sq : Matrix Unit Unit ℝ := Matrix.of fun _ _ => c * N ^ 2
  let C₁₂ : Matrix Unit V' ℝ := Matrix.of fun _ _ => c * N
  let C₂₁ : Matrix V' Unit ℝ := Matrix.of fun _ _ => c * N
  have hstep1 : E_R * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      Matrix.fromBlocks C₁₁ C₁₂ M₂₁ M₂₂ := by
    dsimp only [E_R]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, M₁₁, M₂₁, C₁₁, Matrix.of_apply, one_mul]
      exact hcol_sum root
    · ext _ y
      simp only [Matrix.add_apply, Matrix.mul_apply, M₁₂, M₂₂, L', C₁₂, Matrix.submatrix_apply,
        Matrix.of_apply, one_mul]
      exact hcol_sum y.val
  have hstep2 :
      Matrix.fromBlocks C₁₁ C₁₂ M₂₁ M₂₂ * E_C =
      Matrix.fromBlocks C₁₁_sq C₁₂ C₂₁ M₂₂ := by
    dsimp only [E_C]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, C₁₁, C₁₂, C₁₁_sq, Matrix.of_apply, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hconst := sum_root_add_compl root (fun _ => c * N)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hconst
      calc c * N + (Fintype.card V' : ℝ) * (c * N) = (Fintype.card W : ℝ) * (c * N) := hconst
        _ = c * N ^ 2 := by dsimp only [N]; ring
    · ext x _
      simp only [Matrix.add_apply, Matrix.mul_apply, M₂₁, M₂₂, L', C₂₁, Matrix.submatrix_apply,
        Matrix.of_apply, mul_one]
      exact hrow_sum x.val
  have hstep3 :
      F_R * Matrix.fromBlocks C₁₁_sq C₁₂ C₂₁ M₂₂ =
      Matrix.fromBlocks C₁₁_sq C₁₂ 0 L' := by
    dsimp only [F_R]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · ext x _
      simp only [Matrix.add_apply, Matrix.mul_apply, C₁₁_sq, C₂₁, Matrix.of_apply,
        Fintype.sum_unique, Matrix.zero_apply]
      field_simp [hN_ne]
      ring
    · ext x y
      simp only [Matrix.add_apply, Matrix.mul_apply, C₁₂, M₂₂, Matrix.of_apply, Fintype.sum_unique]
      field_simp [hN_ne]
      ring
  have hprod_eq :
      F_R * (E_R * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * E_C) =
      Matrix.fromBlocks C₁₁_sq C₁₂ 0 L' := by
    rw [hstep1, hstep2, hstep3]
  have hC11_det : C₁₁_sq.det = c * N ^ 2 := by
    rw [Matrix.det_unique]
    rfl
  have hdet_eq := congrArg Matrix.det hprod_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdet_FR, hdet_ER, hdet_EC,
    one_mul, one_mul, mul_one, Matrix.det_fromBlocks_zero₂₁, hC11_det] at hdet_eq
  rw [hdet_eq, kirchhoff_real G root]

end Kirchhoff

open scoped Classical

def lifted {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] : Matrix W W ℝ :=
  G.lapMatrix ℝ + Matrix.of fun _ _ => (Fintype.card W : ℝ)⁻¹

lemma lifted_det {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hc : 0 < Fintype.card W) :
    (lifted G).det = (Fintype.card W : ℝ) * treeCount G := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hc
  rw [lifted, lapMatrix_add_const_det G r, sq, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc.ne'), one_mul]

lemma layer_card (n k : ℕ) : Fintype.card (SubsetOfSize n k) = n.choose k := by
  have h : Finset.univ.filter (fun s : Finset (Fin n) => s.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp
  unfold SubsetOfSize
  rw [Fintype.card_subtype, h, Finset.card_powersetCard]
  simp

section Johnson
variable {n k : ℕ}

def inc (S : SubsetOfSize n (k+1)) (T : SubsetOfSize n k) : ℝ :=
  if T.val ⊆ S.val then 1 else 0

lemma downCount (A : Finset (Fin n)) (r : ℕ) :
    (∑ T : SubsetOfSize n r, if T.val ⊆ A then (1 : ℝ) else 0) = A.card.choose r := by
  rw [Finset.sum_boole, ← Finset.card_powersetCard]
  congr 1
  refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp ht).2, t.property⟩
  · exact fun a _ b _ => Subtype.ext
  · intro t ht
    obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp ht
    exact ⟨⟨t,hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

def layerFlip (n k : ℕ) (hk : k ≤ n) : SubsetOfSize n k ≃ SubsetOfSize n (n-k) where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]⟩
  invFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]; omega⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv S := Subtype.ext (compl_compl S.val)

lemma upCount (A : Finset (Fin n)) (r : ℕ) (hr : r ≤ n) :
    (∑ T : SubsetOfSize n r, if A ⊆ T.val then (1 : ℝ) else 0) =
      (n-A.card).choose (n-r) := by
  have h := downCount Aᶜ (n-r)
  rw [Finset.card_compl, Fintype.card_fin] at h
  rw [← h, ← Equiv.sum_comp (layerFlip n r hr)]
  refine Finset.sum_congr rfl fun T _ => ?_
  change (if A ≤ T.val then (1 : ℝ) else 0) = if T.valᶜ ≤ Aᶜ then 1 else 0
  simp only [compl_le_compl_iff_le]

lemma layer_inter {r : ℕ} (S T : SubsetOfSize n r) (hne : S ≠ T) :
    (S.val ∩ T.val).card < r ∧
    ((johnson n r).Adj S T ↔ (S.val ∩ T.val).card + 1 = r) := by
  have hlt : (S.val ∩ T.val).card < r := by
    by_contra! hc
    have h1 : S.val ∩ T.val = S.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (S.property.trans_le hc)
    have h2 : S.val ∩ T.val = T.val :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (T.property.trans_le hc)
    exact hne (Subtype.ext (h1.symm.trans h2))
  refine ⟨hlt, ?_⟩
  change (S.val \ T.val).card = 1 ∧ (T.val \ S.val).card = 1 ↔ _
  rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm T.val,
    S.property, T.property]
  omega

lemma inc_upper (S T : SubsetOfSize n (k+1)) (hne : S ≠ T) :
    ∑ U : SubsetOfSize n k, inc S U * inc T U =
      (if (johnson n (k+1)).Adj S T then 1 else 0) := by
  obtain ⟨hlt, h⟩ := layer_inter S T hne
  calc
    _ = ∑ U : SubsetOfSize n k, if U.val ⊆ S.val ∩ T.val then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun U _ => ?_
      simp only [inc, Finset.subset_inter_iff]
      split_ifs <;> norm_num <;> tauto
    _ = _ := by
      rw [downCount]
      by_cases ha : (johnson n (k+1)).Adj S T
      · have hh := h.mp ha
        rw [if_pos ha, show (S.val ∩ T.val).card = k by omega, Nat.choose_self, Nat.cast_one]
      · have hh := mt h.mpr ha
        rw [if_neg ha, Nat.choose_eq_zero_of_lt (by omega : (S.val ∩ T.val).card < k), Nat.cast_zero]

lemma inc_lower (hk : k+1 ≤ n) (S T : SubsetOfSize n k) (hne : S ≠ T) :
    ∑ U : SubsetOfSize n (k+1), inc U S * inc U T =
      (if (johnson n k).Adj S T then 1 else 0) := by
  obtain ⟨hlt, h⟩ := layer_inter S T hne
  have hc := Finset.card_union_add_card_inter S.val T.val
  rw [S.property, T.property] at hc
  calc
    _ = ∑ U : SubsetOfSize n (k+1), if S.val ∪ T.val ⊆ U.val then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun U _ => ?_
      simp only [inc, Finset.union_subset_iff]
      split_ifs <;> norm_num <;> tauto
    _ = _ := by
      rw [upCount _ _ hk]
      by_cases ha : (johnson n k).Adj S T
      · have hh := h.mp ha
        rw [if_pos ha, show (S.val ∪ T.val).card = k+1 by omega, Nat.choose_self, Nat.cast_one]
      · have hh := mt h.mpr ha
        have hub : (S.val ∪ T.val).card ≤ n := by simpa using Finset.card_le_univ (S.val ∪ T.val)
        rw [if_neg ha, Nat.choose_eq_zero_of_lt (by omega : n - (S.val ∪ T.val).card < n - (k+1)), Nat.cast_zero]
lemma of_off_diagonal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Matrix V V ℝ)
    (hd : ∀ x y, x ≠ y → M x y = -(if G.Adj x y then 1 else 0))
    (hs : ∀ x, ∑ y, M x y = 0) : G.lapMatrix ℝ = M := by
  have hoff (x y : V) (hne : x ≠ y) : G.lapMatrix ℝ x y = M x y := by
    simp [hd x y hne, lapMatrix, degMatrix, hne, adjMatrix_apply]
  ext x y
  by_cases h : x = y
  · subst y
    have e := (lapMatrix_row_sum_zero G x).trans (hs x).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => M x y) (Finset.mem_univ x)] at e
    apply add_right_cancel (b := ∑ y ∈ Finset.univ.erase x, M x y)
    convert e using 2
    exact (Finset.sum_congr rfl fun y hy => hoff x y (Finset.mem_erase.mp hy).1.symm).symm
  · exact hoff x y h

lemma gram_lap {V U : Type} [Fintype V] [Fintype U] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Matrix V U ℝ) (a b : ℝ)
    (hr : ∀ i, ∑ j, B i j = a) (hc : ∀ j, ∑ i, B i j = b)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = if G.Adj i j then 1 else 0) :
    G.lapMatrix ℝ = Matrix.scalar V (a*b) - B * Bᵀ := by
  apply of_off_diagonal
  · intro i j hij
    simp [Matrix.scalar_apply, hij, Matrix.mul_apply, ho i j hij]
  · intro i
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.scalar_apply, diagonal_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hc, ← Finset.sum_mul, hr, sub_self]

def incidence (n k : ℕ) : Matrix (SubsetOfSize n (k+1)) (SubsetOfSize n k) ℝ :=
  Matrix.of inc

lemma row_inc (S : SubsetOfSize n (k+1)) : ∑ T, incidence n k S T = ((k+1 : ℕ) : ℝ) := by
  change (∑ T : SubsetOfSize n k, if T.val ⊆ S.val then (1 : ℝ) else 0) = _
  rw [downCount, S.property, ← Nat.choose_symm (Nat.le_succ k)]
  simp

lemma col_inc (hk : k+1 ≤ n) (T : SubsetOfSize n k) :
    ∑ S, incidence n k S T = ((n-k : ℕ) : ℝ) := by
  change (∑ S : SubsetOfSize n (k+1), if T.val ⊆ S.val then (1 : ℝ) else 0) = _
  rw [upCount _ _ hk, T.property, show n - (k+1) = n-k-1 by omega,
    Nat.choose_symm (by omega : 1 ≤ n-k)]
  simp

def newRoot (n j : ℕ) : ℝ := ((j * (n+1-j) : ℕ) : ℝ)

lemma det_step (hk : k+1 ≤ n) :
    newRoot n (k+1) ^ n.choose k * (lifted (johnson n (k+1))).det =
    newRoot n (k+1) ^ n.choose (k+1) * (lifted (johnson n k)).det := by
  let A := incidence n k
  let c : ℝ := ((n.choose (k+1) * (k+1) : ℕ) : ℝ)⁻¹
  let J : Matrix (SubsetOfSize n k) (SubsetOfSize n (k+1)) ℝ := Matrix.of fun _ _ => c
  have he : newRoot n (k+1) = ((k+1 : ℕ) : ℝ) * ((n-k : ℕ) : ℝ) := by
    rw [newRoot, Nat.add_sub_add_right, Nat.cast_mul]
  have hu : lifted (johnson n (k+1)) =
      Matrix.scalar _ (newRoot n (k+1)) - A * (Aᵀ - J) := by
    rw [lifted, he, gram_lap _ A _ _ row_inc (col_inc hk) inc_upper, Matrix.mul_sub]
    have hJ : A * J = Matrix.of (fun _ _ => (Fintype.card (SubsetOfSize n (k+1)) : ℝ)⁻¹) := by
      ext i j
      simp only [J, A, Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, row_inc, layer_card]
      simp only [c, Nat.cast_mul, _root_.mul_inv_rev]
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hJ]
    abel
  have hl : lifted (johnson n k) =
      Matrix.scalar _ (newRoot n (k+1)) - (Aᵀ - J) * A := by
    have hL := gram_lap (johnson n k) Aᵀ _ _ (col_inc hk) row_inc (inc_lower hk)
    rw [Matrix.transpose_transpose, mul_comm, ← he] at hL
    rw [lifted, hL, Matrix.sub_mul]
    have hJ : J * A = Matrix.of (fun _ _ => (Fintype.card (SubsetOfSize n k) : ℝ)⁻¹) := by
      ext i j
      simp only [J, A, Matrix.mul_apply, Matrix.of_apply, ← Finset.mul_sum, col_inc hk, layer_card]
      simp only [c, Nat.choose_succ_right_eq, Nat.cast_mul, _root_.mul_inv_rev]
      rw [mul_comm _ ((n-k : ℕ) : ℝ), ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast (show n-k ≠ 0 by omega)), one_mul]
    rw [hJ]
    abel
  have eq := congrArg (Polynomial.eval (newRoot n (k+1))) (Matrix.charpoly_mul_comm' A (Aᵀ-J))
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Matrix.eval_charpoly,
    layer_card, ← hu, ← hl] using eq
def johnsonProduct (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (min k (n-k)), newRoot n j ^ (n.choose j - n.choose (j-1))

lemma prod_rise (h : k < n/2) :
    newRoot n (k+1) ^ n.choose k * johnsonProduct n (k+1) =
    newRoot n (k+1) ^ n.choose (k+1) * johnsonProduct n k := by
  unfold johnsonProduct
  rw [min_eq_left (by omega : k+1 ≤ n-(k+1)), min_eq_left (by omega : k ≤ n-k),
    Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1), Nat.add_sub_cancel,
    mul_left_comm, ← pow_add, Nat.add_sub_of_le (Nat.choose_le_succ_of_lt_half_left h), mul_comm]

lemma prod_flip (hk : k ≤ n) : johnsonProduct n (n-k) = johnsonProduct n k := by
  unfold johnsonProduct
  rw [Nat.sub_sub_self hk, min_comm]

lemma prod_step (hk : k+1 ≤ n) :
    newRoot n (k+1) ^ n.choose k * johnsonProduct n (k+1) =
    newRoot n (k+1) ^ n.choose (k+1) * johnsonProduct n k := by
  by_cases h : k < n/2
  · exact prod_rise h
  by_cases he : n = k+(k+1)
  · rw [Nat.choose_symm_of_eq_add he, ← prod_flip (by omega : k ≤ n),
      show n-k = k+1 by omega]
  let r := n-(k+1)
  have hr : r < n/2 := by dsimp [r]; omega
  have hs : r+1 = n-k := by dsimp [r]; omega
  have ht : newRoot n (r+1) = newRoot n (k+1) := by
    rw [hs, newRoot, newRoot, show n+1-(n-k) = k+1 by omega, Nat.add_sub_add_right, Nat.mul_comm]
  have hp := prod_rise hr
  rw [ht, hs, Nat.choose_symm (by omega : k ≤ n), prod_flip (by omega : k ≤ n)] at hp
  dsimp only [r] at hp
  rw [Nat.choose_symm hk, prod_flip hk] at hp
  exact hp.symm

lemma single_det {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : Fintype.card V = 1) : (lifted G).det = 1 := by
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  let _ : Unique V := ⟨⟨x⟩,hx⟩
  have he := lapMatrix_row_sum_zero G x
  rw [Fintype.sum_unique] at he
  rw [Matrix.det_unique, lifted, Matrix.add_apply, Matrix.of_apply, h]
  change G.lapMatrix ℝ x default + _ = _
  simp [he]

lemma johnson_blocks (n k : ℕ) (hk : k ≤ n) :
    (lifted (johnson n k)).det =
      ∏ j ∈ Finset.Icc 1 (min k (n - k)),
        ((j * (n + 1 - j) : ℕ) : ℝ) ^ (n.choose j - n.choose (j - 1)) := by
  change _ = johnsonProduct n k
  induction k with
  | zero =>
    rw [single_det _ (by rw [layer_card, Nat.choose_zero_right])]
    simp [johnsonProduct]
  | succ k ih =>
    have hne : newRoot n (k+1) ≠ 0 := by
      rw [newRoot, Nat.cast_ne_zero]
      exact mul_ne_zero (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero (n.choose k) hne)
    rw [det_step hk, prod_step hk, ih (by omega)]

end Johnson

section Exchange
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

def stepMatrix (f : V → V) : Matrix V V ℝ := Matrix.of fun x y => if f x = y then 1 else 0

lemma lap_exchange (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin n → V → V)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ∃ i, f i x = y)
    (hu : ∀ i j x, f i x ≠ x → f i x = f j x → i = j) :
    G.lapMatrix ℝ = ∑ i, (1 - stepMatrix (f i)) := by
  apply of_off_diagonal
  · intro x y hne
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply, if_neg hne,
      stepMatrix, Matrix.of_apply, zero_sub, Finset.sum_neg_distrib]
    by_cases ha : G.Adj x y
    · obtain ⟨i,hi⟩ := ((hadj x y).mp ha).2
      rw [if_pos ha, Fintype.sum_eq_single i]
      · rw [if_pos hi]
      · intro j hj
        exact if_neg (fun (h : f j x = y) => hj (hu j i x (fun he => hne (he.symm.trans h)) (h.trans hi.symm)))
    · rw [if_neg ha, Finset.sum_eq_zero]
      exact fun i _ => if_neg fun hi => ha ((hadj x y).mpr ⟨hne,i,hi⟩)
  · intro x
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    simp [Matrix.one_apply, stepMatrix, Finset.sum_sub_distrib]

def permStep (i : Fin n) (x : Equiv.Perm (Fin (n+1))) := x * adjacentSwap i

lemma swap_index (i j : Fin n) (h : adjacentSwap i = adjacentSwap j) : i = j := by
  have hs : adjacentSwap j i.castSucc = i.succ := by
    rw [← h, adjacentSwap, Equiv.swap_apply_left]
  by_cases hl : i.castSucc = j.castSucc
  · exact Fin.ext (congrArg (@Fin.val (n+1)) hl)
  by_cases hr : i.castSucc = j.succ
  · rw [hr, adjacentSwap, Equiv.swap_apply_right] at hs
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hs hr
    omega
  · rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hl hr] at hs
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hs
    omega

lemma lap_perm (n : ℕ) :
    (permutohedron n).lapMatrix ℝ = ∑ i : Fin n, (1 - stepMatrix (permStep i)) := by
  apply lap_exchange
  · intro x y
    constructor
    · rintro ⟨hne, i, hi | hi⟩
      · exact ⟨hne,i,hi⟩
      · refine ⟨hne,i,?_⟩
        rw [permStep, ← hi]
        ext z
        simp [adjacentSwap]
    · rintro ⟨hne,i,hi⟩
      exact ⟨hne,i,Or.inl hi⟩
  · exact fun i j x _ h => swap_index i j (mul_left_cancel h)

def setStep {k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k) : SubsetOfSize (n+1) k :=
  ⟨s.val.image (adjacentSwap i), by
    rw [Finset.card_image_of_injective _ (adjacentSwap i).injective, s.property]⟩

lemma mem_step {k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k) (z : Fin (n+1)) :
    z ∈ (setStep i s).val ↔ adjacentSwap i z ∈ s.val := by
  change z ∈ s.val.image (adjacentSwap i) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [adjacentSwap] using hx
  · intro h
    exact ⟨adjacentSwap i z, h, Equiv.swap_apply_self _ _ _⟩

lemma moved_left {k : ℕ} (i : Fin n) (s : SubsetOfSize (n+1) k)
    (h : setStep i s ≠ s) : ¬ (i.castSucc ∈ (setStep i s).val ↔ i.castSucc ∈ s.val) := by
  rw [mem_step, adjacentSwap, Equiv.swap_apply_left]
  intro he
  apply h
  apply Subtype.ext
  ext z
  rw [mem_step, adjacentSwap, Equiv.swap_apply_def]
  split
  · subst z
    exact he
  · split
    · subst z
      exact he.symm
    · rfl

lemma step_le {k : ℕ} (i j : Fin n) (s : SubsetOfSize (n+1) k)
    (h : setStep i s ≠ s) (he : setStep i s = setStep j s) : j ≤ i := by
  by_contra! hlt
  apply moved_left i s h
  rw [he, mem_step, adjacentSwap, Equiv.swap_apply_of_ne_of_ne
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc]; omega)
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega)]

lemma lap_set (n k : ℕ) :
    (adjacentSubsetGraph n k).lapMatrix ℝ =
      ∑ i : Fin n, (1 - stepMatrix (setStep (k := k) i)) := by
  apply lap_exchange
  · intro x y
    constructor
    · rintro ⟨hne,i,hi | hi⟩
      · exact ⟨hne,i,Subtype.ext hi⟩
      · have hh : setStep i y = x := Subtype.ext hi
        refine ⟨hne,i,?_⟩
        rw [← hh]
        apply Subtype.ext
        ext z
        rw [mem_step, mem_step, adjacentSwap, Equiv.swap_apply_self]
    · rintro ⟨hne,i,hi⟩
      exact ⟨hne,i,Or.inl (congrArg Subtype.val hi)⟩
  · intro i j x h he
    exact le_antisymm (step_le j i x (he ▸ h) he.symm) (step_le i j x h he)
end Exchange

section BasisChange
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {n : ℕ}

abbrev YoungIndices (w : I → Shape (n+1)) := Σ i, Tableau (w i)

def HasYoungBasis (f : Fin n → V → V) (w : I → Shape (n+1)) : Prop :=
  ∃ B : Module.Basis (Unit ⊕ YoungIndices w) ℝ (V → ℝ),
    B (.inl ()) = (fun _ => 1) ∧
    ∀ (i : Fin n) (a b : I) (S : Tableau (w a)) (T : Tableau (w b)),
      (B.repr ((B (.inr ⟨b,T⟩)) ∘ f i)) (.inr ⟨a,S⟩) =
        Matrix.blockDiagonal' (fun r => generator (w r) i) ⟨a,S⟩ ⟨b,T⟩

lemma det_young {w : I → Shape (n+1)}
    (D : Matrix (YoungIndices w) (YoungIndices w) ℝ)
    (hd : ∀ x y, D x y = ∑ i : Fin n, ((1 : Matrix (YoungIndices w) (YoungIndices w) ℝ) x y -
      Matrix.blockDiagonal' (fun r => generator (w r) i) x y)) :
    D.det = ∏ a, blockDet (w a) := by
  let p := Fintype.equivFin I
  have ht : D.BlockTriangular (p ∘ Sigma.fst) := by
    rintro ⟨a,S⟩ ⟨b,T⟩ h
    have hne : a ≠ b := fun he => (ne_of_gt h) (congrArg p he)
    have hxy : (⟨a,S⟩ : YoungIndices w) ≠ ⟨b,T⟩ := fun e => hne (congrArg Sigma.fst e)
    rw [hd]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Matrix.one_apply, if_neg hxy, Matrix.blockDiagonal'_apply_ne _ _ _ hne, sub_zero]
  rw [ht.det_fintype, ← Equiv.prod_comp p]
  refine Finset.prod_congr rfl fun a _ => ?_
  let e : Tableau (w a) ≃ {x : YoungIndices w // p x.1 = p a} :=
    { toFun := fun t => ⟨⟨a,t⟩,rfl⟩
      invFun := fun ⟨⟨b,t⟩,h⟩ => (show b = a from p.injective h) ▸ t
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨b,t⟩,h⟩; have hb : b = a := p.injective h; subst b; rfl }
  rw [← Matrix.det_submatrix_equiv_self e, blockDet]
  congr 1
  ext S T
  change D ⟨a,S⟩ ⟨a,T⟩ = _
  rw [hd, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sub_apply, Matrix.blockDiagonal'_apply_eq, Matrix.one_apply, Matrix.one_apply]
  simp

lemma basis_product (G : SimpleGraph V) [DecidableRel G.Adj] (hc : 0 < Fintype.card V)
    (f : Fin n → V → V) (hl : G.lapMatrix ℝ = ∑ i, (1 - stepMatrix (f i)))
    (w : I → Shape (n+1)) (hb : HasYoungBasis f w) :
    (lifted G).det = ∏ a, blockDet (w a) := by
  obtain ⟨B,h0,hB⟩ := hb
  let M := LinearMap.toMatrix B B (Matrix.toLin' (lifted G))
  have hm : M.det = (lifted G).det := by
    unfold M
    rw [LinearMap.det_toMatrix, ← LinearMap.det_toMatrix',
      LinearMap.toMatrix'_toLin']
  have hcol : ∀ x, M x (.inl ()) = (1 : Matrix (Unit ⊕ YoungIndices w) (Unit ⊕ YoungIndices w) ℝ) x (.inl ()) := by
    intro x
    have hone : (lifted G) *ᵥ B (.inl ()) = B (.inl ()) := by
      rw [h0]
      ext u
      simp only [lifted, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply, mul_one,
        Finset.sum_add_distrib, lapMatrix_row_sum_zero, zero_add, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc.ne')
    simp only [M, LinearMap.toMatrix_apply, Matrix.toLin'_apply, hone,
      Module.Basis.repr_self_apply, Matrix.one_apply, eq_comm]
  let D : Matrix (YoungIndices w) (YoungIndices w) ℝ := M.submatrix Sum.inr Sum.inr
  have hd : ∀ x y, D x y = ∑ i : Fin n, ((1 : Matrix (YoungIndices w) (YoungIndices w) ℝ) x y -
      Matrix.blockDiagonal' (fun r => generator (w r) i) x y) := by
    rintro ⟨a,S⟩ ⟨b,T⟩
    let t := B (.inr ⟨b,T⟩)
    let c := ∑ v, (Fintype.card V : ℝ)⁻¹ * t v
    have hv : (lifted G) *ᵥ t = (∑ i, (t - t ∘ f i)) + c • B (.inl ()) := by
      rw [lifted, hl, Matrix.add_mulVec, Matrix.sum_mulVec, h0]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        congr 1
        ext u
        simp [Matrix.mulVec, dotProduct, stepMatrix]
      · ext u
        simp [Matrix.mulVec, dotProduct, c]
    simp only [D, M, Matrix.submatrix_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    change (B.repr (lifted G *ᵥ t)) (.inr ⟨a,S⟩) = _
    rw [hv, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply,
        Module.Basis.repr_self_apply, if_neg (by simp), smul_zero, add_zero, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, Finsupp.sub_apply]
    simp only [t, hB, Module.Basis.repr_self_apply, Matrix.one_apply, Sum.inr.injEq, eq_comm]
  let R : Matrix Unit (YoungIndices w) ℝ := M.submatrix Sum.inl Sum.inr
  have hf : M = Matrix.fromBlocks 1 R 0 D := by
    ext (u|x) (v|y)
    · cases u; cases v; simp [hcol]
    · rfl
    · cases v; simp [hcol]
    · rfl
  rw [← hm, hf, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_young D hd]
end BasisChange

abbrev RegLabels (n : ℕ) := Σ w : ↥(nontrivialShapes n), Tableau w.val

abbrev regShape (n : ℕ) (a : RegLabels n) : Shape (n+1) := a.1.val

abbrev SubLabels (n k : ℕ) := ↥(Finset.Icc 1 (min k (n + 1 - k)))

abbrev subShape (n k : ℕ) (j : SubLabels n k) := twoRow (n+1) j.val


namespace Ballot
variable {N k : ℕ}
def cnt (P : Finset (Fin N)) (r : ℕ) := (P.filter fun i => i.val < r).card

def Good (P : Finset (Fin N)) (t : ℕ) := ∀ r ≤ t, 2 * cnt P r ≤ r

lemma cnt_end (P : Finset (Fin N)) : cnt P N = P.card := by
  simp [cnt]

lemma cnt_zero (P : Finset (Fin N)) : cnt P 0 = 0 := by simp [cnt]

lemma cnt_next (P : Finset (Fin N)) (i : Fin N) :
    cnt P (i.val+1) = cnt P i.val + if i ∈ P then 1 else 0 := by
  have he : P.filter (fun a => a.val < i.val+1) =
      if i ∈ P then insert i (P.filter fun a => a.val < i.val) else P.filter fun a => a.val < i.val := by
    ext a
    split
    · simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      by_cases h : a = i
      · subst a; simp_all
      · have hne : a.val ≠ i.val := fun e => h (Fin.ext e)
        simp [hne, show a.val < i.val+1 ↔ a.val < i.val by omega]
    · simp only [Finset.mem_filter]
      by_cases h : a = i
      · subst a; simp_all
      · have hne : a.val ≠ i.val := fun e => h (Fin.ext e)
        simp [ show a.val < i.val+1 ↔ a.val < i.val by omega]
  unfold cnt
  rw [he]
  split <;> simp

lemma cnt_mono (P : Finset (Fin N)) {r s : ℕ} (h : r ≤ s) : cnt P r ≤ cnt P s := by
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hm,lt_of_lt_of_le hl h⟩

lemma cnt_lt (P : Finset (Fin N)) {i : Fin N} {r : ℕ} (hi : i ∈ P) (hr : i.val < r) :
    cnt P i.val < cnt P r := by
  have h := cnt_mono P (show i.val+1 ≤ r by omega)
  rw [cnt_next, if_pos hi] at h
  exact h

lemma cnt_sum (P : Finset (Fin N)) {r : ℕ} (hr : r ≤ N) :
    cnt P r + cnt Pᶜ r = r := by
  let s := Finset.univ.filter fun i : Fin N => i.val < r
  have ha : P.filter (fun i => i.val < r) = s.filter (· ∈ P) := by ext; simp [s, and_comm]
  have hb : (Pᶜ).filter (fun i => i.val < r) = s.filter (· ∉ P) := by ext; simp [s, and_comm]
  unfold cnt
  rw [ha, hb, Finset.card_filter_add_card_filter_not, Fin.card_filter_val_lt, min_eq_right hr]

lemma cell_ext {w : Shape N} {a b : Cell w} (h : a.1.val = b.1.val) (h' : a.2.val = b.2.val) :
    a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  have he : i = i' := Fin.ext h
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext h')

lemma width (j : ℕ) (hj : j ≤ N) (i : Fin N) :
    (twoRow N j i).val = if i.val = 0 then N-j else if i.val = 1 then j else 0 := by
  simp only [twoRow]
  split_ifs <;> omega

lemma cell_count (j : ℕ) (hj : 2*j ≤ N) : Fintype.card (Cell (twoRow N j)) = N := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, width j (by omega : j ≤ N)]
  by_cases hN : N = 0
  · subst N; simp
  let a : Fin N := ⟨0,by omega⟩
  by_cases h : j = 0
  · subst j
    rw [Fintype.sum_eq_single a]
    · simp [a]
    · intro x hx
      have hne : x.val ≠ 0 := fun he => hx (Fin.ext he)
      simp [hne]
  let b : Fin N := ⟨1,by omega⟩
  rw [Fintype.sum_eq_add a b (by simp [a,b])]
  · simp [a,b]; omega
  · intro x hx
    have h0 : x.val ≠ 0 := fun he => hx.1 (Fin.ext he)
    have h1 : x.val ≠ 1 := fun he => hx.2 (Fin.ext he)
    simp [h0,h1]

def place (P : Finset (Fin N)) (hg : Good P N) (i : Fin N) : Cell (twoRow N P.card) := by
  have h := hg N le_rfl
  rw [cnt_end] at h
  by_cases hi : i ∈ P
  · have hp := cnt_lt P hi i.isLt
    rw [cnt_end] at hp
    refine ⟨⟨1,by omega⟩, ⟨cnt P i.val, ?_⟩⟩
    rw [width _ (by omega : P.card ≤ N)]
    simpa
  · have hp := cnt_lt Pᶜ (Finset.mem_compl.mpr hi) i.isLt
    rw [cnt_end, Finset.card_compl, Fintype.card_fin] at hp
    refine ⟨⟨0,by omega⟩, ⟨cnt Pᶜ i.val, ?_⟩⟩
    rw [width _ (by omega : P.card ≤ N)]
    simpa

lemma place_row (P : Finset (Fin N)) (hg : Good P N) (i : Fin N) :
    (place P hg i).1.val = if i ∈ P then 1 else 0 := by
  by_cases h : i ∈ P <;> simp [place,h]

lemma place_col (P : Finset (Fin N)) (hg : Good P N) (i : Fin N) :
    (place P hg i).2.val = if i ∈ P then cnt P i.val else cnt Pᶜ i.val := by
  generalize he : place P hg i = x
  dsimp [place] at he
  split at he <;> subst x <;> simp_all only [if_true, if_false]

lemma row_strict (P : Finset (Fin N)) (hg : Good P N) (i j : Fin N)
    (hr : (place P hg i).1 = (place P hg j).1) (hij : i < j) :
    (place P hg i).2.val < (place P hg j).2.val := by
  have hr' := congrArg Fin.val hr
  rw [place_row, place_row] at hr'
  rw [place_col, place_col]
  by_cases hi : i ∈ P <;> by_cases hj : j ∈ P <;> simp [hi,hj] at hr' ⊢
  · exact cnt_lt P hi hij
  · exact cnt_lt Pᶜ (Finset.mem_compl.mpr hi) hij

def fill (P : Finset (Fin N)) (hg : Good P N) : Tableau (twoRow N P.card) := by
  have hbij : Function.Bijective (place P hg) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro i j he
      have heq : (place P hg i).2.val = (place P hg j).2.val := by rw [he]
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim ((row_strict P hg i j (by rw [he]) h).ne heq)
      · exact h
      · exact False.elim ((row_strict P hg j i (by rw [he]) h).ne heq.symm)
    · rw [Fintype.card_fin, cell_count _ (by simpa [cnt_end] using hg N le_rfl)]
  let e := Equiv.ofBijective _ hbij
  refine ⟨e, ?_, ?_⟩
  · intro a b
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro hr hc
    rcases lt_trichotomy i j with h|rfl|h
    · exact h
    · exact False.elim ((lt_irrefl _) hc)
    · exact False.elim ((row_strict P hg j i hr.symm h).not_ge hc.le)
  · intro a b
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change (place P hg i).1.val < (place P hg j).1.val →
      (place P hg i).2.val = (place P hg j).2.val → _
    rw [place_row, place_row, place_col, place_col]
    intro hr hc
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P <;> simp [hi,hj] at hr hc
    by_contra! h
    have hm := cnt_mono Pᶜ (show j.val ≤ i.val from h)
    have hh := hg (j.val+1) j.isLt
    rw [cnt_next, if_pos hj] at hh
    have ht := cnt_sum P (Nat.le_of_lt j.isLt)
    omega

def path {j : ℕ} (T : Tableau (twoRow N j)) : Finset (Fin N) :=
  Finset.univ.filter fun i => (T.val i).1.val = 1

lemma path_fill (P : Finset (Fin N)) (hg : Good P N) : path (fill P hg) = P := by
  ext i
  simp only [path, Finset.mem_filter, Finset.mem_univ, true_and]
  change (place P hg i).1.val = 1 ↔ _
  simp [place_row]

lemma binary_row {j : ℕ} (hj : j ≤ N) (T : Tableau (twoRow N j)) (i : Fin N) :
    (T.val i).1.val = if i ∈ path T then 1 else 0 := by
  have h := (T.val i).2.isLt.trans_eq (width j hj _)
  simp only [path, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs at * <;> omega

lemma row_count {w : Shape N} (T : Tableau w) (a : Fin N) (r : ℕ) :
    cnt (Finset.univ.filter fun i => (T.val i).1 = a) r =
      (Finset.univ.filter fun b : Fin (w a).val => (T.val.symm ⟨a,b⟩).val < r).card := by
  unfold cnt
  symm
  refine Finset.card_bij (fun b _ => T.val.symm ⟨a,b⟩) ?_ ?_ ?_
  · intro b hb
    simp_all
  · intro b _ c _ h
    simpa using T.val.symm.injective h
  · intro x hx
    obtain ⟨⟨i,b⟩,rfl⟩ := T.val.symm.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hx
    obtain ⟨rfl,hx⟩ := hx
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

lemma row_rank {w : Shape N} (T : Tableau w) (i : Fin N) :
    (T.val i).2.val = cnt (Finset.univ.filter fun x => (T.val x).1 = (T.val i).1) i.val := by
  obtain ⟨⟨a,b⟩,rfl⟩ := T.val.symm.surjective i
  simp only [Equiv.apply_symm_apply]
  rw [row_count]
  have h : StrictMono (fun c : Fin (w a).val => T.val.symm ⟨a,c⟩) :=
    fun c d hcd => T.property.1 _ _ rfl hcd
  have he : (Finset.univ.filter fun c : Fin (w a).val =>
      (T.val.symm ⟨a,c⟩).val < (T.val.symm ⟨a,b⟩).val) =
      Finset.univ.filter (fun c : Fin (w a).val => c.val < b.val) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h.lt_iff_lt
  rw [he, Fin.card_filter_val_lt, min_eq_right b.isLt.le]
  exact congrArg (fun z : Cell w => z.2.val) (T.val.apply_symm_apply ⟨a,b⟩)

lemma binary_col {j : ℕ} (hj : j ≤ N) (T : Tableau (twoRow N j)) (i : Fin N) :
    (T.val i).2.val = if i ∈ path T then cnt (path T) i.val else cnt (path T)ᶜ i.val := by
  rw [row_rank]
  split <;> congr 1 <;> ext x <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Fin.ext_iff,
      binary_row hj] <;> split_ifs <;> simp_all

lemma path_size {j : ℕ} (hj : 2*j ≤ N) (T : Tableau (twoRow N j)) :
    (path T).card = j := by
  by_cases hN : N ≤ 1
  · have hj0 : j = 0 := by omega
    have h : path T = ∅ := by
      ext i
      simp [path, show (T.val i).1.val ≠ 1 by omega]
    simp [h,hj0]
  let b : Fin N := ⟨1,by omega⟩
  have h := row_count T b N
  have he : (Finset.univ.filter fun i => (T.val i).1 = b) = path T := by
    ext; simp [Fin.ext_iff,path,b]
  rw [he, cnt_end] at h
  simpa [width j (by omega : j ≤ N), b] using h

lemma path_good {j : ℕ} (hj : 2*j ≤ N) (T : Tableau (twoRow N j)) : Good (path T) N := by
  intro r hr
  have hsum := cnt_sum (path T) hr
  by_cases hN : N ≤ 1
  · have h := cnt_mono (path T) hr
    rw [cnt_end, path_size hj] at h
    omega
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  have hle : (twoRow N j b).val ≤ (twoRow N j a).val := by
    simp [width j (by omega : j ≤ N),a,b]
    omega
  have he : (Finset.univ.filter fun i => (T.val i).1 = b) = path T := by
    ext; simp [Fin.ext_iff,path,b]
  have hf : (Finset.univ.filter fun i => (T.val i).1 = a) = (path T)ᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Fin.ext_iff,
      binary_row (by omega : j ≤ N)]
    by_cases h : x ∈ path T <;> simp [a,h]
  have hc : cnt (path T) r ≤ cnt (path T)ᶜ r := by
    rw [← hf, ← he, row_count, row_count]
    apply Finset.card_le_card_of_injOn (Fin.castLE hle)
    · intro x hx
      have hh := T.property.2 ⟨a,Fin.castLE hle x⟩ ⟨b,x⟩ (by change (0 : ℕ) < 1; decide) rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_trans (show
        (T.val.symm ⟨a,Fin.castLE hle x⟩).val < (T.val.symm ⟨b,x⟩).val from hh)
        (Finset.mem_filter.mp hx).2⟩
    · exact fun x _ y _ h => Fin.ext (congrArg (@Fin.val (twoRow N j a).val) h)
  omega

lemma path_inj {j : ℕ} (hj : 2*j ≤ N) {T U : Tableau (twoRow N j)}
    (he : path T = path U) : T = U := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hh : j ≤ N := by omega
  exact cell_ext (by rw [binary_row hh, binary_row hh, he])
    (by rw [binary_col hh, binary_col hh, he])

def ofPath (j : ℕ) (P : Finset (Fin N)) (hg : Good P N) (hc : P.card = j) :
    Tableau (twoRow N j) := hc ▸ fill P hg

lemma ofPath_spec (j : ℕ) (P : Finset (Fin N)) (hg : Good P N) (hc : P.card = j) :
    path (ofPath j P hg hc) = P := by
  subst j
  exact path_fill P hg

def Valid (k t : ℕ) (P : Finset (Fin N)) :=
  Good P t ∧ P.card ≤ k ∧ k + 2 * cnt P t ≤ t + P.card

def stage (N k t : ℕ) := (Finset.univ : Finset (Finset (Fin N))).filter (Valid k t)

lemma mem_stage (P : Finset (Fin N)) (k t : ℕ) : P ∈ stage N k t ↔ Valid k t P := by
  simp [stage]

lemma before_insert {A : Finset (Fin N)} {i : Fin N} {r : ℕ} (h : r ≤ i.val) :
    cnt (insert i A) r = cnt A r := by
  simp [cnt, Finset.filter_insert, not_lt_of_ge h]

lemma validPair {i : Fin N} {A : Finset (Fin N)} (ha : i ∉ A) :
    (Valid k (i.val+1) A ↔ Valid k i.val A ∨ Valid k i.val (insert i A)) ∧
    (Valid k (i.val+1) (insert i A) ↔ Valid k i.val A ∧ Valid k i.val (insert i A)) := by
  have h1 : Good (insert i A) i.val ↔ Good A i.val := by
    unfold Good
    exact forall_congr' fun r => forall_congr' fun hr => by rw [before_insert hr]
  have h2 (P : Finset (Fin N)) : Good P (i.val+1) ↔ Good P i.val ∧ 2*cnt P (i.val+1) ≤ i.val+1 := by
    exact ⟨fun h => ⟨fun r hr => h r (by omega), h _ le_rfl⟩,
      fun h r hr => by rcases Nat.eq_or_lt_of_le hr with e|e; exact e.symm ▸ h.2; exact h.1 r (by omega)⟩
  unfold Valid
  rw [h2 A, h2 (insert i A), h1, cnt_next, cnt_next, if_neg ha, if_pos (Finset.mem_insert_self _ _),
    before_insert (le_refl i.val), Finset.card_insert_of_notMem ha]
  by_cases hg : Good A i.val
  · have hh := hg _ le_rfl
    simp only [hg, true_and]
    omega
  · simp [hg]

def undo (k : ℕ) (i : Fin N) (P : Finset (Fin N)) :=
  if i ∈ P ∨ Valid k i.val P then P else insert i P

lemma undo_valid (i : Fin N) (P : Finset (Fin N)) (h : Valid k (i.val+1) P) :
    Valid k i.val (undo k i P) ∧
      (undo k i P).erase i = P.erase i ∧
      (i ∈ P ↔ i ∈ undo k i P ∧ Valid k i.val (P.erase i)) := by
  by_cases hi : i ∈ P
  · have hh := (validPair (k := k) (Finset.notMem_erase i P)).2
    rw [Finset.insert_erase hi] at hh
    simp [undo, hi, (hh.mp h).1, (hh.mp h).2]
  · rcases (validPair (k := k) hi).1.mp h with ha|hb
    · simp [undo,hi,ha]
    · by_cases ha : Valid k i.val P <;> simp [undo,hi,ha,hb]

lemma stage_card (N k t : ℕ) (ht : t ≤ N) : (stage N k t).card ≤ N.choose k := by
  induction t with
  | zero =>
    have h : stage N k 0 = Finset.univ.powersetCard k := by
      ext P
      rw [mem_stage, Finset.mem_powersetCard]
      simp only [Valid, Good, cnt_zero, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨_,_,_⟩; omega
      · intro he
        exact ⟨fun r hr => by rw [show r = 0 by omega, cnt_zero], by omega, by omega⟩
    simp [h, Finset.card_powersetCard]
  | succ t ih =>
    let i : Fin N := ⟨t,ht⟩
    apply le_trans _ (ih (by omega))
    apply Finset.card_le_card_of_injOn (undo k i)
    · intro P hp
      exact (mem_stage _ _ _).mpr (undo_valid i P ((mem_stage _ _ _).mp hp)).1
    · intro P hp Q hq he
      have hP := undo_valid i P ((mem_stage _ _ _).mp hp)
      have hQ := undo_valid i Q ((mem_stage _ _ _).mp hq)
      have her : P.erase i = Q.erase i := by rw [← hP.2.1, ← hQ.2.1, he]
      have hm : i ∈ P ↔ i ∈ Q := by rw [hP.2.2,hQ.2.2,he,her]
      ext x
      by_cases hx : x = i
      · subst x; exact hm
      · simpa [hx] using (show x ∈ P.erase i ↔ x ∈ Q.erase i by rw [her])

def weight (t j : ℕ) : ℝ := Real.sqrt (t+1) / Real.sqrt ((t:ℝ)+1-2*j)

def factor (P S : Finset (Fin N)) (t : ℕ) : ℝ :=
  weight t (cnt P t) *
  (if ht : t < N then
    if (⟨t,ht⟩ : Fin N) ∈ P then
      if (⟨t,ht⟩ : Fin N) ∈ S then (t:ℝ) - cnt S t - cnt P t else (cnt P t:ℝ) - cnt S t
    else 1
  else 1)

def amp (P S : Finset (Fin N)) (t : ℕ) : ℝ :=
  ∏ r ∈ Finset.range t, factor P S r

lemma amp_step (P S : Finset (Fin N)) (i : Fin N) :
    amp P S (i.val+1) = amp P S i.val * (weight i.val (cnt P i.val) *
      (if i ∈ P then
        if i ∈ S then (i.val:ℝ) - cnt S i.val - cnt P i.val else (cnt P i.val:ℝ) - cnt S i.val
      else 1)) := by
  rw [amp, Finset.prod_range_succ, factor, dif_pos i.isLt]
  rfl

lemma amp_support (P S : Finset (Fin N)) (t : ℕ) (ht : t ≤ N) (h : amp P S t ≠ 0) :
    cnt P t ≤ cnt S t ∧ cnt P t + cnt S t ≤ t := by
  induction t with
  | zero => simp [cnt_zero]
  | succ t ih =>
    let i : Fin N := ⟨t,ht⟩
    change amp P S (i.val+1) ≠ 0 at h
    rw [amp_step] at h
    have hprev := ih (by omega) (left_ne_zero_of_mul h)
    change cnt P i.val ≤ cnt S i.val ∧ cnt P i.val + cnt S i.val ≤ i.val at hprev
    change cnt P (i.val+1) ≤ cnt S (i.val+1) ∧ cnt P (i.val+1) + cnt S (i.val+1) ≤ i.val+1
    rw [cnt_next, cnt_next]
    by_cases hp : i ∈ P <;> by_cases hs : i ∈ S <;> simp only [hp, hs, if_true, if_false] at h ⊢
    · have hn : cnt P i.val + cnt S i.val ≠ i.val := by
        intro he
        have hcast : (cnt P i.val:ℝ) + cnt S i.val = i.val := by exact_mod_cast he
        apply h
        rw [show (i.val:ℝ) - cnt S i.val - cnt P i.val = 0 by linarith]
        simp
      omega
    · have hn : cnt P i.val ≠ cnt S i.val := by
        intro he
        simp [he] at h
      omega
    · omega
    · omega

def TailEq (t : ℕ) (P S : Finset (Fin N)) := ∀ i : Fin N, t ≤ i.val → (i ∈ P ↔ i ∈ S)

def vec (k t : ℕ) (P : Finset (Fin N)) (S : SubsetOfSize N k) : ℝ :=
  if TailEq t P S.val then amp P S.val t else 0

lemma tail_card {P S : Finset (Fin N)} {t : ℕ} (h : TailEq t P S) :
    P.card + cnt S t = S.card + cnt P t := by
  have he : P.filter (fun i => ¬ i.val < t) = S.filter (fun i => ¬ i.val < t) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    by_cases hi : t ≤ i.val
    · simp [hi,h i hi]
    · simp [hi]
  have hp := Finset.card_filter_add_card_filter_not (s := P) (fun i => i.val < t)
  have hs := Finset.card_filter_add_card_filter_not (s := S) (fun i => i.val < t)
  rw [he] at hp
  unfold cnt
  omega

lemma amp_ins {A : Finset (Fin N)} (i : Fin N) (S : Finset (Fin N)) :
    amp (insert i A) S i.val = amp A S i.val := by
  refine Finset.prod_congr rfl fun r hr => ?_
  have hl := Finset.mem_range.mp hr
  simp only [factor, before_insert hl.le, dif_pos (hl.trans i.isLt), Finset.mem_insert,
    show (⟨r,hl.trans i.isLt⟩ : Fin N) ≠ i from fun e => hl.ne (congrArg Fin.val e), false_or]

lemma tail_ins {A : Finset (Fin N)} {i : Fin N} {S : Finset (Fin N)} (ha : i ∉ A) :
    (TailEq (i.val+1) (insert i A) S ↔ TailEq (i.val+1) A S) ∧
    (TailEq i.val A S ↔ TailEq (i.val+1) A S ∧ i ∉ S) ∧
    (TailEq i.val (insert i A) S ↔ TailEq (i.val+1) A S ∧ i ∈ S) := by
  have hs : TailEq (i.val+1) (insert i A) S ↔ TailEq (i.val+1) A S := by
    unfold TailEq
    exact forall_congr' fun x => forall_congr' fun hx => by
      simp [show x ≠ i from fun e => by subst x; omega]
  have h (P : Finset (Fin N)) :
      TailEq i.val P S ↔ TailEq (i.val+1) P S ∧ (i ∈ P ↔ i ∈ S) := by
    refine ⟨fun h => ⟨fun x hx => h x (by omega),h i le_rfl⟩, ?_⟩
    intro h x hx
    rcases Nat.eq_or_lt_of_le hx with e|e
    · rw [← Fin.ext e]; exact h.2
    · exact h.1 x e
  exact ⟨hs, by rw [h A]; simp [ha], by rw [h (insert i A),hs]; simp⟩

lemma vec_pair {A : Finset (Fin N)} {i : Fin N} (ha : i ∉ A) (k : ℕ) :
    let w := weight i.val (cnt A i.val)
    let v : ℝ := (k:ℝ) - A.card
    let u : ℝ := (i.val:ℝ) + 1 + A.card - k - 2 * cnt A i.val
    vec k (i.val+1) A = w • (vec k i.val A + vec k i.val (insert i A)) ∧
    vec k (i.val+1) (insert i A) =
      w • ((-v) • vec k i.val A + u • vec k i.val (insert i A)) := by
  intro w v u
  constructor <;> ext S <;>
    obtain ⟨h1,h2,h3⟩ := tail_ins (S := S.val) ha <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec, h1,h2,h3,amp_step,
      amp_ins, before_insert (le_refl i.val), Finset.mem_insert_self, ha, if_false, if_true] <;>
    by_cases ht : TailEq (i.val+1) A S.val <;> by_cases hs : i ∈ S.val <;>
    simp [w,ht,hs] <;> try ring1
  · have he := tail_card (h3.mpr ⟨ht,hs⟩)
    rw [Finset.card_insert_of_notMem ha, S.property, before_insert (le_refl i.val)] at he
    have hh : (A.card:ℝ) + 1 + cnt S.val i.val = (k:ℝ) + cnt A i.val := by exact_mod_cast he
    unfold u
    rw [show (i.val:ℝ) - cnt S.val i.val - cnt A i.val =
      i.val + 1 + (A.card:ℝ) - k - 2 * cnt A i.val by linarith]
    ring
  · have he := tail_card (h2.mpr ⟨ht,hs⟩)
    rw [S.property] at he
    have hh : (A.card:ℝ) + cnt S.val i.val = (k:ℝ) + cnt A i.val := by exact_mod_cast he
    unfold v
    rw [show (cnt A i.val:ℝ) - cnt S.val i.val = -((k:ℝ) - A.card) by linarith]
    ring

lemma invalid_zero {P : Finset (Fin N)} {t : ℕ} (ht : t ≤ N)
    (hg : Good P t) (hn : ¬ Valid k t P) : vec k t P = 0 := by
  ext S
  simp only [vec, Pi.zero_apply]
  split
  · rename_i he
    by_contra h
    have hs := amp_support P S.val t ht h
    have hc := tail_card he
    rw [S.property] at hc
    exact hn ⟨hg,by omega,by omega⟩
  · rfl

lemma weight_pos {t j : ℕ} (h : 2*j ≤ t) : 0 < weight t j := by
  have hh : (2:ℝ)*j ≤ t := by exact_mod_cast h
  have : 0 < (t:ℝ) + 1 - 2*j := by linarith
  unfold weight
  positivity

lemma prev_pair (W : Submodule ℝ (SubsetOfSize N k → ℝ)) {i : Fin N}
    (hn : ∀ P, Valid k (i.val+1) P → vec k (i.val+1) P ∈ W)
    {A : Finset (Fin N)} (ha : i ∉ A)
    (h : Valid k i.val A ∨ Valid k i.val (insert i A)) :
    vec k i.val A ∈ W ∧ vec k i.val (insert i A) ∈ W := by
  obtain ⟨hh,hh'⟩ := validPair (k := k) ha
  have hg := (hh.mpr h).1
  have hg1 : Good A i.val := fun r hr => hg r (by omega)
  have hg2 : Good (insert i A) i.val := by
    intro r hr
    rw [before_insert hr]
    exact hg1 r hr
  have hw := (weight_pos (hg1 _ le_rfl)).ne'
  obtain ⟨he,hf⟩ := vec_pair ha k
  have hsum := hn A (hh.mpr h)
  rw [he, W.smul_mem_iff hw] at hsum
  by_cases h1 : Valid k i.val A
  · by_cases h2 : Valid k i.val (insert i A)
    · have hdiff := hn (insert i A) (hh'.mpr ⟨h1,h2⟩)
      rw [hf, W.smul_mem_iff hw] at hdiff
      have hpos : (i.val:ℝ) + 1 - 2 * cnt A i.val ≠ 0 := by
        have hle : (2:ℝ) * cnt A i.val ≤ i.val := by exact_mod_cast hg1 _ le_rfl
        linarith
      have hy : vec k i.val (insert i A) ∈ W := by
        apply (W.smul_mem_iff hpos).mp
        convert W.add_mem hdiff (W.smul_mem ((k:ℝ) - A.card) hsum) using 1
        module
      exact ⟨(W.add_mem_iff_left hy).mp hsum, hy⟩
    · rw [invalid_zero i.isLt.le hg2 h2, add_zero] at hsum
      exact ⟨hsum,by rw [invalid_zero i.isLt.le hg2 h2]; exact W.zero_mem⟩
  · rw [invalid_zero i.isLt.le hg1 h1, zero_add] at hsum
    exact ⟨by rw [invalid_zero i.isLt.le hg1 h1]; exact W.zero_mem,hsum⟩

lemma stage_spans (t : ℕ) (ht : t ≤ N) (W : Submodule ℝ (SubsetOfSize N k → ℝ))
    (h : ∀ P, Valid k t P → vec k t P ∈ W) : ⊤ ≤ W := by
  induction t with
  | zero =>
    rw [← (Pi.basisFun ℝ (SubsetOfSize N k)).span_eq, Submodule.span_le]
    rintro _ ⟨S,rfl⟩
    have he : (Pi.basisFun ℝ (SubsetOfSize N k)) S = vec k 0 S.val := by
      ext T
      have hh : TailEq 0 S.val T.val ↔ T = S := by
        constructor
        · intro hh
          exact Subtype.ext (Finset.ext fun i => (hh i (Nat.zero_le _)).symm)
        · rintro rfl _ _
          rfl
      simp [vec, hh, amp, Pi.single_apply]
    rw [he]
    apply h
    refine ⟨fun r hr => ?_, S.property.le, ?_⟩
    · rw [show r = 0 by omega, cnt_zero]
    · simp [cnt_zero,S.property]
  | succ t ih =>
    apply ih (by omega)
    intro P hp
    let i : Fin N := ⟨t,ht⟩
    by_cases hi : i ∈ P
    · have he := prev_pair W (i := i) h (Finset.notMem_erase i P)
      rw [Finset.insert_erase hi] at he
      exact (he (Or.inr hp)).2
    · exact (prev_pair W h hi (Or.inl hp)).1

lemma valid_end (P : Finset (Fin N)) :
    Valid k N P ↔ Good P N ∧ P.card ≤ min k (N-k) ∧ k ≤ N := by
  rw [Valid,cnt_end, and_congr_right_iff]
  intro _
  omega

lemma vec_end (P : Finset (Fin N)) (S : SubsetOfSize N k) :
    vec k N P S = amp P S.val N := by
  rw [vec,if_pos (show TailEq N P S.val from fun i h => False.elim (by omega))]

lemma empty_vec : vec k N (∅ : Finset (Fin N)) = fun _ => 1 := by
  ext S
  rw [vec_end,amp]
  refine Finset.prod_eq_one fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  simp [factor, weight, cnt, hr', div_self (show Real.sqrt ((r:ℝ)+1) ≠ 0 by positivity)]

variable {n : ℕ}

abbrev Keys (n k : ℕ) := Unit ⊕ YoungIndices (subShape n k)

def code : Keys n k → Finset (Fin (n+1))
  | .inl _ => ∅
  | .inr ⟨_,T⟩ => path T

lemma bounds (j : SubLabels n k) :
    1 ≤ j.val ∧ j.val ≤ min k (n+1-k) ∧ 2*j.val ≤ n+1 := by
  have h := Finset.mem_Icc.mp j.property
  omega

lemma code_valid (hk : k ≤ n+1) (x : Keys n k) : Valid k (n+1) (code x) := by
  rw [valid_end]
  rcases x with _ | ⟨j,T⟩
  · exact ⟨fun r _ => by simp [code,cnt], by simp [code], hk⟩
  · have h := bounds j
    exact ⟨path_good h.2.2 T, (path_size h.2.2 T).trans_le h.2.1, hk⟩

lemma code_inj : Function.Injective (code (n := n) (k := k)) := by
  rintro (⟨⟩|⟨j,T⟩) (⟨⟩|⟨l,U⟩) he
  · rfl
  · have h := bounds l
    have hc : (path U).card = 0 := by rw [show path U = ∅ from he.symm]; rfl
    have hzero := (path_size h.2.2 U).symm.trans hc
    omega
  · have h := bounds j
    have hc : (path T).card = 0 := by rw [show path T = ∅ from he]; rfl
    have hzero := (path_size h.2.2 T).symm.trans hc
    omega
  · have h : j = l := Subtype.ext ((path_size (bounds j).2.2 T).symm.trans
      ((congrArg Finset.card he).trans (path_size (bounds l).2.2 U)))
    subst l
    have htu : T = U := path_inj (bounds j).2.2 he
    rw [htu]

lemma code_surj (P : Finset (Fin (n+1))) (h : Valid k (n+1) P) :
    ∃ x : Keys n k, code x = P := by
  rw [valid_end] at h
  by_cases hz : P.card = 0
  · exact ⟨.inl (), (Finset.card_eq_zero.mp hz).symm⟩
  let j : SubLabels n k := ⟨P.card, Finset.mem_Icc.mpr ⟨by omega,h.2.1⟩⟩
  exact ⟨.inr ⟨j, ofPath j.val P h.1 rfl⟩,ofPath_spec _ _ _ _⟩

lemma build (hk : k ≤ n+1) :
    ∃ B : Module.Basis (Keys n k) ℝ (SubsetOfSize (n+1) k → ℝ),
      ∀ x, B x = vec k (n+1) (code x) := by
  let f := fun x : Keys n k => vec k (n+1) (code x)
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    apply stage_spans (n+1) le_rfl
    intro P hP
    obtain ⟨x,rfl⟩ := code_surj P hP
    exact Submodule.subset_span ⟨x,rfl⟩
  have hc : Fintype.card (Keys n k) ≤ Module.finrank ℝ (SubsetOfSize (n+1) k → ℝ) := by
    rw [Module.finrank_pi,layer_card, ← Finset.card_univ]
    apply le_trans _ (stage_card (n+1) k (n+1) le_rfl)
    apply Finset.card_le_card_of_injOn code
    · exact fun x _ => (mem_stage _ _ _).mpr (code_valid hk x)
    · exact code_inj.injOn
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_le_finrank hs hc) hs,
    fun x => Module.Basis.mk_apply _ _ x⟩

def pair (h z : ℝ) (p q x y : Prop) : ℝ :=
  ((if p then (if x then h-1-z else -z) else 1) *
    (if q then (if y then h-z-(if x then 1 else 0)-(if p then 1 else 0)
       else (if p then 1 else 0)-z-(if x then 1 else 0)) else 1)) /
    Real.sqrt (h+1-2*(if p then 1 else 0))

def gap (h : ℝ) (p q : Prop) : ℝ :=
  if p then (if q then 1 else h) else if q then -h else 1

lemma root_identity (h : ℝ) (hh : 1 < h) :
    Real.sqrt (1 - (h⁻¹)^2) = Real.sqrt (h-1) * Real.sqrt (h+1) / h := by
  have hp : 0 < h := by linarith
  rw [show 1 - (h⁻¹)^2 = (h-1)*(h+1)/h^2 by field_simp; ring,
    Real.sqrt_div (mul_nonneg (by linarith) (by linarith)),
    Real.sqrt_mul (by linarith : 0 ≤ h-1), Real.sqrt_sq hp.le]

lemma mix_left (h A B C : ℝ) (hh : 1 < h) (he : h*A = -B+(h+1)*C) :
    A / Real.sqrt (h+1) = (-h)⁻¹ * (B / Real.sqrt (h+1)) +
      Real.sqrt (1 - ((-h)⁻¹)^2) * (C / Real.sqrt (h-1)) := by
  have hp : 0 < h := by linarith
  have hm : 0 < h-1 := by linarith
  rw [inv_neg, neg_sq, root_identity h hh]
  field_simp
  nlinarith [congrArg (fun r => r*C) (Real.sq_sqrt (by positivity : 0 ≤ h+1))]

lemma mix_right (h A B C : ℝ) (hh : 1 < h) (he : h*A = B+(h-1)*C) :
    A / Real.sqrt (h-1) = h⁻¹ * (B / Real.sqrt (h-1)) +
      Real.sqrt (1 - (h⁻¹)^2) * (C / Real.sqrt (h+1)) := by
  have hp : 0 < h := by linarith
  have hm : 0 < h-1 := by linarith
  rw [root_identity h hh]
  field_simp
  nlinarith [congrArg (fun r => r*C) (Real.sq_sqrt hm.le)]

lemma pair_swap (h z : ℝ) (p q x y : Prop) (hh : 1 ≤ h)
    (hp : p → 1 < h) (hz : h = 1 → z = 0) :
    pair h z p q y x = (gap h p q)⁻¹ * pair h z p q x y +
      Real.sqrt (1-((gap h p q)⁻¹)^2) * pair h z q p x y := by
  by_cases h₁ : p <;> by_cases h₂ : q
  · by_cases hx : x <;> by_cases hy : y <;> simp [pair,gap,h₁,h₂,hx,hy] <;> ring
  · have hl := hp h₁
    simp only [pair,gap, h₁,h₂,if_true,if_false, mul_one,one_mul, mul_zero, sub_zero,
      show h+1-2 = h-1 by ring]
    apply mix_right _ _ _ _ hl
    split_ifs <;> ring
  · rcases hh.eq_or_lt with h0|hl
    · subst h
      rw [hz rfl]
      by_cases hx : x <;> by_cases hy : y <;> norm_num [pair,gap,h₁,h₂,hx,hy,div_eq_mul_inv]
    · simp only [pair,gap,h₁,h₂,if_true,if_false,mul_one,one_mul,mul_zero,sub_zero,
        show h+1-2 = h-1 by ring]
      apply mix_left _ _ _ _ hl
      split_ifs <;> ring
  · simp [pair,gap,h₁,h₂]

variable {n : ℕ}
def flipAt (i : Fin n) (P : Finset (Fin (n+1))) := P.image (adjacentSwap i)

lemma flip_mem (i : Fin n) (P : Finset (Fin (n+1))) (x : Fin (n+1)) :
    x ∈ flipAt i P ↔ adjacentSwap i x ∈ P := mem_step i ⟨P,rfl⟩ x

lemma flip_cnt (i : Fin n) (P : Finset (Fin (n+1))) {r : ℕ} (hr : r ≠ i.val+1) :
    cnt (flipAt i P) r = cnt P r := by
  have hlt (x : Fin (n+1)) : (adjacentSwap i x).val < r ↔ x.val < r := by
    rw [adjacentSwap, Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  unfold cnt
  symm
  refine Finset.card_bij (fun x _ => adjacentSwap i x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
      (hlt x).mpr (Finset.mem_filter.mp hx).2⟩
  · exact fun x _ y _ h => (adjacentSwap i).injective h
  · intro y hy
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨x, Finset.mem_filter.mpr ⟨hx,(hlt x).mp hle⟩,rfl⟩

lemma factor_congr (P Q S R : Finset (Fin N)) (t : ℕ)
    (hc : cnt P t = cnt Q t) (hd : cnt S t = cnt R t)
    (hp : ∀ x : Fin N, x.val = t → (x ∈ P ↔ x ∈ Q))
    (hs : ∀ x : Fin N, x.val = t → (x ∈ S ↔ x ∈ R)) :
    factor P S t = factor Q R t := by
  unfold factor
  rw [hc,hd]
  split
  · rename_i ht
    simp only [hp ⟨t,ht⟩ rfl,hs ⟨t,ht⟩ rfl]
  · rfl

lemma factor_flip (i : Fin n) (P S : Finset (Fin (n+1))) {t : ℕ}
    (h : t ≠ i.val) (h' : t ≠ i.val+1) :
    factor (flipAt i P) S t = factor P S t ∧
    factor P (flipAt i S) t = factor P S t := by
  have hm (A : Finset (Fin (n+1))) (x : Fin (n+1)) (he : x.val = t) :
      x ∈ flipAt i A ↔ x ∈ A := by
    rw [flip_mem, adjacentSwap, Equiv.swap_apply_of_ne_of_ne
      (show x ≠ i.castSucc from fun e => h (he.symm.trans (congrArg Fin.val e)))
      (show x ≠ i.succ from fun e => h' (he.symm.trans (congrArg Fin.val e)))]
  exact ⟨factor_congr _ _ _ _ _ (flip_cnt i P h') rfl (hm P) (fun _ _ => Iff.rfl),
    factor_congr _ _ _ _ _ rfl (flip_cnt i S h') (fun _ _ => Iff.rfl) (hm S)⟩

def heightAt (i : Fin n) (P : Finset (Fin (n+1))) : ℝ := i.val + 1 - 2 * (cnt P i.val:ℝ)
def offset (i : Fin n) (P S : Finset (Fin (n+1))) : ℝ := (cnt S i.val:ℝ) - cnt P i.val

lemma factor_pair (i : Fin n) (P S : Finset (Fin (n+1))) :
    factor P S i.val * factor P S (i.val+1) =
    (weight i.val (cnt P i.val) * Real.sqrt ((i.val:ℝ)+1+1)) *
      pair (heightAt i P) (offset i P S) (i.castSucc ∈ P) (i.succ ∈ P)
        (i.castSucc ∈ S) (i.succ ∈ S) := by
  have ha (A : Finset (Fin (n+1))) :
      cnt A (i.val+1) = cnt A i.val + if i.castSucc ∈ A then 1 else 0 := cnt_next A i.castSucc
  simp only [factor, dif_pos (show i.val < n+1 by omega), dif_pos (show i.val+1 < n+1 by omega),
    ha, show (⟨i.val,by omega⟩ : Fin (n+1)) = i.castSucc from rfl,
    show (⟨i.val+1,by omega⟩ : Fin (n+1)) = i.succ from rfl, pair, heightAt, offset]
  unfold weight
  split_ifs <;> push_cast <;> ring_nf

def diff (i : Fin n) (P : Finset (Fin (n+1))) :=
  gap (heightAt i P) (i.castSucc ∈ P) (i.succ ∈ P)

lemma height_at_least (i : Fin n) (P : Finset (Fin (n+1))) (hg : Good P (n+1)) :
    1 ≤ heightAt i P ∧ (i.castSucc ∈ P → 1 < heightAt i P) := by
  have hx : (2:ℝ)*cnt P i.val ≤ i.val := by exact_mod_cast hg i.val (by omega)
  unfold heightAt
  refine ⟨by linarith, fun hi => ?_⟩
  have h := hg (i.castSucc.val+1) (by simp)
  rw [cnt_next, if_pos hi, Fin.val_castSucc] at h
  have hy : (2:ℝ)*(cnt P i.val+1) ≤ i.val+1 := by exact_mod_cast h
  linarith

lemma amp_swap (i : Fin n) (P S : Finset (Fin (n+1))) (hg : Good P (n+1)) :
    amp P (flipAt i S) (n+1) = (diff i P)⁻¹ * amp P S (n+1) +
      Real.sqrt (1-((diff i P)⁻¹)^2) * amp (flipAt i P) S (n+1) := by
  let t := i.val
  let post (A B : Finset (Fin (n+1))) := ∏ r ∈ Finset.range (n+1-(t+2)), factor A B (t+2+r)
  let common (A B : Finset (Fin (n+1))) :=
    amp A B t * (weight t (cnt A t) * Real.sqrt ((t:ℝ)+1+1)) * post A B
  have expand (A B : Finset (Fin (n+1))) :
      amp A B (n+1) = common A B *
        pair (heightAt i A) (offset i A B) (i.castSucc ∈ A) (i.succ ∈ A)
          (i.castSucc ∈ B) (i.succ ∈ B) := by
    have hcut : n+1 = t+2+(n+1-(t+2)) := by dsimp [t]; omega
    unfold amp common post
    conv => lhs; arg 1; rw [hcut]
    rw [Finset.prod_range_add,Finset.prod_range_succ,Finset.prod_range_succ,mul_assoc
      (∏ x ∈ Finset.range t, factor A B x) (factor A B t),factor_pair i A B]
    unfold amp
    dsimp only [t]
    ring
  have pre1 : amp (flipAt i P) S t = amp P S t :=
    Finset.prod_congr rfl fun r hr => (factor_flip i P S
      (Finset.mem_range.mp hr).ne (by have h := Finset.mem_range.mp hr; dsimp [t] at h; omega)).1
  have pre2 : amp P (flipAt i S) t = amp P S t :=
    Finset.prod_congr rfl fun r hr => (factor_flip i P S
      (Finset.mem_range.mp hr).ne (by have h := Finset.mem_range.mp hr; dsimp [t] at h; omega)).2
  have post1 : post (flipAt i P) S = post P S :=
    Finset.prod_congr rfl fun r _ => (factor_flip (t := t+2+r) i P S
      (by dsimp [t];omega) (by dsimp [t];omega)).1
  have post2 : post P (flipAt i S) = post P S :=
    Finset.prod_congr rfl fun r _ => (factor_flip (t := t+2+r) i P S
      (by dsimp [t];omega) (by dsimp [t];omega)).2
  have hcf (A : Finset (Fin (n+1))) : cnt (flipAt i A) i.val = cnt A i.val :=
    flip_cnt i A (by omega)
  have hc1 : common (flipAt i P) S = common P S := by unfold common; rw [pre1,post1,hcf]
  have hc2 : common P (flipAt i S) = common P S := by unfold common; rw [pre2,post2]
  have h1 : heightAt i (flipAt i P) = heightAt i P := by unfold heightAt; rw [hcf]
  have h2 : offset i (flipAt i P) S = offset i P S := by unfold offset; rw [hcf]
  have h3 : offset i P (flipAt i S) = offset i P S := by unfold offset; rw [hcf]
  have fl (A : Finset (Fin (n+1))) : i.castSucc ∈ flipAt i A ↔ i.succ ∈ A := by
    rw [flip_mem, adjacentSwap,Equiv.swap_apply_left]
  have fr (A : Finset (Fin (n+1))) : i.succ ∈ flipAt i A ↔ i.castSucc ∈ A := by
    rw [flip_mem, adjacentSwap,Equiv.swap_apply_right]
  rw [expand,expand P S,expand (flipAt i P) S,hc1,hc2,h1,h2,h3]
  simp only [fl,fr]
  by_cases he : amp P S t = 0
  · simp [common,he]
  obtain ⟨hh,hp⟩ := height_at_least i P hg
  have hz : heightAt i P = 1 → offset i P S = 0 := by
    intro h
    have ha := amp_support P S i.val (by omega) he
    have hb : 2*cnt P i.val = i.val := by
      unfold heightAt at h
      have heq : (2:ℝ)*cnt P i.val = i.val := by linarith
      exact_mod_cast heq
    unfold offset
    rw [show cnt S i.val = cnt P i.val by omega, sub_self]
  rw [pair_swap _ _ _ _ _ _ hh hp hz]
  unfold diff
  ring

lemma diff_content {j : ℕ} (hj : 2*j ≤ n+1) (T : Tableau (twoRow (n+1) j)) (i : Fin n) :
    ((content T i.succ - content T i.castSucc : ℤ) : ℝ) = diff i (path T) := by
  have hh : j ≤ n+1 := by omega
  have hs := cnt_sum (path T) (show i.val ≤ n+1 by omega)
  have hc : (cnt (path T) i.val:ℝ) + cnt (path T)ᶜ i.val = i.val := by exact_mod_cast hs
  have hn (A : Finset (Fin (n+1))) :
      cnt A i.succ.val = cnt A i.val + if i.castSucc ∈ A then 1 else 0 := cnt_next A i.castSucc
  simp only [content,binary_col hh,binary_row hh,hn,Fin.val_castSucc,diff,gap,heightAt,
    Finset.mem_compl]
  by_cases hp : i.castSucc ∈ path T <;> by_cases hq : i.succ ∈ path T <;>
    simp [hp,hq] <;> linarith

lemma good_flip (P : Finset (Fin (n+1))) (i : Fin n) (hg : Good P (n+1))
    (hm : Real.sqrt (1-((diff i P)⁻¹)^2) ≠ 0) :
    Good (flipAt i P) (n+1) ∧ ¬ (i.castSucc ∈ P ↔ i.succ ∈ P) := by
  have hn : heightAt i P ≠ 1 := by
    intro he
    apply hm
    unfold diff gap
    rw [he]
    split_ifs <;> norm_num
  have hl := (height_at_least i P hg).1.lt_of_ne hn.symm
  have hlt : 2 * cnt P i.val < i.val := by
    unfold heightAt at hl
    have h : (2:ℝ)*cnt P i.val < i.val := by linarith
    exact_mod_cast h
  constructor
  · intro r hr
    by_cases he : r = i.val+1
    · subst r
      have hc := cnt_next (flipAt i P) i.castSucc
      simp only [Fin.val_castSucc, flip_cnt i P (show i.val ≠ i.val+1 by omega)] at hc
      split at hc <;> omega
    · rw [flip_cnt i P he]
      exact hg r hr
  · intro he
    apply hm
    by_cases ha : i.succ ∈ P <;> simp [diff,gap,he,ha]

lemma path_swap_iff {j : ℕ} (hj : 2*j ≤ n+1) (U T : Tableau (twoRow (n+1) j)) (i : Fin n)
    (hne : ¬(i.castSucc ∈ path T ↔ i.succ ∈ path T)) :
    (∀ z, U.val z = T.val (adjacentSwap i z)) ↔ path U = flipAt i (path T) := by
  have hh : j ≤ n+1 := by omega
  constructor
  · intro h
    ext z
    rw [flip_mem]
    simp [path,h]
  intro he z
  apply cell_ext
  · rw [binary_row hh,binary_row hh,he]
    simp only [flip_mem]
  rw [binary_col hh,binary_col hh,he]
  have hec : (flipAt i (path T))ᶜ = flipAt i (path T)ᶜ := by
    ext x
    simp [flip_mem]
  rw [hec]
  have hA (P : Finset (Fin (n+1))) :
      cnt (flipAt i P) i.castSucc.val = cnt P i.val := flip_cnt i P (by simp)
  have hB (P : Finset (Fin (n+1))) :
      cnt (flipAt i P) i.succ.val = cnt P i.val + if i.succ ∈ P then 1 else 0 := by
    rw [show i.succ.val = i.castSucc.val+1 from rfl, cnt_next, hA]
    simp [flip_mem,adjacentSwap]
  have hC (P : Finset (Fin (n+1))) :
      cnt P i.succ.val = cnt P i.val + if i.castSucc ∈ P then 1 else 0 := cnt_next P i.castSucc
  simp only [flip_mem]
  by_cases hx : z = i.castSucc
  · subst z
    rw [adjacentSwap,Equiv.swap_apply_left,hA,hA,hC,hC]
    by_cases hl : i.castSucc ∈ path T <;> by_cases hr : i.succ ∈ path T <;>
      simp_all
  by_cases hy : z = i.succ
  · subst z
    rw [adjacentSwap,Equiv.swap_apply_right,hB,hB]
    by_cases hl : i.castSucc ∈ path T <;> by_cases hr : i.succ ∈ path T <;>
      simp_all
  · have ht : z.val ≠ i.val+1 := fun e => hy (Fin.ext e)
    rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne hx hy,flip_cnt i _ ht,flip_cnt i _ ht]

lemma alt_exists {j : ℕ} (hj : 2*j ≤ n+1) (T : Tableau (twoRow (n+1) j)) (i : Fin n)
    (hm : Real.sqrt (1-((diff i (path T))⁻¹)^2) ≠ 0) :
    ∃ U : Tableau (twoRow (n+1) j), path U = flipAt i (path T) ∧ U ≠ T ∧
      ∀ W : Tableau (twoRow (n+1) j), (∀ z, W.val z = T.val (adjacentSwap i z)) ↔ W = U := by
  obtain ⟨hg, hne⟩ := good_flip _ i (path_good hj T) hm
  have hc : (flipAt i (path T)).card = j := by
    rw [flipAt,Finset.card_image_of_injective _ (adjacentSwap i).injective,path_size hj]
  let U := ofPath j _ hg hc
  have hp : path U = flipAt i (path T) := ofPath_spec j _ hg hc
  refine ⟨U,hp,?_,?_⟩
  · intro he
    apply hne
    rw [he] at hp
    calc
      _ ↔ i.castSucc ∈ flipAt i (path T) := by conv => lhs; rw [hp]
      _ ↔ _ := by rw [flip_mem,adjacentSwap,Equiv.swap_apply_left]
  · intro W
    rw [path_swap_iff hj W T i hne, ← hp]
    exact ⟨fun he => path_inj hj he, fun he => by rw [he]⟩

lemma vec_swap (P : Finset (Fin (n+1))) (hg : Good P (n+1)) (i : Fin n) :
    vec k (n+1) P ∘ setStep i =
      (diff i P)⁻¹ • vec k (n+1) P +
      Real.sqrt (1-((diff i P)⁻¹)^2) • vec k (n+1) (flipAt i P) := by
  ext S
  simp only [Function.comp_apply, vec_end, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact amp_swap i P S.val hg

lemma within_block (i : Fin n) (j : SubLabels n k) (S T : Tableau (twoRow (n+1) j.val))
    (B : Module.Basis (Keys n k) ℝ (SubsetOfSize (n+1) k → ℝ))
    (hB : ∀ x, B x = vec k (n+1) (code x)) :
    B.repr (B (.inr ⟨j,T⟩) ∘ setStep i) (.inr ⟨j,S⟩) = generator _ i S T := by
  have hj := (bounds j).2.2
  have ht : B (.inr ⟨j,T⟩) = vec k (n+1) (path T) := hB _
  rw [ht,vec_swap _ (path_good hj T),← ht]
  unfold generator
  simp only [diff_content hj]
  by_cases hm : Real.sqrt (1-((diff i (path T))⁻¹)^2) = 0
  · rw [hm,zero_smul,add_zero,map_smul,Finsupp.smul_apply,Module.Basis.repr_self_apply]
    by_cases h : S = T
    · subst S; simp
    · simp [h,Ne.symm h]
  · obtain ⟨U,hU,hu,hiff⟩ := alt_exists hj T i hm
    have hv : B (.inr ⟨j,U⟩) = vec k (n+1) (flipAt i (path T)) := by
      rw [← hU]; exact hB _
    rw [← hv,map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      Module.Basis.repr_self_apply,Module.Basis.repr_self_apply]
    by_cases h : S = T
    · subst S; simp [hu]
    · by_cases he : S = U
      · subst S; simp [hu,hu.symm,hiff]
      · simp [h,Ne.symm h,he,Ne.symm he,hiff]

lemma cross_block (i : Fin n) (a b : SubLabels n k) (hne : a ≠ b)
    (S : Tableau (twoRow (n+1) a.val)) (T : Tableau (twoRow (n+1) b.val))
    (B : Module.Basis (Keys n k) ℝ (SubsetOfSize (n+1) k → ℝ))
    (hB : ∀ x, B x = vec k (n+1) (code x)) :
    B.repr (B (.inr ⟨b,T⟩) ∘ setStep i) (.inr ⟨a,S⟩) = 0 := by
  have hj := (bounds b).2.2
  have ht : B (.inr ⟨b,T⟩) = vec k (n+1) (path T) := hB _
  have hf (U : Tableau (twoRow (n+1) b.val)) : B.repr (B (.inr ⟨b,U⟩)) (.inr ⟨a,S⟩) = 0 := by
    rw [Module.Basis.repr_self_apply]
    simp [hne.symm]
  rw [ht,vec_swap _ (path_good hj T),← ht]
  by_cases hm : Real.sqrt (1-((diff i (path T))⁻¹)^2) = 0
  · rw [hm,zero_smul,add_zero,map_smul,Finsupp.smul_apply,hf,smul_zero]
  · obtain ⟨U,hU,_⟩ := alt_exists hj T i hm
    have hv : B (.inr ⟨b,U⟩) = vec k (n+1) (flipAt i (path T)) := by
      rw [← hU]; exact hB _
    rw [← hv,map_add,map_smul,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hf,hf,smul_zero,smul_zero,zero_add]

end Ballot

lemma subset_basis (n k : ℕ) (hk : k ≤ n+1) :
    HasYoungBasis (setStep (n := n) (k := k)) (subShape n k) := by
  obtain ⟨B,hB⟩ := Ballot.build hk
  refine ⟨B,(hB _).trans Ballot.empty_vec,?_⟩
  intro i a b S T
  by_cases h : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    exact Ballot.within_block i a S T B hB
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact Ballot.cross_block i a b h S T B hB

lemma cell_ext {N : ℕ} {w : Shape N} {a b : Cell w} (h : a.1.val = b.1.val) (h' : a.2.val = b.2.val) :
    a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  have he : i = i' := Fin.ext h
  subst i'
  exact congrArg (Sigma.mk i) (Fin.ext h')

namespace Young
variable {N n : ℕ} {w : Shape N}

def pos (T : Tableau w) (i : Fin N) : ℕ × ℕ := ((T.val i).1.val, (T.val i).2.val)

lemma pos_inj (T : Tableau w) : Function.Injective (pos T) := by
  intro i j h
  exact T.val.injective (cell_ext (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma upper {T : Tableau w} (i : Fin N) {r c : ℕ} (hr : r ≤ (pos T i).1)
    (hc : c ≤ (pos T i).2) (hw : Antitone w) :
    ∃ j ≤ i, pos T j = (r,c) := by
  let a : Fin N := ⟨r,lt_of_le_of_lt hr (T.val i).1.isLt⟩
  have hle : a ≤ (T.val i).1 := hr
  have hbd : c < (w a).val := lt_of_le_of_lt hc ((T.val i).2.isLt.trans_le (hw hle))
  let b : Cell w := ⟨a,⟨c,hbd⟩⟩
  let d : Cell w := ⟨(T.val i).1,⟨c,lt_of_le_of_lt hc (T.val i).2.isLt⟩⟩
  refine ⟨T.val.symm b, ?_, by unfold pos; rw [T.val.apply_symm_apply]⟩
  have hb : T.val.symm b ≤ T.val.symm d := by
    rcases hle.eq_or_lt with he|hl
    · exact le_of_eq (congrArg T.val.symm (cell_ext (congrArg Fin.val he) rfl))
    · exact (T.property.2 b d hl rfl).le
  refine hb.trans ?_
  have hd : T.val.symm d ≤ T.val.symm (T.val i) := by
    rcases hc.eq_or_lt with he|hl
    · exact le_of_eq (congrArg T.val.symm (cell_ext rfl he))
    · exact (T.property.1 d (T.val i) rfl hl).le
  simpa using hd

lemma pos_mono (T : Tableau w) (hw : Antitone w) {i j : Fin N} (h : pos T i ≤ pos T j) :
    i ≤ j := by
  obtain ⟨x,hx,he⟩ := upper (T := T) j h.1 h.2 hw
  exact (pos_inj T he) ▸ hx

lemma content_unique {v : Shape N} (T : Tableau w) (U : Tableau v)
    (hw : Antitone w) (hv : Antitone v) (h : ∀ i, content T i = content U i) :
    ∀ i, pos T i = pos U i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : ((pos T i).2:ℤ) - (pos T i).1 = ((pos U i).2:ℤ) - (pos U i).1 := h i
    rcases lt_trichotomy (pos T i).1 (pos U i).1 with hl|hl|hl
    · obtain ⟨j,hj,heq⟩ := upper (T := U) i hl.le (by omega : (pos T i).2 ≤ _) hv
      rcases hj.eq_or_lt with rfl|hlt
      · exact heq.symm
      · exact False.elim (hlt.ne (pos_inj T ((ih j hlt).trans heq)))
    · exact Prod.ext hl (by omega)
    · obtain ⟨j,hj,heq⟩ := upper (T := T) i hl.le (by omega : (pos U i).2 ≤ _) hw
      rcases hj.eq_or_lt with rfl|hlt
      · exact heq
      · exact False.elim (hlt.ne (pos_inj U ((ih j hlt).symm.trans heq)))

lemma shape_unique {v : Shape N} (T : Tableau w) (U : Tableau v)
    (h : ∀ i, pos T i = pos U i) : w = v := by
  have aux {w v : Shape N} (T : Tableau w) (U : Tableau v)
      (h : ∀ i, pos T i = pos U i) (a : Fin N) : w a ≤ v a := by
    by_contra! hlt
    obtain ⟨i,hi⟩ := T.val.surjective ⟨a,⟨(v a).val,hlt⟩⟩
    have he : pos U i = (a.val,(v a).val) := by rw [← h i,pos,hi]
    have hr : (U.val i).1 = a := Fin.ext (congrArg Prod.fst he)
    have hc : (U.val i).2.val = (v a).val := congrArg Prod.snd he
    have hx := (U.val i).2.isLt.trans_eq (congrArg (fun r => (v r).val) hr)
    omega
  exact le_antisymm (aux T U h) (aux U T fun i => (h i).symm)

lemma tab_unique (T U : Tableau w) (hw : Antitone w)
    (h : ∀ i, content T i = content U i) : T = U := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have he := content_unique T U hw hw h i
  exact cell_ext (congrArg Prod.fst he) (congrArg Prod.snd he)

lemma first_zero (T : Tableau w) (hw : Antitone w) (i : Fin N) (hi : i.val = 0) :
    content T i = 0 := by
  obtain ⟨j,hj,he⟩ := upper (T := T) i (Nat.zero_le _) (Nat.zero_le _) hw
  have heq : j = i := by omega
  subst j
  change ((pos T i).2:ℤ) - (pos T i).1 = 0
  rw [he]; simp

variable {v : Shape (n+1)}
def Sw (T U : Tableau v) (i : Fin n) := ∀ z, U.val z = T.val (adjacentSwap i z)

lemma sw_symm {T U : Tableau v} {i : Fin n} (h : Sw T U i) : Sw U T i := by
  intro z
  rw [h,adjacentSwap,Equiv.swap_apply_self]

lemma swap_order (i : Fin n) (x y : Fin (n+1)) (h : x < y)
    (hne : x ≠ i.castSucc ∨ y ≠ i.succ) : adjacentSwap i x < adjacentSwap i y := by
  simp only [adjacentSwap, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,ne_eq] at * <;> omega

lemma sw_make (T : Tableau v) (i : Fin n)
    (hr : (pos T i.castSucc).1 ≠ (pos T i.succ).1)
    (hc : (pos T i.castSucc).2 ≠ (pos T i.succ).2) : ∃ U, Sw T U i := by
  let e := (adjacentSwap i).trans T.val
  refine ⟨⟨e, ?_,?_⟩,fun _ => rfl⟩
  · intro a b hab ha
    apply swap_order i _ _ (T.property.1 a b hab ha)
    by_contra! he
    apply hr
    rw [← he.1,← he.2,pos,pos,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact congrArg Fin.val hab
  · intro a b ha hab
    apply swap_order i _ _ (T.property.2 a b ha hab)
    by_contra! he
    apply hc
    rw [← he.1,← he.2,pos,pos,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hab

lemma increase (T U : Tableau v) (hw : Antitone v) (i : Fin n)
    (h : U.val.symm (T.val i.succ) < U.val.symm (T.val i.castSucc)) : ∃ V, Sw T V i := by
  have hn : ¬ pos T i.castSucc ≤ pos T i.succ := by
    have he (x) : pos U (U.val.symm (T.val x)) = pos T x := by unfold pos; rw [Equiv.apply_symm_apply]
    intro hle
    apply h.not_ge
    exact pos_mono U hw (by rw [he,he]; exact hle)
  have hm : ¬ pos T i.succ ≤ pos T i.castSucc := fun h =>
    (show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_ge (pos_mono T hw h)
  apply sw_make
  · intro he
    rcases le_total (pos T i.castSucc).2 (pos T i.succ).2 with h|h
    · exact hn ⟨he.le,h⟩
    · exact hm ⟨he.ge,h⟩
  · intro he
    rcases le_total (pos T i.castSucc).1 (pos T i.succ).1 with h|h
    · exact hn ⟨h,he.le⟩
    · exact hm ⟨h,he.ge⟩

lemma sorted_perm (p : Equiv.Perm (Fin (n+1))) (h : StrictMono p) : ∀ x, p x = x := by
  have aux (q : Equiv.Perm (Fin (n+1))) (hq : StrictMono q) (x : Fin (n+1)) : x ≤ q x := by
    induction x using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have hlt := hq (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at *
      omega
  intro x
  have hh := aux p.symm (fun a b hab => h.lt_iff_lt.mp (by simpa using hab)) (p x)
  exact le_antisymm (by simpa using hh) (aux p h x)

lemma connected (hw : Antitone v) (p : Tableau v → Prop) (T : Tableau v) (hT : p T)
    (hs : ∀ U V i, Sw U V i → p U → p V) (U : Tableau v) : p U := by
  let score := fun V : Tableau v => ∑ x : Fin (n+1), x.val * (U.val.symm (V.val x)).val
  obtain ⟨V,hV,hmax⟩ := Finset.exists_max_image (Finset.univ.filter p) score
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩
  have hv := (Finset.mem_filter.mp hV).2
  let q := V.val.trans U.val.symm
  suffices StrictMono q by
    have he : V = U := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact U.val.symm.injective ((sorted_perm q this x).trans (U.val.symm_apply_apply x).symm)
    exact he ▸ hv
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  by_contra! h
  have hlt := lt_of_le_of_ne h (q.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne')
  obtain ⟨W,hw'⟩ := increase V U hw i hlt
  have hm := hmax W (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs V W i hw' hv⟩)
  let f := fun x : Fin (n+1) => x.val * (q x).val
  let g := fun x : Fin (n+1) => x.val * (q (adjacentSwap i x)).val
  have he : score W = ∑ x, g x := Finset.sum_congr rfl fun x _ => by
    simp only [hw' x,g,q,Equiv.trans_apply]
  rw [he] at hm
  change ∑ x, g x ≤ ∑ x, f x at hm
  let s := Finset.univ.erase i.castSucc
  have hi : i.succ ∈ s := Finset.mem_erase.mpr ⟨(show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne',Finset.mem_univ _⟩
  have hsub : ∑ x ∈ s.erase i.succ, g x = ∑ x ∈ s.erase i.succ, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hx
    simp [g,f,adjacentSwap,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h2).1 h1]
  rw [← Finset.sum_erase_add _ g (Finset.mem_univ i.castSucc), ← Finset.sum_erase_add _ f
    (Finset.mem_univ i.castSucc),← Finset.sum_erase_add _ g hi, ← Finset.sum_erase_add _ f hi,hsub] at hm
  simp only [g,f,adjacentSwap,Equiv.swap_apply_left,Equiv.swap_apply_right,Fin.val_succ,
    Fin.val_castSucc] at hm
  have hlt' : (q i.succ).val < (q i.castSucc).val := hlt
  nlinarith

lemma sw_pos {T U : Tableau v} {i : Fin n} (h : Sw T U i) (z : Fin (n+1)) :
    pos U z = pos T (adjacentSwap i z) := by unfold pos; rw [h]

lemma sw_content {T U : Tableau v} {i : Fin n} (h : Sw T U i) (z : Fin (n+1)) :
    content U z = content T (adjacentSwap i z) := by unfold content; rw [h]

def delta (T : Tableau v) (i : Fin n) : ℝ :=
  ((content T i.succ - content T i.castSucc : ℤ) : ℝ)

def beta (T : Tableau v) (i : Fin n) : ℝ := Real.sqrt (1 - (delta T i)⁻¹ ^ 2)

lemma sw_delta {T U : Tableau v} {i : Fin n} (h : Sw T U i) :
    delta U i = -delta T i := by
  rw [delta,delta,sw_content h,sw_content h,adjacentSwap,Equiv.swap_apply_left,
    Equiv.swap_apply_right,← neg_sub, Int.cast_neg]

lemma sw_beta {T U : Tableau v} {i : Fin n} (h : Sw T U i) :
    beta U i = beta T i := by rw [beta,beta,sw_delta h,inv_neg,neg_sq]

lemma sw_big {T U : Tableau v} {i : Fin n} (hw : Antitone v) (h : Sw T U i) :
    delta T i ≤ -2 ∨ 2 ≤ delta T i := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have h1 : ¬ pos T i.succ ≤ pos T i.castSucc := fun hs => hlt.not_ge (pos_mono T hw hs)
  have h2 : ¬ pos U i.succ ≤ pos U i.castSucc := fun hs => hlt.not_ge (pos_mono U hw hs)
  rw [sw_pos h,sw_pos h,adjacentSwap,Equiv.swap_apply_left,Equiv.swap_apply_right] at h2
  have hx : content T i.succ - content T i.castSucc ≤ -2 ∨
      2 ≤ content T i.succ - content T i.castSucc := by
    change ¬ ((pos T i.succ).1 ≤ (pos T i.castSucc).1 ∧
      (pos T i.succ).2 ≤ (pos T i.castSucc).2) at h1
    change ¬ ((pos T i.castSucc).1 ≤ (pos T i.succ).1 ∧
      (pos T i.castSucc).2 ≤ (pos T i.succ).2) at h2
    unfold pos at h1 h2
    unfold content
    dsimp only at *
    omega
  unfold delta
  exact_mod_cast hx

lemma small_gap (T : Tableau v) (i : Fin n) (hw : Antitone v) (h : ¬∃ U, Sw T U i) :
    delta T i = 1 ∨ delta T i = -1 := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have h1 : ¬ pos T i.succ ≤ pos T i.castSucc := fun hs => hlt.not_ge (pos_mono T hw hs)
  have h2 : pos T i.castSucc ≤ pos T i.succ := by
    by_contra he
    apply h
    apply sw_make
    · intro hr
      rcases le_total (pos T i.castSucc).2 (pos T i.succ).2 with hc|hc
      · exact he ⟨hr.le,hc⟩
      · exact h1 ⟨hr.ge,hc⟩
    · intro hc
      rcases le_total (pos T i.castSucc).1 (pos T i.succ).1 with hr|hr
      · exact he ⟨hr,hc.le⟩
      · exact h1 ⟨hr,hc.ge⟩
  have hmid (a b : ℕ) (hl : pos T i.castSucc ≤ (a,b)) (hu : (a,b) ≤ pos T i.succ) :
      pos T i.castSucc = (a,b) ∨ pos T i.succ = (a,b) := by
    obtain ⟨j,hj,he⟩ := upper (T := T) i.succ hu.1 hu.2 hw
    have hlow : i.castSucc ≤ j := pos_mono T hw (by rw [he];exact hl)
    have hcase : j = i.castSucc ∨ j = i.succ := by
      simp only [Fin.le_def, Fin.val_succ,Fin.val_castSucc] at hlow hj
      simp only [Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    rcases hcase with rfl|rfl <;> simp [he]
  have he : pos T i.castSucc ≠ pos T i.succ := (pos_inj T).ne hlt.ne
  have hx : content T i.succ - content T i.castSucc = 1 ∨
      content T i.succ - content T i.castSucc = -1 := by
    have hr := h2.1
    have hc := h2.2
    rcases hr.eq_or_lt with hrow|hrow
    · have hcol : (pos T i.castSucc).2 < (pos T i.succ).2 :=
        hc.lt_of_ne (fun e => he (Prod.ext hrow e))
      have hh := hmid (pos T i.castSucc).1 ((pos T i.castSucc).2+1)
        ⟨le_rfl,Nat.le_succ _⟩ ⟨hr,hcol⟩
      simp only [pos,Prod.mk.injEq,content] at hh hrow ⊢
      omega
    · have hh := hmid ((pos T i.castSucc).1+1) (pos T i.castSucc).2
        ⟨Nat.le_succ _,le_rfl⟩ ⟨hrow,hc⟩
      simp only [pos,Prod.mk.injEq,content] at hh ⊢
      omega
  unfold delta
  exact_mod_cast hx

abbrev GroupN (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev Space (n : ℕ) := GroupN n → ℝ

def shift (i : Fin n) : Space n →ₗ[ℝ] Space n where
  toFun f := f ∘ permStep i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma shift_twice (i : Fin n) (f : Space n) : shift i (shift i f) = f := by
  ext x
  change f (permStep i (permStep i x)) = f x
  congr 1
  ext z
  simp [permStep,adjacentSwap]

def jm (n : ℕ) : ℕ → (Space n →ₗ[ℝ] Space n)
  | 0 => 0
  | t+1 => if h : t < n then
      let S := shift (n := n) ⟨t,h⟩
      (S.comp (jm n t)).comp S + S
    else 0

lemma jm_step (i : Fin n) (f : Space n) :
    jm n i.succ.val f = shift i (jm n i.castSucc.val (shift i f)) + shift i f := by
  simp [Fin.val_succ,jm,i.isLt]

def coeff (T : Tableau v) (j : Fin (n+1)) : ℝ := content T j

def Transform (v : Shape (n+1)) (F : Tableau v → Tableau v → Space n) : Prop :=
  (∀ A T, F A T 1 = if A = T then 1 else 0) ∧
  (∀ A T i, (¬∃ U, Sw T U i) → shift i (F A T) = (delta T i)⁻¹ • F A T) ∧
  ∀ A T U i, Sw T U i →
    shift i (F A T) = (delta T i)⁻¹ • F A T + beta T i • F A U

lemma jm_eval (hw : Antitone v) {F : Tableau v → Tableau v → Space n} (hf : Transform v F)
    (A : Tableau v) (j : Fin (n+1)) (T : Tableau v) :
    jm n j.val (F A T) = coeff T j • F A T := by
  induction j using Fin.induction generalizing T with
  | zero => simp [jm,coeff, first_zero T hw 0 rfl]
  | succ i ih =>
    rw [jm_step]
    have hd : delta T i = coeff T i.succ - coeff T i.castSucc := by
      simp [coeff,delta]
    suffices he : jm n i.castSucc.val (shift i (F A T)) =
        coeff T i.succ • shift i (F A T) - F A T by
      rw [he,map_sub,map_smul,shift_twice,sub_add_cancel]
    by_cases h : ∃ U, Sw T U i
    · obtain ⟨U,hU⟩ := h
      have hne : delta T i ≠ 0 := by rcases sw_big hw hU with h|h <;> linarith
      have hu : coeff U i.castSucc = coeff T i.succ := by
        rw [coeff,sw_content hU, adjacentSwap, Equiv.swap_apply_left, coeff]
      rw [hf.2.2 A T U i hU,map_add,map_smul,map_smul,ih,ih,hu]
      have h1 := mul_inv_cancel₀ hne
      rw [hd] at h1
      ext x
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hd]
      linear_combination -(F A T x) * h1
    · rw [hf.2.1 A T i h,map_smul,ih]
      rcases small_gap T i hw h with h|h <;> rw [h] <;> ext x <;>
        simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,inv_one,inv_neg] <;>
        rw [h] at hd <;> linarith [congrArg (fun a : ℝ => a * F A T x) hd]

lemma jm_one (j : Fin (n+1)) :
    jm n j.val (fun _ => 1) = (j.val:ℝ) • (fun _ => 1) := by
  induction j using Fin.induction with
  | zero => simp [jm]
  | succ i ih =>
    have he : shift i (fun _ => 1) = fun _ => 1 := rfl
    rw [jm_step,he,ih,map_smul,he,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,
      add_smul,one_smul]

abbrev Sh (n : ℕ) := ↥(nontrivialShapes n)
abbrev Lab (n : ℕ) := Unit ⊕ RegLabels n
abbrev K (n : ℕ) := Unit ⊕ YoungIndices (regShape n)

def eig : Lab n → Fin (n+1) → ℝ
  | .inl _ => fun i => i.val
  | .inr ⟨_,T⟩ => coeff T

lemma anti (s : Sh n) : Antitone s.val := (Finset.mem_filter.mp s.property).2.1

lemma eig_inj : Function.Injective (eig (n := n)) := by
  have hm (s : Sh n) (T : Tableau s.val) : (fun i : Fin (n+1) => (i.val:ℝ)) ≠ coeff T := by
    intro h
    have h1 : content T (Fin.last n) = n := by
      have he := (congrFun h (Fin.last n)).symm
      simp only [coeff,Fin.val_last] at he
      exact_mod_cast he
    have h2 := (Finset.mem_filter.mp s.property).2.2.2
    have h3 := (T.val (Fin.last n)).2.isLt
    have h4 : (s.val (T.val (Fin.last n)).1).val ≤ (s.val 0).val := anti s (Fin.zero_le _)
    unfold content at h1
    dsimp only at h1
    omega
  rintro (⟨⟩|⟨s,T⟩) (⟨⟩|⟨t,U⟩) he
  · rfl
  · exact False.elim (hm t U he)
  · exact False.elim (hm s T he.symm)
  · have hh (i) : content T i = content U i := by
      have heq : (content T i : ℝ) = content U i := congrFun he i
      exact_mod_cast heq
    have hst : s = t := Subtype.ext (shape_unique T U (content_unique T U (anti s) (anti t) hh))
    subst t
    rw [tab_unique T U (anti s) hh]

lemma separate (s : Finset (Lab n)) (F : Lab n → Space n)
    (he : ∀ x (j : Fin (n+1)), jm n j.val (F x) = eig x j • F x)
    (hz : ∑ x ∈ s, F x = 0) (x : Lab n) (hx : x ∈ s) : F x = 0 := by
  induction s using Finset.induction_on generalizing F x with
  | empty => simp at hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hz
    have vanish (b : Lab n) (hb : b ∈ s) : F b = 0 := by
      have hne : eig b ≠ eig a := eig_inj.ne (fun h => ha (h ▸ hb))
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      let H := fun t => (eig t j - eig a j) • F t
      have hh : ∑ t ∈ s, H t = 0 := by
        have heq := congrArg (jm n j.val) hz
        rw [map_add,he,map_sum,map_zero] at heq
        simp_rw [he] at heq
        have he' := congrArg (fun v : Space n => eig a j • v) hz
        simp only [smul_add,smul_zero] at he'
        simp only [H,sub_smul, Finset.sum_sub_distrib,← Finset.smul_sum]
        exact sub_eq_zero.mpr (add_left_cancel (heq.trans he'.symm))
      have hv := ih H (fun t l => by
        simp only [H,map_smul,he]; rw [smul_comm]) hh b hb
      exact (smul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hj)
    rcases Finset.mem_insert.mp hx with rfl|h
    · rwa [Finset.sum_eq_zero vanish,add_zero] at hz
    · exact vanish x h

abbrev Family (n : ℕ) := ∀ s : Sh n, Tableau s.val → Tableau s.val → Space n

def vecF (F : Family n) : K n → Space n
  | .inl _ => fun _ => 1
  | .inr ⟨⟨s,A⟩,T⟩ => F s A T

def colF (F : Family n) (c : K n → ℝ) : Lab n → Space n
  | .inl _ => c (.inl ()) • (fun _ : GroupN n => (1:ℝ))
  | .inr ⟨s,T⟩ => ∑ A : Tableau s.val, c (.inr ⟨⟨s,A⟩,T⟩) • F s A T

lemma col_comm {A : Type} [Fintype A] (f : A → A → Space n) :
    (∑ t, ∑ a, f a t) = ∑ a, ∑ t, f a t := Finset.sum_comm

set_option maxHeartbeats 800000 in
lemma independent (F : Family n) (hf : ∀ s, Transform s.val (F s)) :
    LinearIndependent ℝ (vecF F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : ∑ x, colF F c x = 0 := by
    rw [← hc]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma,colF,vecF,Fintype.sum_unique]
    apply congrArg (fun z : Space n => c (.inl ()) • (fun _ : GroupN n => (1:ℝ)) + z)
    refine Finset.sum_congr rfl fun s _ => ?_
    exact col_comm (n := n) (fun a t : Tableau s.val => c (.inr ⟨⟨s,a⟩,t⟩) • F s a t)
  have he (x : Lab n) (j : Fin (n+1)) :
      jm n j.val (colF F c x) = eig x j • colF F c x := by
    rcases x with _|⟨s,T⟩
    · simp only [colF,eig,map_smul,jm_one]; rw [smul_comm]
    · simp only [colF,eig,map_sum,Finset.smul_sum,map_smul,jm_eval (anti s) (hf s)]
      exact Finset.sum_congr rfl fun A _ => smul_comm _ _ _
  have h := fun x => separate _ _ he hz x (Finset.mem_univ _)
  rintro (⟨⟩|⟨⟨s,A⟩,T⟩)
  · simpa [colF] using congrFun (h (.inl ())) 1
  · let d := fun U : Tableau s.val => c (.inr ⟨⟨s,U⟩,T⟩)
    let p := fun X : Tableau s.val => ∑ U, d U • F s U X = 0
    have hp : p T := h (.inr ⟨s,T⟩)
    have hstep (X Y : Tableau s.val) (i : Fin n) (hs : Sw X Y i) (hx : p X) : p Y := by
      have hy := congrArg (shift i) (show ∑ U, d U • F s U X = 0 from hx)
      simp only [map_sum,map_smul,(hf s).2.2 _ _ _ _ hs,smul_add, Finset.sum_add_distrib,map_zero] at hy
      simp_rw [smul_comm (d _) (delta X i)⁻¹, smul_comm (d _) (beta X i),
        ← Finset.smul_sum] at hy
      unfold p at hx
      rw [hx,smul_zero,zero_add] at hy
      have hb : beta X i ≠ 0 := by
        apply ne_of_gt
        apply Real.sqrt_pos.mpr
        rw [inv_pow]
        have hlt : 1 < delta X i ^ 2 := by rcases sw_big (anti s) hs with h|h <;> nlinarith
        exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hlt)
      exact (smul_eq_zero.mp hy).resolve_left hb
    have hh := congrFun (show ∑ U, d U • F s U A = 0 from connected (anti s) p T hp hstep A) 1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,(hf s).1,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply] at hh
    exact hh

lemma sw_ne {T U : Tableau v} {i : Fin n} (h : Sw T U i) : T ≠ U := by
  intro he
  subst U
  have hx := T.val.injective (h i.castSucc)
  rw [adjacentSwap,Equiv.swap_apply_left] at hx
  exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne hx

lemma formula (F : Family n) (hf : ∀ s, Transform s.val (F s)) (i : Fin n) (s : Sh n)
    (A T : Tableau s.val) :
    shift i (F s A T) = ∑ U, generator s.val i U T • F s A U := by
  by_cases h : ∃ U, Sw T U i
  · obtain ⟨U,hU⟩ := h
    rw [Fintype.sum_eq_add T U (sw_ne hU), (hf s).2.2 A T U i hU]
    · simp [generator,delta,beta,(sw_ne hU).symm,show ∀ z, U.val z = T.val (adjacentSwap i z) from hU]
    · rintro W ⟨hne,hw⟩
      have hn : ¬ ∀ z, W.val z = T.val (adjacentSwap i z) := by
        intro he
        apply hw
        exact Subtype.ext (Equiv.ext fun z => (he z).trans (hU z).symm)
      simp [generator,hne,hn]
  · rw [Fintype.sum_eq_single T, (hf s).2.1 A T i h]
    · simp [generator,delta]
    · intro U hu
      have hn : ¬ ∀ z, U.val z = T.val (adjacentSwap i z) := fun he => h ⟨U,he⟩
      simp [generator,hu,hn]

lemma reg_basis_of (F : Family n) (hf : ∀ s, Transform s.val (F s))
    (hc : Fintype.card (K n) = (n+1).factorial) :
    HasYoungBasis (permStep (n := n)) (regShape n) := by
  have hd : Fintype.card (K n) = Module.finrank ℝ (Space n) := by
    rw [Module.finrank_pi, Fintype.card_perm, Fintype.card_fin,hc]
  let B := basisOfLinearIndependentOfCardEqFinrank (independent F hf) hd
  have hb : ⇑B = vecF F := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨B,by rw [hb];rfl,?_⟩
  intro i a b S T
  have he : B (.inr ⟨b,T⟩) ∘ permStep i =
      ∑ U, generator (regShape n b) i U T • B (.inr ⟨b,U⟩) := by
    rw [hb]
    rcases b with ⟨s,A⟩
    exact formula F hf i s A T
  rw [he,map_sum,Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply,Module.Basis.repr_self_apply,smul_eq_mul]
  by_cases hab : a = b
  · subst a
    rw [Matrix.blockDiagonal'_apply_eq]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    simp [Ne.symm hab]

namespace Bubble
variable {X : Type}

def desc (p : GroupN n) (i : Fin n) := p i.succ < p i.castSucc

def rank (p : GroupN n) := ∑ x : Fin (n+1), x.val * (n-(p x).val)

lemma dec {p : GroupN n} {i : Fin n} (h : desc p i) : rank (permStep i p) < rank p := by
  let f := fun x : Fin (n+1) => x.val * (n-(p x).val)
  let g := fun x : Fin (n+1) => x.val * (n-(p (adjacentSwap i x)).val)
  let s := Finset.univ.erase i.castSucc
  have hi : i.succ ∈ s := Finset.mem_erase.mpr ⟨(show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne',Finset.mem_univ _⟩
  have hsub : ∑ x ∈ s.erase i.succ, g x = ∑ x ∈ s.erase i.succ, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hx
    simp [g,f,adjacentSwap,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h2).1 h1]
  change ∑ x, g x < ∑ x, f x
  rw [← Finset.sum_erase_add _ g (Finset.mem_univ i.castSucc),← Finset.sum_erase_add _ f
    (Finset.mem_univ i.castSucc),← Finset.sum_erase_add _ g hi,← Finset.sum_erase_add _ f hi,hsub]
  simp only [g,f,adjacentSwap,Equiv.swap_apply_left,Equiv.swap_apply_right,Fin.val_succ,
    Fin.val_castSucc,add_mul,one_mul]
  have hlt : (p i.succ).val < (p i.castSucc).val := h
  omega

lemma twice (p : GroupN n) (i : Fin n) : permStep i (permStep i p) = p := by
  ext z
  simp [permStep,adjacentSwap]

lemma terminal (p : GroupN n) (h : ¬∃ i, desc p i) : p = 1 := by
  apply Equiv.ext
  apply sorted_perm
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  exact lt_of_le_of_ne (le_of_not_gt (fun he => h ⟨i,he⟩))
    (p.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne)

def far (i j : Fin n) := i.val+1 < j.val ∨ j.val+1 < i.val

lemma away {i j : Fin n} (h : far i j) :
    adjacentSwap i j.castSucc = j.castSucc ∧ adjacentSwap i j.succ = j.succ := by
  unfold far at h
  constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;>
    simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] <;> omega

lemma comm {i j : Fin n} (h : far i j) (x : Fin (n+1)) :
    adjacentSwap i (adjacentSwap j x) = adjacentSwap j (adjacentSwap i x) := by
  have he (z : Fin (n+1)) : adjacentSwap i (adjacentSwap i z) = z := Equiv.swap_apply_self _ _ _
  have hf := away h
  have ha : adjacentSwap i x = j.castSucc ↔ x = j.castSucc := by
    rw [← hf.1, (adjacentSwap i).injective.eq_iff,hf.1]
  have hb : adjacentSwap i x = j.succ ↔ x = j.succ := by
    rw [← hf.2, (adjacentSwap i).injective.eq_iff,hf.2]
  simp only [show adjacentSwap j = Equiv.swap j.castSucc j.succ from rfl,
    Equiv.swap_apply_def,ha,hb]
  split_ifs <;> simp [hf.1,hf.2]

lemma near {i j : Fin n} (h : i.val+1 = j.val) :
    i.succ = j.castSucc ∧ adjacentSwap i j.succ = j.succ ∧
    adjacentSwap j i.castSucc = i.castSucc := by
  refine ⟨Fin.ext h,?_,?_⟩ <;> apply Equiv.swap_apply_of_ne_of_ne <;>
    simp only [ne_eq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] <;> omega

lemma braid {i j : Fin n} (h : i.val+1 = j.val) (x : Fin (n+1)) :
    adjacentSwap i (adjacentSwap j (adjacentSwap i x)) =
    adjacentSwap j (adjacentSwap i (adjacentSwap j x)) := by
  obtain ⟨hm,hr,hl⟩ := near h
  have hi : adjacentSwap i i.castSucc = i.succ := Equiv.swap_apply_left _ _
  have hi' : adjacentSwap i i.succ = i.castSucc := Equiv.swap_apply_right _ _
  have hj : adjacentSwap j i.succ = j.succ := hm.symm ▸ Equiv.swap_apply_left j.castSucc j.succ
  have hj' : adjacentSwap j j.succ = i.succ := (Equiv.swap_apply_right _ _).trans hm.symm
  by_cases h1 : x = i.castSucc
  · rw [h1,hi,hj,hr,hl,hi,hj]
  by_cases h2 : x = i.succ
  · rw [h2,hi',hl,hi,hj,hr,hj']
  by_cases h3 : x = j.succ
  · rw [h3,hr,hj',hi',hl]
  have h4 : x ≠ j.castSucc := hm ▸ h2
  simp [adjacentSwap,Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne h4 h3]

def foldPerm (S : Fin n → X → X) (x₀ : X) (p : GroupN n) : X :=
  if h : ∃ i, desc p i then S h.choose (foldPerm S x₀ (permStep h.choose p)) else x₀
termination_by rank p
decreasing_by exact dec h.choose_spec

lemma fold_step (S : Fin n → X → X) (x₀ : X)
    (hs : ∀ i x, S i (S i x) = x)
    (hc : ∀ i j, far i j → ∀ x, S i (S j x) = S j (S i x))
    (hb : ∀ i j, i.val+1 = j.val → ∀ x, S i (S j (S i x)) = S j (S i (S j x)))
    (p : GroupN n) (i : Fin n) :
    foldPerm S x₀ (permStep i p) = S i (foldPerm S x₀ p) := by
  let F := foldPerm S x₀
  have H (q : GroupN n) (a : Fin n) (ha : desc q a) : F q = S a (F (permStep a q)) := by
    induction q using (measure rank).wf.induction generalizing a with
    | h q ih =>
      have hex : ∃ i, desc q i := ⟨a,ha⟩
      suffices hh : ∀ b, desc q b → S b (F (permStep b q)) = S a (F (permStep a q)) by
        change foldPerm S x₀ q = _
        rw [foldPerm,dif_pos hex]
        exact hh _ hex.choose_spec
      have hn (i j : Fin n) (hi : desc q i) (hj : desc q j) (he : i.val+1 = j.val) :
          S i (F (permStep i q)) = S j (F (permStep j q)) := by
        obtain ⟨hm,hr,hl⟩ := near he
        have h1 : desc (permStep i q) j := by
          change q (adjacentSwap i j.succ) < q (adjacentSwap i j.castSucc)
          rw [hr,← hm,adjacentSwap,Equiv.swap_apply_right]
          exact lt_trans (show q j.succ < q i.succ by rw [hm];exact hj) hi
        have h2 : desc (permStep j q) i := by
          change q (adjacentSwap j i.succ) < q (adjacentSwap j i.castSucc)
          rw [hl,hm,adjacentSwap,Equiv.swap_apply_left]
          exact lt_trans hj (show q j.castSucc < q i.castSucc by rw [← hm];exact hi)
        have h3 : desc (permStep j (permStep i q)) i := by
          change q (adjacentSwap i (adjacentSwap j i.succ)) < q (adjacentSwap i (adjacentSwap j i.castSucc))
          rw [hl,hm,show adjacentSwap j j.castSucc = j.succ from Equiv.swap_apply_left _ _,hr,
            show adjacentSwap i i.castSucc = i.succ from Equiv.swap_apply_left _ _,hm]
          exact hj
        have h4 : desc (permStep i (permStep j q)) j := by
          change q (adjacentSwap j (adjacentSwap i j.succ)) < q (adjacentSwap j (adjacentSwap i j.castSucc))
          rw [hr,← hm,show adjacentSwap i i.succ = i.castSucc from Equiv.swap_apply_right _ _,hl,
            show adjacentSwap j j.succ = j.castSucc from Equiv.swap_apply_right _ _,← hm]
          exact hi
        have heq : permStep i (permStep j (permStep i q)) = permStep j (permStep i (permStep j q)) := by
          apply Equiv.ext;intro z; exact congrArg q (braid he z)
        rw [ih _ (dec hi) _ h1,ih _ (dec hj) _ h2,
          ih _ (lt_trans (dec h1) (dec hi)) _ h3,ih _ (lt_trans (dec h2) (dec hj)) _ h4,heq,hb i j he]
      intro b hb'
      by_cases he : a = b
      · rw [he]
      by_cases h1 : b.val+1 = a.val
      · exact hn _ _ hb' ha h1
      by_cases h2 : a.val+1 = b.val
      · exact (hn _ _ ha hb' h2).symm
      have hfar : far a b := by unfold far;omega
      have hd (i j : Fin n) (h : far i j) (h' : desc q j) : desc (permStep i q) j := by
        change q (adjacentSwap i j.succ) < q (adjacentSwap i j.castSucc)
        rw [(away h).1,(away h).2];exact h'
      have heq : permStep b (permStep a q) = permStep a (permStep b q) := by
        apply Equiv.ext;intro z;exact congrArg q (comm hfar z)
      rw [ih _ (dec hb') _ (hd b a (Or.symm hfar) ha),ih _ (dec ha) _ (hd a b hfar hb'),
          heq,hc _ _ hfar]
  by_cases h : desc p i
  · change F _ = S i (F p)
    rw [H p i h,hs]
  · have hh : desc (permStep i p) i := by
      change p (adjacentSwap i i.succ) < p (adjacentSwap i i.castSucc)
      rw [adjacentSwap,Equiv.swap_apply_right,Equiv.swap_apply_left]
      exact lt_of_le_of_ne (le_of_not_gt h) (p.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne)
    simpa only [twice] using H _ _ hh
end Bubble

abbrev Fill (v : Shape (n+1)) := Fin (n+1) ≃ Cell v
def slide (i : Fin n) (t : Fill v) : Fill v := (adjacentSwap i).trans t
def color (t : Fill v) (i : Fin (n+1)) : ℝ := ((t i).2.val:ℝ) - (t i).1.val
def d (i : Fin n) (t : Fill v) : ℝ := color t i.succ - color t i.castSucc
def b (x : ℝ) := Real.sqrt (1 - x⁻¹^2)
def act (i : Fin n) (f : Fill v → ℝ) (t : Fill v) :=
  (d i t)⁻¹ * f t + b (d i t) * f (slide i t)
def restrictF (f : Fill v → ℝ) : Tableau v → ℝ := fun T => f T.val
def extendF (f : Tableau v → ℝ) (t : Fill v) := if ht : IsStandard t then f ⟨t,ht⟩ else 0
def move (i : Fin n) (f : Tableau v → ℝ) := restrictF (act i (extendF f))

lemma dre (i : Fin n) (T : Tableau v) : d i T.val = delta T i := by
  simp [d,color,delta,content]

lemma abs_d (hw : Antitone v) (T : Tableau v) (i : Fin n) :
    1 ≤ (d i T.val)^2 := by
  rw [dre]
  by_cases h : ∃ U, Sw T U i
  · obtain ⟨U,hu⟩ := h
    rcases sw_big hw hu with h|h <;> nlinarith
  · rcases small_gap T i hw h with h|h <;> rw [h] <;> norm_num

lemma b_sq {x : ℝ} (hx : 1 ≤ x^2) : b x ^ 2 = 1 - x⁻¹^2 := by
  apply Real.sq_sqrt
  rw [inv_pow]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hx)

lemma b_neg (x : ℝ) : b (-x) = b x := by simp [b]

lemma agree (hw : Antitone v) (i : Fin n) (f : Fill v → ℝ) :
    move i (restrictF f) = restrictF (act i f) := by
  ext T
  simp only [move,restrictF,act,extendF,dif_pos T.property]
  by_cases h : ∃ U, Sw T U i
  · obtain ⟨U,hU⟩ := h
    have he : slide i T.val = U.val := Equiv.ext fun z => (hU z).symm
    simp [he,U.property]
  · rw [dre]
    rcases small_gap T i hw h with h|h <;> simp [h,b]

lemma ss (i : Fin n) (t : Fill v) : slide i (slide i t) = t := by
  apply Equiv.ext
  intro z
  exact congrArg t (Equiv.swap_apply_self _ _ _)

lemma color_slide (t : Fill v) (i : Fin n) (x : Fin (n+1)) : color (slide i t) x = color t (adjacentSwap i x) := rfl

lemma ds (i : Fin n) (t : Fill v) : d i (slide i t) = -d i t := by
  simp [d,color_slide,adjacentSwap]

lemma inv_act (hw : Antitone v) (i : Fin n) (f : Tableau v → ℝ) : move i (move i f) = f := by
  rw [show move i f = restrictF (act i (extendF f)) from rfl,agree hw]
  ext T
  simp only [restrictF,act,ds,ss,b_neg,inv_neg,extendF,dif_pos T.property]
  nlinarith [congrArg (fun a => a * f T) (b_sq (abs_d hw T i))]

lemma far_act (hw : Antitone v) (i j : Fin n) (h : Bubble.far i j) (f : Tableau v → ℝ) :
    move i (move j f) = move j (move i f) := by
  have aux (a b : Fin n) (h : Bubble.far a b) (t : Fill v) :
      d b (slide a t) = d b t := by
    simp only [d,color_slide,(Bubble.away h).1,(Bubble.away h).2]
  rw [show move j f = restrictF (act j (extendF f)) from rfl,
    show move i f = restrictF (act i (extendF f)) from rfl,agree hw,agree hw]
  ext T
  have hc : slide j (slide i T.val) = slide i (slide j T.val) :=
    Equiv.ext fun z => congrArg T.val (Bubble.comm h z)
  simp only [restrictF,act,aux _ _ h,aux _ _ (Or.symm h),hc]
  ring

lemma mix (x y A B C D E F : ℝ) (hx : 1 ≤ x^2) (hy : 1 ≤ y^2) (hz : x+y ≠ 0) :
    x⁻¹*(y⁻¹*(x⁻¹*A+b x*B)+b y*((x+y)⁻¹*C+b (x+y)*D)) +
      b x*((x+y)⁻¹*((-x)⁻¹*B+b x*A)+b (x+y)*(y⁻¹*E+b y*F)) =
    y⁻¹*(x⁻¹*(y⁻¹*A+b y*C)+b x*((x+y)⁻¹*B+b (x+y)*E)) +
      b y*((x+y)⁻¹*((-y)⁻¹*C+b y*A)+b (x+y)*(x⁻¹*D+b x*F)) := by
  have h1 : x ≠ 0 := by intro h;rw [h] at hx;norm_num at hx
  have h2 : y ≠ 0 := by intro h;rw [h] at hy;norm_num at hy
  have hh := congrArg (fun a => a * ((x+y)⁻¹*A)) (b_sq hx)
  have hh' := congrArg (fun a => a * ((x+y)⁻¹*A)) (b_sq hy)
  rw [inv_neg, inv_neg]
  have hc : x⁻¹*y⁻¹ = (x+y)⁻¹*(x⁻¹+y⁻¹) := by field_simp; ring
  linear_combination hh - hh' + (x⁻¹*A-y⁻¹*A+b x*B-b y*C) * hc

lemma distance_two (hw : Antitone v) (T : Tableau v) (i j : Fin n) (h : i.val+1 = j.val) :
    d i T.val + d j T.val ≠ 0 := by
  rw [d,d,(Bubble.near h).1]
  intro he
  have hd : content T j.succ = content T i.castSucc := by
    have hc : color T.val j.succ = color T.val i.castSucc := by linarith
    have h1 (x) : color T.val x = (content T x:ℝ) := by simp [content,color]
    rw [h1,h1] at hc
    exact_mod_cast hc
  let a := i.castSucc
  let c := j.succ
  have hlt : a.val + 2 = c.val := by simp [a,c,h]
  have hne : ¬ pos T c ≤ pos T a := fun hx => by
    have ht := pos_mono T hw hx
    omega
  change (((pos T c).2:ℤ) - (pos T c).1) = ((pos T a).2:ℤ) - (pos T a).1 at hd
  change ¬ ((pos T c).1 ≤ (pos T a).1 ∧ (pos T c).2 ≤ (pos T a).2) at hne
  have hr : (pos T a).1 < (pos T c).1 := by omega
  have hs : (pos T a).2 < (pos T c).2 := by omega
  obtain ⟨u,hu,eu⟩ := upper (T := T) c hr.le le_rfl hw
  obtain ⟨z,hz,ez⟩ := upper (T := T) c le_rfl hs.le hw
  have ha : a ≤ u := pos_mono T hw (by rw [eu];exact ⟨le_rfl,hs.le⟩)
  have hb : a ≤ z := pos_mono T hw (by rw [ez];exact ⟨hr.le,le_rfl⟩)
  have hu1 : u ≠ a := fun e => hs.ne (by rw [← e,eu])
  have hu2 : u ≠ c := fun e => hr.ne (by rw [← e,eu])
  have hz1 : z ≠ a := fun e => hr.ne (by rw [← e,ez])
  have hz2 : z ≠ c := fun e => hs.ne (by rw [← e,ez])
  have huz : u = z := by omega
  exact hr.ne (by simpa only [eu,ez] using congrArg (fun r => (pos T r).1) huz)

lemma adjacent_d (t : Fill v) (i j : Fin n) (h : i.val+1 = j.val) :
    d j (slide i t) = d i t + d j t ∧ d i (slide j t) = d i t + d j t := by
  obtain ⟨hm,hr,hl⟩ := Bubble.near h
  have h1 : adjacentSwap i j.castSucc = i.castSucc := by rw [← hm,adjacentSwap,Equiv.swap_apply_right]
  have h2 : adjacentSwap j j.castSucc = j.succ := Equiv.swap_apply_left _ _
  simp only [d,color_slide,h1,h2,hr,hl,hm]
  constructor <;> ring

lemma braid_act (hw : Antitone v) (i j : Fin n) (h : i.val+1 = j.val) (f : Tableau v → ℝ) :
    move i (move j (move i f)) = move j (move i (move j f)) := by
  have he (a b c : Fin n) : move a (move b (move c f)) =
      restrictF (act a (act b (act c (extendF f)))) := by
    exact (congrArg (move a) (agree hw b (act c (extendF f)))).trans (agree hw a _)
  rw [he,he]
  ext T
  let t := T.val
  have ht : slide i (slide j (slide i t)) = slide j (slide i (slide j t)) :=
    Equiv.ext fun z => congrArg t (Bubble.braid h z)
  have h1 : d i (slide j (slide i t)) = d j t := by
    rw [(adjacent_d _ _ _ h).2, ds,(adjacent_d _ _ _ h).1];ring
  have h2 : d j (slide i (slide j t)) = d i t := by
    rw [(adjacent_d _ _ _ h).1, ds,(adjacent_d _ _ _ h).2];ring
  change act i (act j (act i (extendF f))) t = act j (act i (act j (extendF f))) t
  simp only [act,h1,h2,(adjacent_d t i j h).1,(adjacent_d t i j h).2,ds,b_neg,ss,ht]
  exact mix _ _ _ _ _ _ _ _ (abs_d hw T i) (abs_d hw T j) (distance_two hw T i j h)

lemma construct (hw : Antitone v) : ∃ F, Transform v F := by
  let start (A T : Tableau v) : ℝ := if A = T then 1 else 0
  let G := fun A => Bubble.foldPerm (move (v := v)) (start A)
  have he (A p i) : G A (permStep i p) = move i (G A p) :=
    Bubble.fold_step _ _ (inv_act hw) (far_act hw) (braid_act hw) _ _
  refine ⟨fun A T p => G A p T,?_,?_,?_⟩
  · intro A T
    have hn : ¬∃ i : Fin n, Bubble.desc 1 i := by
      rintro ⟨i,hi⟩
      exact (show i.castSucc < i.succ from Fin.castSucc_lt_succ).not_gt hi
    simp [G,Bubble.foldPerm,hn,start]
  · intro A T i hn
    ext p
    change G A (permStep i p) T = (delta T i)⁻¹ * G A p T
    rw [he]
    rcases small_gap T i hw hn with h|h <;>
      simp [move,restrictF,act,dre,h,b,extendF,T.property]
  · intro A T U i h
    ext p
    change G A (permStep i p) T = (delta T i)⁻¹ * G A p T + beta T i * G A p U
    rw [he]
    have hu : slide i T.val = U.val := Equiv.ext fun z => (h z).symm
    simp [move,restrictF,act,dre,hu,b,beta,extendF,U.property,T.property]

namespace Count
variable {N : ℕ}
abbrev Box (N : ℕ) := Fin N × Fin N
abbrev Node (N : ℕ) := {s : Finset (Box N) // ∀ a ∈ s, ∀ b : Box N, b ≤ a → b ∈ s}
def E (s t : Node N) := s.val ⊆ t.val ∧ s.val.card + 1 = t.val.card
def up (s : Node N) := Finset.univ.filter (E s)
def dn (s : Node N) := Finset.univ.filter (fun t => E t s)
def topSet (s : Node N) (i : Fin N) := Finset.univ.filter (fun j => (i,j) ∈ s.val)
def len (s : Node N) (i : Fin N) := (topSet s i).card

lemma mem (s : Node N) (i j : Fin N) : (i,j) ∈ s.val ↔ j.val < len s i := by
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun x : Fin N => x.val < j.val+1) ⊆ topSet s i := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.property _ h _ ⟨le_rfl,
        show x.val ≤ j.val from Nat.le_of_lt_succ (Finset.mem_filter.mp hx).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt,min_eq_right j.isLt] at hc
    exact hc
  · intro h
    by_contra hn
    have hsub : topSet s i ⊆ Finset.univ.filter (fun x : Fin N => x.val < j.val) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra! he
      exact hn (s.property _ (Finset.mem_filter.mp hx).2 _ ⟨le_rfl,he⟩)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt,min_eq_right j.isLt.le] at hc
    exact h.not_ge hc

lemma len_anti (s : Node N) : Antitone (len s) := by
  intro i j hij
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.property _ (Finset.mem_filter.mp hx).2 _
    ⟨hij,le_rfl⟩⟩

lemma sum_len (s : Node N) : ∑ i, len s i = s.val.card := by
  have he : s.val = Finset.univ.biUnion (fun i => (topSet s i).image (fun j => (i,j))) := by
    ext ⟨i,j⟩
    simp [topSet]
  conv => rhs; rw [he]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ =>
      (Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)).symm
  · intro i _ j _ hij
    rw [Function.onFun,Finset.disjoint_left]
    rintro x ha hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hb
    exact hij (Prod.mk.inj h).1.symm

lemma missing {s t : Node N} (h : E s t) : ∃ a, a ∉ s.val ∧ insert a s.val = t.val := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (t.val \ s.val).card = 1 by
    rw [Finset.card_sdiff_of_subset h.1,← h.2];simp)
  have hm := Finset.mem_sdiff.mp (show a ∈ t.val \ s.val by rw [ha]; simp)
  exact ⟨a,hm.2,Finset.eq_of_subset_of_card_le (Finset.insert_subset hm.1 h.1)
    (by rw [Finset.card_insert_of_notMem hm.2,h.2])⟩

lemma add_at (s : Node N) (hs : s.val.card < N) (i : Fin N)
    (h : ∀ r < i, len s i < len s r) :
    ∃ t ∈ up s, ∃ j, (i,j) ∈ t.val ∧ (i,j) ∉ s.val := by
  have hc : len s i ≤ s.val.card := by
    rw [← sum_len]
    exact Finset.single_le_sum (fun x _ => Nat.zero_le (len s x)) (Finset.mem_univ i)
  let j : Fin N := ⟨len s i,by omega⟩
  have hn : (i,j) ∉ s.val := by rw [mem];exact lt_irrefl _
  let t := insert (i,j) s.val
  have ht : ∀ a ∈ t, ∀ b : Box N, b ≤ a → b ∈ t := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with he|he
    · subst a
      rcases b with ⟨r,c⟩
      have hr : r ≤ i := hb.1
      have hcol : c.val ≤ len s i := hb.2
      rcases hr.eq_or_lt with rfl|hl
      · rcases hcol.eq_or_lt with he|he
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (Fin.ext he)))
        · exact Finset.mem_insert.mpr (Or.inr ((mem _ _ _).mpr he))
      · exact Finset.mem_insert.mpr (Or.inr ((mem _ _ _).mpr (lt_of_le_of_lt hcol (h r hl))))
    · exact Finset.mem_insert.mpr (Or.inr (s.property _ he _ hb))
  exact ⟨⟨t,ht⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_insert _ _,
    (Finset.card_insert_of_notMem hn).symm⟩,j,Finset.mem_insert_self _ _,hn⟩

lemma diag_count (s : Node N) (hs : s.val.card < N) :
    (dn s).card + 1 ≤ (up s).card := by
  have hex (t : ↥(dn s)) := missing (show E t.val s from (Finset.mem_filter.mp t.property).2)
  choose a ha ea using hex
  have hm (t : ↥(dn s)) : a t ∈ s.val := by rw [← ea t];simp
  have high (t : ↥(dn s)) {x : Box N} (hx : x ∈ s.val) (hle : a t ≤ x) : x = a t := by
    rw [← ea t] at hx
    exact (Finset.mem_insert.mp hx).resolve_right fun h => ha t (t.val.property _ h _ hle)
  have ltN (t : ↥(dn s)) : (a t).1.val + 1 < N := by
    have hi : Finset.univ.filter (fun r : Fin N => r.val < (a t).1.val+1) ⊆
        s.val.image Prod.fst := by
      intro r hr
      exact Finset.mem_image.mpr ⟨(r,(a t).2),s.property _ (hm t) _
        ⟨Nat.le_of_lt_succ (Finset.mem_filter.mp hr).2,le_rfl⟩,rfl⟩
    have hh := (Finset.card_le_card hi).trans Finset.card_image_le
    rw [Fin.card_filter_val_lt,min_eq_right (a t).1.isLt] at hh
    exact lt_of_le_of_lt hh hs
  let f : Option ↥(dn s) → Fin N
    | none => ⟨0,by omega⟩
    | some t => ⟨(a t).1.val+1,ltN t⟩
  have hf : Function.Injective f := by
    rintro (_|t) (_|u) he <;> simp [f,Fin.ext_iff] at he ⊢
    have hrow : (a t).1 = (a u).1 := Fin.ext he
    have heq : a t = a u := by
      rcases le_total (a t).2 (a u).2 with h|h
      · exact (high t (hm u) ⟨hrow.le,h⟩).symm
      · exact high u (hm t) ⟨hrow.ge,h⟩
    apply Subtype.ext
    apply Subtype.ext
    have hh := (ea t).trans (ea u).symm
    rw [heq] at hh
    have ht := ha t
    rw [heq] at ht
    simpa [ht,ha u] using congrArg (fun z : Finset (Box N) => z.erase (a u)) hh
  have he (o) : ∀ r < f o, len s (f o) < len s r := by
    intro r hr
    cases o with
    | none => exact False.elim (Nat.not_lt_zero _ hr)
    | some t =>
      have hr' : r ≤ (a t).1 := Nat.le_of_lt_succ hr
      have h1 := (mem s _ _).mp (hm t)
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h1 (len_anti s hr'))
      by_contra! h
      have hh := high t ((mem s _ _).mpr h) ⟨show (a t).1.val ≤ (a t).1.val+1 by omega,le_rfl⟩
      simpa [f,Fin.ext_iff] using congrArg Prod.fst hh
  choose g hg j hj using fun o => add_at s hs (f o) (he o)
  have hgi : Function.Injective g := by
    intro x y heq
    obtain ⟨z,hz,ez⟩ := missing (show E s (g y) from (Finset.mem_filter.mp (hg y)).2)
    have h1 := (hj x).1
    have h2 := (hj y).1
    rw [heq,← ez] at h1
    rw [← ez] at h2
    exact hf (congrArg Prod.fst (((Finset.mem_insert.mp h1).resolve_right (hj x).2).trans
      ((Finset.mem_insert.mp h2).resolve_right (hj y).2).symm))
  have hc := Fintype.card_le_of_injective (fun o => (⟨g o,hg o⟩ : ↥(up s)))
    (fun x y h => hgi (congrArg Subtype.val h))
  simpa using hc

lemma off_count (s t : Node N) (hne : s ≠ t) :
    ((dn s) ∩ (dn t)).card ≤ ((up s) ∩ (up t)).card := by
  by_cases he : ((dn s) ∩ (dn t)).Nonempty
  · obtain ⟨r,hr⟩ := he
    have aux (u) (hu : u ∈ dn s ∩ dn t) :
        u.val = s.val ∩ t.val ∧ u.val.card+1 = s.val.card ∧ u.val.card+1 = t.val.card := by
      have h := Finset.mem_inter.mp hu
      obtain ⟨h1,h2⟩ := (show E u s from (Finset.mem_filter.mp h.1).2)
      obtain ⟨h3,h4⟩ := (show E u t from (Finset.mem_filter.mp h.2).2)
      refine ⟨Finset.eq_of_subset_of_card_le (Finset.subset_inter h1 h3) ?_,h2,h4⟩
      by_contra! h
      exact hne (Subtype.ext ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (show s.val.card ≤ (s.val ∩ t.val).card by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
    obtain ⟨hi,h1,h2⟩ := aux _ hr
    have hc := Finset.card_union_add_card_inter s.val t.val
    rw [← hi] at hc
    let u : Node N := ⟨s.val ∪ t.val,by
      intro a ha b hb
      exact Finset.mem_union.mpr ((Finset.mem_union.mp ha).imp
        (fun h => s.property _ h _ hb) (fun h => t.property _ h _ hb))⟩
    refine le_trans (show (dn s ∩ dn t).card ≤ 1 from Finset.card_le_one.mpr
      fun x hx y hy => Subtype.ext ((aux x hx).1.trans (aux y hy).1.symm)) ?_
    apply Finset.card_pos.mpr
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.subset_union_left,
      show s.val.card+1 = (s.val ∪ t.val).card by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Finset.subset_union_right,show t.val.card+1 = (s.val ∪ t.val).card by omega⟩⟩⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

def U (f : Node N → ℕ) (t : Node N) := ∑ s ∈ dn t, f s
def D (f : Node N → ℕ) (t : Node N) := ∑ s ∈ up t, f s

lemma switch (s : Finset (Node N)) (F : Node N → Finset (Node N)) (f : Node N → ℕ) :
    (∑ x ∈ s, ∑ y ∈ F x, f y) =
    ∑ y, (s.filter fun x => y ∈ F x).card * f y := by
  have hh (y) : (s.filter fun x => y ∈ F x).card * f y = ∑ _ ∈ s.filter (fun x => y ∈ F x), f y := by simp
  simp_rw [hh]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

lemma du (s : Node N) (f : Node N → ℕ) (hs : s.val.card < N) :
    U (D f) s + f s ≤ D (U f) s := by
  have hu (t : Node N) : (up s).filter (fun x => t ∈ dn x) = up s ∩ up t := by
    ext x
    rw [Finset.mem_filter,Finset.mem_inter]
    exact and_congr_right fun _ => by simp [up,dn]
  have hd (t : Node N) : (dn s).filter (fun x => t ∈ up x) = dn s ∩ dn t := by
    ext x
    rw [Finset.mem_filter,Finset.mem_inter]
    exact and_congr_right fun _ => by simp [up,dn]
  unfold U D
  rw [switch, switch]
  simp_rw [hu,hd]
  conv => lhs; rhs; rw [← Finset.sum_ite_eq (Finset.univ : Finset (Node N)) s f |>.trans
    (if_pos (Finset.mem_univ s))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases he : s = t
  · subst t
    simp only [Finset.inter_self,if_true]
    simpa [add_mul] using Nat.mul_le_mul_right (f s) (diag_count s hs)
  · rw [if_neg he,add_zero]
    exact Nat.mul_le_mul_right _ (off_count s t he)

def empty (N : ℕ) : Node N := ⟨∅,by simp⟩
def ways (N : ℕ) : ℕ → Node N → ℕ
  | 0 => fun s => if s = empty N then 1 else 0
  | t+1 => U (ways N t)

lemma support (t : ℕ) (s : Node N) (h : ways N t s ≠ 0) : s.val.card = t := by
  induction t generalizing s with
  | zero =>
    by_cases he : s = empty N
    · subst s; rfl
    · simp [ways,he] at h
  | succ t ih =>
    obtain ⟨x,hx,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ x ∈ dn s, ways N t x ≠ 0 from h)
    exact (show E x s from (Finset.mem_filter.mp hx).2).2.symm.trans (by rw [ih x hv])

lemma lower (t : ℕ) (ht : t < N) (s : Node N) :
    (t+1) * ways N t s ≤ D (ways N (t+1)) s := by
  induction t generalizing s with
  | zero =>
    by_cases h : ways N 0 s = 0
    · simp [h]
    · simpa only [zero_add,one_mul,ways] using le_trans (Nat.le_add_left _ _) (du s (ways N 0)
        (by rw [support _ _ h];omega))
  | succ t ih =>
    by_cases h : ways N (t+1) s = 0
    · rw [h,mul_zero];exact Nat.zero_le _
    rw [Nat.succ_mul]
    refine le_trans (Nat.add_le_add ?_ (le_refl _)) (du s (ways N (t+1))
      (by rw [support _ _ h];exact ht))
    rw [ways,U,Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => ih (by omega) x

lemma factorial_bound (t : ℕ) (ht : t ≤ N) :
    t.factorial ≤ ∑ s, ways N t s * ways N t s := by
  induction t with
  | zero => simp [ways]
  | succ t ih =>
    rw [Nat.factorial_succ]
    refine le_trans (Nat.mul_le_mul_left _ (ih (by omega))) ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ s, ways N t s * D (ways N (t+1)) s := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (lower t ht s)
      _ = _ := by
        simp only [D,up,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv => rhs; lhs; rw [ways,U,dn,Finset.sum_filter]
        simp only [Finset.sum_mul,ite_mul,zero_mul]

abbrev Labelling (t : ℕ) (s : Node N) := {f : Fin t → Box N //
  (∀ x, x ∈ s.val ↔ ∃ i, f i = x) ∧ (∀ i j, f i ≤ f j → j ≤ i)}

lemma lab_inj {s : Node N} {t : ℕ} (f : Labelling t s) : Function.Injective f.val :=
  fun i j h => le_antisymm (f.property.2 j i h.ge) (f.property.2 i j h.le)

lemma count_le (t : ℕ) (s : Node N) : ways N t s ≤ Fintype.card (Labelling t s) := by
  induction t generalizing s with
  | zero =>
    simp only [ways]
    split
    · rename_i he
      subst s
      apply Fintype.card_pos_iff.mpr
      exact ⟨⟨Fin.elim0, by simp [empty], fun i => Fin.elim0 i⟩⟩
    · exact Nat.zero_le _
  | succ t ih =>
    have hex (r : ↥(dn s)) := missing (show E r.val s from (Finset.mem_filter.mp r.property).2)
    choose a ha ea using hex
    let L := Σ r : ↥(dn s), Labelling t r.val
    let g (l : L) : Fin (t+1) → Box N := Fin.cons (a l.1) l.2.val
    have hg (l : L) : (∀ x, x ∈ s.val ↔ ∃ i, g l i = x) ∧ ∀ i j, g l i ≤ g l j → j ≤ i := by
      constructor
      · intro x
        rw [← ea l.1,Finset.mem_insert,l.2.property.1 x]
        constructor
        · rintro (h|⟨i,h⟩)
          · exact ⟨0,h.symm⟩
          · exact ⟨i.succ,h⟩
        · rintro ⟨i,hi⟩
          cases i using Fin.cases with
          | zero => exact Or.inl hi.symm
          | succ i => exact Or.inr ⟨i,hi⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact fun _ => le_rfl
        · rename_i j
          intro h
          exact False.elim (ha l.1 (l.1.val.property (l.2.val j)
            ((l.2.property.1 _).mpr ⟨j,rfl⟩) _ h))
        · exact fun _ => Fin.zero_le _
        · rename_i i j
          exact fun h => Fin.succ_le_succ_iff.mpr (l.2.property.2 i j h)
    let G : L → Labelling (t+1) s := fun l => ⟨g l,hg l⟩
    have hinj : Function.Injective G := by
      rintro ⟨r,f⟩ ⟨q,b⟩ he
      have hx : f.val = b.val := funext fun i => congrArg (fun z : Labelling (t+1) s => z.val i.succ) he
      have hr : r = q := by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        rw [f.property.1,b.property.1,hx]
      subst q
      rw [show f = b from Subtype.ext hx]
    refine le_trans ?_ (Fintype.card_le_of_injective G hinj)
    rw [ways,U,Fintype.card_sigma,← Finset.sum_coe_sort]
    exact Finset.sum_le_sum fun r _ => ih r.val

lemma bound_len (s : Node N) (i) : len s i ≤ N := by
  simpa [len] using Finset.card_le_univ (topSet s i)

def shape (s : Node N) : Shape N := fun i => ⟨len s i, Nat.lt_succ_of_le (bound_len s i)⟩

lemma shape_inj : Function.Injective (shape (N := N)) := by
  intro s t h
  apply Subtype.ext
  ext ⟨i,j⟩
  have he : len s i = len t i := congrArg Fin.val (congrFun h i)
  rw [mem,mem,he]

def pt (s : Node N) (c : Cell (shape s)) : Box N :=
  (c.1,⟨c.2.val,lt_of_lt_of_le c.2.isLt (bound_len s _)⟩)

def labelEquiv (s : Node N) (f : Labelling N s) : Cell (shape s) ≃ Fin N := by
  have hex (c : Cell (shape s)) : ∃ i, f.val i = pt s c :=
    (f.property.1 _).mp ((mem s _ _).mpr c.2.isLt)
  let g := fun c => (hex c).choose
  have hg (c) : f.val (g c) = pt s c := (hex c).choose_spec
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro a b h
    have e := (hg a).symm.trans ((congrArg f.val h).trans (hg b))
    exact Ballot.cell_ext (congrArg (fun x : Box N => x.1.val) e)
      (congrArg (fun x : Box N => x.2.val) e)
  · intro i
    have h := (mem s _ _).mp ((f.property.1 (f.val i)).mpr ⟨i,rfl⟩)
    let c : Cell (shape s) := ⟨(f.val i).1,⟨(f.val i).2.val,h⟩⟩
    exact ⟨c,lab_inj f (hg c)⟩

lemma label_spec (s : Node N) (f : Labelling N s) (c : Cell (shape s)) :
    f.val (labelEquiv s f c) = pt s c := by
  have hex : ∃ i, f.val i = pt s c :=
    (f.property.1 _).mp ((mem s _ _).mpr c.2.isLt)
  exact hex.choose_spec

def toTab (s : Node N) (f : Labelling N s) : Tableau (shape s) := by
  let e := labelEquiv s f
  have hm (a b : Cell (shape s)) (hl : pt s a ≤ pt s b) (hn : pt s a ≠ pt s b) :
      (e b) < (e a) := by
    have hh : f.val (e a) ≤ f.val (e b) := by
      unfold e;rw [label_spec,label_spec];exact hl
    apply lt_of_le_of_ne (f.property.2 _ _ hh)
    intro he
    exact hn (congrArg (pt s) (e.injective he.symm))
  refine ⟨(e.trans Fin.revPerm).symm,?_,?_⟩
  · intro a b he hlt
    have hh := hm a b ⟨he.le,show a.2.val ≤ b.2.val from hlt.le⟩
      (fun h => hlt.ne (congrArg (fun p : Box N => p.2.val) h))
    change (e a).rev < (e b).rev
    simpa using hh
  · intro a b hlt he
    have hh := hm a b ⟨hlt.le,show a.2.val ≤ b.2.val from he.le⟩
      (fun h => hlt.ne (congrArg Prod.fst h))
    change (e a).rev < (e b).rev
    simpa using hh

lemma count_tab (s : Node N) : ways N N s ≤ Fintype.card (Tableau (shape s)) := by
  apply le_trans (count_le N s)
  apply Fintype.card_le_of_injective (toTab s)
  intro f g h
  apply Subtype.ext
  funext i
  obtain ⟨c,rfl⟩ := (labelEquiv s f).surjective i
  have he : labelEquiv s f c = labelEquiv s g c :=
    Fin.revPerm.injective (congrArg (fun z : Tableau (shape s) => z.val.symm c) h)
  rw [label_spec, he,label_spec]

variable {n : ℕ}

def flat (n : ℕ) : Shape (n+1) := twoRow (n+1) 0

lemma flat_zero (n : ℕ) : (flat n 0).val = n+1 := by simp [flat,twoRow]

lemma full_eq (s : Node (n+1)) (hs : s.val.card = n+1) (hh : len s 0 = n+1) :
    shape s = flat n := by
  funext i
  apply Fin.ext
  by_cases hi : i = 0
  · subst i
    rw [flat_zero]; exact hh
  have he := sum_len s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),hh,hs] at he
  have hle := Finset.single_le_sum (s := Finset.univ.erase (0 : Fin (n+1)))
    (fun x _ => Nat.zero_le (len s x)) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
  change len s i = _
  simp [flat,twoRow,hi']
  omega

lemma key_bound (n : ℕ) (hflat : Fintype.card (Tableau (flat n)) ≤ 1) :
    (n+1).factorial ≤ Fintype.card (K n) := by
  let N := n+1
  let sqF := fun w : Shape (n+1) => Fintype.card (Tableau w) * Fintype.card (Tableau w)
  let X := Finset.univ.filter (fun s : Node (n+1) => s.val.card = n+1)
  have hs : X.image shape ⊆ insert (flat n) (nontrivialShapes n) := by
    intro w hw
    obtain ⟨s,hx,rfl⟩ := Finset.mem_image.mp hw
    have hc : s.val.card = n+1 := (Finset.mem_filter.mp hx).2
    rcases (bound_len s 0).eq_or_lt with h|h
    · exact Finset.mem_insert.mpr (Or.inl (full_eq s hc h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,len_anti s,
        (sum_len s).trans hc,h⟩))
  have hn : flat n ∉ nontrivialShapes n := by
    intro h
    have hh := (Finset.mem_filter.mp h).2.2.2
    rw [flat_zero] at hh
    omega
  have hk : Fintype.card (K n) = 1 + ∑ w ∈ nontrivialShapes n, sqF w := by
    rw [Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma,Fintype.sum_sigma]
    rw [← Finset.sum_coe_sort (nontrivialShapes n) sqF]
    apply congrArg (1 + ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    change (∑ _ : Tableau w.val, Fintype.card (Tableau w.val)) = _
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  refine le_trans (factorial_bound (n+1) le_rfl) ?_
  rw [hk]
  calc
    _ = ∑ s ∈ X, ways (n+1) (n+1) s * ways (n+1) (n+1) s := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro s _ h
      have hz : ways (n+1) (n+1) s = 0 := by
        by_contra hne
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,support _ _ hne⟩)
      rw [hz,zero_mul]
    _ ≤ ∑ w ∈ X.image shape, sqF w := by
      rw [Finset.sum_image shape_inj.injOn]
      exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul (count_tab s) (count_tab s)
    _ ≤ ∑ w ∈ insert (flat n) (nontrivialShapes n), sqF w :=
      Finset.sum_le_sum_of_subset hs
    _ ≤ _ := by
      rw [Finset.sum_insert hn]
      exact Nat.add_le_add (by simpa [sqF] using Nat.mul_le_mul hflat hflat) le_rfl
end Count

lemma transform_exists (s : Sh n) :
    ∃ F : Tableau s.val → Tableau s.val → Space n, Transform s.val F := by
  exact construct (anti s)

lemma keys_card (n : ℕ) : Fintype.card (K n) = (n+1).factorial := by
  choose F hf using (fun s : Sh n => transform_exists s)
  apply le_antisymm
  · have h := (independent F hf).fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_perm,Fintype.card_fin] at h
    exact h
  · apply Count.key_bound
    apply Fintype.card_le_one_iff.mpr
    intro T U
    change Tableau (twoRow (n+1) 0) at T U
    apply Ballot.path_inj (by omega : 2*0 ≤ n+1)
    have he (V : Tableau (twoRow (n+1) 0)) : Ballot.path V = ∅ :=
      Finset.card_eq_zero.mp (Ballot.path_size (by omega) V)
    rw [he T, he U]

end Young

lemma regular_basis (n : ℕ) : HasYoungBasis (permStep (n := n)) (regShape n) := by
  choose F hf using (fun s : Young.Sh n => Young.transform_exists s)
  exact Young.reg_basis_of F hf (Young.keys_card n)

lemma regular_blocks (n : ℕ) :
    (lifted (permutohedron n)).det =
      ∏ w ∈ nontrivialShapes n, blockDet w ^ Nat.card (Tableau w) := by
  rw [basis_product _ Fintype.card_pos _ (lap_perm n) _ (regular_basis n)]
  unfold RegLabels regShape
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]
  exact Finset.prod_coe_sort _ (fun w => blockDet w ^ Fintype.card (Tableau w))

lemma subset_blocks (n k : ℕ) (hk : k ≤ n + 1) :
    (lifted (adjacentSubsetGraph n k)).det =
      ∏ j ∈ Finset.Icc 1 (min k (n + 1 - k)), blockDet (twoRow (n + 1) j) := by
  rw [basis_product _ (by rw [layer_card]; exact Nat.choose_pos hk) _ (lap_set n k) _
    (subset_basis n k hk)]
  exact Finset.prod_coe_sort _ (fun j => blockDet (twoRow (n+1) j))

end TreeBlocks

open TreeBlocks

theorem OMA.solution : type_of% @OMA.S_mo_506164.main := by
  classical
  refine ⟨fun n => ?_, fun n k _ hk => ?_, fun n k hk => ?_⟩
  · rw [← regular_blocks, lifted_det _ Fintype.card_pos, Fintype.card_perm, Fintype.card_fin]
  · have h := johnson_blocks n k hk
    rw [lifted_det _ (by rw [layer_card]; exact Nat.choose_pos hk), layer_card] at h
    exact_mod_cast h
  · rw [← subset_blocks n k hk, lifted_det _ (by rw [layer_card]; exact Nat.choose_pos hk),
      layer_card]