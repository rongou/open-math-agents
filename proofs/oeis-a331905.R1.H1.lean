import OMAReductions.R_oeis_a331905_R1

-- Step proof built on the merged parent proof proofs/oeis-a331905.lean by @CydeWeys (batch PR #170320):
-- its body is reused unchanged below (final theorem renamed OMA.reusedParent); uses its lemmas
-- incMat, laplacian, a_succ_eq_cofactor and main_proof. New part: stepH1/stepH2 at the end.

open scoped BigOperators Matrix
open Matrix Finset OMA.S_oeis_a331905

namespace A331905Proof

/-! ## Part 1: Multigraph Matrix-Tree Theorem -/

/-- Oriented vertex-edge incidence matrix of the multigraph cube `C_{m+1}^3`. -/
def incMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1) × Fin 3) ℤ :=
  fun v e =>
    let p := edgeEndpoints (m + 1) e
    (if v = p.1 then 1 else 0) - (if v = p.2 then 1 else 0)

/-- Multigraph Laplacian of `C_{m+1}^3`. -/
def laplacian (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  incMat m * (incMat m)ᵀ

/-- Canonical enumeration of a size-`m` subset of edges `S` (defaulting outside `S.card = m`). -/
noncomputable def edgeFun {m : ℕ} (S : Finset (Fin (m + 1) × Fin 3)) :
    Fin m → Fin (m + 1) × Fin 3 :=
  if hS : S.card = m then fun i => ((S.equivFinOfCardEq hS).symm i : Fin (m + 1) × Fin 3)
  else fun _ => (0, 0)

lemma edgeFun_injective {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) :
    Function.Injective (edgeFun S) := by
  intro i j hij
  simp only [edgeFun, dif_pos hS] at hij
  exact (S.equivFinOfCardEq hS).symm.injective (Subtype.ext hij)

lemma edgeFun_mem {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) (i : Fin m) :
    edgeFun S i ∈ S := by
  simp only [edgeFun, dif_pos hS]
  exact ((S.equivFinOfCardEq hS).symm i).2

lemma image_edgeFun_eq {m : ℕ} {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m) :
    Finset.univ.image (edgeFun S) = S := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, edgeFun, dif_pos hS]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((S.equivFinOfCardEq hS).symm i).2
  · intro he
    exact ⟨(S.equivFinOfCardEq hS) ⟨e, he⟩, by simp⟩

/-- Cauchy-Binet formula for `(B * Bᵀ).det` where `B : Matrix (Fin m) E ℤ`. -/
lemma det_mul_transpose_eq_sum {m : ℕ} (B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ) :
    (B * Bᵀ).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (m + 1) × Fin 3)).powersetCard m,
        (B.submatrix id (edgeFun S)).det ^ 2 := by
  let E := Fin (m + 1) × Fin 3
  have h1 : (B * Bᵀ).det =
      ∑ f : Fin m → E, (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det := by
    rw [Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        ∏ i : Fin m, (B * Bᵀ) (σ i) i =
          ∑ f : Fin m → E, ∏ i : Fin m, B i (f i) * B (σ i) (f i) := by
      intro σ
      calc ∏ i : Fin m, (B * Bᵀ) (σ i) i
          = ∏ i : Fin m, ∑ e : E, B i e * B (σ i) e := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun e _ => mul_comm _ _
        _ = ∑ f : Fin m → E, ∏ i : Fin m, B i (f i) * B (σ i) (f i) := Fintype.prod_sum _
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    calc ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B i (f i) * B (σ i) (f i)
        = ∑ σ : Equiv.Perm (Fin m),
            (∏ i : Fin m, B i (f i)) * ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B (σ i) (f i)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib]
          ring
      _ = (∏ i : Fin m, B i (f i)) *
            ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, B (σ i) (f i) := by
          rw [← Finset.mul_sum]
      _ = (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det := by
          congr 1
          exact (Matrix.det_apply' (B.submatrix id f)).symm
  rw [h1]
  have hzero : ∀ f ∈ (Finset.univ : Finset (Fin m → E)),
      f ∉ Finset.univ.filter (fun g : Fin m → E => Function.Injective g) →
      (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det = 0 := by
    intro f _ hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    dsimp [Function.Injective] at hf
    push Not at hf
    rcases hf with ⟨i₁, i₂, hfeq, hne⟩
    have hdet : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hfeq])
    simp [hdet]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  let s : Finset (Fin m → E) := Finset.univ.filter Function.Injective
  let t : Finset (Finset E × Equiv.Perm (Fin m)) :=
    ((Finset.univ : Finset E).powersetCard m) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))
  let invFun : (f : Fin m → E) → Function.Injective f → Equiv.Perm (Fin m) := fun f hf =>
    let S := Finset.univ.image f
    let hS : S.card = m := (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
    let g : Fin m → Fin m := fun k =>
      (S.equivFinOfCardEq hS) ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hab' := (S.equivFinOfCardEq hS).injective hab
      exact hf (congrArg Subtype.val hab')
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have hbij :
      ∑ f ∈ s, (∏ i : Fin m, B i (f i)) * (B.submatrix id f).det =
        ∑ p ∈ t, (∏ i : Fin m, B i (edgeFun p.1 (p.2 i))) *
          (B.submatrix id (fun i => edgeFun p.1 (p.2 i))).det := by
    refine Finset.sum_nbij'
      (fun f => (Finset.univ.image f,
        if hf : Function.Injective f then invFun f hf else 1))
      (fun p i => edgeFun p.1 (p.2 i)) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true]
      exact (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
    · intro p hp
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true] at hp
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (edgeFun_injective hp).comp p.2.injective
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      funext k
      have hS : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
      simp only [dif_pos hf, invFun, edgeFun, dif_pos hS, Equiv.ofBijective_apply,
        Equiv.symm_apply_apply]
    · intro p hp
      rcases p with ⟨S, φ⟩
      simp only [t, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_univ, and_true] at hp
      let f : Fin m → E := fun i => edgeFun S (φ i)
      have hinj : Function.Injective f := (edgeFun_injective hp).comp φ.injective
      have himg : Finset.univ.image f = S := by
        calc Finset.univ.image f
            = (Finset.univ.image φ).image (edgeFun S) := by rw [Finset.image_image]; rfl
          _ = Finset.univ.image (edgeFun S) := by
              rw [Finset.image_univ_of_surjective φ.surjective]
          _ = S := image_edgeFun_eq hp
      refine Prod.ext himg ?_
      rw [dif_pos hinj]
      apply Equiv.ext
      intro k
      apply edgeFun_injective hp
      have hS' : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin m)
      calc edgeFun S (invFun f hinj k)
          = edgeFun (Finset.univ.image f) (invFun f hinj k) := by rw [himg]
        _ = f k := by
            simp only [invFun, edgeFun, dif_pos hS', Equiv.ofBijective_apply,
              Equiv.symm_apply_apply]
        _ = edgeFun S (φ k) := rfl
    · intro f hf
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hS : (Finset.univ.image f).card = m :=
        (Finset.card_image_of_injective _ hf).trans (Finset.card_fin m)
      have hfun : ∀ i, edgeFun (Finset.univ.image f)
          ((if hf' : Function.Injective f then invFun f hf' else 1) i) = f i := by
        intro k
        simp only [dif_pos hf, invFun, edgeFun, dif_pos hS, Equiv.ofBijective_apply,
          Equiv.symm_apply_apply]
      dsimp only
      simp_rw [hfun]
  rw [hbij]
  simp only [t, Finset.sum_product]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
  have hsub : ∀ φ : Equiv.Perm (Fin m),
      (B.submatrix id (fun i => edgeFun S (φ i))).det =
        (((Equiv.Perm.sign φ : ℤ) : ℤ)) * (B.submatrix id (edgeFun S)).det := by
    intro φ
    have heq : B.submatrix id (fun i => edgeFun S (φ i)) =
        (B.submatrix id (edgeFun S)).submatrix id φ := rfl
    rw [heq, Matrix.det_permute', Int.cast_id]
  simp_rw [hsub]
  calc ∑ φ : Equiv.Perm (Fin m),
          (∏ i : Fin m, B i (edgeFun S (φ i))) *
            ((((Equiv.Perm.sign φ : ℤ) : ℤ)) * (B.submatrix id (edgeFun S)).det)
      = (∑ φ : Equiv.Perm (Fin m),
            (((Equiv.Perm.sign φ : ℤ) : ℤ)) * ∏ i : Fin m, (B.submatrix id (edgeFun S)) i (φ i)) *
          (B.submatrix id (edgeFun S)).det := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp only [Matrix.submatrix_apply, id_eq]
        ring
    _ = ((B.submatrix id (edgeFun S))ᵀ).det * (B.submatrix id (edgeFun S)).det := by
        congr 1
        rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp [Matrix.transpose_apply]
    _ = (B.submatrix id (edgeFun S)).det ^ 2 := by
        rw [Matrix.det_transpose, sq]

/-- If `S` has size `m` and is not a spanning tree of `C_{m+1}^3`, its minor vanishes. -/
lemma det_sub_eq_zero_of_not_isSpanningTree {m : ℕ}
    {S : Finset (Fin (m + 1) × Fin 3)} (hS : S.card = m)
    (hnot : ¬ IsSpanningTree (m + 1) S) :
    (((incMat m).submatrix Fin.succ id).submatrix id (edgeFun S)).det = 0 := by
  let G := inducedGraph (m + 1) S
  by_cases hconn : G.Connected
  · exfalso
    apply hnot
    have hle : m + 1 ≤ Nat.card G.edgeSet + 1 := by
      simpa using hconn.card_vert_le_card_edgeSet_add_one
    have hmle : m ≤ Nat.card G.edgeSet := Nat.le_of_add_le_add_right hle
    classical
    let Efin : Finset (Sym2 (Fin (m + 1))) :=
      (S.image (edgePair (m + 1))).filter (fun p => ¬ p.IsDiag)
    have hEfin : (Efin : Set (Sym2 (Fin (m + 1)))) = G.edgeSet := by
      ext p
      simp only [Efin, G, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_image, Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
    have hcard_eq : Nat.card G.edgeSet = Efin.card := by
      rw [← hEfin, Nat.card_eq_fintype_card]
      exact Fintype.card_coe Efin
    have hcard_le1 : Efin.card ≤ (S.image (edgePair (m + 1))).card :=
      Finset.card_filter_le _ _
    have hcard_le2 : (S.image (edgePair (m + 1))).card ≤ S.card :=
      Finset.card_image_le
    have hE_m : Efin.card = m := by omega
    have hnodup : (S.image (edgePair (m + 1))).card = S.card := by omega
    have hinj : Set.InjOn (edgePair (m + 1)) (S : Set (Fin (m + 1) × Fin 3)) :=
      Finset.card_image_iff.mp hnodup
    have hnodiag : ∀ e ∈ S, (edgeEndpoints (m + 1) e).1 ≠ (edgeEndpoints (m + 1) e).2 := by
      intro e he
      have hmem : edgePair (m + 1) e ∈ S.image (edgePair (m + 1)) :=
        Finset.mem_image_of_mem _ he
      have hfilt : Efin = S.image (edgePair (m + 1)) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hmem' : edgePair (m + 1) e ∈ Efin := hfilt ▸ hmem
      have hne : ¬ (edgePair (m + 1) e).IsDiag := (Finset.mem_filter.mp hmem').2
      simpa [edgePair, Sym2.mk_isDiag_iff] using hne
    have htree : G.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      exact ⟨hconn, by rw [hcard_eq, hE_m, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
    exact ⟨hnodiag, hinj, htree⟩
  · let c : Fin (m + 1) → ℤ := by
      classical
      exact fun v => if G.Reachable 0 v then 0 else 1
    have hnw : ∃ w : Fin (m + 1), ¬ G.Reachable 0 w := by
      by_contra hall
      push Not at hall
      apply hconn
      exact ⟨fun u v => (hall u).symm.trans (hall v)⟩
    rcases hnw with ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h0
      subst h0
      exact hw (SimpleGraph.Reachable.refl 0)
    let c' : Fin m → ℤ := fun i => c (Fin.succ i)
    have hc'_ne : c' ≠ 0 := by
      intro hc0
      let i : Fin m := w.pred hw0
      have hi : Fin.succ i = w := Fin.succ_pred w hw0
      have hci : c' i = 0 := congrFun hc0 i
      dsimp [c'] at hci
      rw [hi] at hci
      dsimp [c] at hci
      rw [if_neg hw] at hci
      omega
    have hvec : Matrix.vecMul c' (((incMat m).submatrix Fin.succ id).submatrix id (edgeFun S)) = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      let e := edgeFun S j
      have heS : e ∈ S := edgeFun_mem hS j
      let p := edgeEndpoints (m + 1) e
      have hfull : (∑ v : Fin (m + 1), c v * incMat m v e) = c p.1 - c p.2 := by
        calc ∑ v : Fin (m + 1), c v * incMat m v e
            = ∑ v : Fin (m + 1),
                ((if v = p.1 then c v else 0) - (if v = p.2 then c v else 0)) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [incMat]
              split_ifs <;> ring
          _ = (∑ v : Fin (m + 1), if v = p.1 then c v else 0) -
                (∑ v : Fin (m + 1), if v = p.2 then c v else 0) := by
              rw [Finset.sum_sub_distrib]
          _ = c p.1 - c p.2 := by simp
      have hc0 : c 0 = 0 := by
        dsimp [c]
        rw [if_pos (SimpleGraph.Reachable.refl 0)]
      have hsucc : (∑ i : Fin m, c' i * incMat m (Fin.succ i) e) =
          ∑ v : Fin (m + 1), c v * incMat m v e := by
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add]
      rw [hsucc, hfull]
      by_cases hp : p.1 = p.2
      · simp [hp]
      · have hadj : G.Adj p.1 p.2 := by
          dsimp [G, inducedGraph]
          rw [SimpleGraph.fromEdgeSet_adj]
          exact ⟨⟨e, heS, rfl⟩, hp⟩
        have hreach : G.Reachable 0 p.1 ↔ G.Reachable 0 p.2 :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        dsimp [c]
        split_ifs with h1 h2 h2
        · ring
        · exact absurd (hreach.mp h1) h2
        · exact absurd (hreach.mpr h2) h1
        · ring
    exact Matrix.exists_vecMul_eq_zero_iff.mp ⟨c', hc'_ne, hvec⟩

/-- Leaf-elimination determinant lemma: the rooted incidence matrix of any finite tree has `det ^ 2 = 1`. -/
lemma det_sq_eq_one_of_isTree :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = k + 1 →
      ∀ (r : V) (T : SimpleGraph V), T.IsTree →
      ∀ (rIdx : Fin k ≃ {v : V // v ≠ r})
        (eIdx : Fin k ≃ T.edgeSet)
        (orient : T.edgeSet → V × V),
      (∀ e : T.edgeSet, s((orient e).1, (orient e).2) = (e : Sym2 V)) →
      (Matrix.of (fun i j : Fin k =>
        (if (rIdx i : V) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
          (if (rIdx i : V) = (orient (eIdx j)).2 then 1 else 0))).det ^ 2 = 1
  | 0, V, _, _, _, _, _, _, _, _, _, _ => by
      simp
  | k + 1, V, _, _, hV, r, T, hT, rIdx, eIdx, orient, horient => by
      classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rcases hT.exists_ne_and_degree_eq_one with ⟨u, v, huv, hdu, hdv⟩
      obtain ⟨w, hw_ne, hdw⟩ : ∃ w : V, w ≠ r ∧ T.degree w = 1 :=
        if hur : u = r then ⟨v, hur ▸ huv.symm, hdv⟩ else ⟨u, hur, hdu⟩
      have hcard_nb : (T.neighborFinset w).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdw]
      rcases Finset.card_eq_one.mp hcard_nb with ⟨w', hnw⟩
      have hadj_ww' : T.Adj w w' := by
        rw [← SimpleGraph.mem_neighborFinset, hnw]
        exact Finset.mem_singleton_self w'
      have hne_ww' : w ≠ w' := hadj_ww'.ne
      let e0 : T.edgeSet := ⟨s(w, w'), (T.mem_edgeSet).mpr hadj_ww'⟩
      have he_unique : ∀ e : T.edgeSet, w ∈ (e : Sym2 V) → e = e0 := by
        intro e hw_mem
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          have hab : T.Adj a b := (T.mem_edgeSet).mp hp
          simp only [Sym2.mem_iff] at hw_mem
          apply Subtype.ext
          rcases hw_mem with rfl | rfl
          · have hb : b = w' := by
              have : b ∈ T.neighborFinset w := (T.mem_neighborFinset w b).mpr hab
              rw [hnw, Finset.mem_singleton] at this
              exact this
            subst hb
            rfl
          · have ha : a = w' := by
              have : a ∈ T.neighborFinset w := (T.mem_neighborFinset w a).mpr hab.symm
              rw [hnw, Finset.mem_singleton] at this
              exact this
            subst ha
            exact Sym2.eq_swap
      let i0 : Fin (k + 1) := rIdx.symm ⟨w, hw_ne⟩
      let j0 : Fin (k + 1) := eIdx.symm e0
      let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j =>
        (if (rIdx i : V) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
          (if (rIdx i : V) = (orient (eIdx j)).2 then 1 else 0)
      let σr : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i0
      let σc : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j0
      let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := M.submatrix σr σc
      have hdet_sq : M'.det ^ 2 = M.det ^ 2 := by
        have h1 : (M.submatrix σr id).det ^ 2 = M.det ^ 2 := by
          rw [← Matrix.det_transpose (M.submatrix σr id)]
          have ht : (M.submatrix σr id)ᵀ = Mᵀ.submatrix id σr := rfl
          rw [ht, Matrix.det_permute', Matrix.det_transpose, mul_pow]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with h | h <;> simp [h]
        have h2 : M'.det ^ 2 = (M.submatrix σr id).det ^ 2 := by
          have hm : M' = (M.submatrix σr id).submatrix id σc := rfl
          rw [hm, Matrix.det_permute', mul_pow]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with h | h <;> simp [h]
        exact h2.trans h1
      have hrow0 : ∀ j : Fin k, M' 0 (Fin.succ j) = 0 := by
        intro j
        have hj_ne : σc (Fin.succ j) ≠ j0 := by
          intro h
          have : Fin.succ j = 0 := σc.injective (by simp [σc, h])
          exact Fin.succ_ne_zero j this
        have he_ne : eIdx (σc (Fin.succ j)) ≠ e0 :=
          fun h => hj_ne (eIdx.symm_apply_eq.mpr h.symm).symm
        have hw_nmem : w ∉ ((eIdx (σc (Fin.succ j)) : T.edgeSet) : Sym2 V) :=
          fun hmem => he_ne (he_unique _ hmem)
        rw [← horient (eIdx (σc (Fin.succ j)))] at hw_nmem
        simp only [Sym2.mem_iff, not_or] at hw_nmem
        have hr0 : (rIdx (σr 0) : V) = w := by simp [σr, i0]
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hr0]
        rw [if_neg hw_nmem.1, if_neg hw_nmem.2, sub_zero]
      have h00_sq : M' 0 0 ^ 2 = 1 := by
        have hr0 : (rIdx (σr 0) : V) = w := by simp [σr, i0]
        have hc0 : eIdx (σc 0) = e0 := by simp [σc, j0]
        have hpair : s((orient e0).1, (orient e0).2) = s(w, w') := horient e0
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hr0, hc0]
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1.symm, if_neg (fun h => hne_ww' (h.trans h2))]
          norm_num
        · rw [if_neg (fun h => hne_ww' (h.trans h1)), if_pos h2.symm]
          norm_num
      have hlap : M'.det = M' 0 0 * (M'.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_row_zero M']
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin k,
            (-1) ^ (Fin.succ j : ℕ) * M' 0 (Fin.succ j) *
              (M'.submatrix Fin.succ (Fin.succ j).succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hrow0 j, mul_zero, zero_mul]
        rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      let V' := {x : V // x ≠ w}
      let T' : SimpleGraph V' := T.induce {w}ᶜ
      have hV' : Fintype.card V' = k + 1 := by
        have := Fintype.card_subtype_compl (fun x : V => x = w)
        simp only [Fintype.card_unique] at this
        have hcard' : Fintype.card V' = Fintype.card V - 1 := by
          simp [V', ne_eq] at this ⊢
        omega
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdw, hT.isAcyclic.induce _⟩
      let r' : V' := ⟨r, hw_ne.symm⟩
      let rIdx'fun : Fin k → {x : V' // x ≠ r'} := fun i =>
        let vi := rIdx (σr (Fin.succ i))
        have hvi_w : (vi : V) ≠ w := by
          intro hvw
          have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
          exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub]))
        ⟨⟨vi.1, hvi_w⟩, fun hvr => vi.2 (congrArg Subtype.val hvr)⟩
      have hrIdx'_inj : Function.Injective rIdx'fun := by
        intro a b hab
        have := congrArg (fun x => x.1.1) hab
        exact Fin.succ_injective _ (σr.injective (rIdx.injective (Subtype.ext this)))
      have hcard_r' : Fintype.card {x : V' // x ≠ r'} = k := by
        have := Fintype.card_subtype_compl (fun x : V' => x = r')
        simp only [Fintype.card_unique] at this
        have h1 : Fintype.card {x : V' // x ≠ r'} = Fintype.card V' - 1 := by
          simp [ne_eq] at this ⊢
        omega
      let rIdx' : Fin k ≃ {x : V' // x ≠ r'} :=
        Equiv.ofBijective rIdx'fun
          ((Fintype.bijective_iff_injective_and_card rIdx'fun).mpr ⟨hrIdx'_inj, by rw [Fintype.card_fin, hcard_r']⟩)
      have he_sub : ∀ j : Fin k,
          (orient (eIdx (σc (Fin.succ j)))).1 ≠ w ∧
          (orient (eIdx (σc (Fin.succ j)))).2 ≠ w := by
        intro j
        have hj_ne : σc (Fin.succ j) ≠ j0 := by
          intro h
          exact Fin.succ_ne_zero j (σc.injective (by simp [σc, h]))
        have he_ne : eIdx (σc (Fin.succ j)) ≠ e0 :=
          fun h => hj_ne (eIdx.symm_apply_eq.mpr h.symm).symm
        have hw_nmem : w ∉ ((eIdx (σc (Fin.succ j)) : T.edgeSet) : Sym2 V) :=
          fun hmem => he_ne (he_unique _ hmem)
        rw [← horient (eIdx (σc (Fin.succ j)))] at hw_nmem
        simpa [Sym2.mem_iff, not_or, eq_comm] using hw_nmem
      let eIdx'fun : Fin k → T'.edgeSet := fun j =>
        let ej := eIdx (σc (Fin.succ j))
        let p := orient ej
        let hp := he_sub j
        have hadj_p : T.Adj p.1 p.2 := by
          rw [← T.mem_edgeSet]
          dsimp [p]
          rw [horient ej]
          exact ej.2
        ⟨s(⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩), (T'.mem_edgeSet).mpr hadj_p⟩
      have heIdx'_inj : Function.Injective eIdx'fun := by
        intro a b hab
        have hsym : s((orient (eIdx (σc (Fin.succ a)))).1, (orient (eIdx (σc (Fin.succ a)))).2) =
            s((orient (eIdx (σc (Fin.succ b)))).1, (orient (eIdx (σc (Fin.succ b)))).2) := by
          have := congrArg (fun (e : T'.edgeSet) => (e : Sym2 V').map Subtype.val) hab
          simpa [eIdx'fun, Sym2.map_mk] using this
        rw [horient, horient] at hsym
        exact Fin.succ_injective _ (σc.injective (eIdx.injective (Subtype.ext hsym)))
      have hcard_e' : Fintype.card T'.edgeSet = k := by
        have ht'card : Nat.card T'.edgeSet + 1 = Nat.card V' :=
          (SimpleGraph.isTree_iff_connected_and_card).mp hT' |>.2
        have hV'_nat : Nat.card V' = k + 1 := by
          rw [Nat.card_eq_fintype_card, hV']
        rw [← Nat.card_eq_fintype_card]
        omega
      let eIdx' : Fin k ≃ T'.edgeSet :=
        Equiv.ofBijective eIdx'fun
          ((Fintype.bijective_iff_injective_and_card eIdx'fun).mpr ⟨heIdx'_inj, by rw [Fintype.card_fin, hcard_e']⟩)
      let orient' : T'.edgeSet → V' × V' := fun e =>
        let j := eIdx'.symm e
        let p := orient (eIdx (σc (Fin.succ j)))
        let hp := he_sub j
        (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      have horient' : ∀ e : T'.edgeSet, s((orient' e).1, (orient' e).2) = (e : Sym2 V') := by
        intro e
        have heq : e = eIdx' (eIdx'.symm e) := (eIdx'.apply_symm_apply e).symm
        conv_rhs => rw [heq]
        rfl
      have hsub_eq : M'.submatrix Fin.succ Fin.succ =
          Matrix.of (fun i j : Fin k =>
            (if (rIdx' i : V') = (orient' (eIdx' j)).1 then (1 : ℤ) else 0) -
              (if (rIdx' i : V') = (orient' (eIdx' j)).2 then 1 else 0)) := by
        ext i j
        have hor' : orient' (eIdx' j) =
            (⟨(orient (eIdx (σc (Fin.succ j)))).1, (he_sub j).1⟩,
             ⟨(orient (eIdx (σc (Fin.succ j)))).2, (he_sub j).2⟩) := by
          simp [orient']
        simp only [M', M, Matrix.submatrix_apply, Matrix.of_apply, hor', rIdx',
          Equiv.ofBijective_apply, rIdx'fun]
        congr 1
        · by_cases h : (rIdx (σr (Fin.succ i)) : V) = (orient (eIdx (σc (Fin.succ j)))).1
          · simp [h]
          · have h' : (⟨(rIdx (σr (Fin.succ i)) : V), (by
                intro hvw
                have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
                exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub])))⟩ : V') ≠
                ⟨(orient (eIdx (σc (Fin.succ j)))).1, (he_sub j).1⟩ :=
              fun heq => h (congrArg Subtype.val heq)
            simp [h, h']
        · by_cases h : (rIdx (σr (Fin.succ i)) : V) = (orient (eIdx (σc (Fin.succ j)))).2
          · simp [h]
          · have h' : (⟨(rIdx (σr (Fin.succ i)) : V), (by
                intro hvw
                have hsub : rIdx (σr (Fin.succ i)) = rIdx i0 := Subtype.ext (by simpa [i0] using hvw)
                exact Fin.succ_ne_zero i (σr.injective (by simp [σr, rIdx.injective hsub])))⟩ : V') ≠
                ⟨(orient (eIdx (σc (Fin.succ j)))).2, (he_sub j).2⟩ :=
              fun heq => h (congrArg Subtype.val heq)
            simp [h, h']
      have hIH := det_sq_eq_one_of_isTree k hV' r' T' hT' rIdx' eIdx' orient' horient'
      rw [← hsub_eq] at hIH
      rw [← hdet_sq, hlap, mul_pow, h00_sq, hIH, one_mul]

/-- Matrix-Tree theorem for `C_{m+1}^3`: `a (m + 1) = (laplacian m).submatrix Fin.succ Fin.succ |>.det`. -/
lemma a_succ_eq_cofactor (m : ℕ) :
    (a (m + 1) : ℤ) = ((laplacian m).submatrix Fin.succ Fin.succ).det := by
  classical
  let B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ := (incMat m).submatrix Fin.succ id
  have hsub : (laplacian m).submatrix Fin.succ Fin.succ = B * Bᵀ := by
    ext i j
    simp [laplacian, B, Matrix.mul_apply]
  rw [hsub, det_mul_transpose_eq_sum]
  let P := (Finset.univ : Finset (Fin (m + 1) × Fin 3)).powersetCard m
  let Q := Finset.univ.filter (fun S : Finset (Fin (m + 1) × Fin 3) => IsSpanningTree (m + 1) S)
  have hQ_sub_P : Q ⊆ P := by
    intro S hSQ
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rcases hSQ with ⟨hnoloop, hinj, htree⟩
    have hcard_t : Nat.card (inducedGraph (m + 1) S).edgeSet + 1 = Nat.card (Fin (m + 1)) :=
      (SimpleGraph.isTree_iff_connected_and_card).mp htree |>.2
    let Efin := S.image (edgePair (m + 1))
    have hEfin : (Efin : Set (Sym2 (Fin (m + 1)))) = (inducedGraph (m + 1) S).edgeSet := by
      ext p
      simp only [Efin, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Finset.mem_coe,
        Finset.mem_image, Set.mem_sdiff, Set.mem_image, Sym2.mem_diagSet]
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨⟨e, he, rfl⟩, ?_⟩
        simpa [edgePair, Sym2.mk_isDiag_iff] using hnoloop e he
      · rintro ⟨⟨e, he, rfl⟩, _⟩
        exact ⟨e, he, rfl⟩
    have hcard_E : Efin.card = m := by
      have : Nat.card (inducedGraph (m + 1) S).edgeSet = Efin.card := by
        rw [← hEfin, Nat.card_eq_fintype_card]
        exact Fintype.card_coe Efin
      rw [this, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard_t
      omega
    exact (Finset.card_image_of_injOn hinj).symm.trans hcard_E
  have hsum : ∑ S ∈ P, (B.submatrix id (edgeFun S)).det ^ 2 =
      ∑ S ∈ Q, (B.submatrix id (edgeFun S)).det ^ 2 := by
    rw [← Finset.sum_subset hQ_sub_P]
    intro S hSP hSnQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSP
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSnQ
    rw [det_sub_eq_zero_of_not_isSpanningTree hSP hSnQ]
    norm_num
  rw [hsum]
  have hone : ∀ S ∈ Q, (B.submatrix id (edgeFun S)).det ^ 2 = 1 := by
    intro S hSQ
    have hSP : S ∈ P := hQ_sub_P hSQ
    simp only [P, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hSP
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hSQ
    rcases hSQ with ⟨hnoloop, hinj, htree⟩
    let T := inducedGraph (m + 1) S
    let rIdx : Fin m ≃ {v : Fin (m + 1) // v ≠ 0} :=
      { toFun := fun i => ⟨Fin.succ i, Fin.succ_ne_zero i⟩
        invFun := fun v => v.1.pred v.2
        left_inv := fun i => Fin.pred_succ i
        right_inv := fun v => Subtype.ext (Fin.succ_pred v.1 v.2) }
    let eIdx_fun : Fin m → T.edgeSet := fun j =>
      ⟨edgePair (m + 1) (edgeFun S j), by
        simp only [T, inducedGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
          Set.mem_image, Sym2.mem_diagSet]
        refine ⟨⟨edgeFun S j, edgeFun_mem hSP j, rfl⟩, ?_⟩
        simpa [edgePair, Sym2.mk_isDiag_iff] using hnoloop _ (edgeFun_mem hSP j)⟩
    have heIdx_inj : Function.Injective eIdx_fun := by
      intro i j hij
      have := congrArg Subtype.val hij
      exact edgeFun_injective hSP (hinj (edgeFun_mem hSP i) (edgeFun_mem hSP j) this)
    have hcard_e : Fintype.card T.edgeSet = m := by
      have htcard : Nat.card T.edgeSet + 1 = Nat.card (Fin (m + 1)) :=
        (SimpleGraph.isTree_iff_connected_and_card).mp htree |>.2
      have hfin_nat : Nat.card (Fin (m + 1)) = m + 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega
    let eIdx : Fin m ≃ T.edgeSet :=
      Equiv.ofBijective eIdx_fun
        ((Fintype.bijective_iff_injective_and_card eIdx_fun).mpr
          ⟨heIdx_inj, by rw [Fintype.card_fin, hcard_e]⟩)
    let orient : T.edgeSet → Fin (m + 1) × Fin (m + 1) := fun e =>
      edgeEndpoints (m + 1) (edgeFun S (eIdx.symm e))
    have horient : ∀ e : T.edgeSet, s((orient e).1, (orient e).2) = (e : Sym2 (Fin (m + 1))) := by
      intro e
      have heq : e = eIdx (eIdx.symm e) := (eIdx.apply_symm_apply e).symm
      conv_rhs => rw [heq]
      rfl
    have hmeq : B.submatrix id (edgeFun S) =
        Matrix.of (fun i j : Fin m =>
          (if (rIdx i : Fin (m + 1)) = (orient (eIdx j)).1 then (1 : ℤ) else 0) -
            (if (rIdx i : Fin (m + 1)) = (orient (eIdx j)).2 then 1 else 0)) := by
      ext i j
      simp [B, incMat, orient, rIdx, Matrix.submatrix_apply]
    rw [hmeq]
    exact det_sq_eq_one_of_isTree m (Fintype.card_fin (m + 1)) 0 T htree rIdx eIdx orient horient
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1

/-! ## Part 2: DFT Diagonalization and Block Determinant Identity -/

/-! ## Part 3: Chebyshev Polynomial Factorization and Root Product -/

/-! ## Part 4: Algebraic Roots and Recurrence Match to A005822 -/

end A331905Proof

theorem A331905Proof.stepH1 : OMA.R_oeis_a331905_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : ∀ B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ,
      (∀ i e, B i e = A331905Proof.incMat m (Fin.succ i) e) →
        (a (m + 1) : ℤ) = (B * B.transpose).det := by
    intro B hB
    have hBB : B * B.transpose = (A331905Proof.laplacian m).submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        A331905Proof.laplacian, hB]
    rw [hBB, A331905Proof.a_succ_eq_cofactor m]
  show (a (m + 1) : ℤ) =
    (let B : Matrix (Fin m) (Fin (m + 1) × Fin 3) ℤ := fun i e =>
      (if i.val + 1 = (edgeEndpoints (m + 1) e).1.val then 1 else 0) -
      (if i.val + 1 = (edgeEndpoints (m + 1) e).2.val then 1 else 0)
    (B * B.transpose).det)
  exact key _ (fun i e => by simp [A331905Proof.incMat, Fin.ext_iff])

theorem OMA.solution : OMA.R_oeis_a331905_R1.H1 := A331905Proof.stepH1
