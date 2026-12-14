import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R4.H2.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R4.H2.R2.H2.R3.H2.R1
-- Credit: @MatEE404
-- H1 := some four-colouring c of the plane makes at least a 4^-24 fraction of the four-point lines
-- with pairwise disjoint witness sets carry, for each colour i, a point whose witnesses all get i.
-- Proof: a witness set B cap (f p union g p) has at most 3 + 3 points (a line through p meets
-- W union B in at most 4 points, p itself not in B). On a good line enumerate its four points
-- p_0..p_3 and prescribe colour i on the witnesses of p_i (consistent: witness sets are disjoint),
-- at most 24 points. Average over all colourings of the finite union of prescribed points:
-- each good line is served by at least a 4^-24 fraction of them; swap the sums.

open EuclideanGeometry
open scoped Classical

namespace OMA.E2C24

def ext {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α) : Fin 4 :=
  if h : x ∈ V then ω ⟨x, h⟩ else 0

lemma count_good {α : Type} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V) (K : ℕ)
    (hTc : T.card ≤ K) (col : α → Fin 4) :
    Fintype.card (↥V → Fin 4) ≤ 4 ^ K * (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
      ∀ x ∈ T, ext V ω x = col x)).card := by
  let W := V \ T
  let g : (↥W → Fin 4) → (↥V → Fin 4) := fun τ x =>
    if x.1 ∈ T then col x.1 else if h : x.1 ∈ W then τ ⟨x.1, h⟩ else 0
  have hgood : ∀ τ, ∀ x ∈ T, ext V (g τ) x = col x := by
    intro τ x hx
    simp [ext, hT hx, g, hx]
  have hinj : Function.Injective g := by
    intro τ τ' h
    funext x
    have hxW := x.2
    have hxV : x.1 ∈ V := (Finset.mem_sdiff.mp hxW).1
    have hxT : x.1 ∉ T := (Finset.mem_sdiff.mp hxW).2
    have := congrFun h ⟨x.1, hxV⟩
    simpa [g, hxT, hxW] using this
  have hle : Fintype.card (↥W → Fin 4) ≤ (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
      ∀ x ∈ T, ext V ω x = col x)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun τ _ => by simpa using hgood τ)
      (fun τ _ τ' _ h => hinj h)
  have hW : W.card + T.card = V.card := Finset.card_sdiff_add_card_eq_card hT
  have hV : Fintype.card (↥V → Fin 4) = 4 ^ T.card * Fintype.card (↥W → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← hW, pow_add]
    ring
  rw [hV]
  calc 4 ^ T.card * Fintype.card (↥W → Fin 4) ≤ 4 ^ K * Fintype.card (↥W → Fin 4) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hTc)
    _ ≤ _ := Nat.mul_le_mul_left _ hle

lemma cap_line {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

lemma lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (Finset.finite_toSet ((S ×ˢ S).image
    (fun pq : ℝ² × ℝ² => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²)))).subset
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma four_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (· ∈ L)).card = 4 := by
  have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

end OMA.E2C24

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R3_H2_R1.H1 := by
  intro W B hWB hnc f g hfg hM
  let supp : ℝ² → Finset ℝ² := fun p => B.filter (fun b => b ∈ f p ∨ b ∈ g p)
  have hcap3 : ∀ p ∈ W, ∀ M ∈ ({f p, g p} : Finset (AffineSubspace ℝ ℝ²)),
      (B.filter (fun b => b ∈ M)).card ≤ 3 := by
    intro p hp M hMm
    obtain ⟨hpM, ⟨a, -, b, -, -, hMab⟩, -⟩ := hM p hp M hMm
    have hcap := OMA.E2C24.cap_line hnc a b
    have hpB : p ∉ B.filter (fun b => b ∈ M) := fun h =>
      Finset.disjoint_left.mp hWB hp (Finset.mem_filter.mp h).1
    have hsub : insert p (B.filter (fun b => b ∈ M)) ⊆
        (W ∪ B).filter (fun x => x ∈ line[ℝ, a, b]) := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hMab ▸ hpM⟩
      · obtain ⟨hxB, hxM⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxB, hMab ▸ hxM⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpB] at this
    omega
  have hsupp : ∀ p ∈ W, (supp p).card ≤ 6 := by
    intro p hp
    have hs : supp p ⊆ B.filter (fun b => b ∈ f p) ∪ B.filter (fun b => b ∈ g p) := by
      intro b hb
      obtain ⟨hbB, hb'⟩ := Finset.mem_filter.mp hb
      rcases hb' with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h⟩)
    have h1 := hcap3 p hp (f p) (by simp)
    have h2 := hcap3 p hp (g p) (by simp)
    have := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    omega
  let G : Set (AffineSubspace ℝ ℝ²) := {L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ p ∈ W, p ∈ L → ∀ q ∈ W, q ∈ L → p ≠ q → ∀ b ∈ B,
          (b ∈ f p ∨ b ∈ g p) → b ∉ f q ∧ b ∉ g q}
  have hGfin : G.Finite := (OMA.E2C24.lines_finite W).subset (fun L hL => hL.1)
  let GF := hGfin.toFinset
  have hGF : ∀ L : ↥GF, L.1 ∈ G := fun L => hGfin.mem_toFinset.mp L.2
  have hex : ∀ L : ↥GF, ∃ e : Fin 4 → ℝ², (∀ i, e i ∈ W.filter (· ∈ L.1)) ∧ Function.Injective e := by
    intro L
    have hc : Fintype.card ↥(W.filter (· ∈ L.1)) = 4 := by
      rw [Fintype.card_coe]; exact OMA.E2C24.four_on_line (hGF L).1
    let eq := Fintype.equivFinOfCardEq hc
    exact ⟨fun i => (eq.symm i).val, fun i => (eq.symm i).2,
      Subtype.val_injective.comp eq.symm.injective⟩
  choose e he hinj using hex
  have heW : ∀ L i, e L i ∈ W := fun L i => (Finset.mem_filter.mp (he L i)).1
  have heL : ∀ L i, e L i ∈ L.1 := fun L i => (Finset.mem_filter.mp (he L i)).2
  let T : ↥GF → Finset ℝ² := fun L => Finset.univ.biUnion (fun i => supp (e L i))
  have hTc : ∀ L, (T L).card ≤ 24 := by
    intro L
    calc (T L).card ≤ ∑ i : Fin 4, (supp (e L i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 6 := Finset.sum_le_sum (fun i _ => hsupp _ (heW L i))
      _ = 24 := by simp
  let col : ↥GF → ℝ² → Fin 4 := fun L x =>
    if h : ∃ i : Fin 4, x ∈ supp (e L i) then Classical.choose h else 0
  have hcol : ∀ L i x, x ∈ supp (e L i) → col L x = i := by
    intro L i x hx
    have h : ∃ i : Fin 4, x ∈ supp (e L i) := ⟨i, hx⟩
    have hspec := Classical.choose_spec h
    simp only [col, h, dif_pos]
    by_contra hne
    have hne' : e L (Classical.choose h) ≠ e L i := fun h' => hne (hinj L h')
    obtain ⟨hxB, hx'⟩ := Finset.mem_filter.mp hspec
    have := (hGF L).2 _ (heW L _) (heL L _) _ (heW L i) (heL L i) hne' x hxB hx'
    obtain ⟨-, hx2⟩ := Finset.mem_filter.mp hx
    rcases hx2 with h2 | h2
    · exact this.1 h2
    · exact this.2 h2
  let V : Finset ℝ² := Finset.univ.biUnion T
  have hTV : ∀ L, T L ⊆ V := fun L => Finset.subset_biUnion_of_mem T (Finset.mem_univ L)
  let good : (↥V → Fin 4) → ↥GF → Prop := fun ω L =>
    ∀ x ∈ T L, OMA.E2C24.ext V ω x = col L x
  have hcount : ∀ L : ↥GF, Fintype.card (↥V → Fin 4) ≤
      4 ^ 24 * (Finset.univ.filter (fun ω => good ω L)).card := fun L =>
    OMA.E2C24.count_good V (T L) (hTV L) 24 (hTc L) (col L)
  have hsum : ∑ _ω : ↥V → Fin 4, GF.card ≤
      ∑ ω : ↥V → Fin 4, 4 ^ 24 * (Finset.univ.filter (fun L => good ω L)).card := by
    have h1 : ∑ _ω : ↥V → Fin 4, GF.card = ∑ _L : ↥GF, Fintype.card (↥V → Fin 4) := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul, smul_eq_mul, Nat.mul_comm]
    have h2 : ∑ ω : ↥V → Fin 4, 4 ^ 24 * (Finset.univ.filter (fun L => good ω L)).card =
        ∑ L : ↥GF, 4 ^ 24 * (Finset.univ.filter (fun ω => good ω L)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum (fun L _ => hcount L)
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨OMA.E2C24.ext V ω, ?_⟩
  let R : Set (AffineSubspace ℝ ℝ²) := {L ∈ linesWithPointsFor 4 (W : Set ℝ²) |
        ∀ i : Fin 4, ∃ p ∈ W, p ∈ L ∧
          ∀ b ∈ B, (b ∈ f p ∨ b ∈ g p) → OMA.E2C24.ext V ω b = i}
  have hRfin : R.Finite := (OMA.E2C24.lines_finite W).subset (fun L hL => hL.1)
  let GoodF := (Finset.univ.filter (fun L => good ω L)).map (Function.Embedding.subtype _)
  have hsub : (GoodF : Set (AffineSubspace ℝ ℝ²)) ⊆ R := by
    intro L hL
    rw [Finset.mem_coe, Finset.mem_map] at hL
    obtain ⟨L', hL', rfl⟩ := hL
    have hg := (Finset.mem_filter.mp hL').2
    refine ⟨(hGF L').1, fun i => ⟨e L' i, heW L' i, heL L' i, fun b hbB hb => ?_⟩⟩
    have hbs : b ∈ supp (e L' i) := Finset.mem_filter.mpr ⟨hbB, hb⟩
    have hbT : b ∈ T L' := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hbs⟩
    rw [hg b hbT]
    exact hcol L' i b hbs
  have hcardR : GoodF.card ≤ R.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hRfin
  have hcardG : G.ncard = GF.card := Set.ncard_eq_toFinset_card G hGfin
  have hGood : GoodF.card = (Finset.univ.filter (fun L => good ω L)).card := Finset.card_map _
  have hfinal : G.ncard ≤ 4 ^ 24 * R.ncard := by
    rw [hcardG]
    calc GF.card ≤ 4 ^ 24 * (Finset.univ.filter (fun L => good ω L)).card := by
          simpa using hω
      _ ≤ 4 ^ 24 * R.ncard := Nat.mul_le_mul_left _ (hGood ▸ hcardR)
  show (G.ncard : ℝ) ≤ (4 ^ 24 : ℝ) * (R.ncard : ℝ)
  exact_mod_cast hfinal
