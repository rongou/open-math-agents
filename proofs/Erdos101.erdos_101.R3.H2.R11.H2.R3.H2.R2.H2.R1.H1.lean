import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := some four-colouring col and a subfamily G of F with |F| <= 4^16 |G| such that every line
-- of G has its four points f 0..f 3 with all four anchors of f i coloured i.
-- Proof: on a line of F enumerate its four points p_0..p_3 and prescribe colour i on the anchor
-- set W p_i (at most 4 points; consistent since the anchor sets on a line are disjoint), at most
-- 16 points. Average over all colourings of the finite union of prescribed points: each line is
-- served by at least a 4^-16 fraction of them; swap the sums and take the best colouring.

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

lemma four_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (· ∈ L)).card = 4 := by
  have hset : ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp [and_comm]
  have hnc := hL.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

end OMA.E2C24

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R2_H2_R1.H1 := by
  intro T A Q W F hnc hQ hF hdis
  have hex : ∀ L : ↥F, ∃ e : Fin 4 → ℝ², (∀ i, e i ∈ T.filter (fun p => p ∈ L.1)) ∧
      Function.Injective e := by
    intro L
    have hc : Fintype.card ↥(T.filter (fun p => p ∈ L.1)) = 4 := by
      rw [Fintype.card_coe]; exact OMA.E2C24.four_on_line (hF L.1 L.2).1
    let eq := Fintype.equivFinOfCardEq hc
    exact ⟨fun i => (eq.symm i).val, fun i => (eq.symm i).2,
      Subtype.val_injective.comp eq.symm.injective⟩
  choose e he hinj using hex
  have heQ : ∀ L i, e L i ∈ Q := fun L i => (hF L.1 L.2).2 (he L i)
  have hW4 : ∀ p ∈ Q, (W p).card ≤ 4 := by
    intro p hp
    obtain ⟨a, -, b, -, c, -, d, -, -, -, -, -, -, hWp⟩ := hQ p hp
    rw [hWp]
    exact Finset.card_le_four
  let Tl : ↥F → Finset ℝ² := fun L => Finset.univ.biUnion (fun i => W (e L i))
  have hTc : ∀ L, (Tl L).card ≤ 16 := by
    intro L
    calc (Tl L).card ≤ ∑ i : Fin 4, (W (e L i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum (fun i _ => hW4 _ (heQ L i))
      _ = 16 := by simp
  let col : ↥F → ℝ² → Fin 4 := fun L x =>
    if h : ∃ i : Fin 4, x ∈ W (e L i) then Classical.choose h else 0
  have hcol : ∀ L i x, x ∈ W (e L i) → col L x = i := by
    intro L i x hx
    have h : ∃ i : Fin 4, x ∈ W (e L i) := ⟨i, hx⟩
    have hspec := Classical.choose_spec h
    simp only [col, h, dif_pos]
    by_contra hne
    have hne' : e L (Classical.choose h) ≠ e L i := fun h' => hne (hinj L h')
    have hd := hdis L.1 L.2 _ (he L _) _ (he L i) hne'
    exact Finset.disjoint_left.mp hd hspec hx
  let V : Finset ℝ² := Finset.univ.biUnion Tl
  have hTV : ∀ L, Tl L ⊆ V := fun L => Finset.subset_biUnion_of_mem Tl (Finset.mem_univ L)
  let good : (↥V → Fin 4) → ↥F → Prop := fun ω L =>
    ∀ x ∈ Tl L, OMA.E2C24.ext V ω x = col L x
  have hcount : ∀ L : ↥F, Fintype.card (↥V → Fin 4) ≤
      4 ^ 16 * (Finset.univ.filter (fun ω => good ω L)).card := fun L =>
    OMA.E2C24.count_good V (Tl L) (hTV L) 16 (hTc L) (col L)
  have hsum : ∑ _ω : ↥V → Fin 4, F.card ≤
      ∑ ω : ↥V → Fin 4, 4 ^ 16 * (Finset.univ.filter (fun L => good ω L)).card := by
    have h1 : ∑ _ω : ↥V → Fin 4, F.card = ∑ _L : ↥F, Fintype.card (↥V → Fin 4) := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul, smul_eq_mul, Nat.mul_comm]
    have h2 : ∑ ω : ↥V → Fin 4, 4 ^ 16 * (Finset.univ.filter (fun L => good ω L)).card =
        ∑ L : ↥F, 4 ^ 16 * (Finset.univ.filter (fun ω => good ω L)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum (fun L _ => hcount L)
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨OMA.E2C24.ext V ω, (Finset.univ.filter (fun L => good ω L)).map
    (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨L', -, rfl⟩ := Finset.mem_map.mp hL
    exact L'.2
  · rw [Finset.card_map]; exact hω
  · intro L hL
    obtain ⟨L', hL', rfl⟩ := Finset.mem_map.mp hL
    have hg := (Finset.mem_filter.mp hL').2
    refine ⟨e L', hinj L', fun i => ⟨he L' i, ?_⟩⟩
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hl, h1, h2, hWp⟩ := hQ _ (heQ L' i)
    have hcolx : ∀ x ∈ W (e L' i), OMA.E2C24.ext V ω x = i := by
      intro x hx
      have hxT : x ∈ Tl L' := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
      rw [hg x hxT]
      exact hcol L' i x hx
    refine ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hl, h1, h2,
      hcolx a (by rw [hWp]; simp), hcolx b (by rw [hWp]; simp),
      hcolx c (by rw [hWp]; simp), hcolx d (by rw [hWp]; simp)⟩
