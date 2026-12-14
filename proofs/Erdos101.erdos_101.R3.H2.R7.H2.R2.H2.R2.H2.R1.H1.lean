import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2.H2.R1
-- Credit: @MatEE404
-- H1 := if each E j has four members p with pairwise disjoint anchor pairs {a p, b p}, some
-- four-colouring c makes, for at least |A|/4^8 of the j, every colour i the colour of both
-- anchors of some p in E j.
-- Proof: average over all colourings of the finite set V of anchors. For one j, enumerate
-- E j = {p_0, ..., p_3} and prescribe colour i on both anchors of p_i (consistent because the
-- pairs are disjoint); at most 8 points are prescribed, so at least a 4^-8 fraction of all
-- colourings comply (injection from colourings of the other points). Swap the sums.

open EuclideanGeometry

namespace OMA.E2C8

def ext {α : Type} [DecidableEq α] (V : Finset α) (ω : ↥V → Fin 4) (x : α) : Fin 4 :=
  if h : x ∈ V then ω ⟨x, h⟩ else 0

lemma count_good {α : Type} [DecidableEq α] (V T : Finset α) (hT : T ⊆ V) (hTc : T.card ≤ 8)
    (col : α → Fin 4) :
    Fintype.card (↥V → Fin 4) ≤ 4 ^ 8 * (Finset.univ.filter (fun ω : ↥V → Fin 4 =>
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
  calc 4 ^ T.card * Fintype.card (↥W → Fin 4) ≤ 4 ^ 8 * Fintype.card (↥W → Fin 4) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hTc)
    _ ≤ _ := Nat.mul_le_mul_left _ hle

end OMA.E2C8

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2_H2_R1.H1 := by
  intro α β γ A E a b hA
  classical
  have hex : ∀ j : ↥A, ∃ e : Fin 4 → β, (∀ i, e i ∈ E j.1) ∧ Function.Injective e := by
    intro j
    have hc : Fintype.card ↥(E j.1) = 4 := by
      rw [Fintype.card_coe]; exact (hA j.1 j.2).1
    let eq := Fintype.equivFinOfCardEq hc
    exact ⟨fun i => (eq.symm i).val, fun i => (eq.symm i).2,
      Subtype.val_injective.comp eq.symm.injective⟩
  choose e he hinj using hex
  let T : ↥A → Finset α := fun j => Finset.univ.biUnion (fun i => ({a (e j i), b (e j i)} : Finset α))
  have hTc : ∀ j, (T j).card ≤ 8 := by
    intro j
    calc (T j).card ≤ ∑ i : Fin 4, ({a (e j i), b (e j i)} : Finset α).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, 2 := Finset.sum_le_sum (fun i _ => Finset.card_le_two)
      _ = 8 := by simp
  let col : ↥A → α → Fin 4 := fun j x =>
    if h : ∃ i : Fin 4, x = a (e j i) ∨ x = b (e j i) then Classical.choose h else 0
  have hcol : ∀ j i x, (x = a (e j i) ∨ x = b (e j i)) → col j x = i := by
    intro j i x hx
    have h : ∃ i : Fin 4, x = a (e j i) ∨ x = b (e j i) := ⟨i, hx⟩
    have hspec := Classical.choose_spec h
    simp only [col, h, dif_pos]
    by_contra hne
    have hne' : e j (Classical.choose h) ≠ e j i := fun h' => hne (hinj j h')
    have hdis := (hA j.1 j.2).2 _ (he j _) _ (he j i) hne'
    have hx1 : x ∈ ({a (e j (Classical.choose h)), b (e j (Classical.choose h))} : Finset α) := by
      rcases hspec with h1 | h1
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))
    have hx2 : x ∈ ({a (e j i), b (e j i)} : Finset α) := by
      rcases hx with h1 | h1
      · exact Finset.mem_insert.mpr (Or.inl h1)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))
    exact Finset.disjoint_left.mp hdis hx1 hx2
  let V : Finset α := Finset.univ.biUnion T
  have hTV : ∀ j, T j ⊆ V := fun j => Finset.subset_biUnion_of_mem T (Finset.mem_univ j)
  let good : (↥V → Fin 4) → ↥A → Prop := fun ω j => ∀ x ∈ T j, OMA.E2C8.ext V ω x = col j x
  have hcount : ∀ j : ↥A, Fintype.card (↥V → Fin 4) ≤
      4 ^ 8 * (Finset.univ.filter (fun ω => good ω j)).card := fun j =>
    OMA.E2C8.count_good V (T j) (hTV j) (hTc j) (col j)
  have hsum : ∑ _ω : ↥V → Fin 4, A.card ≤
      ∑ ω : ↥V → Fin 4, 4 ^ 8 * (Finset.univ.filter (fun j => good ω j)).card := by
    have h1 : ∑ _ω : ↥V → Fin 4, A.card = ∑ _j : ↥A, Fintype.card (↥V → Fin 4) := by
      simp [Finset.sum_const, Finset.card_univ, mul_comm]
    have h2 : ∑ ω : ↥V → Fin 4, 4 ^ 8 * (Finset.univ.filter (fun j => good ω j)).card =
        ∑ j : ↥A, 4 ^ 8 * (Finset.univ.filter (fun ω => good ω j)).card := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum (fun j _ => hcount j)
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨OMA.E2C8.ext V ω, hω.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro j hj
    have hg := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨j.2, fun i => ⟨e j i, he j i, ?_, ?_⟩⟩
    · have hx : a (e j i) ∈ T j := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
      rw [hg _ hx]
      exact hcol j i _ (Or.inl rfl)
    · have hx : b (e j i) ∈ T j := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩
      rw [hg _ hx]
      exact hcol j i _ (Or.inr rfl)
  · intro j _ j' _ h
    exact Subtype.ext h
