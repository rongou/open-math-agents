import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1
open Finset

/-!
Credit: @Salofe

The complete argument is reused from @Salofe's PR #43025, immutable head
9cdecfa0ce65e124abef6ecb57a2051350b4c393. The already imported parent's
four_points lemma replaces the duplicated cardinality proof, and the subtype
filter correspondence is simplified using card_map and membership simplification.

Rainbow extraction for four-point lines: average over all 4-colourings of the core (each four-point
line is rainbow for 24 * 4^(n-4) colourings), then drop colour-0 points of low rainbow degree.
-/

namespace OMA.Helpers

open EuclideanGeometry
open scoped Classical

theorem e101rb_inj_count {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Finset ι) (hM : M.card = 4) :
    (univ.filter (fun g : ι → Fin 4 => Set.InjOn g (M : Set ι))).card * 256
      = 24 * 4 ^ Fintype.card ι := by
  rw [← Fintype.card_subtype]
  have e : {g : ι → Fin 4 // Set.InjOn g (M : Set ι)} ≃
      ((M ↪ Fin 4) × ({x // x ∉ M} → Fin 4)) :=
    { toFun := fun g => (⟨fun x => g.1 x.1, fun x y hxy => Subtype.ext (g.2 x.2 y.2 hxy)⟩,
        fun x => g.1 x.1)
      invFun := fun q => ⟨fun x => if hx : x ∈ M then q.1 ⟨x, hx⟩ else q.2 ⟨x, hx⟩, by
        intro x hx y hy hxy
        simp only [mem_coe] at hx hy
        simp only [hx, hy, dif_pos] at hxy
        exact congrArg Subtype.val (q.1.injective hxy)⟩
      left_inv := by
        intro g
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ M
        · simp [hx]
          rfl
        · simp [hx]
      right_inv := by
        intro q
        rcases q with ⟨e1, e2⟩
        refine Prod.ext ?_ ?_
        · ext x
          simp
        · funext x
          simp [x.2] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_subtype_compl, Fintype.card_fin]
  simp only [Fintype.card_coe, hM]
  have h4 : 4 ≤ Fintype.card ι := hM ▸ card_le_univ M
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h4
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  norm_num [Nat.descFactorial]
  ring

theorem e101rb_inj_fiber {ι : Type*} (M : Finset ι) (hM : M.card = 4) (g : ι → Fin 4)
    (hg : Set.InjOn g (M : Set ι)) (i : Fin 4) : (M.filter (fun x => g x = i)).card = 1 := by
  have himg : M.image g = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hg, hM, Fintype.card_fin]
  have hi : i ∈ M.image g := himg ▸ mem_univ i
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  rw [card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hgy⟩
    exact hg hy hx hgy
  · rintro rfl
    exact ⟨hx, rfl⟩

noncomputable def e101rb_col (V : Finset ℝ²) (g : V → Fin 4) (p : ℝ²) : Fin 4 :=
  if h : p ∈ V then g ⟨p, h⟩ else 0

noncomputable def e101rb_M (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset V :=
  univ.filter (fun x : V => (x : ℝ²) ∈ L)

theorem e101rb_M_card (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (e101rb_M V L).card = (V.filter (fun p => p ∈ L)).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext p
  simp [e101rb_M, and_comm]

theorem e101rb_class_card (V : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (g : V → Fin 4) (i : Fin 4) :
    ((V.filter (fun p => e101rb_col V g p = i)).filter (fun p => p ∈ L)).card
      = ((e101rb_M V L).filter (fun x => g x = i)).card := by
  rw [← card_map (Function.Embedding.subtype _) (s := (e101rb_M V L).filter _)]
  congr 1
  ext p
  rw [mem_map, mem_filter, mem_filter]
  by_cases hp : p ∈ V <;>
    simp [mem_filter, e101rb_M, e101rb_col, hp, and_comm]

end OMA.Helpers

open EuclideanGeometry OMA.Helpers OMA.R_Erdos101_erdos_101_R3_H2_R1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1.H1 := by
  intro τ hτ
  refine ⟨3 * τ / 256, by positivity, 0, ?_⟩
  intro V _ _ hdeg
  choose! Ap hApc hApm using hdeg
  set Lines := V.biUnion Ap with hLines
  have hLines4 : ∀ L ∈ Lines, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hp, hLp⟩ := mem_biUnion.mp hL
    exact ((hApm p hp) L hLp).2
  have hinc : τ * (V.card : ℝ) * V.card ≤ 4 * Lines.card := by
    have h1 : ∑ p ∈ V, (Ap p).card ≤ ∑ p ∈ V, (Lines.filter (fun L => p ∈ L)).card := by
      apply sum_le_sum
      intro p hp
      apply card_le_card
      intro L hL
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, hL⟩, ((hApm p hp) L hL).1⟩
    have h2 : ∑ p ∈ V, (Lines.filter (fun L => p ∈ L)).card
        = ∑ L ∈ Lines, (V.filter (fun p => p ∈ L)).card := by
      simp only [card_filter]
      exact sum_comm
    have h3 : ∑ L ∈ Lines, (V.filter (fun p => p ∈ L)).card = 4 * Lines.card := by
      rw [sum_congr rfl (fun L hL => four_points (hLines4 L hL))]
      simp [mul_comm]
    have h4 : τ * (V.card : ℝ) * V.card ≤ ∑ p ∈ V, ((Ap p).card : ℝ) := by
      have := card_nsmul_le_sum V (fun p => ((Ap p).card : ℝ)) (τ * V.card)
        (fun p hp => hApc p hp)
      simpa [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this
    have h5 : (∑ p ∈ V, (Ap p).card : ℕ) ≤ 4 * Lines.card := by
      rw [← h3, ← h2]
      exact h1
    calc τ * (V.card : ℝ) * V.card ≤ ∑ p ∈ V, ((Ap p).card : ℝ) := h4
      _ = ((∑ p ∈ V, (Ap p).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((4 * Lines.card : ℕ) : ℝ) := by exact_mod_cast h5
      _ = 4 * Lines.card := by push_cast; ring
  have hcount : ∀ L ∈ Lines,
      (univ.filter (fun g : V → Fin 4 => Set.InjOn g (e101rb_M V L : Set V))).card * 256
        = 24 * 4 ^ V.card := by
    intro L hL
    have := e101rb_inj_count (e101rb_M V L)
      (by rw [e101rb_M_card, four_points (hLines4 L hL)])
    rw [Fintype.card_coe] at this
    exact this
  obtain ⟨g, -, hg⟩ : ∃ g ∈ (univ : Finset (V → Fin 4)), 24 * Lines.card ≤
      256 * (Lines.filter (fun L => Set.InjOn g (e101rb_M V L : Set V))).card := by
    apply exists_le_of_sum_le univ_nonempty
    have hs : ∑ g : V → Fin 4,
        256 * (Lines.filter (fun L => Set.InjOn g (e101rb_M V L : Set V))).card
          = ∑ L ∈ Lines, 24 * 4 ^ V.card := by
      rw [← mul_sum]
      simp only [card_filter]
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro L hL
      rw [← hcount L hL, card_filter, mul_comm]
    rw [hs, sum_const, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    exact le_of_eq (by ring)
  set R := Lines.filter (fun L => Set.InjOn g (e101rb_M V L : Set V)) with hR
  set W : Fin 4 → Finset ℝ² := fun i => V.filter (fun p => e101rb_col V g p = i) with hW
  have hRlines : ∀ L ∈ R, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL =>
    hLines4 L (mem_filter.mp hL).1
  have hRone : ∀ L ∈ R, ∀ i, ((W i).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL i
    obtain ⟨hL1, hL2⟩ := mem_filter.mp hL
    simp only [hW]
    rw [e101rb_class_card]
    exact e101rb_inj_fiber _ (by rw [e101rb_M_card, four_points (hLines4 L hL1)]) g hL2 i
  have hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    exact disjoint_filter.2 (fun p _ h1 h2 => hij (h1 ▸ h2))
  have hWsub : ∀ i, W i ⊆ V := fun i => filter_subset _ _
  set η : ℝ := 3 * τ / 256 with hη
  set n : ℝ := (V.card : ℝ) with hn
  set V0 := (W 0).filter (fun p => η * n ≤ (R.filter (fun L => p ∈ L)).card) with hV0
  set A := R.filter (fun L => ∃ p ∈ V0, p ∈ L) with hA
  have hV0sub : V0 ⊆ W 0 := filter_subset _ _
  refine ⟨V0, W 1, W 2, W 3, hV0sub.trans (hWsub 0), hWsub 1, hWsub 2, hWsub 3,
    (hWdisj 0 1 (by decide)).mono_left hV0sub, (hWdisj 0 2 (by decide)).mono_left hV0sub,
    (hWdisj 0 3 (by decide)).mono_left hV0sub, hWdisj 1 2 (by decide), hWdisj 1 3 (by decide),
    hWdisj 2 3 (by decide), A, ?_, ?_, ?_⟩
  rotate_left
  · intro L hL
    obtain ⟨hLR, p, hpV0, hpL⟩ := mem_filter.mp hL
    refine ⟨hRlines L hLR, ?_, hRone L hLR 1, hRone L hLR 2, hRone L hLR 3⟩
    have h0 := hRone L hLR 0
    have hle : (V0.filter (fun p => p ∈ L)).card ≤ 1 :=
      h0 ▸ card_le_card (filter_subset_filter _ hV0sub)
    have hpos : 0 < (V0.filter (fun p => p ∈ L)).card :=
      card_pos.mpr ⟨p, mem_filter.mpr ⟨hpV0, hpL⟩⟩
    omega
  · intro p hp
    have heq : A.filter (fun L => p ∈ L) = R.filter (fun L => p ∈ L) := by
      ext L
      simp only [hA, mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, p, hp, h2⟩, h2⟩
    rw [heq]
    exact (mem_filter.mp hp).2
  · -- size bound
    set B := R.filter (fun L => ¬ ∃ p ∈ V0, p ∈ L) with hB
    have hsplit : A.card + B.card = R.card := card_filter_add_card_filter_not _
    have hBsub : B ⊆ (W 0 \ V0).biUnion (fun q => R.filter (fun L => q ∈ L)) := by
      intro L hL
      obtain ⟨hLR, hnot⟩ := mem_filter.mp hL
      obtain ⟨q, hq⟩ := card_eq_one.mp (hRone L hLR 0)
      have hqm : q ∈ (W 0).filter (fun p => p ∈ L) := by rw [hq]; exact mem_singleton_self q
      obtain ⟨hqW, hqL⟩ := mem_filter.mp hqm
      refine mem_biUnion.mpr ⟨q, mem_sdiff.mpr ⟨hqW, fun hqV => hnot ⟨q, hqV, hqL⟩⟩,
        mem_filter.mpr ⟨hLR, hqL⟩⟩
    have hBle : (B.card : ℝ) ≤ ∑ q ∈ W 0 \ V0, ((R.filter (fun L => q ∈ L)).card : ℝ) := by
      have := (card_le_card hBsub).trans card_biUnion_le
      exact_mod_cast this
    have hsum : ∑ q ∈ W 0 \ V0, ((R.filter (fun L => q ∈ L)).card : ℝ) ≤ (W 0 \ V0).card • (η * n) := by
      apply sum_le_card_nsmul
      intro q hq
      obtain ⟨hqW, hqV⟩ := mem_sdiff.mp hq
      have : ¬ η * n ≤ (R.filter (fun L => q ∈ L)).card := fun h =>
        hqV (mem_filter.mpr ⟨hqW, h⟩)
      linarith [not_le.mp this]
    have hWc : ((W 0 \ V0).card : ℝ) ≤ n := by
      have : (W 0 \ V0).card ≤ V.card :=
        card_le_card (sdiff_subset.trans (hWsub 0))
      rw [hn]
      exact_mod_cast this
    have hηn : 0 ≤ η * n := by positivity
    have hprod : ((W 0 \ V0).card : ℝ) * (η * n) ≤ n * (η * n) :=
      mul_le_mul_of_nonneg_right hWc hηn
    rw [nsmul_eq_mul] at hsum
    have hgR : (24 : ℝ) * Lines.card ≤ 256 * R.card := by exact_mod_cast hg
    have hsplitR : (A.card : ℝ) + B.card = R.card := by exact_mod_cast hsplit
    have hfin : η * n ^ 2 = 3 / 256 * (τ * n * n) := by rw [hη]; ring
    rw [hfin]
    nlinarith [hinc, hgR, hsplitR, hBle, hsum, hprod]
-- Re-run after the statement or reduction merged upstream.
