import OMAStatements.S_mo_341684

/-!
# Proof of MathOverflow 341684: Noncrossing Partitions in Hopf Algebras via Compositional Inversion

With zero extra imports beyond `OMAStatements.S_mo_341684`, we prove all three parts of
`OMA.S_mo_341684.main`:
1. Binary decomposition of noncrossing partitions by the second-smallest element of the block
   containing `0`, yielding `coeff (n + 1) ((ncSeries a) ^ (r + 1)) = ncPolyBlock a n (r + 1)`,
   the Lagrange–Speicher functional equation `G = X * A.subst G`, and exact two-sided
   compositional inversion `(X * Ainv).subst G = X = G.subst (X * Ainv)`.
2. Unique parametrization of normalized series `X + X^2 R⟦X⟧` by `ncSeries`, the commutative
   reverted-Cauchy-product group law, identity `X`, and antipode `A ↦ A⁻¹`.
3. The Catalan specialization `G1 - G1 ^ 2 = X` at `a ≡ 1`.
-/

namespace OMA.P_mo_341684

private lemma mem_image_iff_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s : Finset α} {a : α} :
    f a ∈ s.image f ↔ a ∈ s := by
  simp [Finset.mem_image, hf.eq_iff]


open OMA.S_mo_341684

private abbrev NCFinset (n : ℕ) : Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter IsNoncrossing

private noncomputable def block0 {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) : Finset (Fin (n + 1)) :=
  Classical.choose (π.exists_mem (Finset.mem_univ (0 : Fin (n + 1))))

private lemma block0_mem {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    block0 π ∈ π.parts :=
  (Classical.choose_spec (π.exists_mem (Finset.mem_univ (0 : Fin (n + 1))))).1

private lemma zero_mem_block0 {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    (0 : Fin (n + 1)) ∈ block0 π :=
  (Classical.choose_spec (π.exists_mem (Finset.mem_univ (0 : Fin (n + 1))))).2

private lemma block0_eq_of_mem {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (n + 1))))
    {B : Finset (Fin (n + 1))} (hB : B ∈ π.parts) (h0 : (0 : Fin (n + 1)) ∈ B) :
    B = block0 π := by
  by_contra hne
  have hdisj : Disjoint B (block0 π) := π.disjoint hB (block0_mem π) hne
  exact Finset.disjoint_left.mp hdisj h0 (zero_mem_block0 π)

private noncomputable def ncPolyBlock {R : Type} [CommRing R] (a : ℕ → R) (n r : ℕ) : R :=
  ∑ π ∈ (NCFinset (n + 1)).filter (fun π => (block0 π).card = r),
    ∏ B ∈ π.parts.erase (block0 π), a B.card

private lemma ncPoly_zero {R : Type} [CommRing R] (a : ℕ → R) :
    ncPoly a 0 = 1 := by
  unfold ncPoly
  let e0 : Finpartition (Finset.univ : Finset (Fin 0)) :=
    { parts := ∅
      supIndep := by simp
      sup_parts := by ext x; exact Fin.elim0 x
      bot_notMem := by simp }
  have huniv : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))).filter
      IsNoncrossing = {e0} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      apply Finpartition.ext
      ext B
      simp only [e0, Finset.notMem_empty, iff_false]
      intro hB
      have hne : B.Nonempty := π.nonempty_of_mem_parts hB
      rcases hne with ⟨x, _⟩
      exact Fin.elim0 x
    · rintro rfl
      intro B₁ hB₁
      simp [e0] at hB₁
  rw [huniv, Finset.sum_singleton]
  simp [e0]

private lemma ncPoly_succ_eq_sum_block {R : Type} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ncPoly a (n + 1) = ∑ r ∈ Finset.Icc 1 (n + 1), a r * ncPolyBlock a n r := by
  unfold ncPoly ncPolyBlock
  have hmaps : ∀ π ∈ NCFinset (n + 1), (block0 π).card ∈ Finset.Icc 1 (n + 1) := by
    intro π _
    rw [Finset.mem_Icc]
    refine ⟨Finset.one_le_card.mpr ⟨0, zero_mem_block0 π⟩, ?_⟩
    exact (Finset.card_le_univ _).trans (by simp)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π hπ
  have hcard : (block0 π).card = r := (Finset.mem_filter.mp hπ).2
  rw [← hcard, Finset.mul_prod_erase π.parts (fun B => a B.card) (block0_mem π)]

private lemma ncPolyBlock_zero_succ_succ {R : Type} [CommRing R] (a : ℕ → R) (r : ℕ) :
    ncPolyBlock a 0 (r + 2) = 0 := by
  unfold ncPolyBlock
  apply Finset.sum_eq_zero
  intro π hπ
  have hcard : (block0 π).card = r + 2 := (Finset.mem_filter.mp hπ).2
  have hle : (block0 π).card ≤ 1 := (Finset.card_le_univ _).trans (by simp)
  omega

/-- Embedding `Fin n ↪ Fin (n + 1)` given by `Fin.succ`. -/
private def succEmb (n : ℕ) : Fin n ↪ Fin (n + 1) :=
  ⟨Fin.succ, Fin.succ_injective n⟩

private lemma ncPolyBlock_one {R : Type} [CommRing R] (a : ℕ → R) (n : ℕ) :
    ncPolyBlock a n 1 = ncPoly a n := by
  unfold ncPolyBlock ncPoly
  let fwd : Finpartition (Finset.univ : Finset (Fin n)) →
      Finpartition (Finset.univ : Finset (Fin (n + 1))) := fun π' =>
    { parts := insert {0} (π'.parts.image (Finset.map (succEmb n)))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B₁ hB₁ B₂ hB₂ hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hB₁ hB₂
        rcases hB₁ with rfl | ⟨A₁, hA₁, rfl⟩
        · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩
          · exact (hne rfl).elim
          · change Disjoint ({0} : Finset (Fin (n + 1))) (A₂.map (succEmb n))
            rw [Finset.disjoint_singleton_left, Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact Fin.succ_ne_zero x hx
        · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩
          · change Disjoint (A₁.map (succEmb n)) ({0} : Finset (Fin (n + 1)))
            rw [Finset.disjoint_singleton_right, Finset.mem_map]
            rintro ⟨x, _, hx⟩
            exact Fin.succ_ne_zero x hx
          · have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
            exact Finset.disjoint_map (succEmb n) |>.mpr (π'.disjoint hA₁ hA₂ hAne)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, iff_true]
        refine Fin.cases ?_ ?_ x
        · exact ⟨{0}, Or.inl rfl, Finset.mem_singleton_self 0⟩
        · intro i
          rcases π'.exists_mem (Finset.mem_univ i) with ⟨A, hA, hiA⟩
          exact ⟨A.map (succEmb n), Or.inr ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨i, hiA, rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
          not_and]
        refine ⟨(Finset.singleton_ne_empty 0).symm, fun A hA hmap => ?_⟩
        have hne : A.Nonempty := π'.nonempty_of_mem_parts hA
        have hne' : (A.map (succEmb n)).Nonempty := hne.map
        rw [hmap] at hne'
        exact Finset.not_nonempty_empty hne' }
  have hblock0_fwd : ∀ π', block0 (fwd π') = {0} := fun π' =>
    (block0_eq_of_mem (fwd π') (Finset.mem_insert_self _ _) (Finset.mem_singleton_self 0)).symm
  have hnotmem_fwd : ∀ (π' : Finpartition (Finset.univ : Finset (Fin n))), ({0} : Finset (Fin (n + 1))) ∉
      π'.parts.image (Finset.map (succEmb n)) := by
    intro π' h
    rcases Finset.mem_image.mp h with ⟨A, _, hA⟩
    have h0 : (0 : Fin (n + 1)) ∈ A.map (succEmb n) := by rw [hA]; exact Finset.mem_singleton_self 0
    rcases Finset.mem_map.mp h0 with ⟨i, _, hi⟩
    exact Fin.succ_ne_zero i hi
  symm
  refine Finset.sum_nbij fwd ?_ ?_ ?_ ?_
  · intro π' hπ'
    have hNC : IsNoncrossing π' := (Finset.mem_filter.mp hπ').2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, by rw [hblock0_fwd, Finset.card_singleton]⟩
    intro B₁ hB₁ B₂ hB₂ hne x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hlt
    simp only [fwd, Finset.mem_insert, Finset.mem_image] at hB₁ hB₂
    rcases hB₁ with rfl | ⟨A₁, hA₁, rfl⟩
    · simp only [Finset.mem_singleton] at hx₁ hx₃
      subst hx₁ hx₃
      exact lt_asymm hlt.1 hlt.2.1
    · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩
      · simp only [Finset.mem_singleton] at hx₂ hx₄
        subst hx₂ hx₄
        exact lt_asymm hlt.2.1 hlt.2.2
      · rcases Finset.mem_map.mp hx₁ with ⟨i₁, hi₁, rfl⟩
        rcases Finset.mem_map.mp hx₂ with ⟨i₂, hi₂, rfl⟩
        rcases Finset.mem_map.mp hx₃ with ⟨i₃, hi₃, rfl⟩
        rcases Finset.mem_map.mp hx₄ with ⟨i₄, hi₄, rfl⟩
        have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
        exact hNC A₁ hA₁ A₂ hA₂ hAne i₁ hi₁ i₂ hi₂ i₃ hi₃ i₄ hi₄
          ⟨Fin.succ_lt_succ_iff.mp hlt.1, Fin.succ_lt_succ_iff.mp hlt.2.1,
            Fin.succ_lt_succ_iff.mp hlt.2.2⟩
  · intro π₁ _ π₂ _ heq
    apply Finpartition.ext
    have hparts : (fwd π₁).parts.erase {0} = (fwd π₂).parts.erase {0} := by rw [heq]
    simp only [fwd, Finset.erase_insert (hnotmem_fwd π₁), Finset.erase_insert (hnotmem_fwd π₂)] at hparts
    ext A
    have hinj : Function.Injective (Finset.map (succEmb n)) := fun X Y hXY => by
      ext i
      have := Finset.ext_iff.mp hXY (Fin.succ i)
      simpa [succEmb] using this
    rw [← mem_image_iff_of_inj (s := π₁.parts) (a := A) hinj,
      ← mem_image_iff_of_inj (s := π₂.parts) (a := A) hinj, hparts]
  · intro π hπ
    have hNC : IsNoncrossing π := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
    have hcard1 : (block0 π).card = 1 := (Finset.mem_filter.mp hπ).2
    have hb0 : block0 π = {0} := by
      rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
      have h0 : (0 : Fin (n + 1)) ∈ ({x} : Finset (Fin (n + 1))) := hx ▸ zero_mem_block0 π
      rw [Finset.mem_singleton] at h0
      rw [hx, h0]
    let pre : Finset (Fin (n + 1)) → Finset (Fin n) :=
      fun B => Finset.univ.filter (fun i => Fin.succ i ∈ B)
    have hpre_map : ∀ B ∈ π.parts.erase {0}, (pre B).map (succEmb n) = B := by
      intro B hB
      have hBne : B ≠ {0} := (Finset.mem_erase.mp hB).1
      have hBmem : B ∈ π.parts := (Finset.mem_erase.mp hB).2
      have h0not : (0 : Fin (n + 1)) ∉ B := fun h0 => hBne (hb0 ▸ block0_eq_of_mem π hBmem h0)
      ext x
      simp only [Finset.mem_map, pre, Finset.mem_filter, Finset.mem_univ, true_and, succEmb,
        Function.Embedding.coeFn_mk]
      refine Fin.cases ?_ ?_ x
      · simp [h0not]
      · intro i
        constructor
        · rintro ⟨j, hj, hji⟩
          have : j = i := Fin.succ_injective n hji
          rwa [← this]
        · intro hi
          exact ⟨i, hi, rfl⟩
    let π' : Finpartition (Finset.univ : Finset (Fin n)) :=
      { parts := (π.parts.erase {0}).image pre
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A₁ hA₁ A₂ hA₂ hne
          simp only [Finset.mem_coe, Finset.mem_image] at hA₁ hA₂
          rcases hA₁ with ⟨B₁, hB₁, rfl⟩
          rcases hA₂ with ⟨B₂, hB₂, rfl⟩
          have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h1 : Fin.succ i ∈ B₁ := (Finset.mem_filter.mp hi₁).2
          have h2 : Fin.succ i ∈ B₂ := (Finset.mem_filter.mp hi₂).2
          exact Finset.disjoint_left.mp
            (π.disjoint (Finset.mem_erase.mp hB₁).2 (Finset.mem_erase.mp hB₂).2 hBne) h1 h2
        sup_parts := by
          ext i
          simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true]
          rcases π.exists_mem (Finset.mem_univ (Fin.succ i)) with ⟨B, hB, hiB⟩
          have hBne : B ≠ {0} := by
            rintro rfl
            exact Fin.succ_ne_zero i (Finset.mem_singleton.mp hiB)
          exact ⟨pre B, ⟨B, Finset.mem_erase.mpr ⟨hBne, hB⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiB⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro B hB hpre
          have hmap := hpre_map B hB
          rw [hpre, Finset.map_empty] at hmap
          rw [← Finset.bot_eq_empty] at hmap
          exact π.bot_notMem (hmap ▸ (Finset.mem_erase.mp hB).2) }
    refine ⟨π', ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro A₁ hA₁ A₂ hA₂ hne i₁ hi₁ i₂ hi₂ i₃ hi₃ i₄ hi₄ hlt
      rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
      have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
      exact hNC B₁ (Finset.mem_erase.mp hB₁).2 B₂ (Finset.mem_erase.mp hB₂).2 hBne
        (Fin.succ i₁) (Finset.mem_filter.mp hi₁).2
        (Fin.succ i₂) (Finset.mem_filter.mp hi₂).2
        (Fin.succ i₃) (Finset.mem_filter.mp hi₃).2
        (Fin.succ i₄) (Finset.mem_filter.mp hi₄).2
        ⟨Fin.succ_lt_succ_iff.mpr hlt.1, Fin.succ_lt_succ_iff.mpr hlt.2.1,
          Fin.succ_lt_succ_iff.mpr hlt.2.2⟩
    · apply Finpartition.ext
      change insert {0} (((π.parts.erase {0}).image pre).image (Finset.map (succEmb n))) = π.parts
      have himg : ((π.parts.erase {0}).image pre).image (Finset.map (succEmb n)) =
          π.parts.erase {0} := by
        rw [Finset.image_image]
        ext B
        simp only [Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨B', hB', rfl⟩
          rwa [hpre_map B' hB']
        · intro hB
          exact ⟨B, hB, hpre_map B hB⟩
      rw [himg, Finset.insert_erase (hb0 ▸ block0_mem π)]
  · intro π' _
    rw [hblock0_fwd]
    change ∏ B ∈ π'.parts, a B.card =
      ∏ B ∈ (insert {0} (π'.parts.image (Finset.map (succEmb n)))).erase {0}, a B.card
    rw [Finset.erase_insert (hnotmem_fwd π'), Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro B _
      rw [Finset.card_map]
    · intro X _ Y _ hXY
      ext i
      have := Finset.ext_iff.mp hXY (Fin.succ i)
      simpa [succEmb] using this

/-- Left interval embedding `Fin m.1 ↪ Fin (n + 2)` sending `i ↦ i + 1`. -/
private def embLeft {n : ℕ} (m : Fin (n + 1)) : Fin m.1 ↪ Fin (n + 2) :=
  ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Right interval embedding `Fin (n - m.1 + 1) ↪ Fin (n + 2)` sending `i ↦ i + m.1 + 1`. -/
private def embRight {n : ℕ} (m : Fin (n + 1)) : Fin (n - m.1 + 1) ↪ Fin (n + 2) :=
  ⟨fun i => ⟨i.1 + m.1 + 1, by omega⟩, fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma embLeft_lt_embRight {n : ℕ} (m : Fin (n + 1))
    (i : Fin m.1) (j : Fin (n - m.1 + 1)) :
    embLeft m i < embRight m j := by
  change i.1 + 1 < j.1 + m.1 + 1
  omega

private lemma zero_lt_embLeft {n : ℕ} (m : Fin (n + 1)) (i : Fin m.1) :
    (0 : Fin (n + 2)) < embLeft m i := by
  change 0 < i.1 + 1
  omega

private lemma zero_lt_embRight {n : ℕ} (m : Fin (n + 1)) (j : Fin (n - m.1 + 1)) :
    (0 : Fin (n + 2)) < embRight m j := by
  change 0 < j.1 + m.1 + 1
  omega

private lemma embLeft_strictMono {n : ℕ} (m : Fin (n + 1)) :
    StrictMono (embLeft m) := fun _ _ h => by
  change _ + 1 < _ + 1
  omega

private lemma embRight_strictMono {n : ℕ} (m : Fin (n + 1)) :
    StrictMono (embRight m) := fun _ _ h => by
  change _ + m.1 + 1 < _ + m.1 + 1
  omega

private lemma ncPolyBlock_succ {R : Type} [CommRing R] (a : ℕ → R) (n r : ℕ) :
    ncPolyBlock a (n + 1) (r + 2) =
      ∑ m : Fin (n + 1), ncPoly a m.1 * ncPolyBlock a (n - m.1) (r + 1) := by
  -- Define the sigma-type index set for the RHS sum
  let S_rhs : Finset (Σ m : Fin (n + 1),
      Finpartition (Finset.univ : Finset (Fin m.1)) ×
      Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1)))) :=
    Finset.univ.sigma fun m =>
      (NCFinset m.1) ×ˢ ((NCFinset (n - m.1 + 1)).filter (fun π₂ => (block0 π₂).card = r + 1))
  have hRHS : ∑ m : Fin (n + 1), ncPoly a m.1 * ncPolyBlock a (n - m.1) (r + 1) =
      ∑ p ∈ S_rhs, (∏ B₁ ∈ p.2.1.parts, a B₁.card) *
        (∏ B₂ ∈ p.2.2.parts.erase (block0 p.2.2), a B₂.card) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_product]
    dsimp only
    unfold ncPoly ncPolyBlock
    exact Finset.sum_mul_sum (NCFinset m.1)
      ((NCFinset (n - m.1 + 1)).filter (fun π₂ => (block0 π₂).card = r + 1))
      (fun x => ∏ B₁ ∈ x.parts, a B₁.card)
      (fun y => ∏ B₂ ∈ y.parts.erase (block0 y), a B₂.card)
  rw [hRHS]
  unfold ncPolyBlock
  -- Define the gluing map from `(m, π₁, π₂)` to a partition of `Fin (n + 2)`
  let glue : (Σ m : Fin (n + 1),
      Finpartition (Finset.univ : Finset (Fin m.1)) ×
      Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1)))) →
      Finpartition (Finset.univ : Finset (Fin (n + 2))) := fun ⟨m, π₁, π₂⟩ =>
    { parts :=
        insert (insert (0 : Fin (n + 2)) ((block0 π₂).map (embRight m)))
          (π₁.parts.image (Finset.map (embLeft m)) ∪
            (π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m)))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B₁ hB₁ B₂ hB₂ hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hB₁ hB₂
        have hdisj_LR : ∀ (A₁ : Finset (Fin m.1)) (A₂ : Finset (Fin (n - m.1 + 1))),
            Disjoint (A₁.map (embLeft m)) (A₂.map (embRight m)) := fun A₁ A₂ => by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨j, _, hj⟩
          have := embLeft_lt_embRight m i j
          rw [hj] at this
          exact lt_irrefl _ this
        have hdisj_0L : ∀ (A₁ : Finset (Fin m.1)),
            Disjoint (insert (0 : Fin (n + 2)) ((block0 π₂).map (embRight m)))
              (A₁.map (embLeft m)) := fun A₁ => by
          rw [Finset.disjoint_insert_left]
          refine ⟨?_, (hdisj_LR A₁ (block0 π₂)).symm⟩
          rw [Finset.mem_map]
          rintro ⟨i, _, hi⟩
          exact ne_of_gt (zero_lt_embLeft m i) hi
        have hdisj_0R : ∀ A₂ ∈ π₂.parts.erase (block0 π₂),
            Disjoint (insert (0 : Fin (n + 2)) ((block0 π₂).map (embRight m)))
              (A₂.map (embRight m)) := fun A₂ hA₂ => by
          rw [Finset.disjoint_insert_left]
          refine ⟨?_, (Finset.disjoint_map (embRight m)).mpr
            (π₂.disjoint (block0_mem π₂) (Finset.mem_erase.mp hA₂).2
              (Finset.mem_erase.mp hA₂).1.symm)⟩
          rw [Finset.mem_map]
          rintro ⟨j, _, hj⟩
          exact ne_of_gt (zero_lt_embRight m j) hj
        rcases hB₁ with rfl | ⟨A₁, hA₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩
        · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
          · exact (hne rfl).elim
          · exact hdisj_0L A₂
          · exact hdisj_0R A₂ hA₂
        · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
          · exact (hdisj_0L A₁).symm
          · exact (Finset.disjoint_map (embLeft m)).mpr (π₁.disjoint hA₁ hA₂ (fun h => hne (by rw [h])))
          · exact hdisj_LR A₁ A₂
        · rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
          · exact (hdisj_0R A₁ hA₁).symm
          · exact (hdisj_LR A₂ A₁).symm
          · exact (Finset.disjoint_map (embRight m)).mpr
              (π₂.disjoint (Finset.mem_erase.mp hA₁).2 (Finset.mem_erase.mp hA₂).2
                (fun h => hne (by rw [h])))
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, iff_true]
        by_cases hx0 : x.1 = 0
        · have hx : x = 0 := Fin.ext hx0
          subst hx
          exact ⟨_, Or.inl rfl, Finset.mem_insert_self _ _⟩
        · by_cases hxm : x.1 ≤ m.1
          · let i : Fin m.1 := ⟨x.1 - 1, by omega⟩
            have hi : embLeft m i = x := Fin.ext (by change x.1 - 1 + 1 = x.1; omega)
            rcases π₁.exists_mem (Finset.mem_univ i) with ⟨A, hA, hiA⟩
            exact ⟨A.map (embLeft m), Or.inr (Or.inl ⟨A, hA, rfl⟩),
              Finset.mem_map.mpr ⟨i, hiA, hi⟩⟩
          · let j : Fin (n - m.1 + 1) := ⟨x.1 - m.1 - 1, by omega⟩
            have hj : embRight m j = x := Fin.ext (by change x.1 - m.1 - 1 + m.1 + 1 = x.1; omega)
            rcases π₂.exists_mem (Finset.mem_univ j) with ⟨A, hA, hjA⟩
            by_cases hAb : A = block0 π₂
            · subst hAb
              exact ⟨_, Or.inl rfl, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hjA, hj⟩)⟩
            · exact ⟨A.map (embRight m), Or.inr (Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAb, hA⟩, rfl⟩),
                Finset.mem_map.mpr ⟨j, hjA, hj⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          not_or, not_exists, not_and]
        refine ⟨(Finset.insert_ne_empty _ _).symm, ⟨fun A hA hmap => ?_, fun A hA hmap => ?_⟩⟩
        · have hne : (A.map (embLeft m)).Nonempty := (π₁.nonempty_of_mem_parts hA).map
          rw [hmap] at hne; exact Finset.not_nonempty_empty hne
        · have hne : (A.map (embRight m)).Nonempty :=
            (π₂.nonempty_of_mem_parts (Finset.mem_erase.mp hA).2).map
          rw [hmap] at hne; exact Finset.not_nonempty_empty hne }
  have hblock0_glue : ∀ (m : Fin (n + 1)) (π₁ : Finpartition (Finset.univ : Finset (Fin m.1)))
      (π₂ : Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1)))),
      block0 (glue ⟨m, π₁, π₂⟩) =
        insert (0 : Fin (n + 2)) ((block0 π₂).map (embRight m)) := fun m π₁ π₂ =>
    (block0_eq_of_mem (glue ⟨m, π₁, π₂⟩) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _)).symm
  have h0_not_mapR : ∀ (m : Fin (n + 1)) (A : Finset (Fin (n - m.1 + 1))),
      (0 : Fin (n + 2)) ∉ A.map (embRight m) := fun m A h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
    exact ne_of_gt (zero_lt_embRight m j) hj
  have h0_not_mapL : ∀ (m : Fin (n + 1)) (A : Finset (Fin m.1)),
      (0 : Fin (n + 2)) ∉ A.map (embLeft m) := fun m A h => by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
    exact ne_of_gt (zero_lt_embLeft m i) hi
  have hblock0_not_in_rest : ∀ (m : Fin (n + 1)) (π₁ : Finpartition (Finset.univ : Finset (Fin m.1)))
      (π₂ : Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1)))),
      insert (0 : Fin (n + 2)) ((block0 π₂).map (embRight m)) ∉
        π₁.parts.image (Finset.map (embLeft m)) ∪
          (π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m)) := by
    intro m π₁ π₂ h
    simp only [Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨A, _, hA⟩ | ⟨A, _, hA⟩
    · exact h0_not_mapL m A (hA ▸ Finset.mem_insert_self _ _)
    · exact h0_not_mapR m A (hA ▸ Finset.mem_insert_self _ _)
  have hdisj_LR_imgs : ∀ (m : Fin (n + 1)) (π₁ : Finpartition (Finset.univ : Finset (Fin m.1)))
      (π₂ : Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1)))),
      Disjoint (π₁.parts.image (Finset.map (embLeft m)))
        ((π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m))) := by
    intro m π₁ π₂
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    rcases Finset.mem_image.mp hB₁ with ⟨A₁, hA₁, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨A₂, _, hA₂⟩
    rcases π₁.nonempty_of_mem_parts hA₁ with ⟨i, hi⟩
    have hx : embLeft m i ∈ A₂.map (embRight m) := hA₂ ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
    have := embLeft_lt_embRight m i j
    rw [hj] at this
    exact lt_irrefl _ this
  symm
  refine Finset.sum_nbij glue ?_ ?_ ?_ ?_
  · -- Maps into target
    rintro ⟨m, π₁, π₂⟩ hp
    simp only [S_rhs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_filter] at hp
    rcases hp with ⟨hNC₁, hNC₂, hcard₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · -- IsNoncrossing (glue ⟨m, π₁, π₂⟩)
      intro B₁ hB₁ B₂ hB₂ hne x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hlt
      simp only [glue, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hB₁ hB₂
      -- Helper: any element of a left block is in [1, m]
      have hL_lt : ∀ (A : Finset (Fin m.1)) (x : Fin (n + 2)),
          x ∈ A.map (embLeft m) → x < embRight m 0 := fun A x hx => by
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact embLeft_lt_embRight m i 0
      have hR_ge : ∀ (A : Finset (Fin (n - m.1 + 1))) (x : Fin (n + 2)),
          x ∈ A.map (embRight m) → embRight m 0 ≤ x := fun A x hx => by
        rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
        change 0 + m.1 + 1 ≤ j.1 + m.1 + 1; omega
      rcases hB₁ with rfl | ⟨A₁, hA₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩
      · -- B₁ = merged block0
        rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
        · exact (hne rfl).elim
        · -- B₂ is a left block: x₂, x₄ ∈ left, so x₃ < x₄ < embRight m 0, hence x₃ = 0, contradicting x₂ < x₃
          have hx₄_lt : x₄ < embRight m 0 := hL_lt A₂ x₄ hx₄
          rcases Finset.mem_insert.mp hx₃ with rfl | hx₃R
          · exact (not_lt_of_ge (Fin.zero_le x₂) hlt.2.1).elim
          · exact not_lt_of_ge (hR_ge (block0 π₂) x₃ hx₃R) (lt_trans hlt.2.2 hx₄_lt)
        · -- B₂ is a right block: x₂, x₄ ∈ right
          rcases Finset.mem_map.mp hx₂ with ⟨j₂, hj₂, rfl⟩
          rcases Finset.mem_map.mp hx₄ with ⟨j₄, hj₄, rfl⟩
          have hx₃R : x₃ ∈ (block0 π₂).map (embRight m) := by
            rcases Finset.mem_insert.mp hx₃ with rfl | h
            · exact (not_lt_of_ge (Fin.zero_le _) hlt.2.1).elim
            · exact h
          rcases Finset.mem_map.mp hx₃R with ⟨j₃, hj₃, rfl⟩
          rcases Finset.mem_insert.mp hx₁ with rfl | hx₁R
          · -- x₁ = 0: use j₁ = 0 ∈ block0 π₂!
            have h0_ne_j₂ : (0 : Fin (n - m.1 + 1)) ≠ j₂ := by
              intro h0; subst h0
              exact Finset.disjoint_left.mp
                (π₂.disjoint (block0_mem π₂) (Finset.mem_erase.mp hA₂).2
                  (Finset.mem_erase.mp hA₂).1.symm)
                (zero_mem_block0 π₂) hj₂
            have h0_lt_j₂ : (0 : Fin (n - m.1 + 1)) < j₂ :=
              lt_of_le_of_ne (Fin.zero_le j₂) h0_ne_j₂
            exact hNC₂ (block0 π₂) (block0_mem π₂) A₂ (Finset.mem_erase.mp hA₂).2
              (Finset.mem_erase.mp hA₂).1.symm
              0 (zero_mem_block0 π₂) j₂ hj₂ j₃ hj₃ j₄ hj₄
              ⟨h0_lt_j₂, (embRight_strictMono m).lt_iff_lt.mp hlt.2.1,
                (embRight_strictMono m).lt_iff_lt.mp hlt.2.2⟩
          · rcases Finset.mem_map.mp hx₁R with ⟨j₁, hj₁, rfl⟩
            exact hNC₂ (block0 π₂) (block0_mem π₂) A₂ (Finset.mem_erase.mp hA₂).2
              (Finset.mem_erase.mp hA₂).1.symm
              j₁ hj₁ j₂ hj₂ j₃ hj₃ j₄ hj₄
              ⟨(embRight_strictMono m).lt_iff_lt.mp hlt.1,
                (embRight_strictMono m).lt_iff_lt.mp hlt.2.1,
                (embRight_strictMono m).lt_iff_lt.mp hlt.2.2⟩
      · -- B₁ is a left block: x₁, x₃ ∈ left, so x₂ < x₃ < embRight m 0 and x₂ > x₁ > 0
        have hx₃_lt : x₃ < embRight m 0 := hL_lt A₁ x₃ hx₃
        rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
        · rcases Finset.mem_insert.mp hx₂ with rfl | hx₂R
          · exact not_lt_of_ge (Fin.zero_le _) hlt.1
          · exact not_lt_of_ge (hR_ge (block0 π₂) x₂ hx₂R) (lt_trans hlt.2.1 hx₃_lt)
        · rcases Finset.mem_map.mp hx₁ with ⟨i₁, hi₁, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨i₂, hi₂, rfl⟩
          rcases Finset.mem_map.mp hx₃ with ⟨i₃, hi₃, rfl⟩
          rcases Finset.mem_map.mp hx₄ with ⟨i₄, hi₄, rfl⟩
          exact hNC₁ A₁ hA₁ A₂ hA₂ (fun h => hne (by rw [h]))
            i₁ hi₁ i₂ hi₂ i₃ hi₃ i₄ hi₄
            ⟨(embLeft_strictMono m).lt_iff_lt.mp hlt.1,
              (embLeft_strictMono m).lt_iff_lt.mp hlt.2.1,
              (embLeft_strictMono m).lt_iff_lt.mp hlt.2.2⟩
        · exact not_lt_of_ge (hR_ge A₂ x₂ hx₂) (lt_trans hlt.2.1 hx₃_lt)
      · -- B₁ is a right block: x₁, x₃ ∈ right, so embRight m 0 ≤ x₁ < x₂ < x₃ < x₄
        have hx₁_ge : embRight m 0 ≤ x₁ := hR_ge A₁ x₁ hx₁
        rcases hB₂ with rfl | ⟨A₂, hA₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩
        · rcases Finset.mem_map.mp hx₁ with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_map.mp hx₃ with ⟨j₃, hj₃, rfl⟩
          have hx₂R : x₂ ∈ (block0 π₂).map (embRight m) := by
            rcases Finset.mem_insert.mp hx₂ with rfl | h
            · exact (not_lt_of_ge (Fin.zero_le _) hlt.1).elim
            · exact h
          have hx₄R : x₄ ∈ (block0 π₂).map (embRight m) := by
            rcases Finset.mem_insert.mp hx₄ with rfl | h
            · exact (not_lt_of_ge (Fin.zero_le _) hlt.2.2).elim
            · exact h
          rcases Finset.mem_map.mp hx₂R with ⟨j₂, hj₂, rfl⟩
          rcases Finset.mem_map.mp hx₄R with ⟨j₄, hj₄, rfl⟩
          exact hNC₂ A₁ (Finset.mem_erase.mp hA₁).2 (block0 π₂) (block0_mem π₂)
            (Finset.mem_erase.mp hA₁).1
            j₁ hj₁ j₂ hj₂ j₃ hj₃ j₄ hj₄
            ⟨(embRight_strictMono m).lt_iff_lt.mp hlt.1,
              (embRight_strictMono m).lt_iff_lt.mp hlt.2.1,
              (embRight_strictMono m).lt_iff_lt.mp hlt.2.2⟩
        · exact not_lt_of_ge hx₁_ge (lt_trans hlt.1 (hL_lt A₂ x₂ hx₂))
        · rcases Finset.mem_map.mp hx₁ with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨j₂, hj₂, rfl⟩
          rcases Finset.mem_map.mp hx₃ with ⟨j₃, hj₃, rfl⟩
          rcases Finset.mem_map.mp hx₄ with ⟨j₄, hj₄, rfl⟩
          exact hNC₂ A₁ (Finset.mem_erase.mp hA₁).2 A₂ (Finset.mem_erase.mp hA₂).2
            (fun h => hne (by rw [h]))
            j₁ hj₁ j₂ hj₂ j₃ hj₃ j₄ hj₄
            ⟨(embRight_strictMono m).lt_iff_lt.mp hlt.1,
              (embRight_strictMono m).lt_iff_lt.mp hlt.2.1,
              (embRight_strictMono m).lt_iff_lt.mp hlt.2.2⟩
    · -- Card of block0 is r + 2
      rw [hblock0_glue, Finset.card_insert_of_notMem (h0_not_mapR m (block0 π₂)), Finset.card_map, hcard₂]
  · -- Injectivity of glue
    rintro ⟨m₁, π₁, π₂⟩ _ ⟨m₂, σ₁, σ₂⟩ _ heq
    have hb0 : block0 (glue ⟨m₁, π₁, π₂⟩) = block0 (glue ⟨m₂, σ₁, σ₂⟩) := by rw [heq]
    rw [hblock0_glue, hblock0_glue] at hb0
    have herase : ((block0 π₂).map (embRight m₁)) = ((block0 σ₂).map (embRight m₂)) := by
      have h := congrArg (fun s => Finset.erase s (0 : Fin (n + 2))) hb0
      rwa [Finset.erase_insert (h0_not_mapR m₁ (block0 π₂)),
        Finset.erase_insert (h0_not_mapR m₂ (block0 σ₂))] at h
    have hm : m₁ = m₂ := by
      have h1 : embRight m₁ 0 ∈ (block0 σ₂).map (embRight m₂) := by
        rw [← herase]
        exact Finset.mem_map.mpr ⟨0, zero_mem_block0 π₂, rfl⟩
      have h2 : embRight m₂ 0 ∈ (block0 π₂).map (embRight m₁) := by
        rw [herase]
        exact Finset.mem_map.mpr ⟨0, zero_mem_block0 σ₂, rfl⟩
      rcases Finset.mem_map.mp h1 with ⟨j₂, _, hj₂⟩
      rcases Finset.mem_map.mp h2 with ⟨j₁, _, hj₁⟩
      have hv1 : j₂.1 + m₂.1 + 1 = 0 + m₁.1 + 1 := congrArg Fin.val hj₂
      have hv2 : j₁.1 + m₁.1 + 1 = 0 + m₂.1 + 1 := congrArg Fin.val hj₁
      exact Fin.ext (by omega)
    subst hm
    have hrest : π₁.parts.image (Finset.map (embLeft m₁)) ∪
        (π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m₁)) =
        σ₁.parts.image (Finset.map (embLeft m₁)) ∪
        (σ₂.parts.erase (block0 σ₂)).image (Finset.map (embRight m₁)) := by
      have h := congrArg (fun π => π.parts.erase (block0 π)) heq
      rw [hblock0_glue, hblock0_glue] at h
      dsimp only [glue] at h
      rwa [Finset.erase_insert (hblock0_not_in_rest m₁ π₁ π₂),
        Finset.erase_insert (hblock0_not_in_rest m₁ σ₁ σ₂)] at h
    have hinjL : Function.Injective (Finset.map (embLeft m₁)) := fun X Y hXY => by
      ext i; have := Finset.ext_iff.mp hXY (embLeft m₁ i); simpa using this
    have hinjR : Function.Injective (Finset.map (embRight m₁)) := fun X Y hXY => by
      ext j; have := Finset.ext_iff.mp hXY (embRight m₁ j); simpa using this
    have hπ₁ : π₁ = σ₁ := by
      apply Finpartition.ext
      ext A
      rw [← mem_image_iff_of_inj (s := π₁.parts) (a := A) hinjL,
        ← mem_image_iff_of_inj (s := σ₁.parts) (a := A) hinjL]
      constructor
      · intro hA
        have hmem : A.map (embLeft m₁) ∈ σ₁.parts.image (Finset.map (embLeft m₁)) ∪
            (σ₂.parts.erase (block0 σ₂)).image (Finset.map (embRight m₁)) := by
          rw [← hrest]; exact Finset.mem_union_left _ hA
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exfalso
          rcases Finset.mem_image.mp hA with ⟨A₁, hA₁, hA₁eq⟩
          rcases Finset.mem_image.mp h with ⟨A₂, _, hA₂eq⟩
          rcases π₁.nonempty_of_mem_parts hA₁ with ⟨i, hi⟩
          have hx : embLeft m₁ i ∈ A₂.map (embRight m₁) :=
            (hA₂eq.trans hA₁eq.symm) ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
          have := embLeft_lt_embRight m₁ i j; rw [hj] at this; exact lt_irrefl _ this
      · intro hA
        have hmem : A.map (embLeft m₁) ∈ π₁.parts.image (Finset.map (embLeft m₁)) ∪
            (π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m₁)) := by
          rw [hrest]; exact Finset.mem_union_left _ hA
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exfalso
          rcases Finset.mem_image.mp hA with ⟨A₁, hA₁, hA₁eq⟩
          rcases Finset.mem_image.mp h with ⟨A₂, _, hA₂eq⟩
          rcases σ₁.nonempty_of_mem_parts hA₁ with ⟨i, hi⟩
          have hx : embLeft m₁ i ∈ A₂.map (embRight m₁) :=
            (hA₂eq.trans hA₁eq.symm) ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
          rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
          have := embLeft_lt_embRight m₁ i j; rw [hj] at this; exact lt_irrefl _ this
    have hπ₂ : π₂ = σ₂ := by
      have hb2 : block0 π₂ = block0 σ₂ := hinjR herase
      apply Finpartition.ext
      ext A
      by_cases hAb : A = block0 π₂
      · subst hAb
        have h1 : block0 π₂ ∈ π₂.parts := block0_mem π₂
        have h2 : block0 π₂ ∈ σ₂.parts := hb2 ▸ block0_mem σ₂
        exact ⟨fun _ => h2, fun _ => h1⟩
      · have hAb' : A ≠ block0 σ₂ := hb2 ▸ hAb
        have hiff1 : A ∈ π₂.parts ↔ A ∈ π₂.parts.erase (block0 π₂) := by
          simp [Finset.mem_erase, hAb]
        have hiff2 : A ∈ σ₂.parts ↔ A ∈ σ₂.parts.erase (block0 σ₂) := by
          simp [Finset.mem_erase, hAb']
        rw [hiff1, hiff2,
          ← mem_image_iff_of_inj (s := π₂.parts.erase (block0 π₂)) (a := A) hinjR,
          ← mem_image_iff_of_inj (s := σ₂.parts.erase (block0 σ₂)) (a := A) hinjR]
        constructor
        · intro hA
          have hmem : A.map (embRight m₁) ∈ σ₁.parts.image (Finset.map (embLeft m₁)) ∪
              (σ₂.parts.erase (block0 σ₂)).image (Finset.map (embRight m₁)) := by
            rw [← hrest]; exact Finset.mem_union_right _ hA
          rcases Finset.mem_union.mp hmem with h | h
          · exfalso
            rcases Finset.mem_image.mp h with ⟨A₁, hA₁, hA₁eq⟩
            rcases Finset.mem_image.mp hA with ⟨A₂, _, hA₂eq⟩
            rcases σ₁.nonempty_of_mem_parts hA₁ with ⟨i, hi⟩
            have hx : embLeft m₁ i ∈ A₂.map (embRight m₁) :=
              (hA₂eq.trans hA₁eq.symm) ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
            rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
            have := embLeft_lt_embRight m₁ i j; rw [hj] at this; exact lt_irrefl _ this
          · exact h
        · intro hA
          have hmem : A.map (embRight m₁) ∈ π₁.parts.image (Finset.map (embLeft m₁)) ∪
              (π₂.parts.erase (block0 π₂)).image (Finset.map (embRight m₁)) := by
            rw [hrest]; exact Finset.mem_union_right _ hA
          rcases Finset.mem_union.mp hmem with h | h
          · exfalso
            rcases Finset.mem_image.mp h with ⟨A₁, hA₁, hA₁eq⟩
            rcases Finset.mem_image.mp hA with ⟨A₂, _, hA₂eq⟩
            rcases π₁.nonempty_of_mem_parts hA₁ with ⟨i, hi⟩
            have hx : embLeft m₁ i ∈ A₂.map (embRight m₁) :=
              (hA₂eq.trans hA₁eq.symm) ▸ Finset.mem_map.mpr ⟨i, hi, rfl⟩
            rcases Finset.mem_map.mp hx with ⟨j, _, hj⟩
            have := embLeft_lt_embRight m₁ i j; rw [hj] at this; exact lt_irrefl _ this
          · exact h
    subst hπ₁ hπ₂
    rfl
  · -- Surjectivity of glue
    intro π hπ
    have hNC : IsNoncrossing π := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
    have hcard : (block0 π).card = r + 2 := (Finset.mem_filter.mp hπ).2
    have herase_ne : ((block0 π).erase 0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (zero_mem_block0 π), hcard]
      omega
    let j0 : Fin (n + 2) := ((block0 π).erase 0).min' herase_ne
    have hj0_mem : j0 ∈ (block0 π).erase 0 := Finset.min'_mem _ herase_ne
    have hj0_b0 : j0 ∈ block0 π := (Finset.mem_erase.mp hj0_mem).2
    have hj0_ne0 : j0 ≠ 0 := (Finset.mem_erase.mp hj0_mem).1
    have hj0_pos : 1 ≤ j0.1 := Nat.pos_of_ne_zero (fun h => hj0_ne0 (Fin.ext h))
    have hj0_min : ∀ x ∈ block0 π, x ≠ 0 → j0 ≤ x := fun x hx hx0 =>
      Finset.min'_le _ x (Finset.mem_erase.mpr ⟨hx0, hx⟩)
    let m : Fin (n + 1) := ⟨j0.1 - 1, by omega⟩
    have hj0_eq : embRight m 0 = j0 := Fin.ext (by change 0 + (j0.1 - 1) + 1 = j0.1; omega)
    -- Every block B ≠ block0 π is either entirely < j0 (and > 0) or entirely ≥ j0
    have hsplit_B : ∀ B ∈ π.parts.erase (block0 π),
        (∀ x ∈ B, 0 < x ∧ x < j0) ∨ (∀ x ∈ B, j0 ≤ x) := by
      intro B hB
      have hBne : B ≠ block0 π := (Finset.mem_erase.mp hB).1
      have hBmem : B ∈ π.parts := (Finset.mem_erase.mp hB).2
      have h0not : (0 : Fin (n + 2)) ∉ B := fun h0 => hBne (block0_eq_of_mem π hBmem h0)
      have hj0not : j0 ∉ B := fun hj =>
        Finset.disjoint_left.mp (π.disjoint hBmem (block0_mem π) hBne) hj hj0_b0
      by_cases hex : ∃ b ∈ B, b < j0
      · left
        rcases hex with ⟨b, hbB, hblt⟩
        have hbpos : (0 : Fin (n + 2)) < b := lt_of_le_of_ne (Fin.zero_le b) (fun h => h0not (h ▸ hbB))
        intro x hxB
        refine ⟨lt_of_le_of_ne (Fin.zero_le x) (fun h => h0not (h ▸ hxB)), ?_⟩
        by_contra hge
        push Not at hge
        have hgt : j0 < x := lt_of_le_of_ne hge (fun h => hj0not (h ▸ hxB))
        exact hNC (block0 π) (block0_mem π) B hBmem hBne.symm
          0 (zero_mem_block0 π) b hbB j0 hj0_b0 x hxB ⟨hbpos, hblt, hgt⟩
      · right
        push Not at hex
        exact hex
    let preL : Finset (Fin (n + 2)) → Finset (Fin m.1) :=
      fun B => Finset.univ.filter (fun i => embLeft m i ∈ B)
    let preR : Finset (Fin (n + 2)) → Finset (Fin (n - m.1 + 1)) :=
      fun B => Finset.univ.filter (fun j => embRight m j ∈ B)
    let leftParts : Finset (Finset (Fin (n + 2))) :=
      (π.parts.erase (block0 π)).filter (fun B => ∀ x ∈ B, 0 < x ∧ x < j0)
    let rightParts : Finset (Finset (Fin (n + 2))) :=
      (π.parts.erase (block0 π)).filter (fun B => ∀ x ∈ B, j0 ≤ x)
    have hpreL_map : ∀ B ∈ leftParts, (preL B).map (embLeft m) = B := by
      intro B hB
      have hB_lt : ∀ x ∈ B, 0 < x ∧ x < j0 := (Finset.mem_filter.mp hB).2
      ext x
      simp only [Finset.mem_map, preL, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have h1 := (hB_lt x hx).1
        have h2 := (hB_lt x hx).2
        have hx1 : 0 < x.1 := h1
        have hx2 : x.1 < j0.1 := h2
        refine ⟨⟨x.1 - 1, by change x.1 - 1 < j0.1 - 1; omega⟩, ?_, ?_⟩
        · have : embLeft m ⟨x.1 - 1, by change x.1 - 1 < j0.1 - 1; omega⟩ = x :=
            Fin.ext (by change x.1 - 1 + 1 = x.1; omega)
          rwa [this]
        · exact Fin.ext (by change x.1 - 1 + 1 = x.1; omega)
    have hpreR_map : ∀ B ∈ rightParts, (preR B).map (embRight m) = B := by
      intro B hB
      have hB_ge : ∀ x ∈ B, j0 ≤ x := (Finset.mem_filter.mp hB).2
      ext x
      simp only [Finset.mem_map, preR, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hxge : j0.1 ≤ x.1 := hB_ge x hx
        have hxlt : x.1 < n + 2 := x.2
        have hmval : m.1 = j0.1 - 1 := rfl
        let j : Fin (n - m.1 + 1) := ⟨x.1 - m.1 - 1, by omega⟩
        have hj : embRight m j = x := Fin.ext (by change x.1 - m.1 - 1 + m.1 + 1 = x.1; omega)
        exact ⟨j, hj ▸ hx, hj⟩
    have hpreR_b0 : (preR (block0 π)).map (embRight m) = (block0 π).erase 0 := by
      ext x
      simp only [Finset.mem_map, preR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨ne_of_gt (zero_lt_embRight m j), hj⟩
      · rintro ⟨hx0, hxb0⟩
        have hxge : j0.1 ≤ x.1 := hj0_min x hxb0 hx0
        have hxlt : x.1 < n + 2 := x.2
        have hmval : m.1 = j0.1 - 1 := rfl
        let j : Fin (n - m.1 + 1) := ⟨x.1 - m.1 - 1, by omega⟩
        have hj : embRight m j = x := Fin.ext (by change x.1 - m.1 - 1 + m.1 + 1 = x.1; omega)
        exact ⟨j, hj ▸ hxb0, hj⟩
    let π₁ : Finpartition (Finset.univ : Finset (Fin m.1)) :=
      { parts := leftParts.image preL
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A₁ hA₁ A₂ hA₂ hne
          simp only [Finset.mem_coe, Finset.mem_image] at hA₁ hA₂
          rcases hA₁ with ⟨B₁, hB₁, rfl⟩; rcases hA₂ with ⟨B₂, hB₂, rfl⟩
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          exact Finset.disjoint_left.mp
            (π.disjoint (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
              (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2 (fun h => hne (by rw [h])))
            (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
        sup_parts := by
          ext i
          simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true]
          rcases π.exists_mem (Finset.mem_univ (embLeft m i)) with ⟨B, hB, hiB⟩
          have hBne : B ≠ block0 π := by
            rintro rfl
            have hge := hj0_min (embLeft m i) hiB (ne_of_gt (zero_lt_embLeft m i))
            exact not_lt_of_ge hge (hj0_eq ▸ embLeft_lt_embRight m i 0)
          have hBerase : B ∈ π.parts.erase (block0 π) := Finset.mem_erase.mpr ⟨hBne, hB⟩
          have hBL : B ∈ leftParts := by
            rw [Finset.mem_filter]
            refine ⟨hBerase, ?_⟩
            rcases hsplit_B B hBerase with hL | hR
            · exact hL
            · exact (not_lt_of_ge (hR (embLeft m i) hiB) (hj0_eq ▸ embLeft_lt_embRight m i 0)).elim
          exact ⟨preL B, ⟨B, hBL, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiB⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro B hB hpre
          have hmap := hpreL_map B hB
          rw [hpre, Finset.map_empty] at hmap
          rw [← Finset.bot_eq_empty] at hmap
          exact π.bot_notMem (hmap ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2) }
    let π₂ : Finpartition (Finset.univ : Finset (Fin (n - m.1 + 1))) :=
      { parts := insert (preR (block0 π)) (rightParts.image preR)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro A₁ hA₁ A₂ hA₂ hne
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA₁ hA₂
          rcases hA₁ with rfl | ⟨B₁, hB₁, rfl⟩
          · rcases hA₂ with rfl | ⟨B₂, hB₂, rfl⟩
            · exact (hne rfl).elim
            · change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂
              exact Finset.disjoint_left.mp
                (π.disjoint (block0_mem π) (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2
                  (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).1.symm)
                (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
          · rcases hA₂ with rfl | ⟨B₂, hB₂, rfl⟩
            · change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂
              exact Finset.disjoint_left.mp
                (π.disjoint (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2 (block0_mem π)
                  (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).1)
                (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
            · change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂
              exact Finset.disjoint_left.mp
                (π.disjoint (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
                  (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2 (fun h => hne (by rw [h])))
                (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
        sup_parts := by
          ext j
          simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, iff_true]
          rcases π.exists_mem (Finset.mem_univ (embRight m j)) with ⟨B, hB, hjB⟩
          by_cases hBb : B = block0 π
          · subst hBb
            exact ⟨preR (block0 π), Or.inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩⟩
          · have hBerase : B ∈ π.parts.erase (block0 π) := Finset.mem_erase.mpr ⟨hBb, hB⟩
            have hBR : B ∈ rightParts := by
              rw [Finset.mem_filter]
              refine ⟨hBerase, ?_⟩
              rcases hsplit_B B hBerase with hL | hR
              · have hge : j0 ≤ embRight m j := by
                  rw [← hj0_eq]; exact (embRight_strictMono m).monotone (Fin.zero_le j)
                exact (not_lt_of_ge hge (hL (embRight m j) hjB).2).elim
              · exact hR
            exact ⟨preR B, Or.inr ⟨B, hBR, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
            not_and]
          refine ⟨?_, fun B hB hpre => ?_⟩
          · intro h0
            have : (0 : Fin (n - m.1 + 1)) ∈ preR (block0 π) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hj0_eq.symm ▸ hj0_b0⟩
            rw [← h0] at this; exact Finset.notMem_empty _ this
          · have hmap := hpreR_map B hB
            rw [hpre, Finset.map_empty, ← Finset.bot_eq_empty] at hmap
            exact π.bot_notMem (hmap ▸ (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2) }
    have hb0_π₂ : block0 π₂ = preR (block0 π) :=
      (block0_eq_of_mem π₂ (Finset.mem_insert_self _ _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hj0_eq.symm ▸ hj0_b0⟩)).symm
    have hnotmem_b0_R : preR (block0 π) ∉ rightParts.image preR := by
      intro h
      rcases Finset.mem_image.mp h with ⟨B, hB, hBeq⟩
      have h0 : (0 : Fin (n - m.1 + 1)) ∈ preR B :=
        hBeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hj0_eq.symm ▸ hj0_b0⟩
      have hj0B : j0 ∈ B := hj0_eq ▸ (Finset.mem_filter.mp h0).2
      exact Finset.disjoint_left.mp
        (π.disjoint (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).2 (block0_mem π)
          (Finset.mem_erase.mp (Finset.mem_filter.mp hB).1).1) hj0B hj0_b0
    refine ⟨⟨m, π₁, π₂⟩, ?_, ?_⟩
    · simp only [S_rhs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · -- IsNoncrossing π₁
        intro A₁ hA₁ A₂ hA₂ hne i₁ hi₁ i₂ hi₂ i₃ hi₃ i₄ hi₄ hlt
        rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, rfl⟩
        exact hNC B₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
          B₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2 (fun h => hne (by rw [h]))
          (embLeft m i₁) (Finset.mem_filter.mp hi₁).2
          (embLeft m i₂) (Finset.mem_filter.mp hi₂).2
          (embLeft m i₃) (Finset.mem_filter.mp hi₃).2
          (embLeft m i₄) (Finset.mem_filter.mp hi₄).2
          ⟨embLeft_strictMono m hlt.1, embLeft_strictMono m hlt.2.1, embLeft_strictMono m hlt.2.2⟩
      · -- IsNoncrossing π₂
        intro A₁ hA₁ A₂ hA₂ hne j₁ hj₁ j₂ hj₂ j₃ hj₃ j₄ hj₄ hlt
        simp only [π₂, Finset.mem_insert, Finset.mem_image] at hA₁ hA₂
        rcases hA₁ with rfl | ⟨B₁, hB₁, rfl⟩
        · rcases hA₂ with rfl | ⟨B₂, hB₂, rfl⟩
          · exact (hne rfl).elim
          · exact hNC (block0 π) (block0_mem π)
              B₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2
              (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).1.symm
              (embRight m j₁) (Finset.mem_filter.mp hj₁).2
              (embRight m j₂) (Finset.mem_filter.mp hj₂).2
              (embRight m j₃) (Finset.mem_filter.mp hj₃).2
              (embRight m j₄) (Finset.mem_filter.mp hj₄).2
              ⟨embRight_strictMono m hlt.1, embRight_strictMono m hlt.2.1,
                embRight_strictMono m hlt.2.2⟩
        · rcases hA₂ with rfl | ⟨B₂, hB₂, rfl⟩
          · exact hNC B₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
              (block0 π) (block0_mem π)
              (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).1
              (embRight m j₁) (Finset.mem_filter.mp hj₁).2
              (embRight m j₂) (Finset.mem_filter.mp hj₂).2
              (embRight m j₃) (Finset.mem_filter.mp hj₃).2
              (embRight m j₄) (Finset.mem_filter.mp hj₄).2
              ⟨embRight_strictMono m hlt.1, embRight_strictMono m hlt.2.1,
                embRight_strictMono m hlt.2.2⟩
          · exact hNC B₁ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₁).1).2
              B₂ (Finset.mem_erase.mp (Finset.mem_filter.mp hB₂).1).2 (fun h => hne (by rw [h]))
              (embRight m j₁) (Finset.mem_filter.mp hj₁).2
              (embRight m j₂) (Finset.mem_filter.mp hj₂).2
              (embRight m j₃) (Finset.mem_filter.mp hj₃).2
              (embRight m j₄) (Finset.mem_filter.mp hj₄).2
              ⟨embRight_strictMono m hlt.1, embRight_strictMono m hlt.2.1,
                embRight_strictMono m hlt.2.2⟩
      · -- (block0 π₂).card = r + 1
        rw [hb0_π₂]
        have h1 := congrArg Finset.card hpreR_b0
        rw [Finset.card_map, Finset.card_erase_of_mem (zero_mem_block0 π), hcard] at h1
        omega
    · -- glue ⟨m, π₁, π₂⟩ = π
      apply Finpartition.ext
      dsimp only [glue]
      rw [hb0_π₂, hpreR_b0, Finset.insert_erase (zero_mem_block0 π)]
      have hπ₂_erase : π₂.parts.erase (preR (block0 π)) = rightParts.image preR :=
        Finset.erase_insert hnotmem_b0_R
      rw [hπ₂_erase]
      have hL_img : (leftParts.image preL).image (Finset.map (embLeft m)) = leftParts := by
        rw [Finset.image_image]
        ext B; simp only [Finset.mem_image, Function.comp_apply]
        exact ⟨fun ⟨B', hB', h⟩ => h ▸ (hpreL_map B' hB').symm ▸ hB',
          fun hB => ⟨B, hB, hpreL_map B hB⟩⟩
      have hR_img : (rightParts.image preR).image (Finset.map (embRight m)) = rightParts := by
        rw [Finset.image_image]
        ext B; simp only [Finset.mem_image, Function.comp_apply]
        exact ⟨fun ⟨B', hB', h⟩ => h ▸ (hpreR_map B' hB').symm ▸ hB',
          fun hB => ⟨B, hB, hpreR_map B hB⟩⟩
      rw [hL_img, hR_img]
      have hunion : leftParts ∪ rightParts = π.parts.erase (block0 π) := by
        ext B
        simp only [leftParts, rightParts, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro h
          rcases hsplit_B B h with hL | hR
          · exact Or.inl ⟨h, hL⟩
          · exact Or.inr ⟨h, hR⟩
      rw [hunion, Finset.insert_erase (block0_mem π)]
  · -- Weight preservation
    rintro ⟨m, π₁, π₂⟩ _
    rw [hblock0_glue]
    dsimp only [glue]
    rw [Finset.erase_insert (hblock0_not_in_rest m π₁ π₂),
      Finset.prod_union (hdisj_LR_imgs m π₁ π₂)]
    have hinjL : Function.Injective (Finset.map (embLeft m)) := fun X Y hXY => by
      ext i; have := Finset.ext_iff.mp hXY (embLeft m i); simpa using this
    have hinjR : Function.Injective (Finset.map (embRight m)) := fun X Y hXY => by
      ext j; have := Finset.ext_iff.mp hXY (embRight m j); simpa using this
    rw [Finset.prod_image (fun X _ Y _ h => hinjL h),
      Finset.prod_image (fun X _ Y _ h => hinjR h)]
    congr 1
    · apply Finset.prod_congr rfl; intro B _; rw [Finset.card_map]
    · apply Finset.prod_congr rfl; intro B _; rw [Finset.card_map]

private lemma coeff_ncSeries_zero {R : Type} [CommRing R] (a : ℕ → R) :
    PowerSeries.coeff 0 (ncSeries a) = 0 := by
  simp [ncSeries]

private lemma constantCoeff_ncSeries {R : Type} [CommRing R] (a : ℕ → R) :
    (ncSeries a).constantCoeff = 0 := by
  simp [ncSeries]

private lemma coeff_ncSeries_one {R : Type} [CommRing R] (a : ℕ → R) :
    PowerSeries.coeff 1 (ncSeries a) = 1 := by
  simp [ncSeries, ncPoly_zero]

private lemma coeff_ncSeries_pow_zero {R : Type} [CommRing R] (a : ℕ → R) (r : ℕ) :
    PowerSeries.coeff 0 ((ncSeries a) ^ (r + 1)) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_ncSeries,
    zero_pow (Nat.succ_ne_zero r)]

private lemma coeff_ncSeries_pow_eq_zero_of_lt {R : Type} [CommRing R] (a : ℕ → R)
    (r k : ℕ) (hk : k < r) :
    PowerSeries.coeff k ((ncSeries a) ^ r) = 0 := by
  have hX : PowerSeries.X ∣ ncSeries a := by
    rw [PowerSeries.X_dvd_iff]
    exact constantCoeff_ncSeries a
  have hXr : PowerSeries.X ^ r ∣ (ncSeries a) ^ r := pow_dvd_pow_of_dvd hX r
  exact (PowerSeries.X_pow_dvd_iff.mp hXr) k hk

private lemma coeff_ncSeries_pow {R : Type} [CommRing R] (a : ℕ → R) :
    ∀ (r n : ℕ), PowerSeries.coeff (n + 1) ((ncSeries a) ^ (r + 1)) = ncPolyBlock a n (r + 1)
  | 0, n => by
    rw [pow_one, ncPolyBlock_one]
    simp [ncSeries]
  | r + 1, 0 => by
    rw [ncPolyBlock_zero_succ_succ]
    exact coeff_ncSeries_pow_eq_zero_of_lt a (r + 2) 1 (by omega)
  | r + 1, n + 1 => by
    rw [pow_succ', PowerSeries.coeff_mul, ncPolyBlock_succ]
    have hsub : (Finset.antidiagonal (n + 2)).filter (fun p => 1 ≤ p.1 ∧ 1 ≤ p.2) ⊆
        Finset.antidiagonal (n + 2) := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · symm
      refine Finset.sum_nbij (fun m : Fin (n + 1) => (m.1 + 1, (n - m.1) + 1)) ?_ ?_ ?_ ?_
      · intro m _
        simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        omega
      · intro m₁ _ m₂ _ h
        exact Fin.ext (by have := congrArg Prod.fst h; dsimp at this; omega)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp
        refine ⟨⟨p.1 - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext <;> dsimp <;> omega
      · intro m _
        rw [coeff_ncSeries_pow a r (n - m.1)]
        simp [ncSeries]
    · intro p hp hnot
      simp only [Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · have hp1 : p.1 = 0 := by omega
        rw [hp1, coeff_ncSeries_zero, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, coeff_ncSeries_pow_zero, mul_zero]

private lemma ncSeries_eq_X_mul_subst {R : Type} [CommRing R] (a : ℕ → R) (ha : a 0 = 1) :
    ncSeries a = PowerSeries.X * (PowerSeries.mk a).subst (ncSeries a) := by
  have hsub : PowerSeries.HasSubst (ncSeries a) := by
    simp [PowerSeries.HasSubst, ← PowerSeries.constantCoeff.eq_def, constantCoeff_ncSeries]
  ext k
  cases k with
  | zero =>
    rw [coeff_ncSeries_zero, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_subst' hsub]
    cases k with
    | zero =>
      rw [finsum_eq_single _ 0]
      · simp [ncSeries, ncPoly_zero, ha]
      · intro d hd
        cases d with
        | zero => exact (hd rfl).elim
        | succ d =>
          rw [coeff_ncSeries_pow_zero, smul_zero]
    | succ n =>
      have hfin : (Function.support fun d : ℕ =>
          PowerSeries.coeff d (PowerSeries.mk a) • PowerSeries.coeff (n + 1) ((ncSeries a) ^ d)) ⊆
          (Finset.Icc 1 (n + 1) : Set ℕ) := by
        intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        simp only [Finset.coe_Icc, Set.mem_Icc]
        cases d with
        | zero =>
          exfalso
          apply hd
          simp [PowerSeries.coeff_one]
        | succ d' =>
          refine ⟨by omega, ?_⟩
          by_contra hgt
          push Not at hgt
          apply hd
          rw [coeff_ncSeries_pow_eq_zero_of_lt a (d' + 1) (n + 1) hgt, smul_zero]
      rw [finsum_eq_sum_of_support_subset _ hfin]
      rw [show PowerSeries.coeff (n + 1 + 1) (ncSeries a) = ncPoly a (n + 1) by simp [ncSeries]]
      rw [ncPoly_succ_eq_sum_block]
      apply Finset.sum_congr rfl
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
      rw [PowerSeries.coeff_mk, smul_eq_mul, coeff_ncSeries_pow]

private lemma subst_X_id {R : Type} [CommRing R] (P : PowerSeries R) :
    P.subst (PowerSeries.X : PowerSeries R) = P := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries R) := PowerSeries.HasSubst.X'
  ext n
  rw [PowerSeries.coeff_subst' hX]
  rw [finsum_eq_single _ n]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd
    simp [PowerSeries.coeff_X_pow, Ne.symm hd]

private def invSeq {R : Type} [CommRing R] (a : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), a (n + 1 - k.1) * invSeq a k.1

private lemma exists_mul_eq_one_of_constantCoeff_one {R : Type} [CommRing R] (A : PowerSeries R)
    (hA0 : A.constantCoeff = 1) : ∃ B : PowerSeries R, A * B = 1 := by
  let a : ℕ → R := fun n => PowerSeries.coeff n A
  let B : PowerSeries R := PowerSeries.mk (invSeq a)
  refine ⟨B, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one, hA0, one_mul]
    simp [B, invSeq]
  | succ n =>
    rw [mul_comm A B, PowerSeries.coeff_mul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
    simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, hA0, mul_one, B,
      PowerSeries.coeff_mk]
    have hsum : ∑ k ∈ Finset.range (n + 1), invSeq a k * PowerSeries.coeff (n + 1 - k) A =
        ∑ k : Fin (n + 1), a (n + 1 - k.1) * invSeq a k.1 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    rw [hsum]
    simp [invSeq]

private theorem part1 (R : Type) [CommRing R] (a : ℕ → R) (ha : a 0 = 1) :
    let A : PowerSeries R := PowerSeries.mk a
    let G : PowerSeries R := ncSeries a
    G = PowerSeries.X * A.subst G ∧
    ∃ Ainv : PowerSeries R, A * Ainv = 1 ∧
      (PowerSeries.X * Ainv).subst G = PowerSeries.X ∧
      G.subst (PowerSeries.X * Ainv) = PowerSeries.X := by
  intro A G
  have hfunc : G = PowerSeries.X * A.subst G := ncSeries_eq_X_mul_subst a ha
  have hGsub : PowerSeries.HasSubst G :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_ncSeries a)
  have hA0 : A.constantCoeff = 1 := by simp [A, ha]
  obtain ⟨Ainv, hAinv⟩ := exists_mul_eq_one_of_constantCoeff_one A hA0
  have hright : (PowerSeries.X * Ainv).subst G = PowerSeries.X := by
    rw [PowerSeries.subst_mul hGsub, PowerSeries.subst_X hGsub]
    calc
      G * Ainv.subst G = (PowerSeries.X * A.subst G) * Ainv.subst G := by rw [← hfunc]
      _ = PowerSeries.X * (A.subst G * Ainv.subst G) := mul_assoc _ _ _
      _ = PowerSeries.X * (A * Ainv).subst G := by rw [← PowerSeries.subst_mul hGsub]
      _ = PowerSeries.X * (1 : PowerSeries R).subst G := by rw [hAinv]
      _ = PowerSeries.X := by
        have h1 : (1 : PowerSeries R).subst G = 1 := by
          rw [← map_one PowerSeries.C, PowerSeries.subst_C]; rfl
        rw [h1, mul_one]
  have hF0 : (PowerSeries.X * Ainv).constantCoeff = 0 := by simp
  have hAinv0 : Ainv.constantCoeff = 1 := by
    have h0 := congrArg PowerSeries.constantCoeff hAinv
    rw [map_mul, map_one] at h0
    rw [hA0, one_mul] at h0
    exact h0
  have hF1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * Ainv)) := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hAinv0]
    exact isUnit_one
  let H : PowerSeries R := (PowerSeries.X * Ainv).substInvOfIsUnit hF1
  have hH_left : H.subst (PowerSeries.X * Ainv) = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left (PowerSeries.X * Ainv) hF0 hF1
  have hFsub : PowerSeries.HasSubst (PowerSeries.X * Ainv) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hF0
  have hGH : G = H := by
    calc
      G = PowerSeries.subst G (PowerSeries.X : PowerSeries R) := (PowerSeries.subst_X hGsub).symm
      _ = PowerSeries.subst G (PowerSeries.subst (PowerSeries.X * Ainv) H) := by rw [hH_left]
      _ = PowerSeries.subst (PowerSeries.subst G (PowerSeries.X * Ainv)) H :=
        PowerSeries.subst_comp_subst_apply hFsub hGsub H
      _ = PowerSeries.subst (PowerSeries.X : PowerSeries R) H := by rw [hright]
      _ = H := subst_X_id H
  refine ⟨hfunc, Ainv, hAinv, hright, ?_⟩
  rw [hGH]
  exact hH_left

private lemma mul_X_cancel {R : Type} [CommRing R] {P Q : PowerSeries R}
    (h : PowerSeries.X * P = PowerSeries.X * Q) : P = Q := by
  ext n
  have := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using this

private theorem part2 (R : Type) [CommRing R] :
    (∀ G : PowerSeries R, G.constantCoeff = 0 → PowerSeries.coeff 1 G = 1 →
      ∃! a : ℕ → R, a 0 = 1 ∧ ncSeries a = G) ∧
    (∀ (a b : ℕ → R), a 0 = 1 → b 0 = 1 →
      let A : PowerSeries R := PowerSeries.mk a
      let B : PowerSeries R := PowerSeries.mk b
      let c : ℕ → R := fun n => PowerSeries.coeff n (A * B)
      c 0 = 1 ∧
      ncSeries c = ncSeries (fun n => PowerSeries.coeff n (B * A)) ∧
      ∀ (Ainv Binv Cinv : PowerSeries R),
        A * Ainv = 1 → B * Binv = 1 → (A * B) * Cinv = 1 →
        PowerSeries.X * (PowerSeries.X * Cinv) = (PowerSeries.X * Ainv) * (PowerSeries.X * Binv)) ∧
    (ncSeries (fun n => if n = 0 then (1 : R) else 0) = PowerSeries.X) ∧
    (∀ (a : ℕ → R), a 0 = 1 →
      ∀ Ainv : PowerSeries R, PowerSeries.mk a * Ainv = 1 →
        let ainv : ℕ → R := fun n => PowerSeries.coeff n Ainv
        ainv 0 = 1 ∧
        ncSeries (fun n => PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk ainv)) =
          PowerSeries.X) := by
  have hid : ncSeries (fun n => if n = 0 then (1 : R) else 0) = PowerSeries.X := by
    have h1 := (part1 R (fun n => if n = 0 then (1 : R) else 0) rfl).1
    have hmk : PowerSeries.mk (fun n => if n = 0 then (1 : R) else 0) = (1 : PowerSeries R) := by
      ext n
      cases n <;> simp [PowerSeries.coeff_one]
    rw [hmk] at h1
    have hsub1 : (1 : PowerSeries R).subst (ncSeries (fun n => if n = 0 then (1 : R) else 0)) = 1 := by
      rw [← map_one PowerSeries.C, PowerSeries.subst_C]; rfl
    rw [hsub1, mul_one] at h1
    exact h1
  refine ⟨?_, ?_, hid, ?_⟩
  · -- Unique parametrization
    intro G hG0 hG1
    have hG1unit : IsUnit (PowerSeries.coeff 1 G) := by rw [hG1]; exact isUnit_one
    let F : PowerSeries R := G.substInvOfIsUnit hG1unit
    have hF0 : F.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit G hG1unit
    have hF1 : PowerSeries.coeff 1 F = 1 := by
      rw [PowerSeries.coeff_one_substInvOfIsUnit]
      have hu : hG1unit.unit = 1 := Units.ext hG1
      rw [hu, inv_one]
      rfl
    have hGF : G.subst F = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right G hG0 hG1unit
    have hFG : F.subst G = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left G hG0 hG1unit
    have hGsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero' hG0
    have hFsub : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' hF0
    let B : PowerSeries R := PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) F)
    have hF_eq : F = PowerSeries.X * B := by
      ext n
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, hF0]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    have hB0 : B.constantCoeff = 1 := by simp [B, hF1]
    obtain ⟨A, hBA⟩ := exists_mul_eq_one_of_constantCoeff_one B hB0
    have hAB : A * B = 1 := by rw [mul_comm]; exact hBA
    have hA0 : A.constantCoeff = 1 := by
      have h0 := congrArg PowerSeries.constantCoeff hAB
      rw [map_mul, map_one, hB0, mul_one] at h0
      exact h0
    let a : ℕ → R := fun n => PowerSeries.coeff n A
    have ha0 : a 0 = 1 := by
      change PowerSeries.coeff 0 A = 1
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hA0]
    have hmkA : PowerSeries.mk a = A := by ext n; simp [a]
    have hG_eq : ncSeries a = G := by
      have hfunc := (part1 R a ha0).1
      rw [hmkA] at hfunc
      have hGa_sub : PowerSeries.HasSubst (ncSeries a) :=
        PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_ncSeries a)
      have hF_Ga : F.subst (ncSeries a) = PowerSeries.X := by
        rw [hF_eq, PowerSeries.subst_mul hGa_sub, PowerSeries.subst_X hGa_sub]
        calc
          ncSeries a * B.subst (ncSeries a) =
              (PowerSeries.X * A.subst (ncSeries a)) * B.subst (ncSeries a) := by rw [← hfunc]
          _ = PowerSeries.X * (A.subst (ncSeries a) * B.subst (ncSeries a)) := mul_assoc _ _ _
          _ = PowerSeries.X * (A * B).subst (ncSeries a) := by rw [← PowerSeries.subst_mul hGa_sub]
          _ = PowerSeries.X * (1 : PowerSeries R).subst (ncSeries a) := by rw [hAB]
          _ = PowerSeries.X := by
            have h1 : (1 : PowerSeries R).subst (ncSeries a) = 1 := by
              rw [← map_one PowerSeries.C, PowerSeries.subst_C]; rfl
            rw [h1, mul_one]
      calc
        ncSeries a = PowerSeries.subst (ncSeries a) (PowerSeries.X : PowerSeries R) :=
          (PowerSeries.subst_X hGa_sub).symm
        _ = PowerSeries.subst (ncSeries a) (PowerSeries.subst F G) := by rw [hGF]
        _ = PowerSeries.subst (PowerSeries.subst (ncSeries a) F) G :=
          PowerSeries.subst_comp_subst_apply hFsub hGa_sub G
        _ = PowerSeries.subst (PowerSeries.X : PowerSeries R) G := by rw [hF_Ga]
        _ = G := subst_X_id G
    refine ⟨a, ⟨ha0, hG_eq⟩, ?_⟩
    rintro a' ⟨ha'0, hG'⟩
    have hfunc1 := (part1 R a ha0).1
    have hfunc2 := (part1 R a' ha'0).1
    rw [hG_eq] at hfunc1
    rw [hG'] at hfunc2
    have hsubst_eq : (PowerSeries.mk a').subst G = (PowerSeries.mk a).subst G :=
      mul_X_cancel (hfunc2.symm.trans hfunc1)
    have hmk_eq : PowerSeries.mk a' = PowerSeries.mk a := by
      calc
        PowerSeries.mk a' = PowerSeries.subst (PowerSeries.X : PowerSeries R) (PowerSeries.mk a') :=
          (subst_X_id _).symm
        _ = PowerSeries.subst (PowerSeries.subst F G) (PowerSeries.mk a') := by rw [hGF]
        _ = PowerSeries.subst F (PowerSeries.subst G (PowerSeries.mk a')) :=
          (PowerSeries.subst_comp_subst_apply hGsub hFsub _).symm
        _ = PowerSeries.subst F (PowerSeries.subst G (PowerSeries.mk a)) := by rw [hsubst_eq]
        _ = PowerSeries.subst (PowerSeries.subst F G) (PowerSeries.mk a) :=
          PowerSeries.subst_comp_subst_apply hGsub hFsub _
        _ = PowerSeries.subst (PowerSeries.X : PowerSeries R) (PowerSeries.mk a) := by rw [hGF]
        _ = PowerSeries.mk a := subst_X_id _
    funext n
    have := congrArg (PowerSeries.coeff n) hmk_eq
    simpa using this
  · -- Commutative group law under reverted Cauchy product
    intro a b ha hb A B c
    refine ⟨?_, ?_, ?_⟩
    · change PowerSeries.coeff 0 (A * B) = 1
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      simp [A, B, ha, hb]
    · have hcomm : A * B = B * A := mul_comm A B
      simp only [c, hcomm]
    · intro Ainv Binv Cinv hA hB hC
      have hCinv : Cinv = Ainv * Binv := by
        calc
          Cinv = 1 * Cinv := (one_mul Cinv).symm
          _ = (Ainv * A) * (Binv * B) * Cinv := by
            simp [mul_comm Ainv A, hA, mul_comm Binv B, hB]
          _ = (Ainv * Binv) * ((A * B) * Cinv) := by ring
          _ = Ainv * Binv := by rw [hC, mul_one]
      rw [hCinv]
      ring
  · -- Antipode / inverse
    intro a ha Ainv hAinv ainv
    have hA0 : (PowerSeries.mk a).constantCoeff = 1 := by simp [ha]
    have hainv0 : ainv 0 = 1 := by
      have h0 := congrArg PowerSeries.constantCoeff hAinv
      rw [map_mul, map_one, hA0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
      exact h0
    refine ⟨hainv0, ?_⟩
    have hmk : PowerSeries.mk ainv = Ainv := by ext n; simp [ainv]
    rw [hmk, hAinv]
    have hfun : (fun n => PowerSeries.coeff n (1 : PowerSeries R)) =
        (fun n => if n = 0 then (1 : R) else 0) := by
      funext n
      cases n <;> simp [PowerSeries.coeff_one]
    rw [hfun]
    exact hid

private theorem part3 :
    let G1 : PowerSeries ℤ := ncSeries (fun _ => (1 : ℤ))
    G1 - G1 ^ 2 = PowerSeries.X ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 1) G1 =
      (((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))).filter
        IsNoncrossing).card : ℤ) := by
  intro G1
  have hfunc : G1 = PowerSeries.X * (PowerSeries.mk (fun _ => (1 : ℤ))).subst G1 :=
    (part1 ℤ (fun _ => (1 : ℤ)) rfl).1
  have hG1sub : PowerSeries.HasSubst G1 :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_ncSeries _)
  let A : PowerSeries ℤ := PowerSeries.mk (fun _ => (1 : ℤ))
  have hA_mul : A * (1 - PowerSeries.X) = 1 := by
    ext n
    cases n with
    | zero =>
      simp [A, PowerSeries.coeff_one, mul_sub]
    | succ n =>
      rw [mul_sub, mul_one, map_sub, mul_comm A PowerSeries.X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]
      simp [A]
  have hsubst_mul : A.subst G1 * (1 - G1) = 1 := by
    have h1 : (1 - PowerSeries.X : PowerSeries ℤ).subst G1 = 1 - G1 := by
      rw [PowerSeries.subst_sub hG1sub, PowerSeries.subst_X hG1sub]
      congr 1
      rw [← map_one PowerSeries.C, PowerSeries.subst_C]; rfl
    calc
      A.subst G1 * (1 - G1) = A.subst G1 * (1 - PowerSeries.X : PowerSeries ℤ).subst G1 := by rw [h1]
      _ = (A * (1 - PowerSeries.X)).subst G1 := (PowerSeries.subst_mul hG1sub A _).symm
      _ = (1 : PowerSeries ℤ).subst G1 := by rw [hA_mul]
      _ = 1 := by rw [← map_one PowerSeries.C, PowerSeries.subst_C]; rfl
  refine ⟨?_, ?_⟩
  · calc
      G1 - G1 ^ 2 = G1 * (1 - G1) := by ring
      _ = (PowerSeries.X * A.subst G1) * (1 - G1) := by rw [← hfunc]
      _ = PowerSeries.X * (A.subst G1 * (1 - G1)) := mul_assoc _ _ _
      _ = PowerSeries.X := by rw [hsubst_mul, mul_one]
  · intro n
    rw [show PowerSeries.coeff (n + 1) G1 = ncPoly (fun _ => (1 : ℤ)) n by simp [G1, ncSeries]]
    unfold ncPoly
    simp

end OMA.P_mo_341684

theorem OMA.solution : type_of% @OMA.S_mo_341684.main :=
  ⟨OMA.P_mo_341684.part1,
   OMA.P_mo_341684.part2,
   OMA.P_mo_341684.part3⟩
