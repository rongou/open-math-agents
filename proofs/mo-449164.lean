import OMAStatements.S_mo_449164

open OMA.S_mo_449164
open scoped Classical

namespace OMA.P_mo_449164

theorem ie {α : Type*} [Fintype α] (F : Finset (Finset α)) :
    (((Finset.univ.filter fun S : Finset α => ∀ A ∈ F, ¬ A ⊆ S).card : ℕ) : ℤ) = countSum F := by
  unfold countSum
  have h1 : ∀ T ∈ F.powerset, (-1 : ℤ) ^ T.card * 2 ^ (Fintype.card α - (T.biUnion id).card)
      = ∑ S : Finset α, if T.biUnion id ⊆ S then (-1 : ℤ) ^ T.card else 0 := by
    intro T _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (Finset.univ.filter fun S : Finset α => T.biUnion id ⊆ S)
        = Finset.Icc (T.biUnion id) Finset.univ := by
      ext S; simp
    rw [this, Finset.card_Icc_finset (Finset.subset_univ _), Finset.card_univ]
    norm_cast
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro S _
  have h2 : ∑ T ∈ F.powerset, (if T.biUnion id ⊆ S then (-1 : ℤ) ^ T.card else 0)
      = ∑ T ∈ (F.filter fun A => A ⊆ S).powerset, (-1 : ℤ) ^ T.card := by
    rw [← Finset.sum_filter]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.biUnion_subset, id]
    constructor
    · rintro ⟨hT, hS⟩ x hx
      exact Finset.mem_filter.2 ⟨hT hx, hS x hx⟩
    · intro h
      exact ⟨fun x hx => (Finset.mem_filter.1 (h hx)).1, fun x hx => (Finset.mem_filter.1 (h hx)).2⟩
  rw [h2, Finset.sum_powerset_neg_one_pow_card]
  by_cases h : ∀ A ∈ F, ¬ A ⊆ S
  · rw [if_pos h, if_pos (Finset.filter_eq_empty_iff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (Finset.filter_eq_empty_iff.1 h'))]

theorem ie' {α : Type*} [Fintype α] (F : Finset (Finset α)) (p : Finset α → Prop)
    [DecidablePred p] (h : ∀ S, p S ↔ ∀ A ∈ F, ¬ A ⊆ S) :
    (((Finset.univ.filter p).card : ℕ) : ℤ) = countSum F := by
  rw [← ie, Finset.filter_congr (fun S _ => h S)]

theorem mm_map {U V : Type*} {p : U → U → Prop} {h h' : V → V → Prop} (σ : V ≃ V)
    (hσ : ∀ v w, h v w → h' (σ v) (σ w)) : minorModel p h → minorModel p h' := by
  rintro ⟨b, hne, hdis, hconn, hadj⟩
  refine ⟨fun i => σ '' b i, fun i => (hne i).image _,
    fun i j hij => (Set.disjoint_image_iff σ.injective).2 (hdis i j hij), ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hconn i x hx y hy).lift σ (fun v w hvw =>
      ⟨Set.mem_image_of_mem _ hvw.1, Set.mem_image_of_mem _ hvw.2.1, hσ v w hvw.2.2⟩)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj i j hij
    exact ⟨σ x, Set.mem_image_of_mem _ hx, σ y, Set.mem_image_of_mem _ hy, hσ x y hxy⟩

theorem obs_transport {m n : ℕ} {A B : Finset (Edge m n)} (σ : Vertex m n ≃ Vertex m n)
    (key : ∀ v w, adj A v w → adj B (σ v) (σ w)) : obstructed A → obstructed B := by
  rintro (h1 | h1)
  · exact Or.inl (mm_map σ key h1)
  · exact Or.inr (mm_map σ key h1)

theorem obs_mono {m n : ℕ} {A B : Finset (Edge m n)} (h : A ⊆ B) :
    obstructed A → obstructed B := by
  apply obs_transport (Equiv.refl _)
  rintro (i | j) (i' | j') hvw <;> simp only [adj, Equiv.refl_apply] at hvw ⊢
  · exact h hvw
  · exact h hvw

theorem obs_rename {m n : ℕ} (g : Relabel m n) {A : Finset (Edge m n)} :
    obstructed A → obstructed (A.map (rename m n g).toEmbedding) := by
  apply obs_transport (Equiv.sumCongr g.1 g.2)
  rintro (i | j) (i' | j') hvw <;>
    simp only [adj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr] at hvw ⊢
  · exact Finset.mem_map_of_mem _ hvw
  · exact Finset.mem_map_of_mem _ hvw

theorem exists_min {m n : ℕ} :
    ∀ B : Finset (Edge m n), obstructed B → ∃ A ⊆ B, minimalObstruction A := by
  intro B
  induction B using Finset.strongInduction with
  | H B ih =>
    intro hB
    by_cases h : ∀ C ⊂ B, ¬ obstructed C
    · exact ⟨B, subset_rfl, hB, h⟩
    · push Not at h
      obtain ⟨C, hC, hCo⟩ := h
      obtain ⟨A, hA, hmin⟩ := ih C hC hCo
      exact ⟨A, hA.trans hC.subset, hmin⟩

theorem map_one_rename {m n : ℕ} (B : Finset (Edge m n)) :
    B.map (rename m n 1).toEmbedding = B := by
  ext e
  simp only [Finset.mem_map_equiv, map_one]
  exact Iff.rfl

theorem map_rename_mul {m n : ℕ} (g h : Relabel m n) (B : Finset (Edge m n)) :
    (B.map (rename m n g).toEmbedding).map (rename m n h).toEmbedding
      = B.map (rename m n (h * g)).toEmbedding := by
  rw [Finset.map_map]
  congr 1

theorem part1 (m n : ℕ) : ∀ B : Finset (Edge m n), admissible B ↔ ¬ obstructed B := by
  intro B
  constructor
  · intro hadm hob
    obtain ⟨A, hAB, hmin⟩ := exists_min B hob
    refine hadm A ?_ hAB
    simp only [forbidden, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, A, hmin, (map_one_rename A).symm⟩
  · intro hnob A hA hAB
    simp only [forbidden, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨g, A', hmin, rfl⟩ := hA
    exact hnob (obs_mono hAB (obs_rename g hmin.1))

theorem adm_map {m n : ℕ} (g : Relabel m n) {B : Finset (Edge m n)} (h : admissible B) :
    admissible (B.map (rename m n g).toEmbedding) := by
  apply (part1 m n _).2
  intro hob
  apply (part1 m n B).1 h
  have := obs_rename g⁻¹ hob
  rwa [map_rename_mul, inv_mul_cancel, map_one_rename] at this

noncomputable instance act (m n : ℕ) :
    MulAction (Relabel m n) {B : Finset (Edge m n) // admissible B} where
  smul g B := ⟨B.1.map (rename m n g).toEmbedding, adm_map g B.2⟩
  one_smul B := Subtype.ext (map_one_rename B.1)
  mul_smul g h B := Subtype.ext (map_rename_mul h g B.1).symm

abbrev mk {m n : ℕ} (g : Relabel m n) (e : Edge m n) : EdgeOrbit g :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid (rename m n g)) e

theorem closed {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n))
    (hB : B.map (rename m n g).toEmbedding = B) (x y : Edge m n)
    (hs : Equiv.Perm.SameCycle (rename m n g) x y) (hx : x ∈ B) : y ∈ B := by
  obtain ⟨k, rfl⟩ := hs
  have step : ∀ z, z ∈ B ↔ (rename m n g) z ∈ B := by
    intro z
    conv_rhs => rw [← hB]
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  refine Int.induction_on k ?_ ?_ ?_
  · simpa using hx
  · intro i ih
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ← step]
    exact ih
  · intro i ih
    rw [step, ← Equiv.Perm.mul_apply, ← zpow_one_add]
    have e1 : (1 : ℤ) + (-(i : ℤ) - 1) = -(i : ℤ) := by ring
    rw [e1]
    exact ih

theorem mem_iff_of_fixed {m n : ℕ} (g : Relabel m n) (B : Finset (Edge m n))
    (hB : B.map (rename m n g).toEmbedding = B) (e : Edge m n) :
    e ∈ B ↔ mk g e ∈ B.image (mk g) := by
  constructor
  · exact Finset.mem_image_of_mem _
  · intro h
    obtain ⟨e', he', heq⟩ := Finset.mem_image.1 h
    have hs : Equiv.Perm.SameCycle (rename m n g) e' e := Quotient.exact heq
    exact closed g B hB e' e hs he'

theorem mk_symm {m n : ℕ} (g : Relabel m n) (e : Edge m n) :
    mk g ((rename m n g).symm e) = mk g e :=
  Quotient.sound (show Equiv.Perm.SameCycle (rename m n g) ((rename m n g).symm e) e from
    ⟨1, by simp⟩)

theorem image_filter_mk {m n : ℕ} (g : Relabel m n) (O : Finset (EdgeOrbit g)) :
    (Finset.univ.filter fun e => mk g e ∈ O).image (mk g) = O := by
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩; exact he
  · intro hq
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    exact ⟨e, hq, rfl⟩

theorem fixed_eq {m n : ℕ} (g : Relabel m n)
    (B : MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) :
    B.1.1.map (rename m n g).toEmbedding = B.1.1 :=
  congrArg Subtype.val (MulAction.mem_fixedBy.1 B.2)

noncomputable def invSet {m n : ℕ} (g : Relabel m n) (O : Finset (EdgeOrbit g)) :
    Finset (Edge m n) :=
  Finset.univ.filter (fun e => mk g e ∈ O)

theorem mem_invSet {m n : ℕ} (g : Relabel m n) (O : Finset (EdgeOrbit g)) (e : Edge m n) :
    e ∈ invSet g O ↔ mk g e ∈ O := by
  simp [invSet]

theorem mem_projected {m n : ℕ} (g : Relabel m n) {A : Finset (Edge m n)}
    (hA : A ∈ forbidden m n) : A.image (mk g) ∈ projected g := by
  simp only [projected, Finset.mem_image]
  exact ⟨A, hA, rfl⟩

theorem inv_adm {m n : ℕ} (g : Relabel m n) (O : Finset (EdgeOrbit g))
    (hO : ∀ P ∈ projected g, ¬ P ⊆ O) : admissible (invSet g O) := by
  intro A hA hAB
  apply hO _ (mem_projected g hA)
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
  exact (mem_invSet g O e).1 (hAB he)

theorem inv_fixed {m n : ℕ} (g : Relabel m n) (O : Finset (EdgeOrbit g))
    (hO : ∀ P ∈ projected g, ¬ P ⊆ O) :
    (⟨invSet g O, inv_adm g O hO⟩ : {B : Finset (Edge m n) // admissible B}) ∈
      MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g := by
  rw [MulAction.mem_fixedBy]
  apply Subtype.ext
  show Finset.map _ _ = _
  ext e
  rw [Finset.mem_map_equiv, mem_invSet, mem_invSet, mk_symm]

noncomputable def fixEquiv {m n : ℕ} (g : Relabel m n) :
    MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g ≃
      {O : Finset (EdgeOrbit g) // ∀ P ∈ projected g, ¬ P ⊆ O} where
  toFun B := ⟨B.1.1.image (mk g), by
      intro P hP hPO
      simp only [projected, Finset.mem_image] at hP
      obtain ⟨A, hA, rfl⟩ := hP
      apply B.1.2 A hA
      intro e he
      exact (mem_iff_of_fixed g B.1.1 (fixed_eq g B) e).2 (hPO (Finset.mem_image_of_mem _ he))⟩
  invFun O := ⟨⟨invSet g O.1, inv_adm g O.1 O.2⟩, inv_fixed g O.1 O.2⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    ext e
    rw [mem_invSet]
    exact (mem_iff_of_fixed g B.1.1 (fixed_eq g B) e).symm
  right_inv O := by
    apply Subtype.ext
    exact image_filter_mk g O.1

theorem fix_count {m n : ℕ} (g : Relabel m n) :
    (Fintype.card (MulAction.fixedBy {B : Finset (Edge m n) // admissible B} g) : ℤ)
      = countSum (projected g) := by
  rw [← ie' (projected g) (fun O => ∀ P ∈ projected g, ¬ P ⊆ O) (fun _ => Iff.rfl),
    ← Fintype.card_subtype]
  congr 1
  exact Fintype.card_congr (fixEquiv g)

end OMA.P_mo_449164

theorem OMA.solution : type_of% @OMA.S_mo_449164.main := by
  intro m n
  have P1 := OMA.P_mo_449164.part1 m n
  refine ⟨P1, ?_, ?_⟩
  · exact OMA.P_mo_449164.ie' _ _ (fun B => (P1 B).symm)
  · refine ⟨MulAction.orbitRel (Relabel m n) {B : Finset (Edge m n) // admissible B}, ?_, ?_⟩
    · intro B C
      show B ∈ MulAction.orbit _ C ↔ _
      rw [MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩
      · rintro ⟨g, hg⟩; exact ⟨g, Subtype.ext hg⟩
    · have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Relabel m n)
        {B : Finset (Edge m n) // admissible B}
      have hG : Fintype.card (Relabel m n) = m.factorial * n.factorial := by
        simp [Fintype.card_prod, Fintype.card_perm]
      rw [Nat.card_eq_fintype_card, ← hG, ← Nat.cast_mul, ← hB, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro g _
      exact OMA.P_mo_449164.fix_count g
