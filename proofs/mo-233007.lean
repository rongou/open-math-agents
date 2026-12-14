-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_233007

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open scoped Topology

namespace OMA_mo_233007

private structure Disc (α : Type) where
  val : α

private instance (α : Type) : TopologicalSpace (Disc α) := ⊥

private instance (α : Type) : DiscreteTopology (Disc α) := ⟨rfl⟩

private structure CoTop (β α : Type) where
  val : α

private instance (β α : Type) [Infinite β] : TopologicalSpace (CoTop β α) where
  IsOpen s := s = ∅ ∨ Cardinal.mk (sᶜ : Set (CoTop β α)) ≤ Cardinal.mk β
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter _)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty _)
      · right
        rw [Set.compl_inter]
        calc Cardinal.mk ↑(sᶜ ∪ tᶜ)
            ≤ Cardinal.mk ↑sᶜ + Cardinal.mk ↑tᶜ := Cardinal.mk_union_le _ _
          _ ≤ Cardinal.mk β + Cardinal.mk β := add_le_add hs ht
          _ = Cardinal.mk β := Cardinal.add_eq_self (Cardinal.aleph0_le_mk β)
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hsne⟩ := h
      have hs := (hS s hsS).resolve_left hsne
      right
      exact (Cardinal.mk_le_mk_of_subset
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))).trans hs
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro s hsS hxs
      exact h ⟨s, hsS, fun h0 => by simp [h0] at hxs⟩

private lemma isClosed_coTop_of_countable {β α : Type} [Infinite β]
    {s : Set (CoTop β α)} (hs : s.Countable) : IsClosed s := by
  rw [← isOpen_compl_iff]
  right
  rw [compl_compl]
  exact (Cardinal.le_aleph0_iff_set_countable.mpr hs).trans (Cardinal.aleph0_le_mk β)

private lemma continuous_unitInterval_coTop_const {β α : Type} [Infinite β]
    (f : C(unitInterval, CoTop β α)) (t : unitInterval) : f t = f 0 := by
  have hfin : (Set.range f).Finite := by
    by_contra hinf
    have hinf' : (Set.range f).Infinite := hinf
    let emb := hinf'.natEmbedding
    let x : ℕ → CoTop β α := fun n => (emb n).1
    have hx_inj : Function.Injective x := fun a b hab =>
      emb.injective (Subtype.ext hab)
    have hx_mem : ∀ n, x n ∈ Set.range f := fun n => (emb n).2
    let S : Set (CoTop β α) := Set.range x
    have hS_closed : IsClosed S := isClosed_coTop_of_countable (Set.countable_range x)
    have hK_compact : IsCompact (f ⁻¹' S) := (hS_closed.preimage f.continuous).isCompact
    let U : ℕ → Set unitInterval := fun n => f ⁻¹' (S \ {x n})ᶜ
    have hU_open : ∀ n, IsOpen (U n) := fun n =>
      (isClosed_coTop_of_countable ((Set.countable_range x).mono Set.sdiff_subset)).isOpen_compl.preimage
        f.continuous
    have hcover : f ⁻¹' S ⊆ ⋃ n, U n := by
      intro u hu
      obtain ⟨n, hn⟩ := hu
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp [U, hn]
    obtain ⟨F, hF⟩ := hK_compact.elim_finite_subcover U hU_open hcover
    let m : ℕ := F.sup id + 1
    have hm_not : m ∉ F := by
      intro hmF
      have hle : m ≤ F.sup id := Finset.le_sup (f := id) hmF
      omega
    obtain ⟨u, hu⟩ := hx_mem m
    have huK : u ∈ f ⁻¹' S := ⟨m, hu.symm⟩
    have huU := hF huK
    simp only [Set.mem_iUnion, exists_prop] at huU
    obtain ⟨n, hnF, hun⟩ := huU
    have hxm_not : x m ∉ S \ {x n} := by
      simpa [U, hu] using hun
    have hxm_eq : x m = x n := by
      by_contra hne
      exact hxm_not ⟨⟨m, rfl⟩, hne⟩
    exact hm_not (hx_inj hxm_eq ▸ hnF)
  let V : Set unitInterval := f ⁻¹' {f 0}
  have hV_closed : IsClosed V :=
    (isClosed_coTop_of_countable (Set.countable_singleton (f 0))).preimage f.continuous
  have hV_compl : Vᶜ = f ⁻¹' (Set.range f \ {f 0}) := by
    ext u
    simp [V]
  have hV_open : IsOpen V := by
    rw [← isClosed_compl_iff, hV_compl]
    exact (isClosed_coTop_of_countable (hfin.sdiff.countable)).preimage f.continuous
  have hV_univ : V = Set.univ :=
    IsClopen.eq_univ ⟨hV_closed, hV_open⟩ ⟨0, rfl⟩
  have ht : t ∈ V := by rw [hV_univ]; trivial
  exact ht

private lemma joined_coTop_iff {β α : Type} [Infinite β] (x y : CoTop β α) :
    Joined x y ↔ x = y := by
  constructor
  · rintro ⟨γ⟩
    have h := continuous_unitInterval_coTop_const γ.toContinuousMap 1
    simpa using h.symm
  · rintro rfl
    exact Joined.refl x

private lemma joined_disc_iff {α : Type} (x y : Disc α) :
    Joined x y ↔ x = y := by
  constructor
  · rintro ⟨γ⟩
    let V : Set unitInterval := γ ⁻¹' {x}
    have hV_clopen : IsClopen V :=
      (isClopen_discrete {x}).preimage γ.continuous
    have hV_univ : V = Set.univ :=
      hV_clopen.eq_univ ⟨0, by simp [V]⟩
    have h1 : (1 : unitInterval) ∈ V := by rw [hV_univ]; trivial
    simpa [V] using h1.symm
  · rintro rfl
    exact Joined.refl x

private def cubePath {n : ℕ} (z : OMA.S_mo_233007.Q n) :
    C(unitInterval, OMA.S_mo_233007.Q n) :=
  ⟨fun t i => t * z i, continuous_pi fun _ =>
    continuous_id.mul continuous_const⟩

private lemma weakHE_disc_to_coTop (β α : Type) [Infinite β] :
    OMA.S_mo_233007.weakHE
      (⟨fun x : Disc α => (⟨x.val⟩ : CoTop β α), continuous_of_discreteTopology⟩ :
        C(Disc α, CoTop β α)) := by
  let f : C(Disc α, CoTop β α) :=
    ⟨fun x => ⟨x.val⟩, continuous_of_discreteTopology⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact ⟨⟨y.val⟩, Joined.refl y⟩
  · intro x y h
    rw [joined_coTop_iff] at h
    cases x
    cases y
    cases h
    exact Joined.refl _
  · intro n x
    let z0 : OMA.S_mo_233007.Q n := fun _ => 0
    have hz0 : z0 ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
    constructor
    · intro b hb
      have hb_const : ∀ z, b z = f x := by
        intro z
        have h1 : b (cubePath z 1) = b (cubePath z 0) :=
          continuous_unitInterval_coTop_const (b.comp (cubePath z)) 1
        have h0 : cubePath z 0 = z0 := by
          ext i
          simp [cubePath, z0]
        have h1' : cubePath z 1 = z := by
          ext i
          simp [cubePath]
        rw [h1', h0, hb z0 hz0] at h1
        exact h1
      refine ⟨ContinuousMap.const (OMA.S_mo_233007.Q n) x, fun _ _ => rfl, ?_⟩
      have heq : f.comp (ContinuousMap.const (OMA.S_mo_233007.Q n) x) = b := by
        ext z
        exact (hb_const z).symm
      rw [heq]
      exact ContinuousMap.HomotopicRel.refl b
    · intro a b ha hb _
      have ha_const : ∀ z, a z = x := by
        intro z
        have hj : Joined (a z0) (a z) := by
          refine ⟨⟨a.comp (cubePath z), ?_, ?_⟩⟩
          · change a (cubePath z 0) = a z0
            congr 1; ext i; simp [cubePath, z0]
          · change a (cubePath z 1) = a z
            congr 1; ext i; simp [cubePath]
        rw [joined_disc_iff] at hj
        rw [← hj, ha z0 hz0]
      have hb_const : ∀ z, b z = x := by
        intro z
        have hj : Joined (b z0) (b z) := by
          refine ⟨⟨b.comp (cubePath z), ?_, ?_⟩⟩
          · change b (cubePath z 0) = b z0
            congr 1; ext i; simp [cubePath, z0]
          · change b (cubePath z 1) = b z
            congr 1; ext i; simp [cubePath]
        rw [joined_disc_iff] at hj
        rw [← hj, hb z0 hz0]
      have heq : a = b := by
        ext z
        rw [ha_const z, hb_const z]
      rw [heq]
      exact ContinuousMap.HomotopicRel.refl b

private lemma exists_open_sep_of_not_joined {R : Type} [TopologicalSpace R]
    {p0 p1 : R} (hnj : ¬ Joined p0 p1) :
    ∃ U : Set R, IsOpen U ∧ p0 ∈ U ∧ p1 ∉ U := by
  by_contra h
  have h' : ∀ U : Set R, IsOpen U → p0 ∈ U → p1 ∈ U := fun U hU hp0 =>
    Classical.byContradiction fun hp1 => h ⟨U, hU, hp0, hp1⟩
  apply hnj
  let γ : unitInterval → R := fun t => if t = 0 then p0 else p1
  have hγ : Continuous γ := by
    rw [continuous_def]
    intro U hU
    by_cases hp0 : p0 ∈ U
    · have hp1 : p1 ∈ U := h' U hU hp0
      have hpre : γ ⁻¹' U = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, γ]
        split_ifs <;> assumption
      rw [hpre]
      exact isOpen_univ
    · by_cases hp1 : p1 ∈ U
      · have hpre : γ ⁻¹' U = ({(0 : unitInterval)} : Set unitInterval)ᶜ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, γ]
          split_ifs with ht
          · simp [ht, hp0]
          · simp [ht, hp1]
        rw [hpre]
        exact isClosed_singleton.isOpen_compl
      · have hpre : γ ⁻¹' U = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, γ]
          split_ifs <;> assumption
        rw [hpre]
        exact isOpen_empty
  exact ⟨⟨⟨γ, hγ⟩, by simp [γ], by simp [γ]⟩⟩

private lemma exists_large_fiber {β R : Type} [Infinite β]
    (hR : Cardinal.mk R ≤ Cardinal.mk β) (f : Set β → R) :
    ∃ r : R, Cardinal.mk β < Cardinal.mk {y : Set β // f y = r} := by
  by_contra h
  have h' : ∀ r : R, Cardinal.mk {y : Set β // f y = r} ≤ Cardinal.mk β := fun r =>
    not_lt.mp fun hr => h ⟨r, hr⟩
  have hle : Cardinal.mk (Set β) ≤ Cardinal.mk β := by
    calc Cardinal.mk (Set β)
        = Cardinal.mk (Σ r : R, {y : Set β // f y = r}) :=
            (Cardinal.mk_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = Cardinal.sum (fun r : R => Cardinal.mk {y : Set β // f y = r}) :=
            Cardinal.mk_sigma _
      _ ≤ Cardinal.sum (fun _ : R => Cardinal.mk β) :=
            Cardinal.sum_le_sum _ _ h'
      _ = Cardinal.mk R * Cardinal.mk β := Cardinal.sum_const' _ _
      _ ≤ Cardinal.mk β * Cardinal.mk β := mul_le_mul_left hR _
      _ = Cardinal.mk β := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk β)
  have hlt : Cardinal.mk β < Cardinal.mk (Set β) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor (Cardinal.mk β)
  exact not_lt_of_ge hle hlt

end OMA_mo_233007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233007.main) := by
  rintro ⟨M, hCof, hW⟩
  let : ModelCategory TopCat := M
  let B : TopCat.{0} := TopCat.of (OMA_mo_233007.Disc Bool)
  let facB := MorphismProperty.factorizationData
    (trivialCofibrations TopCat) (fibrations TopCat) (terminal.from B)
  let R : TopCat.{0} := facB.Z
  let j : B ⟶ R := facB.i
  let q : R ⟶ ⊤_ TopCat := facB.p
  let β : Type := R ⊕ ℕ
  let Y : Type := Set β
  let Xd : TopCat.{0} := TopCat.of (OMA_mo_233007.Disc (Bool × Y))
  let Xc : TopCat.{0} := TopCat.of (OMA_mo_233007.CoTop β (Bool × Y))
  let w : Xd ⟶ Xc := TopCat.ofHom ⟨fun x => ⟨x.val⟩, continuous_of_discreteTopology⟩
  have hw_weak : WeakEquivalence w :=
    (hW w).2 (OMA_mo_233007.weakHE_disc_to_coTop β (Bool × Y))
  let facW := MorphismProperty.factorizationData
    (cofibrations TopCat) (trivialFibrations TopCat) w
  let E : TopCat.{0} := facW.Z
  let i : Xd ⟶ E := facW.i
  let p : E ⟶ Xc := facW.p
  have hi_weak : WeakEquivalence i :=
    weakEquivalence_of_postcomp_of_fac facW.fac
  let c : Xd ⟶ B := TopCat.ofHom ⟨fun x => ⟨x.val.1⟩, continuous_of_discreteTopology⟩
  have sq1 : CommSq (c ≫ j) i q (terminal.from E) := ⟨terminal.hom_ext _ _⟩
  have : HasLiftingProperty i q := ModelCategory.cm4a i q
  let h : E ⟶ R := sq1.lift
  have : Cofibration (initial.to Xc) := hCof Xc
  have sq2 : CommSq (initial.to E) (initial.to Xc) p (𝟙 Xc) := ⟨initial.hom_ext _ _⟩
  have : HasLiftingProperty (initial.to Xc) p := ModelCategory.cm4b (initial.to Xc) p
  let s : Xc ⟶ E := sq2.lift
  let g : Xc ⟶ R := s ≫ h
  have hp_weak : OMA.S_mo_233007.weakHE p.hom := (hW p).1 inferInstance
  have hj_weak : OMA.S_mo_233007.weakHE j.hom := (hW j).1 inferInstance
  have hjoined : ∀ x : Bool × Y, Joined (j.hom ⟨x.1⟩) (g.hom ⟨x⟩) := by
    intro x
    have hpi : p.hom (i.hom ⟨x⟩) = (⟨x⟩ : Xc) := by
      change (i ≫ p).hom ⟨x⟩ = w.hom ⟨x⟩
      rw [facW.fac]
    have hps : p.hom (s.hom ⟨x⟩) = (⟨x⟩ : Xc) := by
      change (s ≫ p).hom ⟨x⟩ = TopCat.Hom.hom (𝟙 Xc) ⟨x⟩
      rw [sq2.fac_right]
    have hEq : Joined (p.hom (i.hom ⟨x⟩)) (p.hom (s.hom ⟨x⟩)) := by
      rw [hpi, hps]
    have hE : Joined (i.hom ⟨x⟩) (s.hom ⟨x⟩) := hp_weak.2.1 _ _ hEq
    have hR : Joined (h.hom (i.hom ⟨x⟩)) (h.hom (s.hom ⟨x⟩)) := by
      obtain ⟨γ⟩ := hE
      exact ⟨γ.map h.hom.continuous⟩
    have hhi : h.hom (i.hom ⟨x⟩) = j.hom ⟨x.1⟩ := by
      change (i ≫ h).hom ⟨x⟩ = (c ≫ j).hom ⟨x⟩
      rw [sq1.fac_left]
    have hhs : h.hom (s.hom ⟨x⟩) = g.hom ⟨x⟩ := rfl
    rwa [hhi, hhs] at hR
  have hR_le : Cardinal.mk R ≤ Cardinal.mk β :=
    Cardinal.mk_le_of_injective Sum.inl_injective
  obtain ⟨p0, hp0⟩ := OMA_mo_233007.exists_large_fiber hR_le (fun y : Y => g.hom ⟨(false, y)⟩)
  obtain ⟨p1, hp1⟩ := OMA_mo_233007.exists_large_fiber hR_le (fun y : Y => g.hom ⟨(true, y)⟩)
  have hp0_ne : Nonempty {y : Y // g.hom ⟨(false, y)⟩ = p0} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : Cardinal.mk {y : Y // g.hom ⟨(false, y)⟩ = p0} = 0 := Cardinal.mk_eq_zero _
    rw [h0] at hp0
    exact not_lt_of_ge zero_le hp0
  have hp1_ne : Nonempty {y : Y // g.hom ⟨(true, y)⟩ = p1} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : Cardinal.mk {y : Y // g.hom ⟨(true, y)⟩ = p1} = 0 := Cardinal.mk_eq_zero _
    rw [h0] at hp1
    exact not_lt_of_ge zero_le hp1
  obtain ⟨⟨y0, hy0⟩⟩ := hp0_ne
  obtain ⟨⟨y1, hy1⟩⟩ := hp1_ne
  have hnj : ¬ Joined p0 p1 := by
    intro h01
    have hj0 : Joined (j.hom ⟨false⟩) p0 := hy0 ▸ hjoined (false, y0)
    have hj1 : Joined (j.hom ⟨true⟩) p1 := hy1 ▸ hjoined (true, y1)
    have hj01 : Joined (j.hom ⟨false⟩) (j.hom ⟨true⟩) :=
      (hj0.trans h01).trans hj1.symm
    have hbool : Joined (⟨false⟩ : OMA_mo_233007.Disc Bool) ⟨true⟩ :=
      hj_weak.2.1 _ _ hj01
    rw [OMA_mo_233007.joined_disc_iff] at hbool
    cases hbool
  obtain ⟨U, hU_open, hp0U, hp1U⟩ := OMA_mo_233007.exists_open_sep_of_not_joined hnj
  let V : Set Xc := g.hom ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage g.hom.continuous
  have hV_ne : V ≠ ∅ := by
    intro hV0
    have hmem : (⟨(false, y0)⟩ : Xc) ∈ V := by
      show g.hom ⟨(false, y0)⟩ ∈ U
      rwa [hy0]
    rw [hV0] at hmem
    exact hmem
  have hVc_le : Cardinal.mk (Vᶜ : Set Xc) ≤ Cardinal.mk β :=
    hV_open.resolve_left hV_ne
  have hinj : Function.Injective
      (fun z : {y : Y // g.hom ⟨(true, y)⟩ = p1} =>
        (⟨⟨(true, z.1)⟩, by
          show g.hom ⟨(true, z.1)⟩ ∉ U
          rwa [z.2]⟩ : (Vᶜ : Set Xc))) := by
    intro a b hab
    apply Subtype.ext
    have hval := congrArg (fun t : (Vᶜ : Set Xc) => t.1.val.2) hab
    exact hval
  have hcard_le : Cardinal.mk {y : Y // g.hom ⟨(true, y)⟩ = p1} ≤ Cardinal.mk (Vᶜ : Set Xc) :=
    Cardinal.mk_le_of_injective hinj
  exact not_lt_of_ge (hcard_le.trans hVc_le) hp1
