import OMAStatements.S_mo_413215
import Mathlib

namespace LabE
open OMA.S_mo_413215

theorem isOpen_au : IsOpen ({M.a, M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

theorem isOpen_vb : IsOpen ({M.v, M.b} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert _ _))))

theorem isOpen_uxv : IsOpen ({M.u, M.x, M.v} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

theorem pre_center :
    collapse ⁻¹' ({Lambda.center} : Set Lambda) = ({M.u, M.x, M.v} : Set M) := by
  ext p
  cases p <;> simp only [Set.mem_preimage, collapse, Set.mem_insert_iff,
    Set.mem_singleton_iff, reduceCtorEq, or_self, or_false, or_true]

theorem pre_a :
    collapse ⁻¹' ({Lambda.a, Lambda.center} : Set Lambda)
      = ({M.a, M.u} : Set M) ∪ {M.u, M.x, M.v} := by
  ext p
  cases p <;> simp only [Set.mem_preimage, collapse, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, reduceCtorEq, or_self, or_false, or_true]

theorem pre_b :
    collapse ⁻¹' ({Lambda.b, Lambda.center} : Set Lambda)
      = ({M.v, M.b} : Set M) ∪ {M.u, M.x, M.v} := by
  ext p
  cases p <;> simp only [Set.mem_preimage, collapse, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, reduceCtorEq, or_self, or_false, or_true]

theorem collapse_cont :
    Continuous collapse := by
  refine continuous_generateFrom_iff.mpr ?_
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · rw [pre_center]
    exact isOpen_uxv
  · rw [pre_a]
    exact isOpen_au.union isOpen_uxv
  · rw [pre_b]
    exact isOpen_vb.union isOpen_uxv

theorem end_closed :
    Topology.IsClosedEmbedding endInclusion := by
  have h : IsClosed ({0, 1} : Set ℝ) := (Set.toFinite _).isClosed
  exact h.isClosedEmbedding_subtypeVal

theorem no_lift :
    ¬ LiftProperty endInclusion projection := by
  intro h
  have hdisc : DiscreteTopology TwoPoint := ⟨rfl⟩
  have h0 : (0 : ℝ) ∈ ({0, 1} : Set ℝ) := Set.mem_insert _ _
  have h1 : (1 : ℝ) ∈ ({0, 1} : Set ℝ) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have htop : Continuous (fun p : ↥({0, 1} : Set ℝ) =>
      if p.val = 0 then TwoPoint.zero else TwoPoint.one) := continuous_of_discreteTopology
  have hbot : Continuous (fun _ : ℝ => ()) := continuous_const
  obtain ⟨l, hl, hlt, -⟩ := h _ (fun _ => ()) htop hbot rfl
  have e0 : l 0 = TwoPoint.zero := by
    have h2 := congrFun hlt ⟨0, h0⟩
    simpa only [endInclusion, Function.comp_apply, ↓reduceIte] using h2
  have e1 : l 1 = TwoPoint.one := by
    have h2 := congrFun hlt ⟨1, h1⟩
    simpa only [endInclusion, Function.comp_apply, one_ne_zero, ↓reduceIte] using h2
  have hc : l 0 = l 1 :=
    IsPreconnected.constant isPreconnected_univ hl.continuousOn (Set.mem_univ 0) (Set.mem_univ 1)
  rw [e0, e1] at hc
  cases hc

end LabE

namespace LabL
open OMA.S_mo_413215

theorem isOpen_center : IsOpen ({Lambda.center} : Set Lambda) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Set.mem_insert _ _

theorem isOpen_a_center : IsOpen ({Lambda.a, Lambda.center} : Set Lambda) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem isOpen_b_center : IsOpen ({Lambda.b, Lambda.center} : Set Lambda) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem isClosed_a : IsClosed ({Lambda.a} : Set Lambda) := by
  have h : ({Lambda.a} : Set Lambda)ᶜ = {Lambda.b, Lambda.center} := by
    ext l
    cases l <;> simp
  rw [← isOpen_compl_iff, h]
  exact isOpen_b_center

theorem isClosed_b : IsClosed ({Lambda.b} : Set Lambda) := by
  have h : ({Lambda.b} : Set Lambda)ᶜ = {Lambda.a, Lambda.center} := by
    ext l
    cases l <;> simp
  rw [← isOpen_compl_iff, h]
  exact isOpen_a_center

theorem isOpen_au : IsOpen ({M.a, M.u} : Set M) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem isOpen_vb : IsOpen ({M.v, M.b} : Set M) := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

theorem collapse_eq_a {m : M} (h : collapse m = Lambda.a) : m = M.a := by
  cases m <;> first | rfl | cases h

theorem collapse_eq_b {m : M} (h : collapse m = Lambda.b) : m = M.b := by
  cases m <;> first | rfl | cases h

theorem not_au_vb (m : M) (h1 : m ∈ ({M.a, M.u} : Set M)) (h2 : m ∈ ({M.v, M.b} : Set M)) :
    False := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> cases h

theorem exists_sep {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [CompletelyNormalSpace B] (i : A → B) (hi : Topology.IsClosedEmbedding i)
    (P Q : Set A) (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q)
    (Fa Fb : Set B) (hFa : IsClosed Fa) (hFb : IsClosed Fb) (hF : Disjoint Fa Fb)
    (hFaP : ∀ p, i p ∈ Fa → p ∈ P) (hFbQ : ∀ p, i p ∈ Fb → p ∈ Q) :
    ∃ Wa Wb : Set B, IsOpen Wa ∧ IsOpen Wb ∧ Disjoint Wa Wb ∧ Fa ⊆ Wa ∧ Fb ⊆ Wb ∧
      (∀ p, i p ∈ Wa ↔ p ∈ P) ∧ (∀ p, i p ∈ Wb ↔ p ∈ Q) := by
  have hinj : Function.Injective i := hi.injective
  have hcm : IsClosedMap i := hi.isClosedMap
  have hPc : IsClosed (i '' Pᶜ) := hcm _ hP.isClosed_compl
  have hQc : IsClosed (i '' Qᶜ) := hcm _ hQ.isClosed_compl
  have hPQ' : ∀ p, p ∈ P → p ∈ Q → False := fun p hp hq => Set.disjoint_left.mp hPQ hp hq
  have hF' : ∀ y, y ∈ Fa → y ∈ Fb → False := fun y ha hb => Set.disjoint_left.mp hF ha hb
  have hcla : closure (Fa ∪ i '' P) ⊆ Fa ∪ i '' Qᶜ := by
    refine closure_minimal ?_ (hFa.union hQc)
    rintro y (hy | ⟨p, hp, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨p, fun hq => hPQ' p hp hq, rfl⟩
  have hclb : closure (Fb ∪ i '' Q) ⊆ Fb ∪ i '' Pᶜ := by
    refine closure_minimal ?_ (hFb.union hPc)
    rintro y (hy | ⟨q, hq, rfl⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨q, fun hp => hPQ' q hp hq, rfl⟩
  have hd1 : Disjoint (closure (Fa ∪ i '' P)) (Fb ∪ i '' Q) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    rcases hcla hy1 with hya | ⟨p, hp, rfl⟩
    · rcases hy2 with hyb | ⟨q, hq, rfl⟩
      · exact hF' y hya hyb
      · exact hPQ' q (hFaP q hya) hq
    · rcases hy2 with hyb | ⟨q, hq, hqp⟩
      · exact hp (hFbQ p hyb)
      · have hqp' : q = p := hinj hqp
        subst hqp'
        exact hp hq
  have hd2 : Disjoint (Fa ∪ i '' P) (closure (Fb ∪ i '' Q)) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    rcases hclb hy2 with hyb | ⟨q, hq, rfl⟩
    · rcases hy1 with hya | ⟨p, hp, rfl⟩
      · exact hF' y hya hyb
      · exact hPQ' p hp (hFbQ p hyb)
    · rcases hy1 with hya | ⟨p, hp, hpq⟩
      · exact hq (hFaP q hya)
      · have hpq' : p = q := hinj hpq
        subst hpq'
        exact hq hp
  obtain ⟨Ga, Gb, hGa, hGb, hSa, hSb, hG⟩ :=
    separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal hd1 hd2)
  have hG' : ∀ y, y ∈ Ga → y ∈ Gb → False := fun y ha hb => Set.disjoint_left.mp hG ha hb
  refine ⟨Ga ∩ (i '' Pᶜ)ᶜ, Gb ∩ (i '' Qᶜ)ᶜ, hGa.inter hPc.isOpen_compl,
    hGb.inter hQc.isOpen_compl, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun y hy1 hy2 => hG' y hy1.1 hy2.1)
  · intro y hy
    refine ⟨hSa (Or.inl hy), ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact hp (hFaP p hy)
  · intro y hy
    refine ⟨hSb (Or.inl hy), ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact hq (hFbQ q hy)
  · intro p
    constructor
    · intro h
      by_contra hp
      exact h.2 ⟨p, hp, rfl⟩
    · intro hp
      refine ⟨hSa (Or.inr ⟨p, hp, rfl⟩), ?_⟩
      rintro ⟨p', hp', h⟩
      have h' : p' = p := hinj h
      subst h'
      exact hp' hp
  · intro q
    constructor
    · intro h
      by_contra hq
      exact h.2 ⟨q, hq, rfl⟩
    · intro hq
      refine ⟨hSb (Or.inr ⟨q, hq, rfl⟩), ?_⟩
      rintro ⟨q', hq', h⟩
      have h' : q' = q := hinj h
      subst h'
      exact hq' hq

theorem exists_lift_fun {B : Type} (bottom : B → Lambda) (Wa Wb : Set B) :
    ∃ L : B → M,
      (∀ y, bottom y = Lambda.a → L y = M.a) ∧
      (∀ y, bottom y = Lambda.b → L y = M.b) ∧
      (∀ y, bottom y = Lambda.center → y ∈ Wa → L y = M.u) ∧
      (∀ y, bottom y = Lambda.center → y ∉ Wa → y ∈ Wb → L y = M.v) ∧
      (∀ y, bottom y = Lambda.center → y ∉ Wa → y ∉ Wb → L y = M.x) := by
  classical
  refine ⟨fun y => if bottom y = Lambda.a then M.a else if bottom y = Lambda.b then M.b
    else if y ∈ Wa then M.u else if y ∈ Wb then M.v else M.x, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h
    simp [h]
  · intro y h
    simp [h]
  · intro y h hWa
    simp [h, hWa]
  · intro y h hWa hWb
    simp [h, hWa, hWb]
  · intro y h hWa hWb
    simp [h, hWa, hWb]

theorem lift_of_closed :
    ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
      [T2Space A] [T2Space B] [CompletelyNormalSpace B]
      (i : A → B), Continuous i →
      Topology.IsClosedEmbedding i → LiftProperty i collapse := by
  intro A B _ _ _ _ _ i _ hi top bottom htop hbottom hsq
  have hpt : ∀ p, collapse (top p) = bottom (i p) := fun p => congrFun hsq p
  have hP : IsOpen (top ⁻¹' {M.a, M.u}) := isOpen_au.preimage htop
  have hQ : IsOpen (top ⁻¹' {M.v, M.b}) := isOpen_vb.preimage htop
  have hPQ : Disjoint (top ⁻¹' {M.a, M.u}) (top ⁻¹' {M.v, M.b}) := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    exact not_au_vb (top p) hp hq
  have hFa : IsClosed (bottom ⁻¹' {Lambda.a}) := isClosed_a.preimage hbottom
  have hFb : IsClosed (bottom ⁻¹' {Lambda.b}) := isClosed_b.preimage hbottom
  have hF : Disjoint (bottom ⁻¹' {Lambda.a}) (bottom ⁻¹' {Lambda.b}) := by
    refine Set.disjoint_left.mpr ?_
    intro y ha hb
    have ha' : bottom y = Lambda.a := ha
    have hb' : bottom y = Lambda.b := hb
    rw [ha'] at hb'
    cases hb'
  have hFaP : ∀ p, i p ∈ bottom ⁻¹' {Lambda.a} → p ∈ top ⁻¹' {M.a, M.u} := by
    intro p h
    have h' : bottom (i p) = Lambda.a := h
    have h3 : top p = M.a := collapse_eq_a ((hpt p).trans h')
    simp [h3]
  have hFbQ : ∀ p, i p ∈ bottom ⁻¹' {Lambda.b} → p ∈ top ⁻¹' {M.v, M.b} := by
    intro p h
    have h' : bottom (i p) = Lambda.b := h
    have h3 : top p = M.b := collapse_eq_b ((hpt p).trans h')
    simp [h3]
  obtain ⟨Wa, Wb, hWa, hWb, hW, hFaW, hFbW, hiWa, hiWb⟩ :=
    exists_sep i hi (top ⁻¹' {M.a, M.u}) (top ⁻¹' {M.v, M.b}) hP hQ hPQ
      (bottom ⁻¹' {Lambda.a}) (bottom ⁻¹' {Lambda.b}) hFa hFb hF hFaP hFbQ
  obtain ⟨L, hLa, hLb, hLu, hLv, hLx⟩ := exists_lift_fun bottom Wa Wb
  have hW' : ∀ y, y ∈ Wa → y ∈ Wb → False := fun y h1 h2 => Set.disjoint_left.mp hW h1 h2
  have hcase : ∀ y,
      (bottom y = Lambda.a ∧ L y = M.a ∧ y ∈ Wa ∧ y ∉ Wb) ∨
      (bottom y = Lambda.b ∧ L y = M.b ∧ y ∉ Wa ∧ y ∈ Wb) ∨
      (bottom y = Lambda.center ∧ L y = M.u ∧ y ∈ Wa ∧ y ∉ Wb) ∨
      (bottom y = Lambda.center ∧ L y = M.v ∧ y ∉ Wa ∧ y ∈ Wb) ∨
      (bottom y = Lambda.center ∧ L y = M.x ∧ y ∉ Wa ∧ y ∉ Wb) := by
    intro y
    cases hb : bottom y with
    | a =>
      have h1 : y ∈ Wa := hFaW (show y ∈ bottom ⁻¹' {Lambda.a} from hb)
      exact Or.inl ⟨rfl, hLa y hb, h1, fun h2 => hW' y h1 h2⟩
    | b =>
      have h2 : y ∈ Wb := hFbW (show y ∈ bottom ⁻¹' {Lambda.b} from hb)
      exact Or.inr (Or.inl ⟨rfl, hLb y hb, fun h1 => hW' y h1 h2, h2⟩)
    | center =>
      by_cases h1 : y ∈ Wa
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hLu y hb h1, h1, fun h2 => hW' y h1 h2⟩))
      · by_cases h2 : y ∈ Wb
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hLv y hb h1 h2, h1, h2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hLx y hb h1 h2, h1, h2⟩)))
  have hOc : IsOpen (bottom ⁻¹' {Lambda.center}) := isOpen_center.preimage hbottom
  refine ⟨L, ?_, ?_, ?_⟩
  · refine continuous_generateFrom_iff.mpr ?_
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · have hset : L ⁻¹' {M.u} = Wa ∩ bottom ⁻¹' {Lambda.center} := by
        ext y
        rcases hcase y with ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ |
          ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ <;> simp [hb, hL, h1]
      rw [hset]
      exact hWa.inter hOc
    · have hset : L ⁻¹' {M.v} = Wb ∩ bottom ⁻¹' {Lambda.center} := by
        ext y
        rcases hcase y with ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ |
          ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ <;> simp [hb, hL, h2]
      rw [hset]
      exact hWb.inter hOc
    · have hset : L ⁻¹' {M.a, M.u} = Wa := by
        ext y
        rcases hcase y with ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ |
          ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ <;> simp [hL, h1]
      rw [hset]
      exact hWa
    · have hset : L ⁻¹' {M.v, M.b} = Wb := by
        ext y
        rcases hcase y with ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ |
          ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ <;> simp [hL, h2]
      rw [hset]
      exact hWb
    · have hset : L ⁻¹' {M.u, M.x, M.v} = bottom ⁻¹' {Lambda.center} := by
        ext y
        rcases hcase y with ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ |
          ⟨hb, hL, h1, h2⟩ | ⟨hb, hL, h1, h2⟩ <;> simp [hb, hL]
      rw [hset]
      exact hOc
  · funext p
    show L (i p) = top p
    cases htp : top p with
    | a =>
      have hbot : bottom (i p) = collapse M.a := (hpt p).symm.trans (congrArg collapse htp)
      exact hLa (i p) hbot
    | b =>
      have hbot : bottom (i p) = collapse M.b := (hpt p).symm.trans (congrArg collapse htp)
      exact hLb (i p) hbot
    | u =>
      have hbot : bottom (i p) = collapse M.u := (hpt p).symm.trans (congrArg collapse htp)
      have hpP : p ∈ top ⁻¹' {M.a, M.u} := by simp [htp]
      exact hLu (i p) hbot ((hiWa p).mpr hpP)
    | v =>
      have hbot : bottom (i p) = collapse M.v := (hpt p).symm.trans (congrArg collapse htp)
      have hpP : p ∉ top ⁻¹' {M.a, M.u} := by simp [htp]
      have hpQ : p ∈ top ⁻¹' {M.v, M.b} := by simp [htp]
      exact hLv (i p) hbot (fun h => hpP ((hiWa p).mp h)) ((hiWb p).mpr hpQ)
    | x =>
      have hbot : bottom (i p) = collapse M.x := (hpt p).symm.trans (congrArg collapse htp)
      have hpP : p ∉ top ⁻¹' {M.a, M.u} := by simp [htp]
      have hpQ : p ∉ top ⁻¹' {M.v, M.b} := by simp [htp]
      exact hLx (i p) hbot (fun h => hpP ((hiWa p).mp h)) (fun h => hpQ ((hiWb p).mp h))
  · funext y
    show collapse (L y) = bottom y
    rcases hcase y with ⟨hb, hL, -, -⟩ | ⟨hb, hL, -, -⟩ | ⟨hb, hL, -, -⟩ |
      ⟨hb, hL, -, -⟩ | ⟨hb, hL, -, -⟩ <;> rw [hb, hL] <;> rfl

end LabL

namespace LabR
open OMA.S_mo_413215

theorem isOpen_u : IsOpen ({M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_insert _ _)

theorem isOpen_au : IsOpen ({M.a, M.u} : Set M) :=
  TopologicalSpace.isOpen_generateFrom_of_mem
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

theorem collapse_eq_a {m : M} (h : collapse m = Lambda.a) : m = M.a := by
  cases m <;> first | rfl | cases h

/-- From two disjoint open sets build a continuous map to M:
value u on the first set, v on the second, x elsewhere. -/
theorem exists_top {A : Type} [TopologicalSpace A] (U V : Set A)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) :
    ∃ top : A → M, Continuous top ∧ (∀ p ∈ U, top p = M.u) ∧ (∀ p ∈ V, top p = M.v) ∧
      (∀ p, p ∉ U → p ∉ V → top p = M.x) ∧ (∀ p, collapse (top p) = Lambda.center) := by
  classical
  have hd : ∀ p, p ∈ U → p ∉ V := fun p h1 => Set.disjoint_left.1 hUV h1
  refine ⟨fun p => if p ∈ U then M.u else if p ∈ V then M.v else M.x, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_generateFrom_iff.2 ?_
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · refine (congrArg IsOpen ?_).mpr hU
      ext p
      by_cases h1 : p ∈ U
      · simp only [Set.mem_preimage, h1, ↓reduceIte, Set.mem_singleton_iff]
      · by_cases h2 : p ∈ V
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_singleton_iff, reduceCtorEq]
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_singleton_iff, reduceCtorEq]
    · refine (congrArg IsOpen ?_).mpr hV
      ext p
      by_cases h1 : p ∈ U
      · have h2 : p ∉ V := hd p h1
        simp only [Set.mem_preimage, h1, ↓reduceIte, Set.mem_singleton_iff, reduceCtorEq, h2]
      · by_cases h2 : p ∈ V
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_singleton_iff]
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_singleton_iff, reduceCtorEq]
    · refine (congrArg IsOpen ?_).mpr hU
      ext p
      by_cases h1 : p ∈ U
      · simp only [Set.mem_preimage, h1, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
          Set.mem_singleton_iff, or_true]
      · by_cases h2 : p ∈ V
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_self]
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_self]
    · refine (congrArg IsOpen ?_).mpr hV
      ext p
      by_cases h1 : p ∈ U
      · have h2 : p ∉ V := hd p h1
        simp only [Set.mem_preimage, h1, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_self, h2]
      · by_cases h2 : p ∈ V
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, or_false]
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_self]
    · refine (congrArg IsOpen ?_).mpr isOpen_univ
      ext p
      by_cases h1 : p ∈ U
      · simp only [Set.mem_preimage, h1, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
          Set.mem_singleton_iff, or_self, or_false, Set.mem_univ]
      · by_cases h2 : p ∈ V
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_true, Set.mem_univ]
        · simp only [Set.mem_preimage, h1, ↓reduceIte, h2, Set.mem_insert_iff, reduceCtorEq,
            Set.mem_singleton_iff, or_false, or_true, Set.mem_univ]
  · intro p h1
    simp only [h1, ↓reduceIte]
  · intro p h2
    have h1 : p ∉ U := fun h => hd p h h2
    simp only [h1, ↓reduceIte, h2]
  · intro p h1 h2
    simp only [h1, ↓reduceIte, h2]
  · intro p
    by_cases h1 : p ∈ U
    · simp only [collapse, h1, ↓reduceIte]
    · by_cases h2 : p ∈ V
      · simp only [collapse, h1, ↓reduceIte, h2]
      · simp only [collapse, h1, ↓reduceIte, h2]

/-- In a T1 space build a continuous map to Lambda: value a at one point, center elsewhere. -/
theorem exists_bottom {B : Type} [TopologicalSpace B] [T1Space B] (y : B) :
    ∃ bot : B → Lambda, Continuous bot ∧ bot y = Lambda.a ∧
      ∀ z, z ≠ y → bot z = Lambda.center := by
  classical
  refine ⟨fun z => if z = y then Lambda.a else Lambda.center, ?_, ?_, ?_⟩
  · refine continuous_generateFrom_iff.2 ?_
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · refine (congrArg IsOpen ?_).mpr (isOpen_compl_singleton (x := y))
      ext z
      by_cases hz : z = y
      · simp only [hz, Set.mem_preimage, ↓reduceIte, Set.mem_singleton_iff, reduceCtorEq,
          Set.mem_compl_iff, not_true_eq_false]
      · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_singleton_iff, Set.mem_compl_iff,
          not_false_eq_true]
    · refine (congrArg IsOpen ?_).mpr isOpen_univ
      ext z
      by_cases hz : z = y
      · simp only [hz, Set.mem_preimage, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff,
          reduceCtorEq, or_false, Set.mem_univ]
      · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
          Set.mem_singleton_iff, or_true, Set.mem_univ]
    · refine (congrArg IsOpen ?_).mpr (isOpen_compl_singleton (x := y))
      ext z
      by_cases hz : z = y
      · simp only [hz, Set.mem_preimage, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
          Set.mem_singleton_iff, or_self, Set.mem_compl_iff, not_true_eq_false]
      · simp only [Set.mem_preimage, hz, ↓reduceIte, Set.mem_insert_iff, reduceCtorEq,
          Set.mem_singleton_iff, or_true, Set.mem_compl_iff, not_false_eq_true]
  · simp only [↓reduceIte]
  · intro z hz
    simp only [hz, ↓reduceIte]

theorem inj_of_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    (i : A → B) (h : LiftProperty i collapse) : Function.Injective i := by
  intro p q hpq
  by_contra hne
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
  obtain ⟨top, htop, htU, htV, -, htc⟩ := exists_top U V hU hV hUV
  obtain ⟨l, -, hl, -⟩ := h top (fun _ => Lambda.center) htop continuous_const
    (by funext r; exact htc r)
  have e1 : l (i p) = M.u := by
    rw [← htU p hpU]
    exact congrFun hl p
  have e2 : l (i q) = M.v := by
    rw [← htV q hqV]
    exact congrFun hl q
  rw [hpq, e2] at e1
  cases e1

theorem closedMap_of_lift {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T1Space B]
    (i : A → B) (h : LiftProperty i collapse) : IsClosedMap i := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨top, htop, htU, -, htx, htc⟩ :=
    exists_top Cᶜ ∅ hC.isOpen_compl isOpen_empty (Set.disjoint_empty _)
  have hx : ∀ c ∈ C, top c = M.x := fun c hc =>
    htx c (fun h1 => h1 hc) (Set.notMem_empty c)
  by_cases hr : y ∈ Set.range i
  · obtain ⟨p, rfl⟩ := hr
    have hpC : p ∈ Cᶜ := fun hp => hy ⟨p, hp, rfl⟩
    obtain ⟨l, hlc, hl, -⟩ := h top (fun _ => Lambda.center) htop continuous_const
      (by funext r; exact htc r)
    refine ⟨l ⁻¹' {M.u}, ?_, isOpen_u.preimage hlc, ?_⟩
    · rintro z hz ⟨c, hc, rfl⟩
      have e : l (i c) = M.x := by
        rw [← hx c hc]
        exact congrFun hl c
      rw [Set.mem_preimage, e] at hz
      have hz1 : M.x = M.u := hz
      cases hz1
    · have e : l (i p) = M.u := by
        rw [← htU p hpC]
        exact congrFun hl p
      rw [Set.mem_preimage, e]
      exact Set.mem_singleton _
  · obtain ⟨bot, hbot, hby, hbn⟩ := exists_bottom y
    have hsq : collapse ∘ top = bot ∘ i := by
      funext r
      have e1 : bot (i r) = Lambda.center := hbn (i r) (fun e => hr ⟨r, e⟩)
      have e2 : collapse (top r) = Lambda.center := htc r
      exact e2.trans e1.symm
    obtain ⟨l, hlc, hl, hl2⟩ := h top bot htop hbot hsq
    have ey : l y = M.a := by
      apply collapse_eq_a
      rw [← hby]
      exact congrFun hl2 y
    refine ⟨l ⁻¹' {M.a, M.u}, ?_, isOpen_au.preimage hlc, ?_⟩
    · rintro z hz ⟨c, hc, rfl⟩
      have e : l (i c) = M.x := by
        rw [← hx c hc]
        exact congrFun hl c
      rw [Set.mem_preimage, e] at hz
      have hz1 : M.x = M.a ∨ M.x = M.u := hz
      rcases hz1 with h1 | h1 <;> cases h1
    · rw [Set.mem_preimage, ey]
      exact Set.mem_insert _ _

theorem closed_of_lift :
    ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B]
      [T2Space A] [T2Space B] [CompletelyNormalSpace B]
      (i : A → B), Continuous i →
      LiftProperty i collapse → Topology.IsClosedEmbedding i := by
  intro A B _ _ _ _ _ i hi h
  exact Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hi
    (inj_of_lift i h) (closedMap_of_lift i h)
end LabR

namespace LabA
open OMA.S_mo_413215
theorem result : type_of% @OMA.S_mo_413215.main := by
  refine ⟨LabE.collapse_cont, ?_, ?_, LabE.no_lift⟩
  · intro A B _ _ _ _ _ i hi
    exact ⟨LabR.closed_of_lift A B i hi, LabL.lift_of_closed A B i hi⟩
  · exact LabL.lift_of_closed _ _ endInclusion LabE.end_closed.continuous LabE.end_closed
end LabA

theorem OMA.solution : type_of% @OMA.S_mo_413215.main := LabA.result
