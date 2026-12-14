import OMAStatements.S_mo_463506

namespace OMA.P_mo_463506

open OMA.S_mo_463506

/-! ### Part 2: Universal Survival & Impossibility Laws -/

private lemma deExt_not_usualPowerset (S : MemStruct) (hInh : Nonempty S.U)
    (hDe : DeExtensionality S) : ¬ UsualPowerset S := by
  intro hPow
  rcases hInh with ⟨A⟩
  rcases hPow A with ⟨P, hP⟩
  exact hDe A ⟨P, fun A' hA' => hP A' (fun z hz => (hA' z).mp hz)⟩

private lemma deExt_not_fullExtReplacement (S : MemStruct) (hInh : Nonempty S.U)
    (hPair : Pairing S) (hDe : DeExtensionality S) : ¬ FullExtReplacement S := by
  intro hFER
  rcases hInh with ⟨a⟩
  rcases hPair a a with ⟨sing, hSing⟩
  have hFunc : ∀ x y₁ y₂ : S.U, Coext S y₁ x → Coext S y₂ x → Coext S y₁ y₂ :=
    fun _ _ _ h1 h2 z => (h1 z).trans (h2 z).symm
  rcases hFER sing (fun x y => Coext S y x) hFunc with ⟨B, hB⟩
  exact hDe a ⟨B, fun a' ha' => hB a ((hSing a).mpr (Or.inl rfl)) a' ha'⟩

private lemma collection_union_implies_boundedness (S : MemStruct)
    (hCol : Collection S) (hUni : UnionAx S) : Boundedness S := by
  intro A R hBound
  rcases hCol A (fun x b => ∀ y : S.U, R x y → S.mem y b) hBound with ⟨C, hC⟩
  rcases hUni C with ⟨B, hB⟩
  refine ⟨B, fun x hx y hR => ?_⟩
  rcases hC x hx with ⟨b, hbC, hby⟩
  exact (hB y).mpr ⟨b, hbC, hby y hR⟩

private lemma collection_implies_extReplacement (S : MemStruct)
    (hCol : Collection S) : ExtReplacement S :=
  fun A R _ hTot => hCol A R hTot

/-! ### Part 1: Tagged Model Construction `taggedStruct M` -/

private def taggedStruct (M : ZFBaseModel) : MemStruct where
  U := M.U × M.U
  mem x y := M.mem (M.pair x.1 x.2) y.1

private lemma tagged_coext_same_fst (M : ZFBaseModel) (x t₁ t₂ : M.U) :
    Coext (taggedStruct M) (x, t₁) (x, t₂) :=
  fun _ => Iff.rfl

private lemma tagged_deExtensionality (M : ZFBaseModel) :
    DeExtensionality (taggedStruct M) := by
  intro A hEx
  rcases hEx with ⟨B, hB⟩
  have hAll : ∀ t : M.U, M.mem (M.pair A.1 t) B.1 :=
    fun t => hB (A.1, t) (tagged_coext_same_fst M A.1 t A.2)
  have hFunc : ∀ z t₁ t₂ : M.U, z = M.pair A.1 t₁ → z = M.pair A.1 t₂ → t₁ = t₂ :=
    fun _ _ _ h1 h2 => (M.pair_inj (h1.symm.trans h2)).2
  rcases M.replacement B.1 (fun z t => z = M.pair A.1 t) hFunc with ⟨U, hU⟩
  have hUniv : ∀ t : M.U, M.mem t U :=
    fun t => (hU t).mpr ⟨M.pair A.1 t, hAll t, rfl⟩
  rcases M.separation U (fun t => ¬ M.mem t t) with ⟨r, hr⟩
  have hrr : M.mem r r ↔ ¬ M.mem r r :=
    ⟨fun h => ((hr r).mp h).2, fun h => (hr r).mpr ⟨hUniv r, h⟩⟩
  have hnr : ¬ M.mem r r := fun h => hrr.mp h h
  exact hnr (hrr.mpr hnr)

private lemma tagged_not_extensionality (M : ZFBaseModel) :
    ¬ Extensionality (taggedStruct M) := by
  intro hExt
  rcases M.hasEmpty with ⟨e, he⟩
  rcases M.pairing e e with ⟨s, hs⟩
  have hne : e ≠ s := by
    intro heq
    have hmem : M.mem e s := (hs e).mpr (Or.inl rfl)
    rw [← heq] at hmem
    exact he e hmem
  have hPairEq : (e, e) = (e, s) := hExt (e, e) (e, s) (tagged_coext_same_fst M e e s)
  exact hne (congrArg Prod.snd hPairEq)

private lemma tagged_powersetStar (M : ZFBaseModel) :
    PowersetStar (taggedStruct M) := by
  intro A
  rcases M.powerset A.1 with ⟨p, hp⟩
  have hFunc : ∀ u w₁ w₂ : M.U, w₁ = M.pair u A.2 → w₂ = M.pair u A.2 → w₁ = w₂ :=
    fun _ _ _ h1 h2 => h1.trans h2.symm
  rcases M.replacement p (fun u w => w = M.pair u A.2) hFunc with ⟨P, hP⟩
  refine ⟨(P, A.2), fun Y hSub => ?_⟩
  rcases M.separation A.1 (fun z => M.mem z Y.1) with ⟨y', hy'⟩
  have hy'Sub : Sub M.toMemStruct y' A.1 := fun z hz => ((hy' z).mp hz).1
  have hy'InP : M.mem (M.pair y' A.2) P := (hP (M.pair y' A.2)).mpr ⟨y', hp y' hy'Sub, rfl⟩
  refine ⟨(y', A.2), hy'InP, fun z => ?_⟩
  change M.mem (M.pair z.1 z.2) y' ↔ M.mem (M.pair z.1 z.2) Y.1
  constructor
  · intro hz
    exact ((hy' (M.pair z.1 z.2)).mp hz).2
  · intro hz
    exact (hy' (M.pair z.1 z.2)).mpr ⟨hSub z hz, hz⟩

private lemma tagged_hasEmpty (M : ZFBaseModel) : HasEmpty (taggedStruct M) := by
  rcases M.hasEmpty with ⟨e, he⟩
  exact ⟨(e, e), fun z hz => he (M.pair z.1 z.2) hz⟩

private lemma tagged_pairing (M : ZFBaseModel) : Pairing (taggedStruct M) := by
  intro a b
  rcases M.pairing (M.pair a.1 a.2) (M.pair b.1 b.2) with ⟨p, hp⟩
  refine ⟨(p, a.2), fun z => ?_⟩
  change M.mem (M.pair z.1 z.2) p ↔ z = a ∨ z = b
  constructor
  · intro hz
    cases (hp (M.pair z.1 z.2)).mp hz with
    | inl h1 =>
      have ⟨h1a, h1b⟩ := M.pair_inj h1
      exact Or.inl (Prod.ext h1a h1b)
    | inr h2 =>
      have ⟨h2a, h2b⟩ := M.pair_inj h2
      exact Or.inr (Prod.ext h2a h2b)
  · intro hz
    cases hz with
    | inl h1 =>
      subst h1
      exact (hp _).mpr (Or.inl rfl)
    | inr h2 =>
      subst h2
      exact (hp _).mpr (Or.inr rfl)

private lemma tagged_unionAx (M : ZFBaseModel) : UnionAx (taggedStruct M) := by
  intro A
  have hFunc : ∀ z x₁ x₂ : M.U,
      (∃ s : M.U, z = M.pair x₁ s) → (∃ s : M.U, z = M.pair x₂ s) → x₁ = x₂ := by
    intro z x₁ x₂ ⟨s₁, h1⟩ ⟨s₂, h2⟩
    exact (M.pair_inj (h1.symm.trans h2)).1
  rcases M.replacement A.1 (fun z x => ∃ s : M.U, z = M.pair x s) hFunc with ⟨X, hX⟩
  rcases M.unionAx X with ⟨u, hu⟩
  refine ⟨(u, A.2), fun z => ?_⟩
  change M.mem (M.pair z.1 z.2) u ↔ ∃ y : M.U × M.U, M.mem (M.pair y.1 y.2) A.1 ∧ M.mem (M.pair z.1 z.2) y.1
  constructor
  · intro hz
    rcases (hu (M.pair z.1 z.2)).mp hz with ⟨x, hxX, hzx⟩
    rcases (hX x).mp hxX with ⟨w, hwA, s, hws⟩
    rw [hws] at hwA
    exact ⟨(x, s), hwA, hzx⟩
  · intro ⟨y, hyA, hzy⟩
    have hyX : M.mem y.1 X := (hX y.1).mpr ⟨M.pair y.1 y.2, hyA, y.2, rfl⟩
    exact (hu (M.pair z.1 z.2)).mpr ⟨y.1, hyX, hzy⟩

private lemma tagged_separation (M : ZFBaseModel) : Separation (taggedStruct M) := by
  intro A P
  rcases M.separation A.1 (fun z => ∃ x s : M.U, z = M.pair x s ∧ P (x, s)) with ⟨B, hB⟩
  refine ⟨(B, A.2), fun z => ?_⟩
  change M.mem (M.pair z.1 z.2) B ↔ M.mem (M.pair z.1 z.2) A.1 ∧ P z
  constructor
  · intro hz
    rcases (hB (M.pair z.1 z.2)).mp hz with ⟨hzA, x, s, hEq, hP⟩
    have ⟨hx, hs⟩ := M.pair_inj hEq
    have hzx : (x, s) = z := (Prod.ext hx hs).symm
    exact ⟨hzA, hzx ▸ hP⟩
  · intro ⟨hzA, hP⟩
    exact (hB (M.pair z.1 z.2)).mpr ⟨hzA, z.1, z.2, rfl, hP⟩

private lemma tagged_replacement (M : ZFBaseModel) : Replacement (taggedStruct M) := by
  intro A R hFunc
  let R_M : M.U → M.U → Prop :=
    fun z w => ∃ x s y u : M.U, z = M.pair x s ∧ w = M.pair y u ∧ R (x, s) (y, u)
  have hFuncM : ∀ z w₁ w₂ : M.U, R_M z w₁ → R_M z w₂ → w₁ = w₂ := by
    intro z w₁ w₂ ⟨x₁, s₁, y₁, u₁, hz1, hw1, hR1⟩ ⟨x₂, s₂, y₂, u₂, hz2, hw2, hR2⟩
    have ⟨hx, hs⟩ := M.pair_inj (hz1.symm.trans hz2)
    subst hx; subst hs
    have hyu : (y₁, u₁) = (y₂, u₂) := hFunc (x₁, s₁) (y₁, u₁) (y₂, u₂) hR1 hR2
    have hy : y₁ = y₂ := congrArg Prod.fst hyu
    have hu : u₁ = u₂ := congrArg Prod.snd hyu
    subst hy; subst hu
    exact hw1.trans hw2.symm
  rcases M.replacement A.1 R_M hFuncM with ⟨B, hB⟩
  refine ⟨(B, A.2), fun y => ?_⟩
  change M.mem (M.pair y.1 y.2) B ↔ ∃ x : M.U × M.U, M.mem (M.pair x.1 x.2) A.1 ∧ R x y
  constructor
  · intro hy
    rcases (hB (M.pair y.1 y.2)).mp hy with ⟨z, hzA, x, s, y', u', hzEq, hyEq, hR⟩
    rw [hzEq] at hzA
    have ⟨hy1, hy2⟩ := M.pair_inj hyEq
    have hyeq : y = (y', u') := Prod.ext hy1 hy2
    rw [hyeq]
    exact ⟨(x, s), hzA, hR⟩
  · intro ⟨x, hxA, hR⟩
    exact (hB (M.pair y.1 y.2)).mpr ⟨M.pair x.1 x.2, hxA, x.1, x.2, y.1, y.2, rfl, rfl, hR⟩

private lemma tagged_collection (M : ZFBaseModel) : Collection (taggedStruct M) := by
  intro A R hTot
  rcases M.separation A.1 (fun z => ∃ x s : M.U, z = M.pair x s) with ⟨A', hA'⟩
  let R_M : M.U → M.U → Prop :=
    fun z w => ∃ x s y u : M.U, z = M.pair x s ∧ w = M.pair y u ∧ R (x, s) (y, u)
  have hTotM : ∀ z : M.U, M.mem z A' → ∃ w : M.U, R_M z w := by
    intro z hz
    rcases (hA' z).mp hz with ⟨hzA, x, s, hzEq⟩
    rw [hzEq] at hzA
    rcases hTot (x, s) hzA with ⟨y, hR⟩
    exact ⟨M.pair y.1 y.2, x, s, y.1, y.2, hzEq, rfl, hR⟩
  rcases M.collection A' R_M hTotM with ⟨B, hB⟩
  refine ⟨(B, A.2), fun x hxA => ?_⟩
  have hxA' : M.mem (M.pair x.1 x.2) A' := (hA' (M.pair x.1 x.2)).mpr ⟨hxA, x.1, x.2, rfl⟩
  rcases hB (M.pair x.1 x.2) hxA' with ⟨w, hwB, x', s', y, u, hxEq, hwEq, hR⟩
  have ⟨hx1, hx2⟩ := M.pair_inj hxEq
  have hxeq : x = (x', s') := Prod.ext hx1 hx2
  rw [hxeq]
  rw [hwEq] at hwB
  exact ⟨(y, u), hwB, hR⟩

private lemma part1 (M : ZFBaseModel) :
    ∃ S : MemStruct,
      DeExtensionality S ∧
      ¬ Extensionality S ∧
      PowersetStar S ∧
      ¬ UsualPowerset S ∧
      HasEmpty S ∧
      Pairing S ∧
      UnionAx S ∧
      Separation S ∧
      Replacement S ∧
      Collection S ∧
      Boundedness S ∧
      ExtReplacement S := by
  let S := taggedStruct M
  have hDe : DeExtensionality S := tagged_deExtensionality M
  have hEmp : HasEmpty S := tagged_hasEmpty M
  have hInh : Nonempty S.U := let ⟨e, _⟩ := hEmp; ⟨e⟩
  have hCol : Collection S := tagged_collection M
  have hUni : UnionAx S := tagged_unionAx M
  exact ⟨S,
    hDe,
    tagged_not_extensionality M,
    tagged_powersetStar M,
    deExt_not_usualPowerset S hInh hDe,
    hEmp,
    tagged_pairing M,
    hUni,
    tagged_separation M,
    tagged_replacement M,
    hCol,
    collection_union_implies_boundedness S hCol hUni,
    collection_implies_extReplacement S hCol⟩

/-! ### Part 3a: Concrete Positive Witness (Hereditarily Finite Tagged Sets `HF`) -/

private inductive HF : Type
  | mk (elems : List HF) (tag : Nat)

private def HF.elems : HF → List HF
  | .mk es _ => es

private def HF.tag : HF → Nat
  | .mk _ t => t

private def maxTagList : List HF → Nat
  | [] => 0
  | x :: xs => Nat.max (x.tag + 1) (maxTagList xs)

private lemma lt_maxTagList : ∀ (xs : List HF) (x : HF), x ∈ xs → x.tag < maxTagList xs
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head =>
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self y.tag) (Nat.le_max_left _ _)
    | tail _ hmem =>
      exact Nat.lt_of_lt_of_le (lt_maxTagList ys x hmem) (Nat.le_max_right _ _)

private def hfStruct : MemStruct where
  U := HF
  mem x y := x ∈ y.elems

private lemma hf_deExtensionality : DeExtensionality hfStruct := by
  intro A ⟨B, hB⟩
  let m := maxTagList B.elems
  let A' : HF := HF.mk A.elems m
  have hCoext : Coext hfStruct A' A := fun _ => Iff.rfl
  have hMem : A' ∈ B.elems := hB A' hCoext
  exact Nat.lt_irrefl m (lt_maxTagList B.elems A' hMem)

private lemma hf_not_extensionality : ¬ Extensionality hfStruct := by
  intro hExt
  have hEq : HF.mk [] 0 = HF.mk [] 1 := hExt (HF.mk [] 0) (HF.mk [] 1) (fun _ => Iff.rfl)
  exact Nat.zero_ne_one (congrArg HF.tag hEq)

private lemma hf_hasEmpty : HasEmpty hfStruct :=
  ⟨HF.mk [] 0, fun _ h => nomatch h⟩

private lemma hf_pairing : Pairing hfStruct := by
  intro a b
  refine ⟨HF.mk [a, b] 0, fun z => ?_⟩
  change z ∈ [a, b] ↔ z = a ∨ z = b
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h2 =>
      cases h2 with
      | head => exact Or.inr rfl
      | tail _ h3 => exact nomatch h3
  · intro h
    cases h with
    | inl h1 => subst h1; exact List.Mem.head _
    | inr h2 => subst h2; exact List.Mem.tail _ (List.Mem.head _)

private lemma hf_unionAx : UnionAx hfStruct := by
  intro A
  refine ⟨HF.mk (A.elems.flatMap HF.elems) 0, fun z => ?_⟩
  change z ∈ A.elems.flatMap HF.elems ↔ ∃ x : HF, x ∈ A.elems ∧ z ∈ x.elems
  exact List.mem_flatMap

private lemma part3a :
    ∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      DeExtensionality S ∧
      ¬ Extensionality S ∧
      ¬ UsualPowerset S ∧
      ¬ FullExtReplacement S ∧
      HasEmpty S ∧
      Pairing S ∧
      UnionAx S :=
  ⟨hfStruct,
    ⟨HF.mk [] 0, HF.mk [HF.mk [] 0] 0, List.Mem.head _⟩,
    hf_deExtensionality,
    hf_not_extensionality,
    deExt_not_usualPowerset hfStruct ⟨HF.mk [] 0⟩ hf_deExtensionality,
    deExt_not_fullExtReplacement hfStruct ⟨HF.mk [] 0⟩ hf_pairing hf_deExtensionality,
    hf_hasEmpty,
    hf_pairing,
    hf_unionAx⟩

/-! ### Part 3b: Concrete Negative Witness (`Bool`) -/

private def boolStruct : MemStruct where
  U := Bool
  mem x y := x = false ∧ y = true

private lemma bool_extensionality : Extensionality boolStruct := by
  intro x y h
  cases x <;> cases y
  · rfl
  · exact absurd ((h false).mpr ⟨rfl, rfl⟩).2 Bool.false_ne_true
  · exact absurd ((h false).mp ⟨rfl, rfl⟩).2 Bool.false_ne_true
  · rfl

private lemma bool_not_deExtensionality : ¬ DeExtensionality boolStruct := by
  intro hDe
  exact hDe false ⟨true, fun A' hA' => ⟨bool_extensionality A' false hA', rfl⟩⟩

private lemma part3b :
    ∃ S : MemStruct,
      (∃ x y : S.U, S.mem x y) ∧
      Extensionality S ∧
      ¬ DeExtensionality S :=
  ⟨boolStruct, ⟨false, true, rfl, rfl⟩, bool_extensionality, bool_not_deExtensionality⟩

end OMA.P_mo_463506

theorem OMA.solution : type_of% @OMA.S_mo_463506.main :=
  ⟨OMA.P_mo_463506.part1,
   OMA.P_mo_463506.deExt_not_usualPowerset,
   OMA.P_mo_463506.deExt_not_fullExtReplacement,
   fun S hCol hUni =>
     ⟨OMA.P_mo_463506.collection_union_implies_boundedness S hCol hUni,
      OMA.P_mo_463506.collection_implies_extReplacement S hCol⟩,
   OMA.P_mo_463506.part3a,
   OMA.P_mo_463506.part3b⟩
