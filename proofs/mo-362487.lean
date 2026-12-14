-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_362487

namespace MO362487Proof

open OMA.S_mo_362487 (CantorSpace AlmostDisjoint DependsOnBit)

private lemma fin2_ne_one_sub (b : Fin 2) : 1 - b ≠ b := by
  fin_cases b <;> decide

private lemma fin2_eq_or_eq (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma fin2_eq_one_sub_of_ne {a b : Fin 2} (h : a ≠ b) : a = 1 - b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-! ### Meagre sets and the Baire property for Borel sets -/

private def IsMeagre {α : Type*} [TopologicalSpace α] (S : Set α) : Prop :=
  ∃ F : ℕ → Set α, (∀ k, IsClosed (F k) ∧ interior (F k) = ∅) ∧ S ⊆ ⋃ k, F k

private lemma isMeagre_empty {α : Type*} [TopologicalSpace α] : IsMeagre (∅ : Set α) :=
  ⟨fun _ => ∅, fun _ => ⟨isClosed_empty, interior_empty⟩, Set.empty_subset _⟩

private lemma isMeagre_subset {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hST : S ⊆ T) (hT : IsMeagre T) : IsMeagre S := by
  rcases hT with ⟨F, hF, hsub⟩
  exact ⟨F, hF, hST.trans hsub⟩

private lemma isMeagre_iUnion {α : Type*} [TopologicalSpace α] {S : ℕ → Set α}
    (hS : ∀ n, IsMeagre (S n)) : IsMeagre (⋃ n, S n) := by
  choose F hF hsub using hS
  refine ⟨fun k => F (Nat.unpair k).1 (Nat.unpair k).2, fun k => hF _ _, ?_⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
  rcases Set.mem_iUnion.mp (hsub n hxn) with ⟨j, hxj⟩
  exact Set.mem_iUnion.mpr ⟨Nat.pair n j, by simpa [Nat.unpair_pair] using hxj⟩

private lemma isMeagre_union {α : Type*} [TopologicalSpace α] {S T : Set α}
    (hS : IsMeagre S) (hT : IsMeagre T) : IsMeagre (S ∪ T) := by
  have h : IsMeagre (⋃ n : ℕ, if n = 0 then S else T) := by
    refine isMeagre_iUnion (fun n => ?_)
    by_cases hn : n = 0 <;> simp [hn, hS, hT]
  refine isMeagre_subset ?_ h
  intro x hx
  rcases hx with hx | hx
  · exact Set.mem_iUnion.mpr ⟨0, by simp [hx]⟩
  · exact Set.mem_iUnion.mpr ⟨1, by simp [hx]⟩

private lemma isClosed_and_empty_interior_closure_diff_open {α : Type*} [TopologicalSpace α]
    {O : Set α} (hO : IsOpen O) :
    IsClosed (closure O \ O) ∧ interior (closure O \ O) = ∅ := by
  refine ⟨isClosed_closure.inter hO.isClosed_compl, ?_⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hx_mem : x ∈ closure O \ O := interior_subset hx
  rcases mem_closure_iff.mp hx_mem.1 (interior (closure O \ O)) isOpen_interior hx with ⟨y, hyU, hyO⟩
  exact (interior_subset hyU).2 hyO

private lemma isMeagre_closure_diff_open {α : Type*} [TopologicalSpace α]
    {O : Set α} (hO : IsOpen O) : IsMeagre (closure O \ O) :=
  ⟨fun _ => closure O \ O, fun _ => isClosed_and_empty_interior_closure_diff_open hO,
    fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩⟩

private def HasBaireProperty {α : Type*} [TopologicalSpace α] (A : Set α) : Prop :=
  ∃ O : Set α, IsOpen O ∧ IsMeagre (symmDiff A O)

private lemma hasBaireProperty_of_isOpen {α : Type*} [TopologicalSpace α]
    {O : Set α} (hO : IsOpen O) : HasBaireProperty O :=
  ⟨O, hO, by simpa using isMeagre_empty⟩

private lemma hasBaireProperty_compl {α : Type*} [TopologicalSpace α]
    {A : Set α} (hA : HasBaireProperty A) : HasBaireProperty Aᶜ := by
  rcases hA with ⟨O, hO, hM⟩
  refine ⟨(closure O)ᶜ, isClosed_closure.isOpen_compl, ?_⟩
  refine isMeagre_subset ?_ (isMeagre_union hM (isMeagre_closure_diff_open hO))
  intro x hx
  rcases Set.mem_symmDiff.mp hx with ⟨hxA, hxCl⟩ | ⟨hxCl, hxA⟩
  · have hxCl' : x ∈ closure O := by
      simpa using hxCl
    by_cases hxO : x ∈ O
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hxO, hxA⟩))
    · exact Or.inr ⟨hxCl', hxO⟩
  · have hxA' : x ∈ A := by
      simpa using hxA
    have hxO : x ∉ O := fun h => hxCl (subset_closure h)
    exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hxA', hxO⟩))

private lemma hasBaireProperty_iUnion {α : Type*} [TopologicalSpace α]
    {A : ℕ → Set α} (hA : ∀ n, HasBaireProperty (A n)) : HasBaireProperty (⋃ n, A n) := by
  choose O hO hM using hA
  refine ⟨⋃ n, O n, isOpen_iUnion hO, ?_⟩
  refine isMeagre_subset ?_ (isMeagre_iUnion hM)
  intro x hx
  rcases Set.mem_symmDiff.mp hx with ⟨hxA, hxO⟩ | ⟨hxO, hxA⟩
  · rcases Set.mem_iUnion.mp hxA with ⟨n, hxn⟩
    have hxnO : x ∉ O n := fun h => hxO (Set.mem_iUnion.mpr ⟨n, h⟩)
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_symmDiff.mpr (Or.inl ⟨hxn, hxnO⟩)⟩
  · rcases Set.mem_iUnion.mp hxO with ⟨n, hxn⟩
    have hxnA : x ∉ A n := fun h => hxA (Set.mem_iUnion.mpr ⟨n, h⟩)
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_symmDiff.mpr (Or.inr ⟨hxn, hxnA⟩)⟩

private lemma hasBaireProperty_of_borel {α : Type*} [TopologicalSpace α]
    {A : Set α} (hA : @MeasurableSet α (borel α) A) : HasBaireProperty A := by
  let M : MeasurableSpace α :=
    { MeasurableSet' := HasBaireProperty
      measurableSet_empty := hasBaireProperty_of_isOpen isOpen_empty
      measurableSet_compl := fun _ h => hasBaireProperty_compl h
      measurableSet_iUnion := fun _ h => hasBaireProperty_iUnion h }
  have hle : borel α ≤ M :=
    MeasurableSpace.generateFrom_le fun _ hO => hasBaireProperty_of_isOpen hO
  exact hle A hA

/-! ### Cylinders and basic topology on Cantor space -/

private def cyl {L : ℕ} (u : Fin L → Fin 2) : Set CantorSpace :=
  {X | ∀ i : Fin L, X i = u i}

private def restrict (L : ℕ) (X : CantorSpace) : Fin L → Fin 2 :=
  fun i => X i

private def Extends {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    (u : Fin L₁ → Fin 2) (w : Fin L₂ → Fin 2) : Prop :=
  ∀ i : Fin L₁, w ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩ = u i

private def pad {M : ℕ} (L : ℕ) (s : Fin M → Fin 2) (c : Fin 2) : Fin L → Fin 2 :=
  fun i => if hi : i.1 < M then s ⟨i.1, hi⟩ else c

private lemma extends_pad {M L : ℕ} (h : M ≤ L) (s : Fin M → Fin 2) (c : Fin 2) :
    Extends h s (pad L s c) := by
  intro i
  simp [pad, i.2]

private lemma extends_trans {L₁ L₂ L₃ : ℕ} {h₁ : L₁ ≤ L₂} {h₂ : L₂ ≤ L₃}
    {u : Fin L₁ → Fin 2} {v : Fin L₂ → Fin 2} {w : Fin L₃ → Fin 2}
    (huv : Extends h₁ u v) (hvw : Extends h₂ v w) :
    Extends (le_trans h₁ h₂) u w := by
  intro i
  rw [← huv i, ← hvw ⟨i.1, Nat.lt_of_lt_of_le i.2 h₁⟩]

private lemma cyl_subset_of_extends {L₁ L₂ : ℕ} {h : L₁ ≤ L₂}
    {u : Fin L₁ → Fin 2} {w : Fin L₂ → Fin 2} (he : Extends h u w) :
    cyl w ⊆ cyl u := by
  intro X hX i
  rw [← he i]
  exact hX ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

private lemma mem_cyl_restrict (L : ℕ) (X : CantorSpace) : X ∈ cyl (restrict L X) :=
  fun _ => rfl

private lemma extends_restrict {L M : ℕ} (h : L ≤ M) {u : Fin L → Fin 2}
    {X : CantorSpace} (hX : X ∈ cyl u) : Extends h u (restrict M X) :=
  fun i => hX i

private lemma isClopen_cyl {L : ℕ} (u : Fin L → Fin 2) : IsClopen (cyl u) := by
  have heq : cyl u = ⋂ i : Fin L, (fun X : CantorSpace => X i.1) ⁻¹' ({u i} : Set (Fin 2)) := by
    ext X
    simp [cyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete ({u i} : Set (Fin 2))).preimage (continuous_apply i.1)

private lemma cyl_nonempty {L : ℕ} (u : Fin L → Fin 2) : (cyl u).Nonempty :=
  ⟨fun m => if hm : m < L then u ⟨m, hm⟩ else 0, fun i => by simp [i.2]⟩

private lemma exists_cyl_subset_of_isOpen {O : Set CantorSpace} (hO : IsOpen O)
    {X : CantorSpace} (hX : X ∈ O) (L : ℕ) :
    ∃ M : ℕ, L ≤ M ∧ cyl (restrict M X) ⊆ O := by
  have hmem : O ∈ nhds X := hO.mem_nhds hX
  rw [nhds_pi, Filter.mem_pi'] at hmem
  rcases hmem with ⟨I, t, ht, hsub⟩
  refine ⟨max L (I.sup (· + 1)), le_max_left _ _, ?_⟩
  intro Y hY
  apply hsub
  intro i hi
  have hiM : i < max L (I.sup (· + 1)) := by
    have h1 : i + 1 ≤ I.sup (· + 1) := Finset.le_sup (f := fun n : ℕ => n + 1) hi
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans h1 (le_max_right _ _))
  have hYi : Y i = X i := hY ⟨i, hiM⟩
  rw [hYi]
  exact mem_of_mem_nhds (ht i)

private lemma subset_closure_inter_cyl {G : Set CantorSpace} (hG : Dense G)
    {L : ℕ} (u : Fin L → Fin 2) : cyl u ⊆ closure (G ∩ cyl u) := by
  intro X hX
  refine mem_closure_iff.mpr fun V hV hXV => ?_
  have hVO : IsOpen (V ∩ cyl u) := hV.inter (isClopen_cyl u).isOpen
  have hVne : (V ∩ cyl u).Nonempty := ⟨X, hXV, hX⟩
  rcases hG.inter_open_nonempty (V ∩ cyl u) hVO hVne with ⟨Y, ⟨hYV, hYu⟩, hYG⟩
  exact ⟨Y, hYV, hYG, hYu⟩

private lemma isOpen_coord_eq (j : ℕ) (c : Fin 2) : IsOpen {X : CantorSpace | X j = c} := by
  have heq : {X : CantorSpace | X j = c} = (fun X : CantorSpace => X j) ⁻¹' ({c} : Set (Fin 2)) := by
    ext X
    simp
  rw [heq]
  exact (isOpen_discrete ({c} : Set (Fin 2))).preimage (continuous_apply j)

private lemma almostDisjoint_inter_cyl {G : Set CantorSpace} (hG : Dense G)
    {L : ℕ} (u : Fin L → Fin 2) : AlmostDisjoint (G ∩ cyl u) := by
  intro b
  refine (Set.finite_lt_nat L).subset ?_
  intro m hm
  by_contra hlt
  have hge : L ≤ m := Nat.le_of_not_lt hlt
  let V : Set CantorSpace := cyl u ∩ {X | X m = 1 - b}
  have hV_open : IsOpen V :=
    (isClopen_cyl u).isOpen.inter (isOpen_coord_eq m (1 - b))
  have hV_ne : V.Nonempty := by
    refine ⟨fun k => if hk : k < L then u ⟨k, hk⟩ else 1 - b, ?_, ?_⟩
    · intro i
      simp [i.2]
    · have : ¬ m < L := Nat.not_lt.mpr hge
      simp [this]
  rcases hG.inter_open_nonempty V hV_open hV_ne with ⟨X, ⟨hXu, hXm⟩, hXG⟩
  have hEq : X m = b := hm X ⟨hXG, hXu⟩
  exact fin2_ne_one_sub b (hXm.symm.trans hEq)

/-! ### Single-coordinate dichotomy on G ∩ cyl u -/

private lemma exists_bit_varying
    {Γ : CantorSpace → CantorSpace} {G : Set CantorSpace} (hG : Dense G)
    {L : ℕ} (u : Fin L → Fin 2) {n : ℕ}
    (hnd : ¬ ∃ m : ℕ, DependsOnBit Γ (G ∩ cyl u) n m) :
    ∃ b : Fin 2, ∀ j ≥ L, ∀ c : Fin 2, ∃ X ∈ G ∩ cyl u, Γ X n = b ∧ X j = c := by
  by_contra hall
  push Not at hall
  rcases hall 0 with ⟨j₀, hj₀, c₀, h₀⟩
  rcases hall 1 with ⟨j₁, hj₁, c₁, h₁⟩
  by_cases hj : j₀ = j₁
  · subst hj
    by_cases hc : c₀ = c₁
    · subst hc
      let V : Set CantorSpace := cyl u ∩ {X | X j₀ = c₀}
      have hV_open : IsOpen V :=
        (isClopen_cyl u).isOpen.inter (isOpen_coord_eq j₀ c₀)
      have hV_ne : V.Nonempty := by
        refine ⟨fun k => if hk : k < L then u ⟨k, hk⟩ else c₀, fun i => by simp [i.2], ?_⟩
        have : ¬ j₀ < L := Nat.not_lt.mpr hj₀
        simp [this]
      rcases hG.inter_open_nonempty V hV_open hV_ne with ⟨X, ⟨hXu, hXj⟩, hXG⟩
      rcases fin2_eq_or_eq (Γ X n) with hΓ0 | hΓ1
      · exact h₀ X ⟨hXG, hXu⟩ hΓ0 hXj
      · exact h₁ X ⟨hXG, hXu⟩ hΓ1 hXj
    · apply hnd
      refine ⟨j₀, fun X hX Y hY hXY => ?_⟩
      rcases fin2_eq_or_eq (Γ X n) with hX0 | hX1 <;>
        rcases fin2_eq_or_eq (Γ Y n) with hY0 | hY1
      · rw [hX0, hY0]
      · exfalso
        have h1 : X j₀ ≠ c₀ := h₀ X hX hX0
        have h2 : Y j₀ ≠ c₁ := h₁ Y hY hY1
        rw [← hXY] at h2
        have e1 := fin2_eq_one_sub_of_ne h1
        have e2 := fin2_eq_one_sub_of_ne h2
        have ec := fin2_eq_one_sub_of_ne hc
        omega
      · exfalso
        have h1 : X j₀ ≠ c₁ := h₁ X hX hX1
        have h2 : Y j₀ ≠ c₀ := h₀ Y hY hY0
        rw [← hXY] at h2
        have e1 := fin2_eq_one_sub_of_ne h1
        have e2 := fin2_eq_one_sub_of_ne h2
        have ec := fin2_eq_one_sub_of_ne hc
        omega
      · rw [hX1, hY1]
  · let V : Set CantorSpace := cyl u ∩ {X | X j₀ = c₀} ∩ {X | X j₁ = c₁}
    have hV_open : IsOpen V :=
      ((isClopen_cyl u).isOpen.inter (isOpen_coord_eq j₀ c₀)).inter (isOpen_coord_eq j₁ c₁)
    have hV_ne : V.Nonempty := by
      refine ⟨fun k => if hk : k < L then u ⟨k, hk⟩ else if k = j₀ then c₀ else c₁, ?_, ?_⟩
      · refine ⟨fun i => by simp [i.2], ?_⟩
        have : ¬ j₀ < L := Nat.not_lt.mpr hj₀
        simp [this]
      · have h1 : ¬ j₁ < L := Nat.not_lt.mpr hj₁
        have h2 : j₁ ≠ j₀ := Ne.symm hj
        simp [h1, h2]
    rcases hG.inter_open_nonempty V hV_open hV_ne with ⟨X, ⟨⟨hXu, hXj₀⟩, hXj₁⟩, hXG⟩
    rcases fin2_eq_or_eq (Γ X n) with hΓ0 | hΓ1
    · exact h₀ X ⟨hXG, hXu⟩ hΓ0 hXj₀
    · exact h₁ X ⟨hXG, hXu⟩ hΓ1 hXj₁

/-! ### Stage construction -/

private structure Stage where
  L : ℕ
  S : Set (Fin L → Fin 2)
  hS : S.Nonempty
  n : ℕ
  b : Fin 2

private def ValidStep (W : ℕ → Set CantorSpace) (D : ℕ → Fin 2 → Set CantorSpace)
    (k : ℕ) (st st' : Stage) : Prop :=
  ∃ hL : st.L < st'.L,
    st.n < st'.n ∧
    (∀ u ∈ st.S, ∃ w ∈ st'.S, Extends hL.le u w) ∧
    (∀ w ∈ st'.S, ∃ u ∈ st.S, Extends hL.le u w) ∧
    (∀ w ∈ st'.S, cyl w ⊆ W k ∩ D st'.n st'.b) ∧
    (∀ j : ℕ, st.L ≤ j → ∀ hj : j < st'.L, ∀ c : Fin 2, ∃ w ∈ st'.S, w ⟨j, hj⟩ = c)

private lemma stage_step
    {Γ : CantorSpace → CantorSpace}
    (hAD : ∀ P : Set CantorSpace, AlmostDisjoint P → AlmostDisjoint (Γ '' P))
    (hcontra : ∀ U P : Set CantorSpace, IsClopen U → U.Nonempty → P ⊆ U → U ⊆ closure P →
      {n : ℕ | ¬ ∃ m : ℕ, DependsOnBit Γ P n m}.Infinite)
    {W : ℕ → Set CantorSpace} (hW_open : ∀ k, IsOpen (W k))
    {D : ℕ → Fin 2 → Set CantorSpace} (hD_open : ∀ n b, IsOpen (D n b))
    {G : Set CantorSpace} (hG_eq : G = ⋂ k, W k) (hG_dense : Dense G)
    (hGD : ∀ X ∈ G, ∀ n b, Γ X n = b ↔ X ∈ D n b)
    (k : ℕ) (st : Stage) :
    ∃ st' : Stage, ValidStep W D k st st' := by
  rcases st.hS with ⟨u₁, hu₁⟩
  -- Non-single-bit output coordinates on G ∩ cyl u₁ are infinite
  have hE_inf : {n : ℕ | ¬ ∃ m : ℕ, DependsOnBit Γ (G ∩ cyl u₁) n m}.Infinite :=
    hcontra (cyl u₁) (G ∩ cyl u₁) (isClopen_cyl u₁) (cyl_nonempty u₁)
      Set.inter_subset_right (subset_closure_inter_cyl hG_dense u₁)
  -- For each u : Fin st.L → Fin 2, coordinates where Γ is constant on G ∩ cyl u are finite
  have hC_fin : ∀ u : Fin st.L → Fin 2,
      {n : ℕ | ∃ b : Fin 2, ∀ X ∈ G ∩ cyl u, Γ X n = b}.Finite := by
    intro u
    have hΓu : AlmostDisjoint (Γ '' (G ∩ cyl u)) :=
      hAD (G ∩ cyl u) (almostDisjoint_inter_cyl hG_dense u)
    have hsub : {n : ℕ | ∃ b : Fin 2, ∀ X ∈ G ∩ cyl u, Γ X n = b} ⊆
        {n : ℕ | ∀ Y ∈ Γ '' (G ∩ cyl u), Y n = 0} ∪
        {n : ℕ | ∀ Y ∈ Γ '' (G ∩ cyl u), Y n = 1} := by
      intro n ⟨b, hb⟩
      rcases fin2_eq_or_eq b with rfl | rfl
      · left; rintro _ ⟨X, hX, rfl⟩; exact hb X hX
      · right; rintro _ ⟨X, hX, rfl⟩; exact hb X hX
    exact ((hΓu 0).union (hΓu 1)).subset hsub
  let Bad : Set ℕ :=
    (⋃ u : Fin st.L → Fin 2, {n : ℕ | ∃ b : Fin 2, ∀ X ∈ G ∩ cyl u, Γ X n = b}) ∪
    {n : ℕ | n ≤ st.n}
  have hBad_fin : Bad.Finite :=
    (Set.finite_iUnion hC_fin).union (Set.finite_le_nat st.n)
  obtain ⟨n', hn'E, hn'Bad⟩ := (hE_inf.sdiff hBad_fin).nonempty
  have hn_lt : st.n < n' := by
    have : ¬ n' ≤ st.n := fun h => hn'Bad (Or.inr h)
    omega
  have hnonconst : ∀ u : Fin st.L → Fin 2, ∀ b : Fin 2, ∃ X ∈ G ∩ cyl u, Γ X n' = b := by
    intro u b
    have hnot : ¬ (∀ X ∈ G ∩ cyl u, Γ X n' = 1 - b) := by
      intro hall
      exact hn'Bad (Or.inl (Set.mem_iUnion.mpr ⟨u, 1 - b, hall⟩))
    push Not at hnot
    rcases hnot with ⟨X, hX, hne⟩
    refine ⟨X, hX, ?_⟩
    have h1 := fin2_eq_one_sub_of_ne hne
    fin_cases b <;> simp_all
  -- Apply single-coordinate dichotomy to u₁ and n'
  rcases exists_bit_varying hG_dense u₁ hn'E with ⟨b', hb'⟩
  -- Open target set O = W k ∩ D n' b'
  let O : Set CantorSpace := W k ∩ D n' b'
  have hO_open : IsOpen O := (hW_open k).inter (hD_open n' b')
  have hG_sub_W : G ⊆ W k := by
    rw [hG_eq]
    exact Set.iInter_subset W k
  have hmemO : ∀ X ∈ G, Γ X n' = b' → X ∈ O := fun X hXG hΓX =>
    ⟨hG_sub_W hXG, (hGD X hXG n' b').mp hΓX⟩
  -- Pick one cylinder [s₀] ⊆ O extending u₁
  rcases hb' st.L le_rfl 0 with ⟨X₀, ⟨hX₀G, hX₀u⟩, hΓX₀, _⟩
  rcases exists_cyl_subset_of_isOpen hO_open (hmemO X₀ hX₀G hΓX₀) st.L with ⟨M, hLM, hs₀_sub⟩
  let s₀ : Fin M → Fin 2 := restrict M X₀
  have hs₀_ext : Extends hLM u₁ s₀ := extends_restrict hLM hX₀u
  -- For each m with st.L ≤ m < M, pick a cylinder [t m] ⊆ O extending u₁ with opposite bit at m
  have ht_exists : ∀ m : ℕ, st.L ≤ m → ∀ hm : m < M,
      ∃ (Mm : ℕ) (tm : Fin Mm → Fin 2) (hLm : st.L ≤ Mm) (hmm : m < Mm),
        Extends hLm u₁ tm ∧ cyl tm ⊆ O ∧ tm ⟨m, hmm⟩ = 1 - s₀ ⟨m, hm⟩ := by
    intro m hLm hm
    rcases hb' m hLm (1 - s₀ ⟨m, hm⟩) with ⟨Ym, ⟨hYmG, hYmu⟩, hΓYm, hYmm⟩
    rcases exists_cyl_subset_of_isOpen hO_open (hmemO Ym hYmG hΓYm) (m + 1) with ⟨Mm, hMm, hsub⟩
    have hLMm : st.L ≤ Mm := le_trans hLm (le_trans (Nat.le_succ m) hMm)
    have hmm : m < Mm := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hMm
    refine ⟨Mm, restrict Mm Ym, hLMm, hmm, extends_restrict hLMm hYmu, hsub, ?_⟩
    exact hYmm
  -- For each u ∈ st.S, pick a cylinder [r u] ⊆ O extending u
  have hr_exists : ∀ u : Fin st.L → Fin 2,
      ∃ (Ru : ℕ) (ru : Fin Ru → Fin 2) (hLu : st.L ≤ Ru),
        Extends hLu u ru ∧ cyl ru ⊆ O := by
    intro u
    rcases hnonconst u b' with ⟨Zu, ⟨hZuG, hZuu⟩, hΓZu⟩
    rcases exists_cyl_subset_of_isOpen hO_open (hmemO Zu hZuG hΓZu) st.L with ⟨Ru, hRu, hsub⟩
    exact ⟨Ru, restrict Ru Zu, hRu, extends_restrict hRu hZuu, hsub⟩
  -- Choose lengths to take a finite maximum
  let lenT : ℕ → ℕ := fun m =>
    if hm : st.L ≤ m ∧ m < M then Classical.choose (ht_exists m hm.1 hm.2) else 0
  let lenR : (Fin st.L → Fin 2) → ℕ := fun u => Classical.choose (hr_exists u)
  let R₁ : ℕ := (Finset.Ico st.L M).sup lenT
  let R₂ : ℕ := (Finset.univ : Finset (Fin st.L → Fin 2)).sup lenR
  let L' : ℕ := max (M + 1) (max R₁ R₂)
  have hML' : M ≤ L' := le_trans (Nat.le_succ M) (le_max_left _ _)
  have hLL' : st.L < L' := Nat.lt_of_le_of_lt hLM (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _))
  let S' : Set (Fin L' → Fin 2) :=
    {w | (∃ u ∈ st.S, Extends hLL'.le u w) ∧ cyl w ⊆ O}
  have hpad_s₀ : ∀ c : Fin 2, pad L' s₀ c ∈ S' := by
    intro c
    refine ⟨⟨u₁, hu₁, extends_trans hs₀_ext (extends_pad hML' s₀ c)⟩, ?_⟩
    exact (cyl_subset_of_extends (extends_pad hML' s₀ c)).trans hs₀_sub
  refine ⟨⟨L', S', ⟨pad L' s₀ 0, hpad_s₀ 0⟩, n', b'⟩, hLL', hn_lt, ?_, ?_, ?_, ?_⟩
  · -- Forward extension for every u ∈ st.S
    intro u hu
    have hspec := Classical.choose_spec (hr_exists u)
    rcases hspec with ⟨ru, hLu, hru_ext, hru_sub⟩
    have hRuL' : lenR u ≤ L' :=
      le_trans (Finset.le_sup (f := lenR) (Finset.mem_univ u))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    let w : Fin L' → Fin 2 := pad L' ru 0
    have hw_ext : Extends hLL'.le u w := extends_trans hru_ext (extends_pad hRuL' ru 0)
    have hw_sub : cyl w ⊆ O := (cyl_subset_of_extends (extends_pad hRuL' ru 0)).trans hru_sub
    exact ⟨w, ⟨⟨u, hu, hw_ext⟩, hw_sub⟩, hw_ext⟩
  · -- Backward extension
    intro w hw
    exact hw.1
  · -- Cylinder inclusion
    intro w hw
    exact hw.2
  · -- Variation on every j with st.L ≤ j < L'
    intro j hjL hjL' c
    by_cases hjM : j < M
    · by_cases hcs : c = s₀ ⟨j, hjM⟩
      · refine ⟨pad L' s₀ 0, hpad_s₀ 0, ?_⟩
        simp [pad, hjM, hcs]
      · have hspec := Classical.choose_spec (ht_exists j hjL hjM)
        rcases hspec with ⟨tj, hLj, hjj, htj_ext, htj_sub, htj_bit⟩
        have hTjL' : Classical.choose (ht_exists j hjL hjM) ≤ L' := by
          have hmem : j ∈ Finset.Ico st.L M := Finset.mem_Ico.mpr ⟨hjL, hjM⟩
          have hle1 : lenT j ≤ R₁ := Finset.le_sup (f := lenT) hmem
          have hle2 : R₁ ≤ L' := le_trans (le_max_left _ _) (le_max_right _ _)
          have hlen : lenT j = Classical.choose (ht_exists j hjL hjM) := by
            simp [lenT, hjL, hjM]
          rw [← hlen]
          exact le_trans hle1 hle2
        let w : Fin L' → Fin 2 := pad L' tj 0
        have hw_ext : Extends hLL'.le u₁ w := extends_trans htj_ext (extends_pad hTjL' tj 0)
        have hw_sub : cyl w ⊆ O := (cyl_subset_of_extends (extends_pad hTjL' tj 0)).trans htj_sub
        refine ⟨w, ⟨⟨u₁, hu₁, hw_ext⟩, hw_sub⟩, ?_⟩
        have hc_eq : c = 1 - s₀ ⟨j, hjM⟩ := fin2_eq_one_sub_of_ne hcs
        dsimp only [w, pad]
        rw [dif_pos hjj, htj_bit, hc_eq]
    · refine ⟨pad L' s₀ c, hpad_s₀ c, ?_⟩
      simp [pad, hjM]

/-! ### Putting the tree together -/

private def initStage : Stage where
  L := 0
  S := Set.univ
  hS := ⟨Fin.elim0, trivial⟩
  n := 0
  b := 0

private lemma main_proof
    (Γ : CantorSpace → CantorSpace)
    (hΓ : @Measurable CantorSpace CantorSpace (borel CantorSpace) (borel CantorSpace) Γ)
    (hAD : ∀ P : Set CantorSpace, AlmostDisjoint P → AlmostDisjoint (Γ '' P)) :
    ∃ U P : Set CantorSpace, IsClopen U ∧ U.Nonempty ∧ P ⊆ U ∧ U ⊆ closure P ∧
      {n : ℕ | ¬ ∃ m : ℕ, DependsOnBit Γ P n m}.Finite := by
  by_contra hcontra
  have hcontra' : ∀ U P : Set CantorSpace, IsClopen U → U.Nonempty → P ⊆ U → U ⊆ closure P →
      {n : ℕ | ¬ ∃ m : ℕ, DependsOnBit Γ P n m}.Infinite := by
    intro U P hU hUne hPU hUP hfin
    exact hcontra ⟨U, P, hU, hUne, hPU, hUP, hfin⟩
  -- Step 1: Extract open approximations D n b and dense G_delta set G = ⋂ k, W k
  have hBaire_coord : ∀ n : ℕ, HasBaireProperty {X : CantorSpace | Γ X n = 1} := by
    intro n
    have hopen : IsOpen ({Y : CantorSpace | Y n = 1}) := isOpen_coord_eq n 1
    have hmeas : @MeasurableSet CantorSpace (borel CantorSpace) {Y : CantorSpace | Y n = 1} :=
      MeasurableSpace.measurableSet_generateFrom hopen
    exact hasBaireProperty_of_borel (hΓ hmeas)
  choose O hO_open hO_meagre using hBaire_coord
  choose F hF_prop hF_sub using hO_meagre
  let D : ℕ → Fin 2 → Set CantorSpace := fun n b =>
    if b = 1 then O n else (closure (O n))ᶜ
  have hD_open : ∀ n b, IsOpen (D n b) := by
    intro n b
    by_cases hb : b = 1
    · simp [D, hb, hO_open n]
    · simp [D, hb, isClosed_closure.isOpen_compl]
  let E : ℕ → ℕ → Set CantorSpace := fun n j =>
    match j with
    | 0 => closure (O n) \ O n
    | j + 1 => F n j
  have hE_prop : ∀ n j, IsClosed (E n j) ∧ interior (E n j) = ∅ := by
    intro n j
    cases j with
    | zero => exact isClosed_and_empty_interior_closure_diff_open (hO_open n)
    | succ j => exact hF_prop n j
  let W : ℕ → Set CantorSpace := fun k => (E (Nat.unpair k).1 (Nat.unpair k).2)ᶜ
  have hW_open : ∀ k, IsOpen (W k) := fun k => (hE_prop _ _).1.isOpen_compl
  have hW_dense : ∀ k, Dense (W k) := by
    intro k
    rw [dense_iff_closure_eq]
    simp [W, closure_compl, (hE_prop _ _).2]
  let G : Set CantorSpace := ⋂ k, W k
  have hG_dense : Dense G := dense_iInter_of_isOpen hW_open hW_dense
  have hGD : ∀ X ∈ G, ∀ n b, Γ X n = b ↔ X ∈ D n b := by
    intro X hXG n b
    have hnotE0 : X ∉ closure (O n) \ O n := by
      have h := Set.mem_iInter.mp hXG (Nat.pair n 0)
      simpa [W, E, Nat.unpair_pair] using h
    have hnotF : ∀ j, X ∉ F n j := by
      intro j
      have h := Set.mem_iInter.mp hXG (Nat.pair n (j + 1))
      simpa [W, E, Nat.unpair_pair] using h
    have hnotSD : X ∉ symmDiff {Y : CantorSpace | Γ Y n = 1} (O n) := by
      intro hsd
      rcases Set.mem_iUnion.mp (hF_sub n hsd) with ⟨j, hj⟩
      exact hnotF j hj
    have hiff1 : Γ X n = 1 ↔ X ∈ O n := by
      constructor
      · intro h1
        by_contra hno
        exact hnotSD (Set.mem_symmDiff.mpr (Or.inl ⟨h1, hno⟩))
      · intro ho
        by_contra hne
        exact hnotSD (Set.mem_symmDiff.mpr (Or.inr ⟨ho, hne⟩))
    rcases fin2_eq_or_eq b with rfl | rfl
    · simp only [D, zero_ne_one, ↓reduceIte, Set.mem_compl_iff]
      constructor
      · intro h0 hcl
        have hno : X ∉ O n := fun ho => by
          have h1 := hiff1.mpr ho
          rw [h0] at h1
          exact zero_ne_one h1
        exact hnotE0 ⟨hcl, hno⟩
      · intro hncl
        have hno : X ∉ O n := fun ho => hncl (subset_closure ho)
        have hne1 : Γ X n ≠ 1 := fun h1 => hno (hiff1.mp h1)
        rcases fin2_eq_or_eq (Γ X n) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
    · simpa [D] using hiff1
  -- Step 2: Build the recursive sequence of stages
  have hstep : ∀ k st, ∃ st', ValidStep W D k st st' := fun k st =>
    stage_step hAD hcontra' hW_open hD_open rfl hG_dense hGD k st
  let seq : ℕ → Stage := Nat.rec initStage (fun k st => Classical.choose (hstep k st))
  have hseq : ∀ k, ValidStep W D k (seq k) (seq (k + 1)) := fun k =>
    Classical.choose_spec (hstep k (seq k))
  have hL_lt : ∀ k, (seq k).L < (seq (k + 1)).L := fun k => (hseq k).1
  have hL_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → (seq k₁).L ≤ (seq k₂).L := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (hL_lt m).le
  have hL_ge : ∀ k, k ≤ (seq k).L := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hL_lt k))
  have hn_strictMono : StrictMono (fun k => (seq (k + 1)).n) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact (hseq (k + 1)).2.1
  -- Step 3: Define the limit set P of infinite paths
  let P : Set CantorSpace := {X | ∀ k, restrict (seq k).L X ∈ (seq k).S}
  -- Extension lemma: every w ∈ (seq k).S extends to some X ∈ P
  have hex_P : ∀ k (w : Fin (seq k).L → Fin 2), w ∈ (seq k).S →
      ∃ X ∈ P, restrict (seq k).L X = w := by
    intro k w hw
    have hfwd : ∀ r (z : Fin (seq r).L → Fin 2), z ∈ (seq r).S →
        ∃ z' ∈ (seq (r + 1)).S, Extends (hL_lt r).le z z' := fun r z hz =>
      (hseq r).2.2.1 z hz
    let chain : ∀ d : ℕ, {z : Fin (seq (k + d)).L → Fin 2 // z ∈ (seq (k + d)).S} :=
      Nat.rec ⟨w, hw⟩ fun d cur =>
        ⟨Classical.choose (hfwd (k + d) cur.1 cur.2),
         (Classical.choose_spec (hfwd (k + d) cur.1 cur.2)).1⟩
    have hchain_step : ∀ d : ℕ,
        Extends (hL_lt (k + d)).le (chain d).1 (chain (d + 1)).1 := fun d =>
      (Classical.choose_spec (hfwd (k + d) (chain d).1 (chain d).2)).2
    have hchain_coh : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
        Extends (hL_mono (Nat.add_le_add_left h k)) (chain d₁).1 (chain d₂).1 := by
      intro d₁ d₂ h
      induction h with
      | refl => intro i; rfl
      | @step d hle ih => exact extends_trans ih (hchain_step d)
    let X : CantorSpace := fun m =>
      (chain (m + 1)).1 ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
        (le_trans (Nat.le_add_left (m + 1) k) (hL_ge (k + (m + 1))))⟩
    have hX_chain : ∀ d : ℕ, restrict (seq (k + d)).L X = (chain d).1 := by
      intro d
      funext i
      change X i.1 = (chain d).1 i
      dsimp only [X]
      by_cases hle : i.1 + 1 ≤ d
      · exact (hchain_coh hle ⟨i.1, _⟩).symm
      · have hle' : d ≤ i.1 + 1 := by omega
        exact hchain_coh hle' i
    refine ⟨X, ?_, ?_⟩
    · intro r
      by_cases hkr : k ≤ r
      · have hsub : k + (r - k) = r := Nat.add_sub_of_le hkr
        have hmem : restrict (seq (k + (r - k))).L X ∈ (seq (k + (r - k))).S := by
          rw [hX_chain (r - k)]
          exact (chain (r - k)).2
        rw [hsub] at hmem
        exact hmem
      · have hrk : r ≤ k := by omega
        -- Downward induction from k to r
        have hdown : ∀ t ≤ k, restrict (seq (k - t)).L X ∈ (seq (k - t)).S := by
          intro t ht
          induction t with
          | zero =>
            simpa using (hX_chain 0 ▸ (chain 0).2)
          | succ t ih =>
            have hprev := ih (Nat.le_of_succ_le ht)
            have hidx : k - (t + 1) + 1 = k - t := by omega
            rw [← hidx] at hprev
            rcases (hseq (k - (t + 1))).2.2.2.1 _ hprev with ⟨u, huS, huext⟩
            have heq : restrict (seq (k - (t + 1))).L X = u := by
              funext i
              exact huext i
            rw [heq]
            exact huS
        have hmem := hdown (k - r) (Nat.sub_le k r)
        have hkr' : k - (k - r) = r := Nat.sub_sub_self hrk
        rw [hkr'] at hmem
        exact hmem
    · exact hX_chain 0
  -- Step 4: Show AlmostDisjoint P
  have hP_AD : AlmostDisjoint P := by
    intro b
    have hempty : {j : ℕ | ∀ X ∈ P, X j = b} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      have hex : ∃ r : ℕ, j < (seq r).L :=
        ⟨j + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hL_ge (j + 1))⟩
      let r : ℕ := Nat.find hex
      have hr_lt : j < (seq r).L := Nat.find_spec hex
      have hr_pos : r ≠ 0 := by
        intro h0
        rw [h0] at hr_lt
        exact Nat.not_lt_zero j hr_lt
      let k : ℕ := r - 1
      have hr_eq : r = k + 1 := (Nat.succ_pred_eq_of_ne_zero hr_pos).symm
      have hj_ge : (seq k).L ≤ j := by
        have hmin : ¬ j < (seq k).L := Nat.find_min hex (by omega)
        omega
      have hj_lt : j < (seq (k + 1)).L := by simpa [hr_eq] using hr_lt
      rcases (hseq k).2.2.2.2.2 j hj_ge hj_lt (1 - b) with ⟨w, hwS, hwj⟩
      rcases hex_P (k + 1) w hwS with ⟨X, hXP, hXw⟩
      have hXj : X j = 1 - b := by
        have := congrFun hXw ⟨j, hj_lt⟩
        simpa [restrict] using this.trans hwj
      exact fin2_ne_one_sub b (hXj.symm.trans (hj X hXP))
    rw [hempty]
    exact Set.finite_empty
  -- Step 5: Show P ⊆ G and Γ X (seq (k + 1)).n = (seq (k + 1)).b for all X ∈ P, k : ℕ
  have hP_G : P ⊆ G := by
    intro X hXP
    refine Set.mem_iInter.mpr fun k => ?_
    have hw : restrict (seq (k + 1)).L X ∈ (seq (k + 1)).S := hXP (k + 1)
    exact ((hseq k).2.2.2.2.1 _ hw (mem_cyl_restrict _ X)).1
  have hP_val : ∀ X ∈ P, ∀ k : ℕ, Γ X (seq (k + 1)).n = (seq (k + 1)).b := by
    intro X hXP k
    have hw : restrict (seq (k + 1)).L X ∈ (seq (k + 1)).S := hXP (k + 1)
    have hDmem : X ∈ D (seq (k + 1)).n (seq (k + 1)).b :=
      ((hseq k).2.2.2.2.1 _ hw (mem_cyl_restrict _ X)).2
    exact (hGD X (hP_G hXP) _ _).mpr hDmem
  -- Step 6: Contradict AlmostDisjoint (Γ '' P)
  have hΓP_AD : AlmostDisjoint (Γ '' P) := hAD P hP_AD
  have huniv_inf : ({k : ℕ | (seq (k + 1)).b = 0} ∪ {k : ℕ | (seq (k + 1)).b = 1}).Infinite := by
    have heq : {k : ℕ | (seq (k + 1)).b = 0} ∪ {k : ℕ | (seq (k + 1)).b = 1} = Set.univ := by
      ext k
      simp [fin2_eq_or_eq]
    rw [heq]
    exact Set.infinite_univ
  have hinf_b : ∃ b : Fin 2, {k : ℕ | (seq (k + 1)).b = b}.Infinite := by
    by_contra hall
    push Not at hall
    exact huniv_inf ((hall 0).union (hall 1))
  rcases hinf_b with ⟨b, hb_inf⟩
  have himg_inf : ((fun k => (seq (k + 1)).n) '' {k : ℕ | (seq (k + 1)).b = b}).Infinite :=
    hb_inf.image hn_strictMono.injective.injOn
  have hsub : (fun k => (seq (k + 1)).n) '' {k : ℕ | (seq (k + 1)).b = b} ⊆
      {n : ℕ | ∀ Y ∈ Γ '' P, Y n = b} := by
    rintro _ ⟨k, hk, rfl⟩ Y ⟨X, hXP, rfl⟩
    rw [hP_val X hXP k, hk]
  exact himg_inf ((hΓP_AD b).subset hsub)

end MO362487Proof

theorem OMA.solution : type_of% @OMA.S_mo_362487.main :=
  MO362487Proof.main_proof
