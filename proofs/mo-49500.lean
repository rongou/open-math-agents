import OMAStatements.S_mo_49500

namespace OMA.S_mo_49500

-- ============================================================================
-- 1. Basic Topological & Dynamical Helpers
-- ============================================================================

private lemma isOpen_ext {X : Type} (T : TopSpace X) {U V : X → Prop}
    (hU : T.IsOpen U) (h : ∀ x, U x ↔ V x) : T.IsOpen V := by
  have heq : U = V := funext (fun x => propext (h x))
  rw [← heq]
  exact hU

private lemma isOpen_empty {X : Type} (T : TopSpace X) : T.IsOpen (fun _ => False) := by
  apply isOpen_ext T (T.isOpen_sUnion (S := fun _ => False) (fun _ h => False.elim h))
  intro x
  constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; exact False.elim h

private lemma isOpen_union {X : Type} (T : TopSpace X) {U V : X → Prop}
    (hU : T.IsOpen U) (hV : T.IsOpen V) : T.IsOpen (fun x => U x ∨ V x) := by
  apply isOpen_ext T (T.isOpen_sUnion (S := fun W => W = U ∨ W = V) (by
    rintro W (rfl | rfl)
    · exact hU
    · exact hV))
  intro x
  constructor
  · rintro ⟨W, rfl | rfl, hW⟩
    · exact Or.inl hW
    · exact Or.inr hW
  · rintro (h | h)
    · exact ⟨U, Or.inl rfl, h⟩
    · exact ⟨V, Or.inr rfl, h⟩

private lemma isOpen_iUnion {X ι : Type} (T : TopSpace X) {U : ι → X → Prop}
    (hU : ∀ i, T.IsOpen (U i)) : T.IsOpen (fun x => ∃ i, U i x) := by
  apply isOpen_ext T (T.isOpen_sUnion (S := fun W => ∃ i, W = U i) (by
    rintro W ⟨i, rfl⟩
    exact hU i))
  intro x
  constructor
  · rintro ⟨W, ⟨i, rfl⟩, hW⟩
    exact ⟨i, hW⟩
  · rintro ⟨i, hix⟩
    exact ⟨U i, ⟨i, rfl⟩, hix⟩

private lemma isOpen_and_prop {X : Type} (T : TopSpace X) (P : Prop) {U : X → Prop}
    (hU : T.IsOpen U) : T.IsOpen (fun x => P ∧ U x) := by
  apply isOpen_ext T (T.isOpen_sUnion (S := fun W => P ∧ W = U) (by
    rintro W ⟨_, rfl⟩
    exact hU))
  intro x
  constructor
  · rintro ⟨W, ⟨hP, rfl⟩, hW⟩
    exact ⟨hP, hW⟩
  · rintro ⟨hP, hUx⟩
    exact ⟨U, ⟨hP, rfl⟩, hUx⟩

private lemma isClosed_inter {X : Type} (T : TopSpace X) {F G : X → Prop}
    (hF : IsClosed T F) (hG : IsClosed T G) : IsClosed T (fun x => F x ∧ G x) := by
  apply isOpen_ext T (isOpen_union T hF hG)
  intro x
  constructor
  · rintro (h1 | h2) ⟨hf, hg⟩
    · exact h1 hf
    · exact h2 hg
  · intro h
    rcases Classical.em (F x) with hf | hf
    · exact Or.inr (fun hg => h ⟨hf, hg⟩)
    · exact Or.inl hf

private lemma isClosed_preimage {X Y : Type} {TX : TopSpace X} {TY : TopSpace Y}
    {f : X → Y} (hf : Continuous TX TY f) {F : Y → Prop} (hF : IsClosed TY F) :
    IsClosed TX (fun x => F (f x)) :=
  hf (fun y => ¬ F y) hF

private lemma iter_add {X : Type} (f : X → X) (m n : Nat) (x : X) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter, ih]

private lemma iter_succ_comm {X : Type} (f : X → X) (k : Nat) (x : X) :
    iter f k (f x) = f (iter f k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iter, ih]

private lemma continuous_iter {X : Type} {T : TopSpace X} {f : X → X}
    (hf : Continuous T T f) (k : Nat) : Continuous T T (iter f k) := by
  induction k with
  | zero => intro U hU; exact hU
  | succ k ih => intro U hU; exact ih _ (hf U hU)

private lemma isInvariant_iter {X : Type} {f : X → X} {F : X → Prop}
    (hF : IsInvariant f F) (k : Nat) {x : X} (hx : F x) : F (iter f k x) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact hF _ ih

private lemma isCompact_closed {X : Type} {T : TopSpace X} (hComp : IsCompact T)
    {F : X → Prop} (hF : IsClosed T F)
    (C : (X → Prop) → Prop) (hOpen : ∀ U, C U → T.IsOpen U)
    (hCov : ∀ x, F x → ∃ U, C U ∧ U x) :
    ∃ L : List (X → Prop), (∀ U, U ∈ L → C U) ∧ (∀ x, F x → ∃ U, U ∈ L ∧ U x) := by
  let C' : (X → Prop) → Prop := fun U => C U ∨ U = (fun x => ¬ F x)
  have hOpen' : ∀ U, C' U → T.IsOpen U := by
    rintro U (hU | rfl)
    · exact hOpen U hU
    · exact hF
  have hCov' : ∀ x, ∃ U, C' U ∧ U x := by
    intro x
    rcases Classical.em (F x) with hx | hx
    · rcases hCov x hx with ⟨U, hUC, hUx⟩
      exact ⟨U, Or.inl hUC, hUx⟩
    · exact ⟨fun z => ¬ F z, Or.inr rfl, hx⟩
  rcases hComp C' hOpen' hCov' with ⟨L', hL'C, hL'cov⟩
  have hFilter : ∀ (L : List (X → Prop)), (∀ U, U ∈ L → C' U) →
      ∃ L0 : List (X → Prop), (∀ U, U ∈ L0 → C U) ∧
        ∀ x, F x → (∃ U, U ∈ L ∧ U x) → ∃ U, U ∈ L0 ∧ U x := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), fun _ _ ⟨_, h, _⟩ => False.elim (List.not_mem_nil h)⟩
    | cons U rest ih =>
      intro hUrest
      rcases ih (fun V hV => hUrest V (List.mem_cons_of_mem U hV)) with ⟨L0, hL0C, hL0cov⟩
      rcases hUrest U (List.mem_cons_self ..) with hUC | hUeq
      · refine ⟨U :: L0, ?_, ?_⟩
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV0
          · exact hUC
          · exact hL0C V hV0
        · intro x hx ⟨V, hV, hVx⟩
          rcases List.mem_cons.mp hV with rfl | hVr
          · exact ⟨V, List.mem_cons_self .., hVx⟩
          · rcases hL0cov x hx ⟨V, hVr, hVx⟩ with ⟨W, hW0, hWx⟩
            exact ⟨W, List.mem_cons_of_mem U hW0, hWx⟩
      · refine ⟨L0, hL0C, ?_⟩
        intro x hx ⟨V, hV, hVx⟩
        rcases List.mem_cons.mp hV with rfl | hVr
        · rw [hUeq] at hVx
          exact False.elim (hVx hx)
        · exact hL0cov x hx ⟨V, hVr, hVx⟩
  rcases hFilter L' hL'C with ⟨L0, hL0C, hL0cov⟩
  exact ⟨L0, hL0C, fun x hx => hL0cov x hx (hL'cov x)⟩

private lemma isRegular_of_compact_hausdorff {X : Type} {T : TopSpace X}
    (hComp : IsCompact T) (hHaus : IsHausdorff T)
    {F : X → Prop} (hF : IsClosed T F) {x : X} (hx : ¬ F x) :
    ∃ U W : X → Prop, T.IsOpen U ∧ T.IsOpen W ∧ U x ∧ (∀ y, F y → W y) ∧ ∀ z, ¬ (U z ∧ W z) := by
  let C : (X → Prop) → Prop := fun V =>
    T.IsOpen V ∧ ∃ U : X → Prop, T.IsOpen U ∧ U x ∧ ∀ z, ¬ (U z ∧ V z)
  have hCov : ∀ y, F y → ∃ V, C V ∧ V y := by
    intro y hy
    have hne : x ≠ y := fun heq => hx (heq ▸ hy)
    rcases hHaus x y hne with ⟨U, V, hUo, hVo, hUx, hVy, hdisj⟩
    exact ⟨V, ⟨hVo, U, hUo, hUx, hdisj⟩, hVy⟩
  rcases isCompact_closed hComp hF C (fun _ h => h.1) hCov with ⟨L, hLC, hLcov⟩
  have hInter : ∀ (L : List (X → Prop)), (∀ V, V ∈ L → C V) →
      ∃ U : X → Prop, T.IsOpen U ∧ U x ∧ ∀ V, V ∈ L → ∀ z, ¬ (U z ∧ V z) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨fun _ => True, T.isOpen_univ, trivial, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons V rest ih =>
      intro hC
      rcases hC V (List.mem_cons_self ..) with ⟨_, U1, hU1o, hU1x, hU1d⟩
      rcases ih (fun W hW => hC W (List.mem_cons_of_mem V hW)) with ⟨U2, hU2o, hU2x, hU2d⟩
      refine ⟨fun z => U1 z ∧ U2 z, T.isOpen_inter hU1o hU2o, ⟨hU1x, hU2x⟩, ?_⟩
      intro W hW z ⟨⟨h1, h2⟩, hWz⟩
      rcases List.mem_cons.mp hW with rfl | hWr
      · exact hU1d z ⟨h1, hWz⟩
      · exact hU2d W hWr z ⟨h2, hWz⟩
  rcases hInter L hLC with ⟨U, hUo, hUx, hUdisj⟩
  let W : X → Prop := fun z => ∃ V, V ∈ L ∧ V z
  have hWo : T.IsOpen W := T.isOpen_sUnion (S := fun V => V ∈ L) (fun V hV => (hLC V hV).1)
  refine ⟨U, W, hUo, hWo, hUx, hLcov, ?_⟩
  rintro z ⟨hUz, V, hVL, hVz⟩
  exact hUdisj V hVL z ⟨hUz, hVz⟩

private lemma isClosed_image_of_compact_hausdorff {U X : Type}
    {TU : TopSpace U} {TX : TopSpace X} {φ : U → X}
    (hComp : IsCompact TU) (hHaus : IsHausdorff TX) (hCont : Continuous TU TX φ)
    {M : U → Prop} (hM : IsClosed TU M) :
    IsClosed TX (fun x => ∃ u, M u ∧ φ u = x) := by
  let img : X → Prop := fun x => ∃ u, M u ∧ φ u = x
  have hPoint : ∀ x, ¬ img x → ∃ W : X → Prop, TX.IsOpen W ∧ W x ∧ ∀ y, img y → ¬ W y := by
    intro x hx
    let C : (U → Prop) → Prop := fun A =>
      TU.IsOpen A ∧ ∃ W : X → Prop, TX.IsOpen W ∧ W x ∧ ∀ u, A u → ¬ W (φ u)
    have hCov : ∀ u, M u → ∃ A, C A ∧ A u := by
      intro u hu
      have hne : x ≠ φ u := fun heq => hx ⟨u, hu, heq.symm⟩
      rcases hHaus x (φ u) hne with ⟨W, V, hWo, hVo, hWx, hVu, hdisj⟩
      refine ⟨fun v => V (φ v), ⟨hCont V hVo, W, hWo, hWx, fun v hv hWv => hdisj (φ v) ⟨hWv, hv⟩⟩, hVu⟩
    rcases isCompact_closed hComp hM C (fun _ h => h.1) hCov with ⟨L, hLC, hLcov⟩
    have hInter : ∀ (L : List (U → Prop)), (∀ A, A ∈ L → C A) →
        ∃ W : X → Prop, TX.IsOpen W ∧ W x ∧ ∀ A, A ∈ L → ∀ u, A u → ¬ W (φ u) := by
      intro L
      induction L with
      | nil =>
        intro _
        exact ⟨fun _ => True, TX.isOpen_univ, trivial, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons A rest ih =>
        intro hC
        rcases hC A (List.mem_cons_self ..) with ⟨_, W1, hW1o, hW1x, hW1d⟩
        rcases ih (fun B hB => hC B (List.mem_cons_of_mem A hB)) with ⟨W2, hW2o, hW2x, hW2d⟩
        refine ⟨fun z => W1 z ∧ W2 z, TX.isOpen_inter hW1o hW2o, ⟨hW1x, hW2x⟩, ?_⟩
        intro B hB u hBu ⟨h1, h2⟩
        rcases List.mem_cons.mp hB with rfl | hBr
        · exact hW1d u hBu h1
        · exact hW2d B hBr u hBu h2
    rcases hInter L hLC with ⟨W, hWo, hWx, hWdisj⟩
    refine ⟨W, hWo, hWx, ?_⟩
    rintro y ⟨u, huM, rfl⟩ hWu
    rcases hLcov u huM with ⟨A, hAL, hAu⟩
    exact hWdisj A hAL u hAu hWu
  apply isOpen_ext TX (TX.isOpen_sUnion (S := fun W => TX.IsOpen W ∧ ∀ y, img y → ¬ W y) (fun _ h => h.1))
  intro x
  constructor
  · rintro ⟨W, ⟨_, hWdisj⟩, hWx⟩ hx
    exact hWdisj x hx hWx
  · intro hx
    rcases hPoint x hx with ⟨W, hWo, hWx, hWdisj⟩
    exact ⟨W, ⟨hWo, hWdisj⟩, hWx⟩

-- ============================================================================
-- 2. Part 1: ZF Existence of Minimal Sets on Second-Countable Compact Spaces
-- ============================================================================

private def elimOpen {X : Type} (f : X → X) (B : Nat → X → Prop) : Nat → X → Prop
  | 0 => fun _ => False
  | n + 1 => fun x =>
      elimOpen f B n x ∨
      ((∃ y, ¬ elimOpen f B n y ∧ ∀ k, ¬ B n (iter f k y)) ∧ ∃ k, B n (iter f k x))

private lemma elimOpen_isOpen {X : Type} {T : TopSpace X} {f : X → X}
    (hf : Continuous T T f) {B : Nat → X → Prop} (hB : ∀ n, T.IsOpen (B n)) :
    ∀ n, T.IsOpen (elimOpen f B n) := by
  intro n
  induction n with
  | zero => exact isOpen_empty T
  | succ n ih =>
    apply isOpen_union T ih
    apply isOpen_and_prop T
    apply isOpen_iUnion T
    intro k
    exact continuous_iter hf k (B n) (hB n)

private lemma elimOpen_inv {X : Type} {f : X → X} {B : Nat → X → Prop} :
    ∀ n x, elimOpen f B n (f x) → elimOpen f B n x := by
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro x h
    rcases h with h1 | ⟨hP, k, hk⟩
    · exact Or.inl (ih x h1)
    · refine Or.inr ⟨hP, k + 1, ?_⟩
      rw [iter_succ_comm] at hk
      exact hk

private lemma elimOpen_mono {X : Type} {f : X → X} {B : Nat → X → Prop}
    {m n : Nat} (hmn : m ≤ n) {x : X} (hx : elimOpen f B m x) : elimOpen f B n x := by
  induction hmn with
  | refl => exact hx
  | step _ ih => exact Or.inl ih

private lemma elimOpen_proper {X : Type} (hNe : Nonempty X) {f : X → X} {B : Nat → X → Prop} :
    ∀ n, ¬ ∀ x, elimOpen f B n x := by
  intro n
  induction n with
  | zero =>
    intro hall
    rcases hNe with ⟨x⟩
    exact hall x
  | succ n ih =>
    intro hall
    apply ih
    intro x
    rcases hall x with hx | ⟨⟨y, hyO, hyB⟩, _⟩
    · exact hx
    · rcases hall y with hy1 | ⟨_, k, hk⟩
      · exact False.elim (hyO hy1)
      · exact False.elim (hyB k hk)

private lemma part1_secondCountable_minimal :
    ∀ (X : Type) (T : TopSpace X) (f : X → X),
      Nonempty X → IsCompact T → IsSecondCountable T → Continuous T T f →
      ∃ M : X → Prop, IsMinimal T f M := by
  intro X T f hNe hComp ⟨B, hBopen, hBbasis⟩ hf
  let O := elimOpen f B
  let M : X → Prop := fun x => ∀ n, ¬ O n x
  have hMne : ∃ x, M x := by
    apply Classical.byContradiction
    intro hEmpty
    have hCov : ∀ x, ∃ U, (∃ n, U = O n) ∧ U x := by
      intro x
      have hx : ¬ ∀ n, ¬ O n x := fun hx => hEmpty ⟨x, hx⟩
      rcases Classical.not_forall.mp hx with ⟨n, hn⟩
      exact ⟨O n, ⟨n, rfl⟩, Classical.not_not.mp hn⟩
    rcases hComp (fun U => ∃ n, U = O n) (by rintro _ ⟨n, rfl⟩; exact elimOpen_isOpen hf hBopen n) hCov with
      ⟨L, hLC, hLcov⟩
    have hMax : ∀ (L : List (X → Prop)), (∀ U, U ∈ L → ∃ n, U = O n) →
        ∃ N, ∀ U, U ∈ L → ∀ x, U x → O N x := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons U rest ih =>
        intro hU
        rcases hU U (List.mem_cons_self ..) with ⟨n, rfl⟩
        rcases ih (fun V hV => hU V (List.mem_cons_of_mem _ hV)) with ⟨N, hN⟩
        refine ⟨Nat.max n N, ?_⟩
        intro V hV x hVx
        rcases List.mem_cons.mp hV with rfl | hVr
        · exact elimOpen_mono (Nat.le_max_left n N) hVx
        · exact elimOpen_mono (Nat.le_max_right n N) (hN V hVr x hVx)
    rcases hMax L hLC with ⟨N, hN⟩
    apply elimOpen_proper hNe N
    intro x
    rcases hLcov x with ⟨U, hUL, hUx⟩
    exact hN U hUL x hUx
  have hMclosed : IsClosed T M := by
    apply isOpen_ext T (isOpen_iUnion T (fun n => elimOpen_isOpen hf hBopen n))
    intro x
    constructor
    · rintro ⟨n, hn⟩ hM
      exact hM n hn
    · intro hnotM
      rcases Classical.not_forall.mp hnotM with ⟨n, hn⟩
      exact ⟨n, Classical.not_not.mp hn⟩
  have hMinv : IsInvariant f M :=
    fun x hx n hfx => hx n (elimOpen_inv n x hfx)
  refine ⟨M, hMne, hMclosed, hMinv, ?_⟩
  intro F ⟨y, hyF⟩ hFclosed hFinv hFsub x hxM
  apply Classical.byContradiction
  intro hxnotF
  rcases hBbasis (fun z => ¬ F z) hFclosed x hxnotF with ⟨n, hBnx, hBnsub⟩
  have hPn : ∃ z, ¬ O n z ∧ ∀ k, ¬ B n (iter f k z) :=
    ⟨y, hFsub y hyF n, fun k hBk => hBnsub (iter f k y) hBk (isInvariant_iter hFinv k hyF)⟩
  have hOn1 : O (n + 1) x := Or.inr ⟨hPn, 0, hBnx⟩
  exact hxM (n + 1) hOn1

-- ============================================================================
-- 3. Part 2: Birkhoff Equivalence (Minimal Sets <-> Almost Periodic Points)
-- ============================================================================

private lemma minimal_implies_almostPeriodic {X : Type} {T : TopSpace X} {f : X → X}
    (hComp : IsCompact T) (hf : Continuous T T f)
    {M : X → Prop} (hMin : IsMinimal T f M) {x : X} (hxM : M x) :
    IsAlmostPeriodic T f x := by
  intro U hUo hUx
  rcases hMin with ⟨_, hMclosed, hMinv, hMmin⟩
  let V : X → Prop := fun z => ∃ k : Nat, U (iter f k z)
  have hVo : T.IsOpen V := isOpen_iUnion T (fun k => continuous_iter hf k U hUo)
  let F : X → Prop := fun z => M z ∧ ¬ V z
  have hFclosed : IsClosed T F := isClosed_inter T hMclosed (by
    apply isOpen_ext T hVo
    intro z
    exact ⟨fun hv h => h hv, fun h => Classical.not_not.mp h⟩)
  have hFinv : IsInvariant f F := by
    intro z ⟨hzM, hzV⟩
    refine ⟨hMinv z hzM, ?_⟩
    rintro ⟨k, hk⟩
    apply hzV
    refine ⟨k + 1, ?_⟩
    rw [iter_succ_comm] at hk
    exact hk
  have hMcov : ∀ z, M z → ∃ W, (∃ k : Nat, W = fun w => U (iter f k w)) ∧ W z := by
    intro z hzM
    have hVz : V z := by
      apply Classical.byContradiction
      intro hnotV
      have hMsubF := hMmin F ⟨z, hzM, hnotV⟩ hFclosed hFinv (fun _ h => h.1)
      exact (hMsubF x hxM).2 ⟨0, hUx⟩
    rcases hVz with ⟨k, hk⟩
    exact ⟨fun w => U (iter f k w), ⟨k, rfl⟩, hk⟩
  rcases isCompact_closed hComp hMclosed (fun W => ∃ k : Nat, W = fun w => U (iter f k w))
      (by rintro _ ⟨k, rfl⟩; exact continuous_iter hf k U hUo) hMcov with ⟨L, hLC, hLcov⟩
  have hBound : ∀ (L : List (X → Prop)), (∀ W, W ∈ L → ∃ k : Nat, W = fun w => U (iter f k w)) →
      ∃ N : Nat, ∀ W, W ∈ L → ∀ z, W z → ∃ j, j ≤ N ∧ U (iter f j z) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons W rest ih =>
      intro hW
      rcases hW W (List.mem_cons_self ..) with ⟨k, rfl⟩
      rcases ih (fun A hA => hW A (List.mem_cons_of_mem _ hA)) with ⟨N, hN⟩
      refine ⟨Nat.max k N, ?_⟩
      intro A hA z hAz
      rcases List.mem_cons.mp hA with rfl | hAr
      · exact ⟨k, Nat.le_max_left k N, hAz⟩
      · rcases hN A hAr z hAz with ⟨j, hjN, hjU⟩
        exact ⟨j, Nat.le_trans hjN (Nat.le_max_right k N), hjU⟩
  rcases hBound L hLC with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro m
  have hmM : M (iter f m x) := isInvariant_iter hMinv m hxM
  rcases hLcov (iter f m x) hmM with ⟨W, hWL, hWm⟩
  rcases hN W hWL (iter f m x) hWm with ⟨j, hjN, hjU⟩
  refine ⟨j, hjN, ?_⟩
  rw [iter_add]
  exact hjU

private lemma almostPeriodic_implies_minimal_orbitClosure {X : Type} {T : TopSpace X} {f : X → X}
    (hComp : IsCompact T) (hHaus : IsHausdorff T) (hf : Continuous T T f)
    {x : X} (hAP : IsAlmostPeriodic T f x) :
    IsMinimal T f (OrbitClosure T f x) := by
  let M := OrbitClosure T f x
  have hxM : M x := fun U _ hUx => ⟨0, hUx⟩
  have hMclosed : IsClosed T M := by
    apply isOpen_ext T (T.isOpen_sUnion (S := fun U => T.IsOpen U ∧ ∀ k, ¬ U (iter f k x)) (fun _ h => h.1))
    intro y
    constructor
    · rintro ⟨U, ⟨hUo, hUdisj⟩, hUy⟩ hMy
      rcases hMy U hUo hUy with ⟨k, hk⟩
      exact hUdisj k hk
    · intro hnotMy
      have h1 : ∃ U, ¬ (T.IsOpen U → U y → ∃ k, U (iter f k x)) := Classical.not_forall.mp hnotMy
      rcases h1 with ⟨U, hU⟩
      have hUo : T.IsOpen U := Classical.byContradiction (fun h => hU (fun ho => False.elim (h ho)))
      have hUy : U y := Classical.byContradiction (fun h => hU (fun _ hy => False.elim (h hy)))
      have hUdisj : ∀ k, ¬ U (iter f k x) := fun k hk => hU (fun _ _ => ⟨k, hk⟩)
      exact ⟨U, ⟨hUo, hUdisj⟩, hUy⟩
  have hMinv : IsInvariant f M := by
    intro y hyM U hUo hUfy
    rcases hyM (fun z => U (f z)) (hf U hUo) hUfy with ⟨k, hk⟩
    exact ⟨k + 1, hk⟩
  refine ⟨⟨x, hxM⟩, hMclosed, hMinv, ?_⟩
  intro F ⟨y, hyF⟩ hFclosed hFinv hFsub
  have hxF : F x := by
    apply Classical.byContradiction
    intro hxnotF
    rcases isRegular_of_compact_hausdorff hComp hHaus hFclosed hxnotF with
      ⟨U, W, hUo, hWo, hUx, hFsubW, hdisj⟩
    rcases hAP U hUo hUx with ⟨N, hN⟩
    have hGopen : ∀ n : Nat, T.IsOpen (fun z => ∀ j, j ≤ n → W (iter f j z)) := by
      intro n
      induction n with
      | zero =>
        apply isOpen_ext T hWo
        intro z
        exact ⟨fun hz j hj => by cases Nat.eq_zero_of_le_zero hj; exact hz, fun h => h 0 (Nat.le_refl 0)⟩
      | succ n ih =>
        apply isOpen_ext T (T.isOpen_inter ih (continuous_iter hf (n + 1) W hWo))
        intro z
        constructor
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | hlt
          · exact h2
          · exact h1 j (Nat.le_of_lt_succ hlt)
        · intro h
          exact ⟨fun j hj => h j (Nat.le_succ_of_le hj), h (n + 1) (Nat.le_refl _)⟩
    let G : X → Prop := fun z => ∀ j, j ≤ N → W (iter f j z)
    have hGy : G y := fun j _ => hFsubW _ (isInvariant_iter hFinv j hyF)
    rcases hFsub y hyF G (hGopen N) hGy with ⟨m, hmG⟩
    rcases hN m with ⟨j, hjN, hjU⟩
    have hjW : W (iter f (m + j) x) := by
      rw [iter_add]
      exact hmG j hjN
    exact hdisj (iter f (m + j) x) ⟨hjU, hjW⟩
  intro z hzM
  apply Classical.byContradiction
  intro hznotF
  rcases hzM (fun w => ¬ F w) hFclosed hznotF with ⟨k, hk⟩
  exact hk (isInvariant_iter hFinv k hxF)

-- ============================================================================
-- 4. Part 3: Universal Minimal System Reduction
-- ============================================================================

private lemma part3_universal_reduction :
    ∀ (U : Type) (TU : TopSpace U) (σ : U → U) (u₀ : U),
      IsCompact TU → Continuous TU TU σ →
      (∀ (X : Type) (TX : TopSpace X) (f : X → X) (x₀ : X),
        IsCompact TX → IsHausdorff TX → Continuous TX TX f →
        ∃ φ : U → X, Continuous TU TX φ ∧ φ u₀ = x₀ ∧ ∀ u, φ (σ u) = f (φ u)) →
      (∃ M : U → Prop, IsMinimal TU σ M) →
      ∀ (X : Type) (TX : TopSpace X) (f : X → X),
        Nonempty X → IsCompact TX → IsHausdorff TX → Continuous TX TX f →
        ∃ M : X → Prop, IsMinimal TX f M := by
  intro U TU σ u₀ hCompU _ hUniv ⟨MU, ⟨u1, hu1⟩, hMUclosed, hMUinv, hMUmin⟩ X TX f ⟨x₀⟩ hCompX hHausX hf
  rcases hUniv X TX f x₀ hCompX hHausX hf with ⟨φ, hφCont, _, hφEquiv⟩
  let MX : X → Prop := fun x => ∃ u, MU u ∧ φ u = x
  have hMXne : ∃ x, MX x := ⟨φ u1, u1, hu1, rfl⟩
  have hMXclosed : IsClosed TX MX :=
    isClosed_image_of_compact_hausdorff hCompU hHausX hφCont hMUclosed
  have hMXinv : IsInvariant f MX := by
    rintro x ⟨u, huM, rfl⟩
    exact ⟨σ u, hMUinv u huM, hφEquiv u⟩
  refine ⟨MX, hMXne, hMXclosed, hMXinv, ?_⟩
  intro F ⟨y, hyF⟩ hFclosed hFinv hFsub
  rcases hFsub y hyF with ⟨u2, hu2M, hu2eq⟩
  let M' : U → Prop := fun u => MU u ∧ F (φ u)
  have hM'ne : ∃ u, M' u := ⟨u2, hu2M, hu2eq.symm ▸ hyF⟩
  have hM'closed : IsClosed TU M' := isClosed_inter TU hMUclosed (isClosed_preimage hφCont hFclosed)
  have hM'inv : IsInvariant σ M' := by
    intro u ⟨huM, huF⟩
    refine ⟨hMUinv u huM, ?_⟩
    rw [hφEquiv u]
    exact hFinv (φ u) huF
  have hMUsubM' := hMUmin M' hM'ne hM'closed hM'inv (fun _ h => h.1)
  rintro x ⟨u, huM, rfl⟩
  exact (hMUsubM' u huM).2

-- ============================================================================
-- 5. Part 4: Cantor Space, Dyadic Odometer, and Discrete Nat Witnesses
-- ============================================================================

private lemma cantor_uncountable :
    ¬ ∃ g : Nat → CantorPt, ∀ x : CantorPt, ∃ n, g n = x := by
  rintro ⟨g, hg⟩
  let d : CantorPt := fun n => !(g n n)
  rcases hg d with ⟨n, hn⟩
  have h := congrArg (fun f => f n) hn
  dsimp [d] at h
  cases hgn : g n n <;> rw [hgn] at h <;> cases h

private def prefixOf (x : CantorPt) : Nat → List Bool
  | 0 => []
  | n + 1 => prefixOf x n ++ [x n]

private lemma prefixOf_length (x : CantorPt) (n : Nat) : (prefixOf x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

private lemma prefixOf_getElem (x : CantorPt) (n i : Nat) (hi : i < (prefixOf x n).length) :
    (prefixOf x n)[i] = x i := by
  induction n with
  | zero => simp [prefixOf] at hi
  | succ n ih =>
    have hlen : (prefixOf x n).length = n := prefixOf_length x n
    simp only [prefixOf] at hi ⊢
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by rw [List.length_append, hlen] at hi; exact hi)) with hlt | rfl
    · rw [List.getElem_append_left (by omega)]
      exact ih (by omega)
    · rw [List.getElem_append_right (by omega)]
      simp [hlen]

private lemma cyl_prefixOf_self (x : CantorPt) (n : Nat) : Cyl (prefixOf x n) x :=
  fun i hi => (prefixOf_getElem x n i hi).symm

private lemma cyl_isOpen (l : List Bool) : cantorTop.IsOpen (Cyl l) :=
  fun _ hx => ⟨l, hx, fun _ hy => hy⟩

private lemma cantor_hausdorff : IsHausdorff cantorTop := by
  intro x y hne
  have hdiff : ∃ n, x n ≠ y n := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext n
    apply Classical.byContradiction
    intro hne'
    exact hall ⟨n, hne'⟩
  rcases hdiff with ⟨n, hn⟩
  refine ⟨Cyl (prefixOf x (n + 1)), Cyl (prefixOf y (n + 1)),
    cyl_isOpen _, cyl_isOpen _, cyl_prefixOf_self x (n + 1), cyl_prefixOf_self y (n + 1), ?_⟩
  intro z ⟨hzx, hzy⟩
  have hx' : z n = x n := by
    have h1 := hzx n (by rw [prefixOf_length]; omega)
    rw [prefixOf_getElem] at h1
    exact h1
  have hy' : z n = y n := by
    have h1 := hzy n (by rw [prefixOf_length]; omega)
    rw [prefixOf_getElem] at h1
    exact h1
  exact hn (hx'.symm.trans hy')

-- Explicit bijection encoding List Bool into Nat for second countability of Cantor space.
private def encodeList : List Bool → Nat
  | [] => 0
  | false :: l => 2 * encodeList l + 1
  | true :: l => 2 * encodeList l + 2

private def decodeList : Nat → List Bool
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then false :: decodeList (n / 2)
    else true :: decodeList (n / 2)
termination_by n => n

private lemma decodeList_encodeList (l : List Bool) : decodeList (encodeList l) = l := by
  induction l with
  | nil => simp [encodeList, decodeList]
  | cons b l ih =>
    cases b
    · unfold encodeList
      rw [decodeList]
      have hmod : (2 * encodeList l) % 2 = 0 := by omega
      have hdiv : (2 * encodeList l) / 2 = encodeList l := by omega
      simp [hmod, hdiv, ih]
    · unfold encodeList
      rw [decodeList]
      have hdiv : (2 * encodeList l + 1) / 2 = encodeList l := by omega
      simp [hdiv, ih]

private lemma cantor_secondCountable : IsSecondCountable cantorTop := by
  refine ⟨fun n => Cyl (decodeList n), fun n => cyl_isOpen (decodeList n), ?_⟩
  intro U hUo x hUx
  rcases hUo x hUx with ⟨l, hlx, hlsub⟩
  refine ⟨encodeList l, ?_, ?_⟩
  · dsimp only; rw [decodeList_encodeList]; exact hlx
  · intro y hy; rw [decodeList_encodeList] at hy; exact hlsub y hy

private lemma cyl_split (l : List Bool) (x : CantorPt) (hx : Cyl l x) :
    Cyl (l ++ [false]) x ∨ Cyl (l ++ [true]) x := by
  cases hxn : x l.length
  · left
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hx i hlt
    · rw [List.getElem_append_right (Nat.le_refl _)]; simp [hxn]
  · right
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [List.getElem_append_left hlt]; exact hx i hlt
    · rw [List.getElem_append_right (Nat.le_refl _)]; simp [hxn]

private lemma cantor_compact : IsCompact cantorTop := by
  intro C hOpen hCov
  apply Classical.byContradiction
  intro hNoFin
  let Covered (l : List Bool) : Prop :=
    ∃ L : List (CantorPt → Prop), (∀ U, U ∈ L → C U) ∧ (∀ x, Cyl l x → ∃ U, U ∈ L ∧ U x)
  have hUncovNil : ¬ Covered [] := by
    rintro ⟨L, hLC, hLcov⟩
    exact hNoFin ⟨L, hLC, fun x => hLcov x (fun _ hi => False.elim (Nat.not_lt_zero _ hi))⟩
  have hSplit : ∀ l, ¬ Covered l → ¬ Covered (l ++ [false]) ∨ ¬ Covered (l ++ [true]) := by
    intro l hl
    apply Classical.byContradiction
    intro hboth
    have h0 : Covered (l ++ [false]) := Classical.byContradiction (fun h => hboth (Or.inl h))
    have h1 : Covered (l ++ [true]) := Classical.byContradiction (fun h => hboth (Or.inr h))
    rcases h0 with ⟨L0, hL0C, hL0cov⟩
    rcases h1 with ⟨L1, hL1C, hL1cov⟩
    apply hl
    refine ⟨L0 ++ L1, ?_, ?_⟩
    · intro U hU
      rcases List.mem_append.mp hU with h | h
      · exact hL0C U h
      · exact hL1C U h
    · intro x hx
      rcases cyl_split l x hx with hx0 | hx1
      · rcases hL0cov x hx0 with ⟨U, hU, hUx⟩
        exact ⟨U, List.mem_append_left L1 hU, hUx⟩
      · rcases hL1cov x hx1 with ⟨U, hU, hUx⟩
        exact ⟨U, List.mem_append_right L0 hU, hUx⟩
  let : DecidablePred (fun l => ¬ Covered l) := fun _ => Classical.propDecidable _
  let pref : Nat → List Bool := Nat.rec [] (fun _ p => if ¬ Covered (p ++ [false]) then p ++ [false] else p ++ [true])
  have hPrefLen : ∀ n, (pref n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (if ¬ Covered (pref n ++ [false]) then pref n ++ [false] else pref n ++ [true]).length = n + 1
      split <;> simp [ih]
  have hPrefUncov : ∀ n, ¬ Covered (pref n) := by
    intro n
    induction n with
    | zero => exact hUncovNil
    | succ n ih =>
      change ¬ Covered (if ¬ Covered (pref n ++ [false]) then pref n ++ [false] else pref n ++ [true])
      split
      · assumption
      · next h =>
        rcases hSplit (pref n) ih with h0 | h1
        · exact False.elim (h h0)
        · exact h1
  have hPrefStep : ∀ n i (hi : i < (pref n).length),
      (pref (n + 1))[i]'(by have h1 := hPrefLen (n + 1); have h2 := hPrefLen n; omega) = (pref n)[i] := by
    intro n i hi
    change (if ¬ Covered (pref n ++ [false]) then pref n ++ [false] else pref n ++ [true])[i]'_ = (pref n)[i]
    split
    · exact List.getElem_append_left hi
    · exact List.getElem_append_left hi
  have hPrefMono : ∀ n m (hnm : n ≤ m) i (hi : i < (pref n).length),
      (pref m)[i]'(by have h1 := hPrefLen m; have h2 := hPrefLen n; omega) = (pref n)[i] := by
    intro n m hnm
    induction hnm with
    | refl => intro _ _; rfl
    | @step m' hle ih =>
      intro i hi
      rw [hPrefStep m' i (by have h1 := hPrefLen m'; have h2 := hPrefLen n; have h3 : n ≤ m' := hle; omega)]
      exact ih i hi
  let x : CantorPt := fun n => (pref (n + 1))[n]'(by have h1 := hPrefLen (n + 1); omega)
  have hxCyl : ∀ n, Cyl (pref n) x := by
    intro n i hi
    have hi' : i < n := by have h1 := hPrefLen n; omega
    change (pref (i + 1))[i]'_ = (pref n)[i]
    exact (hPrefMono (i + 1) n hi' i (by have h1 := hPrefLen (i + 1); omega)).symm
  rcases hCov x with ⟨U, hUC, hUx⟩
  rcases hOpen U hUC x hUx with ⟨l, hlx, hlsub⟩
  have hEq : pref l.length = l := by
    apply List.ext_getElem
    · exact hPrefLen l.length
    · intro i h1 h2
      rw [← hxCyl l.length i h1, hlx i h2]
  apply hPrefUncov l.length
  refine ⟨[U], fun V hV => by rcases List.mem_singleton.mp hV with rfl; exact hUC, ?_⟩
  intro y hy
  rw [hEq] at hy
  exact ⟨U, List.mem_singleton_self U, hlsub y hy⟩

-- Dyadic odometer arithmetic via value modulo 2^n.
private def valMod (x : CantorPt) : Nat → Nat
  | 0 => 0
  | n + 1 => valMod x n + if x n then 2 ^ n else 0

private lemma valMod_lt (x : CantorPt) (n : Nat) : valMod x n < 2 ^ n := by
  induction n with
  | zero => simp [valMod]
  | succ n ih =>
    simp only [valMod, Nat.pow_succ]
    cases x n <;> simp <;> omega

private lemma allTrueBelow_iff (x : CantorPt) (n : Nat) :
    allTrueBelow x n = true ↔ ∀ i, i < n → x i = true := by
  induction n with
  | zero => simp [allTrueBelow]
  | succ n ih =>
    simp only [allTrueBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

private lemma allTrueBelow_eq_valMod (x : CantorPt) (n : Nat) :
    allTrueBelow x n = true ↔ valMod x n + 1 = 2 ^ n := by
  induction n with
  | zero => simp [allTrueBelow, valMod]
  | succ n ih =>
    have hlt := valMod_lt x n
    simp only [allTrueBelow, Bool.and_eq_true, ih, valMod, Nat.pow_succ]
    cases hxn : x n <;> simp <;> omega

private lemma valMod_odometer (x : CantorPt) (n : Nat) :
    valMod (dyadicOdometer x) n = (valMod x n + 1) % 2 ^ n := by
  induction n with
  | zero => simp [valMod]
  | succ n ih =>
    have hlt := valMod_lt x n
    have hAtb := allTrueBelow_eq_valMod x n
    simp only [valMod, ih, dyadicOdometer]
    rcases Bool.eq_false_or_eq_true (allTrueBelow x n) with hat | hat
    · have heq : valMod x n + 1 = 2 ^ n := hAtb.mp hat
      simp only [hat, ↓reduceIte, heq, Nat.mod_self, Nat.zero_add, Nat.pow_succ]
      cases x n
      · simp
        have h1 : valMod x n + 1 < 2 ^ n * 2 := by omega
        rw [Nat.mod_eq_of_lt h1]
        omega
      · simp
        have h2 : valMod x n + 2 ^ n + 1 = 2 ^ n * 2 := by omega
        rw [h2, Nat.mod_self]
    · have hne : valMod x n + 1 ≠ 2 ^ n := fun heq => by
        have := hAtb.mpr heq; rw [hat] at this; cases this
      have hlt1 : valMod x n + 1 < 2 ^ n := by omega
      simp only [hat, Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]
      cases x n
      · simp
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
      · simp
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
        omega

private lemma valMod_iter_odometer (x : CantorPt) (k n : Nat) :
    valMod (iter dyadicOdometer k x) n = (valMod x n + k) % 2 ^ n := by
  induction k with
  | zero =>
    simp [iter, Nat.mod_eq_of_lt (valMod_lt x n)]
  | succ k ih =>
    simp only [iter, valMod_odometer, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h : valMod x n + k + 1 = valMod x n + (k + 1) := by omega
    rw [h]

private lemma valMod_eq_iff (x y : CantorPt) (n : Nat) :
    valMod x n = valMod y n ↔ ∀ i, i < n → x i = y i := by
  induction n with
  | zero => simp [valMod]
  | succ n ih =>
    have hx := valMod_lt x n
    have hy := valMod_lt y n
    simp only [valMod]
    constructor
    · intro heq
      have hxn : x n = y n := by
        cases h1 : x n <;> cases h2 : y n <;> simp [h1, h2] at heq ⊢ <;> omega
      have hprev : valMod x n = valMod y n := by
        rw [hxn] at heq; cases y n <;> simp at heq <;> omega
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact (ih.mp hprev) i hlt
      · exact hxn
    · intro hall
      have hprev : valMod x n = valMod y n := ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      have hxn : x n = y n := hall n (Nat.lt_succ_self n)
      rw [hprev, hxn]

private lemma allTrueBelow_congr {x y : CantorPt} {n : Nat}
    (h : ∀ i, i < n → x i = y i) : allTrueBelow x n = allTrueBelow y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allTrueBelow, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma dyadicOdometer_continuous : Continuous cantorTop cantorTop dyadicOdometer := by
  intro U hUo x hUx
  rcases hUo (dyadicOdometer x) hUx with ⟨l, hlx, hlsub⟩
  refine ⟨prefixOf x l.length, cyl_prefixOf_self x l.length, ?_⟩
  intro y hy
  apply hlsub
  intro i hi
  have hagree : ∀ j, j < l.length → y j = x j := by
    intro j hj
    have h1 := hy j (by rw [prefixOf_length]; exact hj)
    rw [prefixOf_getElem] at h1
    exact h1
  have h1 : dyadicOdometer y i = dyadicOdometer x i := by
    unfold dyadicOdometer
    rw [allTrueBelow_congr (fun j hj => hagree j (Nat.lt_trans hj hi)), hagree i hi]
  rw [h1]
  exact hlx i hi

private lemma lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    omega

private lemma dyadicOdometer_no_periodic (x : CantorPt) (k : Nat) (hk : 0 < k) :
    iter dyadicOdometer k x ≠ x := by
  intro heq
  have hv := congrArg (fun z => valMod z k) heq
  rw [valMod_iter_odometer] at hv
  have hx := valMod_lt x k
  have hklt := lt_two_pow k
  have hcase : (valMod x k + k) % 2 ^ k = valMod x k := hv
  rcases Nat.lt_or_ge (valMod x k + k) (2 ^ k) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hcase; omega
  · have hlt2 : valMod x k + k - 2 ^ k < 2 ^ k := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at hcase
    omega

private lemma dyadicOdometer_minimal : IsMinimal cantorTop dyadicOdometer (fun _ => True) := by
  refine ⟨⟨fun _ => false, trivial⟩, isOpen_ext cantorTop (isOpen_empty cantorTop) (fun _ => ⟨False.elim, fun h => h trivial⟩), fun _ _ => trivial, ?_⟩
  intro F ⟨x, hxF⟩ hFclosed hFinv _ y _
  apply Classical.byContradiction
  intro hynotF
  rcases hFclosed y hynotF with ⟨l, hly, hlsub⟩
  let n := l.length
  let k := (2 ^ n + valMod y n - valMod x n) % 2 ^ n
  have hx := valMod_lt x n
  have hy := valMod_lt y n
  have hval : valMod (iter dyadicOdometer k x) n = valMod y n := by
    rw [valMod_iter_odometer]
    dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : valMod x n + (2 ^ n + valMod y n - valMod x n) = valMod y n + 2 ^ n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  have hagree := (valMod_eq_iff (iter dyadicOdometer k x) y n).mp hval
  have hcyl : Cyl l (iter dyadicOdometer k x) := fun i hi => by
    rw [hagree i hi]; exact hly i hi
  exact hlsub _ hcyl (isInvariant_iter hFinv k hxF)

private lemma discreteNat_witness :
    IsHausdorff discreteNatTop ∧ IsSecondCountable discreteNatTop ∧
    Continuous discreteNatTop discreteNatTop Nat.succ ∧
    ¬ ∃ M : Nat → Prop, IsMinimal discreteNatTop Nat.succ M := by
  refine ⟨?_, ?_, fun _ _ => trivial, ?_⟩
  · intro x y hne
    exact ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
      fun _ ⟨h1, h2⟩ => hne (h1.symm.trans h2)⟩
  · refine ⟨fun n z => z = n, fun _ => trivial, ?_⟩
    intro U _ x hUx
    exact ⟨x, rfl, fun y hy => hy ▸ hUx⟩
  · rintro ⟨M, ⟨m, hmM⟩, _, hMinv, hMmin⟩
    let F : Nat → Prop := fun k => M k ∧ m + 1 ≤ k
    have hFne : ∃ k, F k := ⟨m + 1, hMinv m hmM, Nat.le_refl _⟩
    have hFinv : IsInvariant Nat.succ F := fun k ⟨hkM, hkle⟩ => ⟨hMinv k hkM, Nat.le_succ_of_le hkle⟩
    have hMsubF := hMmin F hFne trivial hFinv (fun _ h => h.1)
    have hmF := hMsubF m hmM
    omega

-- ============================================================================
-- 6. Main Theorem Assembly
-- ============================================================================

theorem main_proof :
    (∀ (X : Type) (T : TopSpace X) (f : X → X),
      Nonempty X → IsCompact T → IsSecondCountable T → Continuous T T f →
      ∃ M : X → Prop, IsMinimal T f M) ∧
    (∀ (X : Type) (T : TopSpace X) (f : X → X),
      IsCompact T → Continuous T T f →
      (∀ M : X → Prop, IsMinimal T f M → ∀ x, M x → IsAlmostPeriodic T f x) ∧
      (IsHausdorff T → ∀ x : X, IsAlmostPeriodic T f x → IsMinimal T f (OrbitClosure T f x))) ∧
    (∀ (U : Type) (TU : TopSpace U) (σ : U → U) (u₀ : U),
      IsCompact TU → Continuous TU TU σ →
      (∀ (X : Type) (TX : TopSpace X) (f : X → X) (x₀ : X),
        IsCompact TX → IsHausdorff TX → Continuous TX TX f →
        ∃ φ : U → X, Continuous TU TX φ ∧ φ u₀ = x₀ ∧ ∀ u, φ (σ u) = f (φ u)) →
      (∃ M : U → Prop, IsMinimal TU σ M) →
      ∀ (X : Type) (TX : TopSpace X) (f : X → X),
        Nonempty X → IsCompact TX → IsHausdorff TX → Continuous TX TX f →
        ∃ M : X → Prop, IsMinimal TX f M) ∧
    ((¬ ∃ g : Nat → CantorPt, ∀ x : CantorPt, ∃ n, g n = x) ∧
      IsCompact cantorTop ∧ IsHausdorff cantorTop ∧ IsSecondCountable cantorTop ∧
      Continuous cantorTop cantorTop dyadicOdometer ∧
      (∀ x : CantorPt, ∀ k : Nat, 0 < k → iter dyadicOdometer k x ≠ x) ∧
      IsMinimal cantorTop dyadicOdometer (fun _ => True) ∧
      (IsHausdorff discreteNatTop ∧ IsSecondCountable discreteNatTop ∧
        Continuous discreteNatTop discreteNatTop Nat.succ ∧
        ¬ ∃ M : Nat → Prop, IsMinimal discreteNatTop Nat.succ M)) :=
  ⟨part1_secondCountable_minimal,
   fun _ _ _ hComp hf =>
     ⟨fun _ hMin _ hx => minimal_implies_almostPeriodic hComp hf hMin hx,
      fun hHaus _ hAP => almostPeriodic_implies_minimal_orbitClosure hComp hHaus hf hAP⟩,
   part3_universal_reduction,
   ⟨cantor_uncountable, cantor_compact, cantor_hausdorff, cantor_secondCountable,
    dyadicOdometer_continuous, dyadicOdometer_no_periodic, dyadicOdometer_minimal,
    discreteNat_witness⟩⟩

end OMA.S_mo_49500

theorem OMA.solution : type_of% @OMA.S_mo_49500.main :=
  OMA.S_mo_49500.main_proof
