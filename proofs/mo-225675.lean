import OMAStatements.S_mo_225675

open OMA.S_mo_225675

namespace OMA.P_mo_225675

/-! ### Part 1: Preorder & Quotient Partial Order on `Cu S` -/

private theorem cuntzLe_refl (S : CuSystem) (x : S.Carrier) : CuntzLe S x x :=
  fun s' hs' => ⟨s', hs', S.iso_refl s'⟩

private theorem cuntzLe_trans (S : CuSystem) {x y z : S.Carrier}
    (hxy : CuntzLe S x y) (hyz : CuntzLe S y z) : CuntzLe S x z := by
  intro s' hs'
  obtain ⟨t', ht', hst⟩ := hxy s' hs'
  obtain ⟨u', hu', htu⟩ := hyz t' ht'
  exact ⟨u', hu', S.iso_trans hst htu⟩

private theorem part1_partial_order (S : CuSystem) :
    (∀ x, CuntzLe S x x) ∧
    (∀ {x y z}, CuntzLe S x y → CuntzLe S y z → CuntzLe S x z) ∧
    (∀ q : Cu S, CuLe S q q) ∧
    (∀ {q1 q2 q3 : Cu S}, CuLe S q1 q2 → CuLe S q2 q3 → CuLe S q1 q3) ∧
    (∀ {q1 q2 : Cu S}, CuLe S q1 q2 → CuLe S q2 q1 → q1 = q2) := by
  refine ⟨cuntzLe_refl S, @cuntzLe_trans S, ?_, ?_, ?_⟩
  · intro q
    induction q using Quot.ind with
    | _ x => exact cuntzLe_refl S x
  · intro q1 q2 q3
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y =>
        induction q3 using Quot.ind with
        | _ z => exact fun hxy hyz => cuntzLe_trans S hxy hyz
  · intro q1 q2
    induction q1 using Quot.ind with
    | _ x =>
      induction q2 using Quot.ind with
      | _ y => exact fun hxy hyx => Quot.sound ⟨hxy, hyx⟩

/-! ### Part 2: Monotonicity, Composition & Strict Functoriality of `Cu` -/

private theorem cuMorphism_mono {A B : CuSystem} {F : A.Carrier → B.Carrier}
    (hF : IsCuMorphism A B F) {s t : A.Carrier} (hst : CuntzLe A s t) :
    CuntzLe B (F s) (F t) := by
  intro y hy
  obtain ⟨s', hs', hdom⟩ := hF.wb_cofinal s y hy
  obtain ⟨t', ht', hs't'⟩ := hst s' hs'
  have hFt' : B.wb (F t') (F t) := hF.map_wb ht'
  have hIso : B.iso (F s') (F t') := hF.map_iso hs't'
  rcases hdom with hywb | hyiso
  · exact ⟨y, B.wb_trans (B.wb_iso_right hywb hIso) hFt', B.iso_refl y⟩
  · exact ⟨F t', hFt', B.iso_trans hyiso hIso⟩

private theorem cuMorphism_comp {A B C : CuSystem}
    {F : A.Carrier → B.Carrier} {G : B.Carrier → C.Carrier}
    (hF : IsCuMorphism A B F) (hG : IsCuMorphism B C G) :
    IsCuMorphism A C (fun x => G (F x)) where
  map_iso h := hG.map_iso (hF.map_iso h)
  map_wb h := hG.map_wb (hF.map_wb h)
  wb_cofinal s z hz := by
    obtain ⟨y, hyFs, hzdom⟩ := hG.wb_cofinal (F s) z hz
    obtain ⟨s', hs's, hydom⟩ := hF.wb_cofinal s y hyFs
    refine ⟨s', hs's, ?_⟩
    rcases hzdom with hzwb | hziso
    · rcases hydom with hywb | hyiso
      · exact Or.inl (C.wb_trans hzwb (hG.map_wb hywb))
      · exact Or.inl (C.wb_iso_right hzwb (hG.map_iso hyiso))
    · rcases hydom with hywb | hyiso
      · exact Or.inl (C.wb_iso_left (C.iso_symm hziso) (hG.map_wb hywb))
      · exact Or.inr (C.iso_trans hziso (hG.map_iso hyiso))

private def liftCu {A B : CuSystem} (F : A.Carrier → B.Carrier)
    (hF : IsCuMorphism A B F) : Cu A → Cu B :=
  Quot.lift (fun s => cuMk B (F s))
    (fun _ _ ⟨h12, h21⟩ => Quot.sound ⟨cuMorphism_mono hF h12, cuMorphism_mono hF h21⟩)

private theorem liftCu_mono {A B : CuSystem} {F : A.Carrier → B.Carrier}
    (hF : IsCuMorphism A B F) {q1 q2 : Cu A} (h : CuLe A q1 q2) :
    CuLe B (liftCu F hF q1) (liftCu F hF q2) := by
  induction q1 using Quot.ind with
  | _ x =>
    induction q2 using Quot.ind with
    | _ y => exact cuMorphism_mono hF h

private theorem part2_functoriality (A B C : CuSystem)
    (F : A.Carrier → B.Carrier) (G : B.Carrier → C.Carrier)
    (hF : IsCuMorphism A B F) (hG : IsCuMorphism B C G) :
    IsCuMorphism A C (fun x => G (F x)) ∧
    (∃ (f : Cu A → Cu B) (g : Cu B → Cu C) (h : Cu A → Cu C),
      (∀ s, f (cuMk A s) = cuMk B (F s)) ∧
      (∀ {q1 q2}, CuLe A q1 q2 → CuLe B (f q1) (f q2)) ∧
      (∀ s, g (cuMk B s) = cuMk C (G s)) ∧
      (∀ {q1 q2}, CuLe B q1 q2 → CuLe C (g q1) (g q2)) ∧
      (∀ s, h (cuMk A s) = cuMk C (G (F s))) ∧
      (∀ q : Cu A, h q = g (f q))) := by
  have hGF : IsCuMorphism A C (fun x => G (F x)) := cuMorphism_comp hF hG
  refine ⟨hGF, liftCu F hF, liftCu G hG, liftCu (fun x => G (F x)) hGF,
    fun _ => rfl, @liftCu_mono A B F hF,
    fun _ => rfl, @liftCu_mono B C G hG,
    fun _ => rfl, ?_⟩
  intro q
  induction q using Quot.ind with
  | _ _ => rfl

/-! ### Part 3: Concrete Non-Degenerate Positive & Negative Witnesses -/

private def a0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
private def a1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
private def a2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
private def b3 : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

private theorem part3_witnesses :
    (cuMk cuSysA a0 ≠ cuMk cuSysA a1) ∧
    (swap12 a1 ≠ a1) ∧
    IsCuMorphism cuSysA cuSysA swap12 ∧
    (∀ {x y}, cuSysA.iso x y → cuSysB.iso (incBad x) (incBad y)) ∧
    (∀ {x y}, cuSysA.wb x y → cuSysB.wb (incBad x) (incBad y)) ∧
    (¬ IsCuMorphism cuSysA cuSysB incBad) ∧
    CuntzEquiv cuSysA a1 a2 ∧
    ¬ CuntzLe cuSysB (incBad a1) (incBad a2) ∧
    ¬ CuntzEquiv cuSysB (incBad a1) (incBad a2) := by
  have hA12 : CuntzEquiv cuSysA a1 a2 := by
    constructor
    · intro s' ⟨hs0, _⟩
      exact ⟨s', ⟨hs0, Or.inr rfl⟩, rfl⟩
    · intro s' ⟨hs0, _⟩
      exact ⟨s', ⟨hs0, Or.inl rfl⟩, rfl⟩
  have hNotLeB : ¬ CuntzLe cuSysB (incBad a1) (incBad a2) := by
    intro hle
    have hb31 : cuSysB.wb b3 (incBad a1) := Or.inr ⟨rfl, rfl⟩
    obtain ⟨t', ht', hiso⟩ := hle b3 hb31
    rcases ht' with ⟨ht0, _⟩ | ⟨_, ht1⟩
    · have h30 : (3 : Nat) = 0 := (congrArg Fin.val hiso).trans ht0
      exact Nat.noConfusion h30
    · exact Nat.noConfusion (Nat.succ.inj ht1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hA12, hNotLeB, fun h => hNotLeB h.1⟩
  · -- `[0] ≠ [1]` in `Cu cuSysA`: if `[0] = [1]` then `CuLe [1] [0]`, i.e. `CuntzLe 1 0`, impossible
    intro hEq
    have hLe : CuLe cuSysA (cuMk cuSysA a1) (cuMk cuSysA a0) := by
      rw [hEq]
      exact cuntzLe_refl cuSysA a1
    obtain ⟨t', ⟨_, ht | ht⟩, _⟩ := hLe a0 ⟨rfl, Or.inl rfl⟩
    · exact Nat.noConfusion ht
    · exact Nat.noConfusion ht
  · -- `swap12 1 = 2 ≠ 1`
    intro h
    exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  · -- `IsCuMorphism cuSysA cuSysA swap12`
    refine ⟨fun h => congrArg swap12 h, ?_, ?_⟩
    · intro ⟨xv, hx⟩ ⟨yv, hy⟩ ⟨hx0, hy12⟩
      subst hx0
      rcases hy12 with rfl | rfl
      · exact ⟨rfl, Or.inr rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
    · intro ⟨sv, hs⟩ ⟨yv, hy⟩ ⟨hy0, hsw⟩
      subst hy0
      match sv with
      | 0 => rcases hsw with h | h <;> exact Nat.noConfusion h
      | 1 => exact ⟨a0, ⟨rfl, Or.inl rfl⟩, Or.inr rfl⟩
      | 2 => exact ⟨a0, ⟨rfl, Or.inr rfl⟩, Or.inr rfl⟩
      | n + 3 => exact absurd hs (Nat.not_lt.mpr (Nat.le_add_left 3 n))
  · -- `incBad` preserves `iso`
    intro _ _ h
    exact congrArg incBad h
  · -- `incBad` preserves `wb`
    intro _ _ h
    exact Or.inl h
  · -- `¬ IsCuMorphism cuSysA cuSysB incBad`
    intro hM
    exact hNotLeB (cuMorphism_mono hM hA12.1)

end OMA.P_mo_225675

theorem OMA.solution : type_of% @OMA.S_mo_225675.main :=
  ⟨OMA.P_mo_225675.part1_partial_order,
   OMA.P_mo_225675.part2_functoriality,
   OMA.P_mo_225675.part3_witnesses⟩
