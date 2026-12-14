import OMAStatements.S_mo_309644

open OMA.S_mo_309644

namespace OMA.P_mo_309644

open Set

theorem stage_succ {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ) :
    stage step (j+1) = stage step j ∪ step (stage step j) := rfl

theorem stage_mono {α : Type} (step : Set (Set α) → Set (Set α)) :
    Monotone (stage step) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [stage_succ]
  exact subset_union_left

theorem stage_stable {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ)
    (h : stage step (j+1) = stage step j) : ∀ m, stage step (j+m) = stage step j := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, stage_succ, ih, ← stage_succ step j, h]

theorem term_finite {α : Type} [Finite α] (step : Set (Set α) → Set (Set α)) :
    terminates step ↔ stage step (Nat.card α + 1) = stage step (Nat.card α) := by
  unfold terminates
  constructor
  · rintro (⟨_, j, hj, h⟩ | ⟨hi, _⟩)
    · have h1 := stage_stable step j h (Nat.card α - j)
      have h2 := stage_stable step j h (Nat.card α - j + 1)
      have e : j + (Nat.card α - j) = Nat.card α := by omega
      rw [e] at h1
      rw [← Nat.add_assoc, e] at h2
      rw [h2, h1]
    · exact absurd hi (not_infinite_iff_finite.mpr inferInstance)
  · intro h
    exact Or.inl ⟨inferInstance, Nat.card α, le_rfl, h⟩

theorem outputs_union_closed {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α) :
    outputs f (⋃ j, stage (outputs f) j) ⊆ ⋃ j, stage (outputs f) j := by
  rintro v ⟨z, hz, rfl⟩
  have : ∀ i, ∃ j, z i ∈ stage (outputs f) j := fun i => mem_iUnion.mp (hz i)
  choose J hJ using this
  have hK : ∀ i, z i ∈ stage (outputs f) (Finset.univ.sup J) := fun i =>
    stage_mono _ (Finset.le_sup (Finset.mem_univ i)) (hJ i)
  refine mem_iUnion.mpr ⟨Finset.univ.sup J + 1, ?_⟩
  rw [stage_succ]
  exact Or.inr ⟨z, hK, rfl⟩

theorem part1 : ∀ (α : Type) (n : ℕ) (f : (Fin n → Set α) → Set α),
      terminates (outputs f) ↔
        Infinite α ∨ stage (outputs f) (Nat.card α + 1) =
          stage (outputs f) (Nat.card α) := by
  intro α n f
  rcases finite_or_infinite α with hα | hα
  · have := hα
    rw [term_finite]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd h (not_infinite_iff_finite.mpr hα)
      · exact h
  · constructor
    · intro _
      exact Or.inl hα
    · intro _
      unfold terminates
      exact Or.inr ⟨hα, outputs_union_closed f⟩

theorem outputs_one {α : Type} (F : Set α → Set α) (S : Set (Set α)) :
    outputs (fun z : Fin 1 → Set α => F (z 0)) S = F '' S := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z 0, hz 0, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun _ => s, fun _ => hs, rfl⟩

theorem core {α : Type} [Finite α] (hcard : Nat.card α = 3)
    (c0 c1 c2 c3 c4 : Set α) (F G : Set α → Set α)
    (h0 : c0 ∈ seed α) (n1 : c1 ∉ seed α) (n2 : c2 ∉ seed α) (n3 : c3 ∉ seed α)
    (n4 : c4 ∉ seed α) (d12 : c1 ≠ c2) (d13 : c1 ≠ c3) (d23 : c2 ≠ c3)
    (d41 : c4 ≠ c1) (d42 : c4 ≠ c2) (d43 : c4 ≠ c3)
    (hF : ∀ s, F s = c0 ∨ F s = c1 ∨ (s = c2 ∧ F s = c3))
    (hG : ∀ s, G s = c0 ∨ (s = c1 ∧ G s = c2) ∨ (s = c3 ∧ G s = c4))
    (eF0 : F c0 = c1) (eG1 : G c1 = c2) (eF2 : F c2 = c3) (eG3 : G c3 = c4) :
    terminates (outputs (fun z : Fin 1 → Set α => F (z 0))) ∧
    terminates (outputs (fun z : Fin 1 → Set α => G (z 0))) ∧
    ¬ terminates (joint (fun z : Fin 1 → Set α => F (z 0))
      (fun z : Fin 1 → Set α => G (z 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold terminates
    refine Or.inl ⟨inferInstance, 1, by omega, ?_⟩
    show stage _ (1+1) = stage _ 1
    rw [stage_succ, union_eq_left, outputs_one]
    have hs1 : stage (outputs (fun z : Fin 1 → Set α => F (z 0))) 1
        = seed α ∪ F '' seed α := by
      show stage _ (0+1) = _
      rw [stage_succ, outputs_one]
      rfl
    rw [hs1]
    rintro v ⟨t, ht, rfl⟩
    have ht2 : t ≠ c2 := by
      rcases ht with ht | ⟨u, hu, rfl⟩
      · rintro rfl
        exact n2 ht
      · rcases hF u with h | h | ⟨rfl, _⟩
        · rw [h]
          rintro rfl
          exact n2 h0
        · rw [h]
          exact d12
        · exact absurd hu n2
    rcases hF t with h | h | ⟨h', _⟩
    · rw [h]
      exact Or.inl h0
    · rw [h, ← eF0]
      exact Or.inr ⟨c0, h0, rfl⟩
    · exact absurd h' ht2
  · unfold terminates
    refine Or.inl ⟨inferInstance, 0, by omega, ?_⟩
    show stage _ (0+1) = stage _ 0
    rw [stage_succ, union_eq_left, outputs_one]
    show G '' seed α ⊆ seed α
    rintro v ⟨t, ht, rfl⟩
    rcases hG t with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [h]
      exact h0
    · exact absurd ht n1
    · exact absurd ht n3
  · obtain ⟨J, hJ⟩ : ∃ J, J = joint (fun z : Fin 1 → Set α => F (z 0))
        (fun z : Fin 1 → Set α => G (z 0)) := ⟨_, rfl⟩
    rw [← hJ]
    have hJS : ∀ S, J S = F '' S ∪ G '' S := by
      intro S
      rw [hJ]
      unfold joint
      rw [outputs_one, outputs_one]
    have m0 : c0 ∈ stage J 0 := h0
    have m1 : c1 ∈ stage J 1 := by
      show c1 ∈ stage J (0+1)
      rw [stage_succ, hJS]
      exact Or.inr (Or.inl ⟨c0, m0, eF0⟩)
    have m2 : c2 ∈ stage J 2 := by
      show c2 ∈ stage J (1+1)
      rw [stage_succ, hJS]
      exact Or.inr (Or.inr ⟨c1, m1, eG1⟩)
    have m3 : c3 ∈ stage J 3 := by
      show c3 ∈ stage J (2+1)
      rw [stage_succ, hJS]
      exact Or.inr (Or.inl ⟨c2, m2, eF2⟩)
    have m4 : c4 ∈ stage J 4 := by
      show c4 ∈ stage J (3+1)
      rw [stage_succ, hJS]
      exact Or.inr (Or.inr ⟨c3, m3, eG3⟩)
    have b1 : ∀ s ∈ stage J 1, s ∈ seed α ∨ s = c1 := by
      intro s hs
      change s ∈ stage J (0+1) at hs
      rw [stage_succ, hJS] at hs
      rcases hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl hs
      · rcases hF t with h | h | ⟨rfl, _⟩
        · rw [h]
          exact Or.inl h0
        · exact Or.inr h
        · exact absurd ht n2
      · rcases hG t with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [h]
          exact Or.inl h0
        · exact absurd ht n1
        · exact absurd ht n3
    have b2 : ∀ s ∈ stage J 2, (s ∈ seed α ∨ s = c1) ∨ s = c2 := by
      intro s hs
      change s ∈ stage J (1+1) at hs
      rw [stage_succ, hJS] at hs
      rcases hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl (b1 s hs)
      · rcases hF t with h | h | ⟨rfl, _⟩
        · rw [h]
          exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr h)
        · rcases b1 _ ht with h | h
          · exact absurd h n2
          · exact absurd h.symm d12
      · rcases hG t with h | ⟨_, h⟩ | ⟨rfl, _⟩
        · rw [h]
          exact Or.inl (Or.inl h0)
        · exact Or.inr h
        · rcases b1 _ ht with h | h
          · exact absurd h n3
          · exact absurd h.symm d13
    have b3 : ∀ s ∈ stage J 3, ((s ∈ seed α ∨ s = c1) ∨ s = c2) ∨ s = c3 := by
      intro s hs
      change s ∈ stage J (2+1) at hs
      rw [stage_succ, hJS] at hs
      rcases hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl (b2 s hs)
      · rcases hF t with h | h | ⟨_, h⟩
        · rw [h]
          exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      · rcases hG t with h | ⟨_, h⟩ | ⟨rfl, _⟩
        · rw [h]
          exact Or.inl (Or.inl (Or.inl h0))
        · exact Or.inl (Or.inr h)
        · rcases b2 _ ht with (h | h) | h
          · exact absurd h n3
          · exact absurd h.symm d13
          · exact absurd h.symm d23
    intro hT
    unfold terminates at hT
    rcases hT with ⟨_, j, hjle, hj'⟩ | ⟨hinf, _⟩
    · rw [hcard] at hjle
      have e3 := stage_stable J j hj' (3 - j)
      have e4 := stage_stable J j hj' (4 - j)
      rw [show j + (3 - j) = 3 by omega] at e3
      rw [show j + (4 - j) = 4 by omega] at e4
      have m43 : c4 ∈ stage J 3 := by
        rw [e3, ← e4]
        exact m4
      rcases b3 _ m43 with ((h | h) | h) | h
      · exact n4 h
      · exact d41 h
      · exact d42 h
      · exact d43 h
    · exact absurd hinf (not_infinite_iff_finite.mpr inferInstance)

theorem part2 : ¬ ∀ (α : Type) (n m : ℕ) (f : (Fin n → Set α) → Set α)
      (g : (Fin m → Set α) → Set α),
      terminates (outputs f) → terminates (outputs g) → terminates (joint f g) := by
  classical
  intro H
  have ne : ∀ s t : Finset (Fin 3), s ≠ t → (s : Set (Fin 3)) ≠ t :=
    fun s t h h' => h (Finset.coe_inj.mp h')
  have nseed : ∀ t : Finset (Fin 3), (∀ a, ({a} : Finset (Fin 3)) ≠ t) →
      (t : Set (Fin 3)) ∉ seed (Fin 3) := by
    intro t ht h
    obtain ⟨a, ha⟩ := Set.mem_range.mp h
    apply ht a
    apply Finset.coe_inj.mp
    rw [Finset.coe_singleton]
    exact ha
  have h0 : ((({0} : Finset (Fin 3)) : Set (Fin 3))) ∈ seed (Fin 3) :=
    Set.mem_range.mpr ⟨0, (Finset.coe_singleton 0).symm⟩
  have n2 : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) ∉ seed (Fin 3) :=
    nseed _ (by decide)
  have n3 : ((({0, 1} : Finset (Fin 3)) : Set (Fin 3))) ∉ seed (Fin 3) :=
    nseed _ (by decide)
  have d02 : ((({0} : Finset (Fin 3)) : Set (Fin 3))) ≠ ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) :=
    ne _ _ (by decide)
  have d13 : (((∅ : Finset (Fin 3)) : Set (Fin 3))) ≠ ((({0, 1} : Finset (Fin 3)) : Set (Fin 3))) :=
    ne _ _ (by decide)
  have key := core (α := Fin 3) (by simp)
    ((({0} : Finset (Fin 3)) : Set (Fin 3)))
    (((∅ : Finset (Fin 3)) : Set (Fin 3)))
    ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
    ((({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
    ((({1, 2} : Finset (Fin 3)) : Set (Fin 3)))
    (fun s => if s = ((({0} : Finset (Fin 3)) : Set (Fin 3))) then
        (((∅ : Finset (Fin 3)) : Set (Fin 3)))
      else if s = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) then
        ((({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      else ((({0} : Finset (Fin 3)) : Set (Fin 3))))
    (fun s => if s = (((∅ : Finset (Fin 3)) : Set (Fin 3))) then
        ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
      else if s = ((({0, 1} : Finset (Fin 3)) : Set (Fin 3))) then
        ((({1, 2} : Finset (Fin 3)) : Set (Fin 3)))
      else ((({0} : Finset (Fin 3)) : Set (Fin 3))))
    h0 (nseed _ (by decide)) n2 n3 (nseed _ (by decide))
    (ne _ _ (by decide)) d13 (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (by
      intro s
      split_ifs with h1 h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h2, rfl⟩)
      · exact Or.inl rfl)
    (by
      intro s
      split_ifs with h1 h2
      · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      · exact Or.inr (Or.inr ⟨h2, rfl⟩)
      · exact Or.inl rfl)
    (by rw [if_pos rfl])
    (by rw [if_pos rfl])
    (by rw [if_neg d02.symm, if_pos rfl])
    (by rw [if_neg d13.symm, if_pos rfl])
  exact key.2.2 (H (Fin 3) 1 1 _ _ key.1 key.2.1)

theorem part3 : ¬ ∀ α : Type, Cardinal.mk (obtainable α) = Cardinal.mk α := by
  intro H
  have h1 := H Unit
  rw [Cardinal.mk_eq_one Unit] at h1
  have hsub : Subsingleton (obtainable Unit) := Cardinal.le_one_iff_subsingleton.mp h1.le
  have hmem : ∀ (f0 : (Fin 0 → Set Unit) → Set Unit),
      f0 (fun i => i.elim0) ∈ stage (outputs f0) 1 := by
    intro f0
    show _ ∈ stage (outputs f0) (0+1)
    rw [stage_succ]
    exact Or.inr ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩
  have hterm : ∀ (f0 : (Fin 0 → Set Unit) → Set Unit), terminates (outputs f0) := by
    intro f0
    unfold terminates
    refine Or.inl ⟨inferInstance, 1, by simp, ?_⟩
    show stage _ (1+1) = stage _ 1
    rw [stage_succ, union_eq_left]
    rintro v ⟨z, _, rfl⟩
    have hz : z = fun i => i.elim0 := funext fun i => i.elim0
    rw [hz]
    exact hmem f0
  have a1 : (∅ : Set Unit) ∈ obtainable Unit :=
    ⟨0, fun _ => ∅, hterm _, 1, hmem (fun _ => ∅)⟩
  have a2 : (univ : Set Unit) ∈ obtainable Unit := by
    refine ⟨0, fun _ => ∅, hterm _, 0, ?_⟩
    show (univ : Set Unit) ∈ seed Unit
    refine Set.mem_range.mpr ⟨(), ?_⟩
    ext x
    simp
  have := congrArg Subtype.val (hsub.elim ⟨_, a1⟩ ⟨_, a2⟩)
  exact Set.empty_ne_univ this

end OMA.P_mo_309644

theorem OMA.solution : type_of% @OMA.S_mo_309644.main := by
  exact ⟨OMA.P_mo_309644.part1, OMA.P_mo_309644.part2, OMA.P_mo_309644.part3⟩
