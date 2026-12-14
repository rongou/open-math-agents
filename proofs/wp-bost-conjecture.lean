import OMAStatements.S_wp_bost_conjecture

open OMA.S_wp_bost_conjecture
open Set Topology Metric

namespace OMA.P_wp_bost_conjecture

universe u

def cells (X : Type u) : ℕ → Type u
  | 0 => X
  | _ + 1 => PEmpty

def attach (X : Type u) : (n : ℕ) → cells X n → PartialEquiv (Fin n → ℝ) X
  | 0, i => PartialEquiv.single ![] i
  | _ + 1, i => i.elim

theorem finiteCW (X : Type u) [TopologicalSpace X] [Finite X] :
    Nonempty (CWComplex (univ : Set X)) := by
  classical
  refine ⟨CWComplex.mkFinite _ (cells X) (attach X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [Filter.eventually_atTop]
    exact ⟨1, fun n hn => by cases n <;> simp_all [cells] <;> infer_instance⟩
  · intro n
    cases n <;> simp only [cells] <;> infer_instance
  · intro n i
    cases n with
    | zero => simp [attach, PartialEquiv.single, ball, Matrix.empty_eq, eq_univ_iff_forall]
    | succ n => exact i.elim
  · intro n i
    cases n with
    | zero => exact continuousOn_const
    | succ n => exact i.elim
  · intro n i
    cases n with
    | zero => exact continuousOn_const
    | succ n => exact i.elim
  · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun]
    rintro ⟨_|n, j⟩ _ ⟨_|m, i⟩ _ ne
    · have hj : j ≠ i := fun e => ne (by cases e; rfl)
      change Disjoint ((fun _ : Fin 0 → ℝ => j) '' ball 0 1)
        ((fun _ : Fin 0 → ℝ => i) '' ball 0 1)
      have hb : (ball (0 : Fin 0 → ℝ) 1).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
      rw [hb.image_const, hb.image_const]
      simpa using hj
    · exact i.elim
    · exact j.elim
    · exact i.elim
  · intro n i
    cases n with
    | zero => simp [Matrix.zero_empty, sphere_eq_empty_of_subsingleton]
    | succ n => exact i.elim
  · apply eq_univ_of_forall
    intro x
    simp only [mem_iUnion, mem_image, mem_closedBall, dist_zero_right]
    exact ⟨0, x, 0, by rw [norm_zero]; exact zero_le_one, rfl⟩

end OMA.P_wp_bost_conjecture

open OMA.P_wp_bost_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_bost_conjecture.main) := by
  classical
  intro h
  let G := PUnit
  let X := ULift Bool
  letI : TopologicalSpace X := ⊤
  letI : IndiscreteTopology X := ⟨rfl⟩
  letI : MulAction G X :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let ctx : BostContext G :=
    { H :=
        { groups := fun Y _ _ _ => FreeAbelianGroup Y
          addGroup := fun _ _ _ _ => inferInstance
          map := fun _ _ _ _ _ _ f _ _ => FreeAbelianGroup.map f
          map_id := by intros; funext x; exact FreeAbelianGroup.map_id_apply x
          map_comp := by intros; funext x; exact FreeAbelianGroup.map_comp_apply x }
      KTopL1 := fun _ => ℤ
      addGroupK := fun _ => inferInstance
      pointIdent := fun _ => (FreeAbelianGroup.uniqueEquiv PUnit).toEquiv }
  have hX : IsModelForFiniteSubgroups G X := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨cw⟩ := finiteCW X
      letI := cw
      refine ⟨inferInstance, ?_, ?_⟩
      · intro g
        exact continuous_id
      · intro g n i
        exact ⟨i, Set.image_id _⟩
    · intro x
      unfold IsFiniteSubgroup
      infer_instance
    · intro H _
      haveI : Nonempty {x : X // ∀ h ∈ H, h • x = x} :=
        ⟨⟨⟨false⟩, fun _ _ => rfl⟩⟩
      infer_instance
  have hi := (h G ctx X hX 0).1
  have he := hi (a₁ := FreeAbelianGroup.of (⟨false⟩ : X))
    (a₂ := FreeAbelianGroup.of (⟨true⟩ : X)) (by
      change ctx.pointIdent 0 (FreeAbelianGroup.map (fun _ : X => PUnit.unit)
        (FreeAbelianGroup.of (⟨false⟩ : X))) =
        ctx.pointIdent 0 (FreeAbelianGroup.map (fun _ : X => PUnit.unit)
        (FreeAbelianGroup.of (⟨true⟩ : X)))
      simp)
  have hn := FreeAbelianGroup.of_injective he
  exact Bool.noConfusion (congrArg ULift.down hn)
