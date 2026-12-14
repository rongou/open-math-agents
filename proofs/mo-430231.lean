import OMAStatements.S_mo_430231
open Set OMA.S_mo_430231
open scoped NNReal
theorem s {n : ℕ} (a : ℝ≥0) (p : Tree n) : ∃ q : Tree n, val q = (a : ℝ) • val p := by
  induction p with
  | const c => exact ⟨.const ((a : ℝ)*c), rfl⟩
  | leaf i b => refine ⟨.leaf i (a*b), ?_⟩; funext x; exact mul_assoc _ _ _
  | add p q hp hq => obtain ⟨u,hu⟩ := hp; obtain ⟨v,hv⟩ := hq; exact ⟨.add u v, by simp [val,hu,hv]⟩
  | floorAt c p hp => obtain ⟨u,hu⟩ := hp; refine ⟨.floorAt ((a : ℝ)*c) u, ?_⟩; funext x; simp [val,hu]; exact (mul_max_of_nonneg _ _ a.property).symm

theorem OMA.solution : type_of% @OMA.S_mo_430231.main := by
  intro n f
  constructor
  · intro h
    apply h
    constructor
    · exact isClosed_closure
    · intro c; exact subset_closure ⟨.const c,rfl⟩
    · intro i; exact subset_closure ⟨.leaf i 1, by simp [val]⟩
    · intro p hp q hq
      apply map_mem_closure₂ (f := (· + ·)) continuous_add hp hq
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; exact ⟨.add u v,rfl⟩
    · intro a ha p hp
      apply map_mem_closure (f := (a • ·)) (by continuity) hp
      rintro _ ⟨u,rfl⟩; exact s ⟨a,ha⟩ u
    · intro p hp
      apply map_mem_closure (f := fun g x => max (g x) 0) (by continuity) hp
      rintro _ ⟨u,rfl⟩; exact ⟨.floorAt 0 u,rfl⟩
  · intro hf S hS
    apply closure_minimal _ hS.closed hf
    rintro _ ⟨t,rfl⟩
    induction t with
    | const c => exact hS.const c
    | leaf i a => exact hS.scale a a.property _ (hS.coord i)
    | add p q hp hq => exact hS.add _ hp _ hq
    | floorAt c p hp =>
      have h := hS.add _ (hS.pos _ (hS.add _ hp _ (hS.const (-c)))) _ (hS.const c)
      convert h using 1
      funext x
      change max (val p x) c = max (val p x + -c) 0 + c
      rw [← max_add_add_right]; simp
