import OMAStatements.S_mo_25848
import Mathlib

/-!
Necessity is restriction. For sufficiency, work in the product space `Time → X`: the functions with
values in the compact `K` form a compact set (Tychonoff). For `n` and a finite `T`, the functions
with the right endpoints, values in `S n` on `T` and the Lipschitz bound on `T` form a closed set,
nonempty by the finite test; these sets are directed, so they have a common point, which is an
admissible curve. The carpet case is the same argument with `K = square`, `S = stage`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_25848.main := by
  refine ⟨?_, ?_⟩
  · intro X _ K hK S hS hSa hSK x y L
    constructor
    · rintro ⟨f, hf0, hf1, hfS, hfL⟩ n T
      exact ⟨fun t => f t, hf0, hf1, fun t => Set.mem_iInter.1 (hfS t) n, fun s t => hfL s t⟩
    · intro hT
      let A : ℕ × Finset OMA.S_mo_25848.Time → Set (OMA.S_mo_25848.Time → X) := fun i =>
        Set.pi Set.univ (fun _ => K) ∩ {f | f OMA.S_mo_25848.start = x} ∩
          {f | f OMA.S_mo_25848.finish = y} ∩
          (⋂ t ∈ i.2, (fun f : OMA.S_mo_25848.Time → X => f t) ⁻¹' S i.1) ∩
          ⋂ s ∈ i.2, ⋂ t ∈ i.2, {f : OMA.S_mo_25848.Time → X | dist (f s) (f t) ≤ L * dist s t}
      have hcl : ∀ i, IsClosed (A i) := fun i =>
        ((((isClosed_set_pi fun _ _ => hK.isClosed).inter
          (isClosed_eq (continuous_apply _) continuous_const)).inter
          (isClosed_eq (continuous_apply _) continuous_const)).inter
          (isClosed_biInter fun t _ => (hS i.1).preimage (continuous_apply t))).inter
          (isClosed_biInter fun s _ => isClosed_biInter fun t _ =>
            isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)
      have hcpt : ∀ i, IsCompact (A i) := fun i =>
        IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => hK) (hcl i)
          (fun _ hf => hf.1.1.1.1)
      have hmono : ∀ i j : ℕ × Finset OMA.S_mo_25848.Time, i.1 ≤ j.1 → i.2 ⊆ j.2 → A j ⊆ A i := by
        intro i j h1 h2 f hf
        obtain ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, hS'⟩, hL⟩ := hf
        refine ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, ?_⟩, ?_⟩
        · exact Set.mem_iInter₂.2 fun t ht => hSa h1 (Set.mem_iInter₂.1 hS' t (h2 ht))
        · exact Set.mem_iInter₂.2 fun s hs => Set.mem_iInter₂.2 fun t ht =>
            Set.mem_iInter₂.1 (Set.mem_iInter₂.1 hL s (h2 hs)) t (h2 ht)
      have hdir : Directed (· ⊇ ·) A := by
        intro i j
        exact ⟨(max i.1 j.1, i.2 ∪ j.2), hmono _ _ (le_max_left _ _) Finset.subset_union_left,
          hmono _ _ (le_max_right _ _) Finset.subset_union_right⟩
      have hne : ∀ i, (A i).Nonempty := by
        intro i
        obtain ⟨p, hp0, hp1, hpS, hpL⟩ := hT i.1 i.2
        have hx : x ∈ K := hp0 ▸ hSK _ (hpS _)
        let f : OMA.S_mo_25848.Time → X := fun t =>
          if h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2) then
            p ⟨t, Finset.mem_coe.2 h⟩ else x
        have hf : ∀ t (h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2)),
            f t = p ⟨t, Finset.mem_coe.2 h⟩ := fun t h => dif_pos h
        refine ⟨f, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · intro t _
          by_cases h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2)
          · rw [hf t h]
            exact hSK _ (hpS _)
          · show (if h : t ∈ insert OMA.S_mo_25848.start
                (insert OMA.S_mo_25848.finish i.2) then p ⟨t, Finset.mem_coe.2 h⟩ else x) ∈ K
            rw [dif_neg h]
            exact hx
        · show f OMA.S_mo_25848.start = x
          rw [hf _ (Finset.mem_insert_self _ _)]
          exact hp0
        · show f OMA.S_mo_25848.finish = y
          rw [hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
          exact hp1
        · refine Set.mem_iInter₂.2 fun t ht => ?_
          show f t ∈ S i.1
          rw [hf t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
          exact hpS _
        · refine Set.mem_iInter₂.2 fun s hs => Set.mem_iInter₂.2 fun t ht => ?_
          show dist (f s) (f t) ≤ L * dist s t
          rw [hf s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)),
            hf t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
          exact hpL _ _
      obtain ⟨f, hf⟩ :=
        IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hne hcpt hcl
      rw [Set.mem_iInter] at hf
      refine ⟨f, (hf (0, ∅)).1.1.1.2, (hf (0, ∅)).1.1.2, fun t => Set.mem_iInter.2 fun n =>
        Set.mem_iInter₂.1 (hf (n, {t})).1.2 t (Finset.mem_singleton_self t), fun s t => ?_⟩
      exact Set.mem_iInter₂.1 (Set.mem_iInter₂.1 (hf (0, {s, t})).2 s (by simp)) t (by simp)
  · have key : ∀ (K : Set OMA.S_mo_25848.Plane), IsCompact K →
        ∀ (S : ℕ → Set OMA.S_mo_25848.Plane), (∀ n, IsClosed (S n)) → Antitone S →
        (∀ n, S n ⊆ K) → ∀ x y L, OMA.S_mo_25848.Fits (⋂ n, S n) x y L ↔
          ∀ n T, OMA.S_mo_25848.Test (S n) x y L T := by
      intro K hK S hS hSa hSK x y L
      constructor
      · rintro ⟨f, hf0, hf1, hfS, hfL⟩ n T
        exact ⟨fun t => f t, hf0, hf1, fun t => Set.mem_iInter.1 (hfS t) n, fun s t => hfL s t⟩
      · intro hT
        let A : ℕ × Finset OMA.S_mo_25848.Time →
            Set (OMA.S_mo_25848.Time → OMA.S_mo_25848.Plane) := fun i =>
          Set.pi Set.univ (fun _ => K) ∩ {f | f OMA.S_mo_25848.start = x} ∩
            {f | f OMA.S_mo_25848.finish = y} ∩
            (⋂ t ∈ i.2, (fun f : OMA.S_mo_25848.Time → OMA.S_mo_25848.Plane => f t) ⁻¹' S i.1) ∩
            ⋂ s ∈ i.2, ⋂ t ∈ i.2,
              {f : OMA.S_mo_25848.Time → OMA.S_mo_25848.Plane | dist (f s) (f t) ≤ L * dist s t}
        have hcl : ∀ i, IsClosed (A i) := fun i =>
          ((((isClosed_set_pi fun _ _ => hK.isClosed).inter
            (isClosed_eq (continuous_apply _) continuous_const)).inter
            (isClosed_eq (continuous_apply _) continuous_const)).inter
            (isClosed_biInter fun t _ => (hS i.1).preimage (continuous_apply t))).inter
            (isClosed_biInter fun s _ => isClosed_biInter fun t _ =>
              isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)
        have hcpt : ∀ i, IsCompact (A i) := fun i =>
          IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => hK) (hcl i)
            (fun _ hf => hf.1.1.1.1)
        have hmono : ∀ i j : ℕ × Finset OMA.S_mo_25848.Time, i.1 ≤ j.1 → i.2 ⊆ j.2 →
            A j ⊆ A i := by
          intro i j h1 h2 f hf
          obtain ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, hS'⟩, hL⟩ := hf
          refine ⟨⟨⟨⟨hpi, h0⟩, h1'⟩, ?_⟩, ?_⟩
          · exact Set.mem_iInter₂.2 fun t ht => hSa h1 (Set.mem_iInter₂.1 hS' t (h2 ht))
          · exact Set.mem_iInter₂.2 fun s hs => Set.mem_iInter₂.2 fun t ht =>
              Set.mem_iInter₂.1 (Set.mem_iInter₂.1 hL s (h2 hs)) t (h2 ht)
        have hdir : Directed (· ⊇ ·) A := by
          intro i j
          exact ⟨(max i.1 j.1, i.2 ∪ j.2), hmono _ _ (le_max_left _ _) Finset.subset_union_left,
            hmono _ _ (le_max_right _ _) Finset.subset_union_right⟩
        have hne : ∀ i, (A i).Nonempty := by
          intro i
          obtain ⟨p, hp0, hp1, hpS, hpL⟩ := hT i.1 i.2
          have hx : x ∈ K := hp0 ▸ hSK _ (hpS _)
          let f : OMA.S_mo_25848.Time → OMA.S_mo_25848.Plane := fun t =>
            if h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2) then
              p ⟨t, Finset.mem_coe.2 h⟩ else x
          have hf : ∀ t (h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2)),
              f t = p ⟨t, Finset.mem_coe.2 h⟩ := fun t h => dif_pos h
          refine ⟨f, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
          · intro t _
            by_cases h : t ∈ insert OMA.S_mo_25848.start (insert OMA.S_mo_25848.finish i.2)
            · rw [hf t h]
              exact hSK _ (hpS _)
            · show (if h : t ∈ insert OMA.S_mo_25848.start
                  (insert OMA.S_mo_25848.finish i.2) then p ⟨t, Finset.mem_coe.2 h⟩ else x) ∈ K
              rw [dif_neg h]
              exact hx
          · show f OMA.S_mo_25848.start = x
            rw [hf _ (Finset.mem_insert_self _ _)]
            exact hp0
          · show f OMA.S_mo_25848.finish = y
            rw [hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
            exact hp1
          · refine Set.mem_iInter₂.2 fun t ht => ?_
            show f t ∈ S i.1
            rw [hf t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
            exact hpS _
          · refine Set.mem_iInter₂.2 fun s hs => Set.mem_iInter₂.2 fun t ht => ?_
            show dist (f s) (f t) ≤ L * dist s t
            rw [hf s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)),
              hf t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
            exact hpL _ _
        obtain ⟨f, hf⟩ :=
          IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hne hcpt hcl
        rw [Set.mem_iInter] at hf
        refine ⟨f, (hf (0, ∅)).1.1.1.2, (hf (0, ∅)).1.1.2, fun t => Set.mem_iInter.2 fun n =>
          Set.mem_iInter₂.1 (hf (n, {t})).1.2 t (Finset.mem_singleton_self t), fun s t => ?_⟩
        exact Set.mem_iInter₂.1 (Set.mem_iInter₂.1 (hf (0, {s, t})).2 s (by simp)) t (by simp)
    have hsq : IsCompact OMA.S_mo_25848.square := by
      have h1 : OMA.S_mo_25848.square = (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)) ⁻¹'
          Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) :=
        Set.ext fun p => ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
      rw [h1, Homeomorph.isCompact_preimage]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hc0 : Continuous fun p : OMA.S_mo_25848.Plane => p 0 := by fun_prop
    have hc1 : Continuous fun p : OMA.S_mo_25848.Plane => p 1 := by fun_prop
    have hcl : ∀ n, IsClosed (OMA.S_mo_25848.stage n) := fun n =>
      hsq.isClosed.sdiff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1))
    have hanti : Antitone OMA.S_mo_25848.stage := by
      intro m n hmn
      refine Set.sdiff_subset_sdiff_right (Set.iUnion_subset fun k => ?_)
      exact Set.subset_iUnion (fun k : Fin n => ⋃ a : Fin (3 ^ (k : ℕ)), ⋃ b : Fin (3 ^ (k : ℕ)),
        {p : OMA.S_mo_25848.Plane |
          p 0 ∈ Set.Ioo (((3 * (a : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                      (((3 * (a : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1)) ∧
          p 1 ∈ Set.Ioo (((3 * (b : ℕ) + 1 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))
                      (((3 * (b : ℕ) + 2 : ℕ) : ℝ) / (3 : ℝ) ^ ((k : ℕ) + 1))})
        (Fin.castLE hmn k)
    have hsub : ∀ n, OMA.S_mo_25848.stage n ⊆ OMA.S_mo_25848.square := fun _ => Set.sdiff_subset
    exact fun x y L => key _ hsq _ hcl hanti hsub x y L
