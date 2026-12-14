import OMAStatements.S_mo_181754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181754.main := by
  intro k _ G _ N _ V _ _ _ ρ hρ
  classical
  have := hρ
  let Stab : Submodule k V → Prop := fun S => ∀ n ∈ N, ∀ v ∈ S, ρ n v ∈ S
  have hinj : ∀ g : G, Function.Injective (ρ g) := by
    intro g a b h
    have := congrArg (ρ g⁻¹) h
    simpa [← Module.End.mul_apply, ← map_mul] using this
  have hex : ∃ d, ∃ S : Submodule k V, Stab S ∧ S ≠ ⊥ ∧ Module.finrank k S = d := by
    refine ⟨_, ⊤, fun _ _ _ _ => Submodule.mem_top, ?_, rfl⟩
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    apply Subrepresentation.toSubmodule_injective
    exact h.symm
  obtain ⟨W0, hW0s, hW0b, hW0d⟩ := Nat.find_spec hex
  have hmin : ∀ S : Submodule k V, Stab S → S ≠ ⊥ → Nat.find hex ≤ Module.finrank k S :=
    fun S h1 h2 => Nat.find_min' hex ⟨S, h1, h2, rfl⟩
  have hd0 : 0 < Nat.find hex := by
    rw [← hW0d]
    have : Nontrivial W0 := Submodule.nontrivial_iff_ne_bot.2 hW0b
    exact Module.finrank_pos
  have keyA : ∀ S T : Submodule k V, Stab S → Module.finrank k S = Nat.find hex → Stab T →
      S ⊓ T = ⊥ ∨ S ≤ T := by
    intro S T hS hSd hT
    by_cases h : S ⊓ T = ⊥
    · exact Or.inl h
    · right
      have h1 := hmin (S ⊓ T) (fun n hn v hv => ⟨hS n hn v hv.1, hT n hn v hv.2⟩) h
      have h2 : S ⊓ T = S := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      rw [← h2]
      exact inf_le_right
  let T : G → Submodule k V := fun g => W0.map (ρ g)
  have hTs : ∀ g, Stab (T g) := by
    intro g n hn v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    refine Submodule.mem_map.2 ⟨ρ (g⁻¹ * n * g) w, hW0s _ ?_ w hw, ?_⟩
    · have := (inferInstance : N.Normal).conj_mem n hn g⁻¹
      simpa using this
    · show (ρ g) (ρ (g⁻¹ * n * g) w) = ρ n (ρ g w)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        show g * (g⁻¹ * n * g) = n * g by group]
  have hTd : ∀ g, Module.finrank k (T g) = Nat.find hex := fun g =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (ρ g) (hinj g) W0)).symm.trans hW0d
  have hU : ⨆ g, T g = ⊤ := by
    have hUs : ∀ h : G, ∀ v ∈ ⨆ g, T g, ρ h v ∈ ⨆ g, T g := by
      intro h v hv
      refine Submodule.iSup_induction T (motive := fun v => ρ h v ∈ ⨆ g, T g) hv ?_ ?_ ?_
      · intro g x hx
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx
        apply Submodule.mem_iSup_of_mem (h * g)
        exact Submodule.mem_map.2 ⟨w, hw, by rw [map_mul, Module.End.mul_apply]⟩
      · simp
      · intro x y hx hy
        simp only [map_add]
        exact add_mem hx hy
    rcases eq_bot_or_eq_top (⟨⨆ g, T g, hUs⟩ : Subrepresentation ρ) with h | h
    · exfalso
      apply hW0b
      have h' : (⨆ g, T g) = ⊥ := congrArg Subrepresentation.toSubmodule h
      have : T 1 ≤ ⨆ g, T g := le_iSup T 1
      rw [h'] at this
      simpa [T, Module.End.one_eq_id, Submodule.map_id] using this
    · exact congrArg Subrepresentation.toSubmodule h
  have hSup : ∀ s : Finset G, Stab (Finset.sup s T : Submodule k V) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro n _ v hv; simp at hv; simp [hv]
    | insert a s _ ih =>
      intro n hn v hv
      rw [Finset.sup_insert] at hv ⊢
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (hTs a n hn y hy) (ih n hn z hz)
  have step : ∀ m : ℕ, ∃ s : Finset G, s.SupIndep T ∧
      (s.sup T = ⊤ ∨ m ≤ Module.finrank k ↥(Finset.sup s T : Submodule k V)) := by
    intro m
    induction m with
    | zero => exact ⟨∅, Finset.supIndep_empty _, Or.inr (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨s, hs, hor⟩ := ih
      by_cases htop : s.sup T = ⊤
      · exact ⟨s, hs, Or.inl htop⟩
      · have hlt : m ≤ Module.finrank k ↥(Finset.sup s T : Submodule k V) := hor.resolve_left htop
        obtain ⟨g, hg⟩ : ∃ g, ¬ T g ≤ s.sup T := by
          by_contra hcon
          push Not at hcon
          exact htop (eq_top_iff.2 (hU ▸ iSup_le hcon))
        have hdis : T g ⊓ s.sup T = ⊥ :=
          (keyA _ _ (hTs g) (hTd g) (hSup s)).resolve_right hg
        refine ⟨insert g s, hs.insert (disjoint_iff.2 hdis), Or.inr ?_⟩
        rw [Finset.sup_insert]
        have := Submodule.finrank_sup_add_finrank_inf_eq (T g) (s.sup T)
        rw [hdis, finrank_bot, hTd g] at this
        omega
  obtain ⟨s, hs, hor⟩ := step (Module.finrank k V + 1)
  have hsup : s.sup T = ⊤ := hor.resolve_right (fun h => by
    have := Submodule.finrank_le (s.sup T)
    omega)
  have irr : ∀ S : Subrepresentation (ρ.comp N.subtype),
      Module.finrank k S.toSubmodule = Nat.find hex → S.toRepresentation.IsIrreducible := by
    intro S hS
    have hne : S.toSubmodule ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hS
      omega
    refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
    · intro h
      apply hne
      have h' := congrArg Subrepresentation.toSubmodule h
      rw [eq_bot_iff]
      intro v hv
      have : (⟨v, hv⟩ : S.toSubmodule) ∈ (⊥ : Submodule k S.toSubmodule) := by
        rw [show (⊥ : Submodule k S.toSubmodule) = ⊤ from h']
        trivial
      simpa using this
    · intro X
      let Y : Submodule k V := X.toSubmodule.map S.toSubmodule.subtype
      have hY : Stab Y := by
        intro n hn v hv
        obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
        exact Submodule.mem_map.2
          ⟨S.toRepresentation ⟨n, hn⟩ w, X.apply_mem_toSubmodule ⟨n, hn⟩ hw, rfl⟩
      have hYd : Module.finrank k Y = Module.finrank k X.toSubmodule :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
          S.toSubmodule.injective_subtype X.toSubmodule)).symm
      by_cases hX : X.toSubmodule = ⊥
      · left
        exact Subrepresentation.toSubmodule_injective hX
      · right
        apply Subrepresentation.toSubmodule_injective
        have hYne : Y ≠ ⊥ := by
          intro h
          apply hX
          rw [h, finrank_bot] at hYd
          exact Submodule.finrank_eq_zero.1 hYd.symm
        have h1 := hmin Y hY hYne
        have h2 := Submodule.finrank_le X.toSubmodule
        exact Submodule.eq_top_of_finrank_eq (by omega)
  let e := s.equivFin
  let Wf : Fin s.card → Subrepresentation (ρ.comp N.subtype) := fun i =>
    ⟨T (e.symm i), fun n v hv => hTs _ n n.2 v hv⟩
  refine ⟨s.card, Wf, ?_, fun i => irr (Wf i) (hTd _), fun i j => (hTd _).trans (hTd _).symm⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · have h1 : iSupIndep (T ∘ ((↑) : s → G)) := hs.independent
    exact h1.comp e.symm.injective
  · rw [← hsup, Finset.sup_eq_iSup]
    show ⨆ i, T (e.symm i : G) = _
    rw [e.symm.iSup_comp (g := fun x : s => T x)]
    simp [iSup_subtype]
