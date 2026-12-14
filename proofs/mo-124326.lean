import OMAStatements.S_mo_124326

open OMA.S_mo_124326

namespace OMA.P_mo_124326

open Representation

variable {K : Type} [Group K]

lemma action_apply (g : Actors K) (x : Points K) :
    action K g x = (g.1 * x.1, g.2 x.2) := rfl

lemma permRep_apply {G X : Type*} [Group G] (p : G →* Equiv.Perm X) (g : G) (f : X → ℂ) (x : X) :
    permRep p g f x = f (p g⁻¹ x) := rfl

noncomputable def toDual {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    (Representation.IntertwiningMap (ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4))))
      (permRep (action K))) ≃ₗ[ℂ] Module.Dual ℂ V where
  toFun f := (LinearMap.proj ((1 : K), (0 : Fin 4))) ∘ₗ f.toLinearMap
  map_add' f g := rfl
  map_smul' c f := rfl
  invFun φ :=
    { toLinearMap := LinearMap.pi (fun x : Points K => φ ∘ₗ ρ x.1⁻¹)
      isIntertwining' := by
        intro g
        ext v x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply,
          MonoidHom.coe_comp, MonoidHom.coe_fst]
        rw [permRep_apply, LinearMap.pi_apply, action_apply]
        simp only [LinearMap.coe_comp, Function.comp_apply, Prod.fst_inv, mul_inv_rev, inv_inv,
          ← Module.End.mul_apply, ← map_mul] }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    ext v x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply,
      LinearMap.coe_proj, Function.eval]
    have h := IntertwiningMap.isIntertwining _ _ f ((x.1⁻¹, Equiv.swap 0 x.2) : Actors K) v
    simp only [MonoidHom.coe_comp, MonoidHom.coe_fst, Function.comp_apply] at h
    rw [IntertwiningMap.coe_toLinearMap, h, permRep_apply, action_apply]
    simp
  right_inv φ := by
    ext v
    simp

lemma finrank_eq {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ K V) :
    Module.finrank ℂ (Representation.IntertwiningMap
          (ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4)))) (permRep (action K))) =
          Module.finrank ℂ V := by
  rw [LinearEquiv.finrank_eq (toDual ρ), Subspace.dual_finrank_eq]

lemma perm_exists (a b a' b' : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ a = a' ∧ σ b = b' := by
  set c := Equiv.swap a a' b with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Equiv.swap_apply_def]
    split_ifs <;> assumption
  have hca : c ≠ a' := by
    intro h
    have : Equiv.swap a a' b = Equiv.swap a a' a := by rw [← hc, h, Equiv.swap_apply_left]
    exact hab ((Equiv.injective _ this).symm)
  refine ⟨Equiv.swap c b' * Equiv.swap a a', ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha.symm ha'.symm,
      Equiv.swap_apply_of_ne_of_ne hc0.symm hb'.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hca) hab']
  · rw [Equiv.Perm.mul_apply, ← hc, Equiv.swap_apply_left]

lemma part_K (K : Type) [Group K] :
    Function.Injective (action K) ∧
      (∀ x y : Points K, ∃ g, action K g x = y) ∧
      hasTwoTransitiveSuborbit (action K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h hgh
    have e : ∀ x, action K g x = action K h x := fun x => by rw [hgh]
    have e1 : g.1 = h.1 := by
      have := congrArg Prod.fst (e (1, 0))
      simpa [action_apply] using this
    have e2 : g.2 = h.2 := Equiv.ext fun i => by
      have := congrArg Prod.snd (e (1, i))
      simpa [action_apply] using this
    exact Prod.ext e1 e2
  · intro x y
    refine ⟨(y.1 * x.1⁻¹, Equiv.swap x.2 y.2), ?_⟩
    rw [action_apply]
    ext
    · simp
    · simp
  · refine ⟨((1 : K), (0 : Fin 4)), ((1 : K), (1 : Fin 4)),
      {x | x.1 = 1 ∧ x.2 ≠ 0}, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · rintro ⟨k, j⟩
      simp only [Set.mem_ofPred_eq, action_apply, mul_one, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hj⟩
        refine ⟨((1 : K), Equiv.swap 1 j), ⟨rfl, Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj)⟩,
          rfl, Equiv.swap_apply_left _ _⟩
      · rintro ⟨g, ⟨h1, h0⟩, rfl, rfl⟩
        refine ⟨h1, ?_⟩
        intro h
        rw [← h0] at h
        exact absurd (g.2.injective h) (by decide)
    · refine ⟨((1 : K), (2 : Fin 4)), by simp, ((1 : K), (3 : Fin 4)), by simp, ?_, ?_, ?_⟩ <;> simp
    · rintro ⟨x1, x2⟩ ⟨rfl, hx⟩ ⟨y1, y2⟩ ⟨rfl, hy⟩ ⟨x1', x2'⟩ ⟨rfl, hx'⟩ ⟨y1', y2'⟩ ⟨rfl, hy'⟩ hxy hxy'
      have hxy2 : x2 ≠ y2 := fun h => hxy (by rw [h])
      have hxy2' : x2' ≠ y2' := fun h => hxy' (by rw [h])
      obtain ⟨σ, h0, ha, hb⟩ := perm_exists x2 y2 x2' y2' hx hy hxy2 hx' hy' hxy2'
      refine ⟨((1 : K), σ), ?_, ?_, ?_⟩ <;> simp [action_apply, h0, ha, hb]

end OMA.P_mo_124326

theorem OMA.solution : type_of% @OMA.S_mo_124326.main := by
  refine ⟨fun K _ _ => ⟨(OMA.P_mo_124326.part_K K).1, (OMA.P_mo_124326.part_K K).2.1, (OMA.P_mo_124326.part_K K).2.2,
    fun V _ _ _ ρ => OMA.P_mo_124326.finrank_eq ρ⟩, ?_⟩
  intro χ
  refine ⟨?_, ⟨((-1 : ℤˣ), 1), ?_⟩, Module.finrank_self ℂ, ?_⟩
  · show IsSimpleOrder (Subrepresentation χ)
    exact { exists_pair_ne := ⟨⊥, ⊤, fun h =>
              bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩
            eq_bot_or_eq_top := fun S => (eq_bot_or_eq_top S.toSubmodule).imp
              (fun h => Subrepresentation.toSubmodule_injective h)
              (fun h => Subrepresentation.toSubmodule_injective h) }
  · intro h
    have := LinearMap.congr_fun h 1
    simp [χ, signLine] at this
    norm_num at this
  · exact (OMA.P_mo_124326.finrank_eq signLine).trans (Module.finrank_self ℂ)
