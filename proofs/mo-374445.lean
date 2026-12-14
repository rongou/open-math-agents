import OMAStatements.S_mo_374445

open CategoryTheory Limits

namespace OMA.Sol374445

open OMA.S_mo_374445

universe u v w z

abbrev K := ZMod 2

abbrev C := FGModuleCat.{0} K

instance finHom (X Y : C) : Finite (X ⟶ Y) := Module.finite_of_finite K

abbrev X0 : C := FGModuleCat.of K K

noncomputable def z0 : X0 ⟶ X0 := FGModuleCat.ofHom (0 : K →ₗ[K] K)

lemma hX0 : z0 ≠ 𝟙 X0 := by
  intro h
  have := congrArg (fun f : X0 ⟶ X0 => f.hom.hom (1 : K)) h
  change (0 : K →ₗ[K] K) 1 = (1 : K) at this
  simp at this

lemma not_full : ¬ (Functor.const (Discrete (Fin 2)) : C ⥤ _).Full := by
  intro hF
  let α : (Functor.const (Discrete (Fin 2))).obj X0 ⟶ (Functor.const (Discrete (Fin 2))).obj X0 :=
    Discrete.natTrans (fun i => if i.as = 0 then z0 else 𝟙 X0)
  obtain ⟨f, hf⟩ := hF.map_surjective α
  have h0 := congrArg (fun β => NatTrans.app β ⟨0⟩) hf
  have h1 := congrArg (fun β => NatTrans.app β ⟨1⟩) hf
  simp only [Functor.const_map_app] at h0 h1
  have e0 : f = z0 := h0
  have e1 : f = 𝟙 X0 := h1
  exact hX0 (e0.symm.trans e1)

lemma not_module : ¬ IsModuleCategory.{u, v} C := by
  rintro ⟨R, _, ⟨E⟩⟩
  have hN : ∃ x : E.functor.obj X0, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hX0
    apply E.functor.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (hcon _).trans (hcon _).symm
  obtain ⟨x, hx⟩ := hN
  let N := E.functor.obj X0
  let M : ModuleCat.{v} R := ModuleCat.of R (ℕ → N)
  let p : ℕ → (M ⟶ M) := fun n =>
    ModuleCat.ofHom ((LinearMap.single R (fun _ : ℕ => N) n).comp (LinearMap.proj n))
  have hp : Function.Injective p := by
    intro m n h
    by_contra hmn
    have := congrArg (fun f : M ⟶ M => f.hom (Pi.single n x) n) h
    exact hx (by simpa [p, M, Pi.single_apply, hmn, Ne.symm hmn] using this.symm)
  have : Finite (M ⟶ M) := Finite.of_equiv _ E.fullyFaithfulInverse.homEquiv.symm
  have : Finite ℕ := Finite.of_injective p hp
  exact not_finite ℕ

theorem main' :
    ∃ (C D : Type 1) (_ : Category.{0} C) (_ : Category.{0} D)
      (_ : Abelian C) (_ : Abelian D) (F : C ⥤ D),
      F.Faithful ∧ ¬ F.Full ∧ F.IsRightAdjoint ∧ F.IsLeftAdjoint ∧
        ¬ (IsModuleCategory.{u, v} C ∧ IsModuleCategory.{w, z} D) :=
  ⟨C, Discrete (Fin 2) ⥤ C, inferInstance, inferInstance, inferInstance, inferInstance,
    Functor.const _, inferInstance, not_full, ⟨_, ⟨colimConstAdj⟩⟩, ⟨_, ⟨constLimAdj⟩⟩,
    fun h => not_module h.1⟩

end OMA.Sol374445

theorem OMA.solution : type_of% @OMA.S_mo_374445.main := OMA.Sol374445.main'
