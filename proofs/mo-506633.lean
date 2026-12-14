import OMAStatements.S_mo_506633
import Mathlib
open CategoryTheory ModuleCat Module
open OMA.S_mo_506633
private lemma map_surj {A : Type} [Ring A] {P S : ModuleCat.{0} A} [Simple S] (f : P ⟶ S) (h : f ≠ 0) : Function.Surjective f := by
  have := epi_of_nonzero_to_simple h
  exact (ModuleCat.epi_iff_surjective f).1 inferInstance
private lemma cover_ne {A : Type} [Ring A] {P S : ModuleCat.{0} A} [Simple S] (p : P ⟶ S) (hp : IsProjectiveCover p) : p ≠ 0 := by
  have := hp.2.1
  intro h
  apply id_nonzero S
  apply (cancel_epi p).1
  simp [h]
private lemma finite_source {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A] {P S : ModuleCat.{0} A} [Simple S] (p : P ⟶ S) (hp : IsProjectiveCover p) : Module.Finite K P := by
  have hne := cover_ne p hp
  obtain ⟨x,hx⟩ : ∃ x : P, p x ≠ 0 := by
    by_contra! hh
    exact hne (by ext x; exact hh x)
  let g : ModuleCat.of A A ⟶ P := ModuleCat.ofHom (LinearMap.toSpanSingleton A P x)
  have hgp : g ≫ p ≠ 0 := by
    intro hh
    have he := congrArg (fun f : ModuleCat.of A A ⟶ S => f 1) hh
    apply hx
    simpa [g] using he
  have : Epi g := hp.2.2 g ((ModuleCat.epi_iff_surjective _).2 (map_surj _ hgp))
  exact Module.Finite.of_surjective (g.hom.restrictScalars K) ((ModuleCat.epi_iff_surjective g).1 inferInstance)
set_option maxHeartbeats 2000000 in
private lemma offzero {A : Type} [Ring A] {P S T : ModuleCat.{0} A} [Simple S] [Simple T] (p : P ⟶ S) (hp : IsProjectiveCover p) (h : IsEmpty (T ≅ S)) (f : P ⟶ T) : f = 0 := by
  by_contra hf
  have hsur := map_surj f hf
  let g : ModuleCat.of A (LinearMap.ker f.hom) ⟶ P := ModuleCat.ofHom (LinearMap.ker f.hom).subtype
  have hg : g ≫ p = 0 := by
    by_contra hgp
    have he := hp.2.2 g ((ModuleCat.epi_iff_surjective _).2 (map_surj _ hgp))
    apply hf
    ext x
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective g).1 he x
    exact y.property
  have hk : LinearMap.ker f.hom ≤ LinearMap.ker p.hom := by
    intro x hx
    exact congrArg (fun m : ModuleCat.of A (LinearMap.ker f.hom) ⟶ S => m ⟨x,hx⟩) hg
  let e := f.hom.quotKerEquivOfSurjective hsur
  let t : T ⟶ S := ModuleCat.ofHom (((LinearMap.ker f.hom).liftQ p.hom hk).comp e.symm.toLinearMap)
  have ht : f ≫ t = p := by
    ext x
    change (LinearMap.ker f.hom).liftQ p.hom hk (e.symm (f.hom x)) = p.hom x
    have he : e.symm (f.hom x) = (LinearMap.ker f.hom).mkQ x := by
      apply e.injective
      simp [e]
    rw [he]; rfl
  have hnt : t ≠ 0 := by intro h0; apply cover_ne p hp; simp [← ht, h0]
  have := epi_of_nonzero_to_simple hnt
  have := isIso_of_epi_of_nonzero hnt
  exact h.false (asIso t)
theorem OMA.solution : type_of% @OMA.S_mo_506633.main := by
  intros K A _ _ _ _ hgd hdual ι _ _ S P π hs hpair hclass hcover
  let d := fun i => (finrank K (P i ⟶ S i) : ℝ)
  have he : cartanMatrix (K := K) S P = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [cartanMatrix,d]
    · have : Subsingleton (P i ⟶ S j) := ⟨fun f g => (offzero (π i) (hcover i) (hpair (Ne.symm hij)) f).trans (offzero (π i) (hcover i) (hpair (Ne.symm hij)) g).symm⟩
      simp [cartanMatrix, Matrix.diagonal, hij, Module.finrank_zero_of_subsingleton]
  rw [he]
  apply Matrix.PosDef.diagonal
  intro i
  have := finite_source (K := K) (π i) (hcover i)
  have := (hcover i).2.1
  have : Module.Finite K (S i) := Module.Finite.of_surjective ((π i).hom.restrictScalars K) ((ModuleCat.epi_iff_surjective (π i)).1 (hcover i).2.1)
  have : Nontrivial (P i ⟶ S i) := ⟨⟨_,_,cover_ne (π i) (hcover i)⟩⟩
  let F : (P i ⟶ S i) →ₗ[K] (P i →ₗ[K] S i) :=
    { toFun := fun f => f.hom.restrictScalars K
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have : Module.Finite K (P i ⟶ S i) := Module.Finite.of_injective F (by
    intro f g h
    ext x
    exact DFunLike.congr_fun h x)
  change 0 < (finrank K (P i ⟶ S i) : ℝ)
  exact_mod_cast Module.finrank_pos (R := K) (M := (P i ⟶ S i))
