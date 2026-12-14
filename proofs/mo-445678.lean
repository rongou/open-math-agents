import OMAStatements.S_mo_445678

/-!
# A relatively flat sheaf without nonzero coherent flat subobjects

Over a finite field, let A and B be successive rings of dual numbers.
The second infinitesimal generator acts on the polynomial module A[X]
by multiplication by the product of X and the first generator.
Flatness forces a finite subobject to contain arbitrarily high shifts
of every nonzero element in its image under the first generator.
-/

noncomputable section
universe u v w t

section

open Polynomial
open scoped DualNumber
namespace FlatShift

variable {k : Type u} [Field k]

/-- In the dual numbers the annihilator of ε is precisely (ε). -/
theorem eps_divides {a : DualNumber k} (h : ε * a = 0) :
    ∃ b : DualNumber k, a = ε * b := by
  have ha : a.fst = 0 := by
    simpa using congrArg TrivSqZeroExt.snd h
  refine ⟨TrivSqZeroExt.inl a.snd, ?_⟩
  ext <;> simp [ha]

/-- The one-term equational criterion for flatness lifts the same exact sequence. -/
theorem eps_exact {N : Type v} [AddCommGroup N] [Module (DualNumber k) N]
    [Module.Flat (DualNumber k) N] {x : N} (h : (ε : DualNumber k) • x = 0) :
    ∃ y : N, x = (ε : DualNumber k) • y := by
  have hrel : ∑ _ : Fin 1, (ε : DualNumber k) • x = 0 := by simpa using h
  obtain ⟨l, a, b, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => (ε : DualNumber k)) (x := fun _ => x) hrel
  have hdiv (j : Fin l) : ∃ c : DualNumber k, a 0 j = ε * c :=
    eps_divides (by simpa using h2 j)
  choose c hc using hdiv
  refine ⟨∑ j, c j • b j, ?_⟩
  refine (h1 0).trans ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hc j, mul_smul]

/-- The second dual generator acts on polynomials by multiplication by εX. -/
def actionHom (k : Type u) [Field k] :
    DualNumber (DualNumber k) →ₐ[DualNumber k] (DualNumber k)[X] :=
  DualNumber.lift (R := DualNumber k) (A := DualNumber k) (B := (DualNumber k)[X])
    ⟨(Algebra.ofId _ _, C (ε : DualNumber k) * X), by
      change (C (ε : DualNumber k) * X) * (C ε * X) = 0
      calc
        _ = C (ε * ε : DualNumber k) * X ^ 2 := by rw [map_mul]; ring
        _ = 0 := by simp
      , fun a => by
        change (C (ε : DualNumber k) * X) * C a = C a * (C ε * X)
        ring⟩

theorem action_eps :
    actionHom k (ε : DualNumber (DualNumber k)) = C (ε : DualNumber k) * X := by
  unfold actionHom
  apply DualNumber.lift_apply_eps (R := DualNumber k) (A := DualNumber k) (B := (DualNumber k)[X])

/-- A finite flat subrepresentation of the shift must vanish. -/
theorem zero_of_finite_flat_image {N : Type v} [AddCommGroup N] [Module (DualNumber k) N]
    [Module.Flat (DualNumber k) N] [Finite N]
    (j : N →ₗ[DualNumber k] (DualNumber k)[X]) (hj : Function.Injective j)
    (stable : ∀ v : N, ∃ w : N, j w = X * (C ε * j v)) : ∀ v, j v = 0 := by
  classical
  have move (v : N) : ∃ w : N, C ε * j w = X * (C ε * j v) := by
    obtain ⟨z, hz⟩ := stable v
    have hz0 : (ε : DualNumber k) • z = 0 := by
      apply hj
      rw [map_smul, map_zero, ← Polynomial.C_mul', hz]
      calc
        C ε * (X * (C ε * j v)) = C (ε * ε : DualNumber k) * (X * j v) := by
          rw [map_mul]; ring
        _ = 0 := by simp
    obtain ⟨w, hw⟩ := eps_exact hz0
    use w
    rw [hw, map_smul, ← Polynomial.C_mul'] at hz
    exact hz
  have allzero (v : N) : C (ε : DualNumber k) * j v = 0 := by
    by_contra h
    choose succ hs using move
    have hit (a : ℕ) : C (ε : DualNumber k) * j (succ^[a] v) =
        (C ε * j v) * X ^ a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Function.iterate_succ_apply', hs, ih, pow_succ]
        ring
    let degree (w : N) := (C (ε : DualNumber k) * j w).natDegree
    let _ := Fintype.ofFinite N
    let bound := Finset.univ.sup degree
    have hle : degree (succ^[bound + 1] v) ≤ bound := Finset.le_sup (Finset.mem_univ _)
    simp only [degree, hit, Polynomial.natDegree_mul_X_pow _ h] at hle
    omega
  intro v
  have h : (ε : DualNumber k) • v = 0 := by
    apply hj
    rw [map_smul, map_zero, ← Polynomial.C_mul', allzero]
  obtain ⟨w, rfl⟩ := eps_exact h
  rw [map_smul, ← Polynomial.C_mul', allzero]
end FlatShift

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopCat TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
namespace FlatShift

/-- On a one-point scheme a finite family of local generators gives a finite global epimorphism. -/
theorem global_finite_epi {X : Scheme.{u}} [Subsingleton X] [Nonempty X]
    (M : X.Modules) [SheafOfModules.IsFiniteType.{u} M] :
    ∃ (ι : Type u) (_ : Finite ι) (q : SheafOfModules.free.{u} ι ⟶ M), Epi q := by
  classical
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  let iPoint : X := Classical.choice ‹Nonempty X›
  have cover := p.coversTop
  rw [Opens.coversTop_iff, IsOpenCover] at cover
  have hi : iPoint ∈ (⨆ i, p.X i) := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hi
  have ht : p.X i = ⊤ := by
    apply top_unique
    intro x _
    exact Subsingleton.elim iPoint x ▸ hi
  have hgen : ∃ (s : (M.over (⊤ : X.Opens)).GeneratingSections), s.IsFiniteType := by
    rw [← ht]
    exact ⟨p.generators i, hp.isFiniteType i⟩
  obtain ⟨g, hg⟩ := hgen
  let F := (overEquiv (⊤ : X.Opens)).functor ⋙ restrictFunctor X.topIso.inv
  have : PreservesColimitsOfSize.{u, u} (restrictFunctor X.topIso.inv) := inferInstance
  let e : SheafOfModules.overFunctor X.ringCatSheaf ⊤ ⋙ F ≅ 𝟭 _ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (overFunctorEquiv _) _ ≪≫
      (restrictFunctorComp _ _).symm ≪≫
      restrictFunctorCongr X.topIso.inv_hom_id ≪≫ restrictFunctorId
  have pres : PreservesColimitsOfSize.{u, u} F := by dsimp [F]; infer_instance
  let g' := @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _
    g F pres (restrictUnitIso X.topIso.inv).symm
  let eM : F.obj (M.over (⊤ : X.Opens)) ≅ M := e.app M
  refine ⟨g'.I, ?_, g'.π ≫ eM.hom, @epi_comp _ _ _ _ _ g'.π g'.epi eM.hom (@IsIso.epi_of_iso _ _ _ _ _ eM.isIso_hom)⟩
  exact hg.finite

/-- A coherent subobject on an affine one-point scheme has finitely many
global sections when its coordinate ring is finite. -/
theorem finiteSections {R : CommRingCat.{u}} [Finite R] [Subsingleton (Spec R)]
    [Nonempty (Spec R)] (M : (Spec R).Modules) [M.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} M] : Finite ((moduleSpecΓFunctor (R := R)).obj M) := by
  obtain ⟨ι, hι, q, hq⟩ := global_finite_epi M
  let N := (moduleSpecΓFunctor (R := R)).obj M
  have isoCounit : IsIso (Scheme.Modules.fromTildeΓ (R := R) M) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) M
  let unitIso := @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := R) M) isoCounit
  let g : tilde (ModuleCat.of R (ι →₀ R)) ⟶ tilde N :=
    (tildeFinsupp (R := R) ι).hom ≫ q ≫ unitIso.inv
  let h := (tilde.fullyFaithfulFunctor (R := R)).preimage g
  have hm : (tilde.functor R).map h = g := (tilde.fullyFaithfulFunctor (R := R)).map_preimage g
  have hg : Epi g :=
    @epi_comp _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ (tildeFinsupp (R := R) ι).isIso_hom) _
      (@epi_comp _ _ _ _ _ q hq _ (@IsIso.epi_of_iso _ _ _ _ _ unitIso.isIso_inv))
  have he : Epi h := (tilde.functor R).epi_of_epi_map (hm.symm ▸ hg)
  let _ : Finite (ι →₀ (R : Type u)) := Finite.of_equiv _ (Finsupp.equivFunOnFinite.symm)
  exact Finite.of_surjective _ ((ModuleCat.epi_iff_surjective h).mp he)
end FlatShift

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopCat TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules OMA.S_mo_445678
namespace FlatShift

theorem flat_semilinear {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    {N : Type w} {M : Type t} [AddCommGroup N] [AddCommGroup M] [Module A N] [Module B M]
    (e : A ≃+* B) (f : N ≃+ M) (hf : ∀ a x, f (a • x) = e a • f x)
    [Module.Flat B M] : Module.Flat A N := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a x hx
  have hh : ∑ i, e (a i) • f (x i) = 0 := by simpa [hf] using congrArg f hx
  obtain ⟨l, d, y, hx', ha'⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := e ∘ a) (x := f ∘ x) hh
  refine ⟨l, fun i j => e.symm (d i j), fun j => f.symm (y j), ?_, ?_⟩
  · intro i; apply f.injective
    simpa [hf] using hx' i
  · intro j; apply e.injective
    simpa using ha' j

/-- Restriction of the global sections to the smaller coordinate ring. -/
def algebraFlat {A B : CommRingCat.{u}} (h : A ⟶ B) (M : (Spec B).Modules) : Prop :=
  Module.Flat A ((ModuleCat.restrictScalars h.hom).obj ((moduleSpecΓFunctor (R := B)).obj M))

/-- The same condition in the section rings used by the registered statement. -/
def topFlat {A B : CommRingCat.{u}} (h : A ⟶ B) (M : (Spec B).Modules) : Prop :=
  let _ : Module Γ(Spec A, ⊤) Γ(M, ⊤) :=
    Module.compHom Γ(M, ⊤) (Spec.map h).appTop.hom
  Module.Flat Γ(Spec A, ⊤) Γ(M, ⊤)

theorem flat_at_top_iff {A B : CommRingCat.{u}} (h : A ⟶ B) (M : (Spec B).Modules) :
    algebraFlat h M ↔ topFlat h M := by
  let N := (moduleSpecΓFunctor (R := B)).obj M
  let _ : Module A N := Module.compHom N h.hom
  let _ : Module Γ(Spec A, ⊤) Γ(M, ⊤) := Module.compHom Γ(M, ⊤) (Spec.map h).appTop.hom
  let e := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
  let f : N ≃+ Γ(M, ⊤) := AddEquiv.refl _
  have sm (a : A) (x : N) : f (a • x) = e a • f x := by
    let act (r : Γ(Spec B, ⊤)) (y : Γ(M, ⊤)) : Γ(M, ⊤) := r • y
    change act ((Scheme.ΓSpecIso B).inv (h a)) x =
      act ((Spec.map h).appTop ((Scheme.ΓSpecIso A).inv a)) x
    apply congrArg (fun r => act r x)
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality h) a
  constructor
  · intro ha; let _ : Module.Flat A N := ha
    apply flat_semilinear e.symm f.symm
    intro a x
    apply f.injective
    simp [sm]
  · intro hb; let _ : Module.Flat Γ(Spec A, ⊤) Γ(M, ⊤) := hb
    exact flat_semilinear e f sm

theorem opens_dichotomy {X : Scheme.{u}} [Subsingleton X] (U : X.Opens) :
    U = ⊥ ∨ U = ⊤ := by
  classical
  by_cases h : ∃ x, x ∈ U
  · obtain ⟨p, hp⟩ := h
    exact Or.inr (top_unique fun q _ => Subsingleton.elim p q ▸ hp)
  · exact Or.inl (bot_unique fun q hq => False.elim (h ⟨q, hq⟩))

theorem topMap_eq {X S : Scheme.{u}} (f : X ⟶ S) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := f.appLE_eq_app (U := ⊤)

theorem relative_implies_algebra {A B : CommRingCat.{u}} (h : A ⟶ B) (M : (Spec B).Modules)
    (hf : IsFlatOver (Spec.map h) M) : algebraFlat h M := by
  apply (flat_at_top_iff h M).mpr
  have H := hf ⊤ ⊤ (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
  change @Module.Flat _ _ _ _ (Module.compHom Γ(M, ⊤) ((Spec.map h).appLE ⊤ ⊤ (by simp)).hom) at H
  let P (φ : Γ(Spec A, ⊤) ⟶ Γ(Spec B, ⊤)) : Prop :=
    @Module.Flat _ _ _ _ (Module.compHom Γ(M, ⊤) φ.hom)
  exact (congrArg P (topMap_eq (Spec.map h) (by simp))).mp H

theorem relative_of_algebra {A B : CommRingCat.{u}} [Subsingleton (Spec A)] [Subsingleton (Spec B)]
    [Nonempty (Spec B)] (h : A ⟶ B) (M : (Spec B).Modules) (hf : algebraFlat h M) :
    IsFlatOver (Spec.map h) M := by
  intro U V huv hU hV
  rcases opens_dichotomy U with rfl | rfl
  · let _ : Module Γ(Spec A, V) Γ(M, ⊥) :=
      Module.compHom Γ(M, ⊥) ((Spec.map h).appLE V ⊥ huv).hom
    let _ : Subsingleton Γ(M, ⊥) := Module.subsingleton Γ(Spec B, ⊥) Γ(M, ⊥)
    let _ := Module.Free.of_subsingleton Γ(Spec A, V) Γ(M, ⊥)
    infer_instance
  · rcases opens_dichotomy V with rfl | rfl
    · simp at huv
    · have H := (flat_at_top_iff h M).mp hf
      unfold topFlat at H
      change @Module.Flat _ _ _ _ (Module.compHom Γ(M, ⊤) ((Spec.map h).appLE ⊤ ⊤ huv).hom)
      rwa [topMap_eq]

end FlatShift

end

section

open CategoryTheory AlgebraicGeometry
open scoped DualNumber
namespace FlatShift

theorem finiteDual {R : Type u} [Finite R] : Finite (DualNumber R) :=
  inferInstanceAs (Finite (R × R))

theorem dualLocal {R : Type u} [CommRing R] [IsLocalRing R] : IsLocalRing (DualNumber R) := by
  refine .of_is_unit_or_is_unit_of_add_one fun {a b} h => ?_
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg (fun x : DualNumber R => x.fst) h)

theorem onePoint {R : Type u} [CommRing R] [IsLocalRing R] [Finite R] :
    Subsingleton (Spec (.of R)) := by
  change Subsingleton (PrimeSpectrum R)
  let _ : IsArtinianRing R := isArtinian_of_finite
  refine ⟨fun x y => PrimeSpectrum.ext ?_⟩
  let _ : x.asIdeal.IsPrime := x.2
  let _ : y.asIdeal.IsPrime := y.2
  exact (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime x.asIdeal)).trans
    (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime y.asIdeal)).symm

theorem spectrum_nonempty {R : Type u} [CommRing R] [Nontrivial R] : Nonempty (Spec (.of R)) :=
  PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance

end FlatShift

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped DualNumber
namespace FlatShift

variable (k : Type u) [Field k]
abbrev baseRing := DualNumber k
abbrev totalRing := DualNumber (baseRing k)

def inclusion : CommRingCat.of (baseRing k) ⟶ CommRingCat.of (totalRing k) :=
  CommRingCat.ofHom (algebraMap (baseRing k) (totalRing k))

/-- The polynomial representation bundled as a module on the total space. -/
def shiftModule : ModuleCat.{u} (totalRing k) :=
  let _ : Module (totalRing k) (baseRing k)[X] :=
    Module.compHom (baseRing k)[X] (actionHom k).toRingHom
  ModuleCat.of _ (baseRing k)[X]

def baseIso : ((ModuleCat.restrictScalars (inclusion k).hom).obj (shiftModule k)) ≃ₗ[baseRing k]
    (baseRing k)[X] where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let y : (baseRing k)[X] := x
    change actionHom k (algebraMap (baseRing k) (totalRing k) r) * y = r • y
    rw [AlgHom.commutes]
    exact Polynomial.C_mul' _ _

theorem zero_mono {N : ModuleCat.{u} (totalRing k)} [Finite N]
    (hf : Module.Flat (baseRing k) ((ModuleCat.restrictScalars (inclusion k).hom).obj N))
    (g : N ⟶ shiftModule k) [Mono g] : g = 0 := by
  let N₀ := (ModuleCat.restrictScalars (inclusion k).hom).obj N
  let j : N₀ →ₗ[baseRing k] (baseRing k)[X] :=
    (baseIso k).toLinearMap.comp (((ModuleCat.restrictScalars (inclusion k).hom).map g).hom)
  have inj : Function.Injective j := (baseIso k).injective.comp ((ModuleCat.mono_iff_injective g).mp inferInstance)
  have stable (v : N₀) : ∃ w : N₀, j w = X * (C ε * j v) := by
    refine ⟨((ε : totalRing k) • (v : N) : N), ?_⟩
    let y : (baseRing k)[X] := g.hom (v : N)
    let underlying (p : shiftModule k) : (baseRing k)[X] := p
    change underlying (g.hom ((ε : totalRing k) • (v : N))) = X * (C ε * y)
    refine (congrArg underlying (g.hom.map_smul (ε : totalRing k) (v : N))).trans ?_
    change (actionHom k ε) * y = _
    rw [action_eps]
    ring
  let _ : Finite N₀ := ‹Finite N›
  let _ : Module.Flat (baseRing k) N₀ := hf
  have hz := zero_of_finite_flat_image j inj stable
  apply ModuleCat.hom_ext
  ext v
  exact hz v

end FlatShift

end

section

open CategoryTheory AlgebraicGeometry
open scoped DualNumber TensorProduct
namespace FlatShift

/-- The two coordinates are a free basis for the finite morphism. -/
def dualCoordinates (R : Type u) [CommRing R] : DualNumber R ≃ₗ[R] R × R where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteFlatSpec (k : Type u) [Field k] :
    IsFinite (Spec.map (inclusion k)) ∧ Flat (Spec.map (inclusion k)) := by
  constructor
  · apply (IsFinite.SpecMap_iff _).mpr
    apply (@RingHom.finite_algebraMap (baseRing k) (totalRing k) _ _ _).mpr
    exact Module.Finite.equiv (dualCoordinates (baseRing k)).symm
  · apply Flat.SpecMap_iff.mpr
    apply (@RingHom.flat_algebraMap_iff (baseRing k) (totalRing k) _ _ _).mpr
    exact Module.Flat.of_linearEquiv (dualCoordinates (baseRing k))

end FlatShift

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped DualNumber
open OMA.S_mo_445678
namespace FlatShift

variable (k : Type u) [Field k]

/-- The underlying polynomial representation is free over the base ring. -/
theorem shiftFlat : algebraFlat (inclusion k) (tilde (R := CommRingCat.of (totalRing k)) (shiftModule k)) := by
  let restrictF := ModuleCat.restrictScalars (inclusion k).hom
  let B := CommRingCat.of (totalRing k)
  let iso : restrictF.obj (shiftModule k) ≅
      restrictF.obj ((moduleSpecΓFunctor (R := B)).obj (tilde (R := B) (shiftModule k))) :=
    restrictF.mapIso ((tilde.toTildeΓNatIso (R := B)).app (shiftModule k))
  let e := iso.toLinearEquiv.symm.trans (baseIso k)
  unfold algebraFlat
  exact Module.Flat.of_linearEquiv e

theorem mono_of_tilde {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (g : M ⟶ N) (h : Mono (tilde.map (R := R) g)) : Mono g :=
  (tilde.functor R).mono_of_mono_map h

theorem id_zero_of_tilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (h : 𝟙 (tilde (R := R) M) = 0) : 𝟙 M = 0 := by
  apply (tilde.functor R).map_injective
  calc
    (tilde.functor R).map (𝟙 M) = 𝟙 _ := (tilde.functor R).map_id M
    _ = 0 := h
    _ = (tilde.functor R).map (0 : M ⟶ M) := (tilde.map_zero (R := R)).symm

theorem subobject_zero [Finite k] (M : (Spec (.of (totalRing k))).Modules)
    (q : M ⟶ tilde (R := CommRingCat.of (totalRing k)) (shiftModule k)) [Mono q] (hc : IsCoherent M)
    (hf : IsFlatOver (Spec.map (inclusion k)) M) : q = 0 := by
  let B := CommRingCat.of (totalRing k)
  let N := (moduleSpecΓFunctor (R := B)).obj M
  let _ : Finite (baseRing k) := finiteDual
  let _ : Finite (totalRing k) := finiteDual
  let _ : IsLocalRing (totalRing k) := dualLocal
  let _ : Subsingleton (Spec B) := onePoint
  let _ : Nonempty (Spec B) := spectrum_nonempty
  let _ : M.IsQuasicoherent := hc.1
  let _ : SheafOfModules.IsFiniteType.{u} M := hc.2
  let _ : Finite N := finiteSections M
  have hi : IsIso (Scheme.Modules.fromTildeΓ (R := B) M) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := B) M
  let F := tilde.fullyFaithfulFunctor (R := B)
  let a : tilde (R := B) N ⟶ tilde (R := B) (shiftModule k) :=
    (Scheme.Modules.fromTildeΓ (R := B) M) ≫ q
  let j : N ⟶ shiftModule k := F.preimage a
  have hj : (tilde.functor B).map j = a := F.map_preimage a
  have m : Mono a := @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ hi) q ‹Mono q›
  let _ : Mono j := mono_of_tilde (R := B) j (by
    change Mono ((tilde.functor B).map j)
    rw [hj]
    exact m)
  have hzero : j = 0 := zero_mono k (N := N) (relative_implies_algebra (inclusion k) M hf) j
  apply (cancel_epi (Scheme.Modules.fromTildeΓ (R := B) M)).mp
  change a = _ ≫ 0
  have ha : a = 0 := hj.symm.trans (by
    rw [hzero]
    exact tilde.map_zero (R := B))
  exact ha.trans (Limits.comp_zero (f := Scheme.Modules.fromTildeΓ (R := B) M)).symm

theorem impossible [Finite k]
    (H : IsFilteredColimitOfCoherentFlatSubs (Spec.map (inclusion k)) (tilde (R := CommRingCat.of (totalRing k)) (shiftModule k))) :
    False := by
  obtain ⟨I, hcat, hfil, D, τ, hD, ⟨c⟩⟩ := H
  have z (i : I) : τ.app i = 0 := by
    let _ : Mono (τ.app i) := (hD i).1
    exact subobject_zero k _ (τ.app i) (hD i).2.1 (hD i).2.2
  have hid : 𝟙 (tilde (R := CommRingCat.of (totalRing k)) (shiftModule k)) = 0 := by
    apply c.hom_ext
    intro i
    change τ.app i ≫ 𝟙 _ = τ.app i ≫ 0
    rw [z i, Limits.zero_comp, Limits.zero_comp]
  have h : 𝟙 (shiftModule k) = (0 : shiftModule k ⟶ shiftModule k) :=
    id_zero_of_tilde (R := CommRingCat.of (totalRing k)) (shiftModule k) hid
  have hbad := ConcreteCategory.congr_hom h (show shiftModule k from (1 : (baseRing k)[X]))
  exact one_ne_zero (show (1 : (baseRing k)[X]) = 0 from hbad)

end FlatShift

open FlatShift

/-- A finite flat morphism of one-point affine schemes and a free base module
with no nonzero coherent, relatively flat subobject. -/
theorem FlatShift.contradictionFromRelativeUnion
    (H : ∀ {X S : Scheme.{u}} [IsNoetherian X] [IsNoetherian S] (f : X ⟶ S) (M : X.Modules),
      IsFinite f → Flat f → M.IsQuasicoherent → IsFlatOver f M →
        IsFilteredColimitOfCoherentFlatSubs f M) : False := by
  let k := ULift.{u} (ZMod 2)
  let A := CommRingCat.of (baseRing k)
  let B := CommRingCat.of (totalRing k)
  let _ : Finite (baseRing k) := finiteDual
  let _ : Finite (totalRing k) := finiteDual
  let _ : Subsingleton (Spec A) := onePoint
  let _ : IsLocalRing (totalRing k) := dualLocal
  let _ : Subsingleton (Spec B) := onePoint
  let _ : Nonempty (Spec B) := spectrum_nonempty
  let _ : IsNoetherian (Spec A) := isNoetherian_Spec.mpr (isNoetherian_of_finite _ _)
  let _ : IsNoetherian (Spec B) := isNoetherian_Spec.mpr (isNoetherian_of_finite _ _)
  let f := Spec.map (inclusion k)
  let M := tilde (R := CommRingCat.of (totalRing k)) (shiftModule k)
  obtain ⟨hfin, hflat⟩ := finiteFlatSpec k
  exact impossible k (H f M hfin hflat (by infer_instance)
    (relative_of_algebra (inclusion k) M (shiftFlat k)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445678.main) :=
  fun h => FlatShift.contradictionFromRelativeUnion (fun f M _ _ => h.1 f M)

end

end
