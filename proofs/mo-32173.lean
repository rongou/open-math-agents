import OMAStatements.S_mo_32173
/- References:
Agustí Roig, Mitchell's embedding theorem, MathOverflow (2010), https://mathoverflow.net/questions/32173
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v

namespace OMA.Mo32173

abbrev C := FGModuleCat.{0} ℤ

instance (n : ℕ) : NeZero (2 ^ (n + 1) : ℕ) := ⟨by positivity⟩

noncomputable abbrev obj (n : ℕ) : C := FGModuleCat.of ℤ (ZMod (2 ^ (n + 1)))

noncomputable def shift (n : ℕ) : ZMod (2 ^ (n + 1)) →+ ZMod (2 ^ (n + 1 + 1)) :=
  ZMod.lift _ ⟨((LinearMap.toSpanSingleton ℤ _ 2).toAddMonoidHom), by
    change (↑(2 ^ (n + 1) : ℕ) : ℤ) • (2 : ZMod (2 ^ (n + 1 + 1))) = 0
    simpa only [pow_succ (2 : ℕ) (n + 1), Nat.cast_mul, Nat.cast_ofNat,
      Int.cast_natCast, zsmul_eq_mul] using (ZMod.natCast_self (2 ^ (n + 1 + 1)))⟩

lemma shift_cast (n : ℕ) (a : ℤ) :
    shift n (a : ZMod (2 ^ (n + 1))) = a • (2 : ZMod (2 ^ (n + 1 + 1))) := by
  unfold shift
  rw [ZMod.lift_coe]
  rfl

noncomputable def step (n : ℕ) : obj n ⟶ obj (n + 1) :=
  FGModuleCat.ofHom (shift n).toIntLinearMap

noncomputable abbrev diagram : ℕ ⥤ C := Functor.ofSequence step


lemma dia_cast {i j : ℕ} (h : i ≤ j) (a : ℤ) :
    (diagram.map (homOfLE h)).hom.hom (a : ZMod (2 ^ (i + 1))) =
      ((a * 2 ^ (j - i) : ℤ) : ZMod (2 ^ (j + 1))) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
    simp
    rfl
  | succ j h ih =>
    have hEq : homOfLE (Nat.le.step h) =
        homOfLE h ≫ homOfLE (Nat.le_succ j) := Subsingleton.elim _ _
    rw [hEq, Functor.map_comp, show diagram.map (homOfLE (Nat.le_succ j)) = step j
      from Functor.ofSequence_map_homOfLE_succ step j]
    change shift j ((diagram.map (homOfLE h)).hom.hom _) = _
    rw [ih, shift_cast, show j + 1 - i = j - i + 1 by omega, pow_succ (2 : ℤ) (j - i),
      ← mul_assoc, Int.cast_mul, zsmul_eq_mul, Int.cast_ofNat]


lemma dia_mono {i j : ℕ} (f : i ⟶ j) : Mono (diagram.map f) := by
  have h := leOfHom f
  have hf : f = homOfLE h := Subsingleton.elim _ _
  rw [hf]
  have hinj : Function.Injective (diagram.map (homOfLE h)).hom.hom := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [dia_cast] at hx
    change ((a * 2 ^ (j - i) : ℤ) : ZMod (2 ^ (j + 1))) = 0 at hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, show j + 1 = i + 1 + (j - i) by omega,
      pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      ((mul_dvd_mul_iff_right (by positivity : (2 : ℤ) ^ (j - i) ≠ 0)).1 hx)
  constructor
  intro Z g k heq
  apply FGModuleCat.hom_ext
  ext x
  exact hinj (congrArg (fun m : Z ⟶ diagram.obj j => m.hom.hom x) heq)

-- Noetherianity gives a uniform exponent for all elements killed by a power of two.
lemma bounded_power_torsion (M : C) : ∃ N : ℕ, ∀ (m : ℕ) (x : M),
    (2 ^ m : ℤ) • x = 0 → (2 ^ N : ℤ) • x = 0 := by
  have sm (a : ℤ) (x : M) := Int.cast_smul_eq_zsmul ℤ a x
  simp only [Int.cast_id] at sm
  let K : ℕ →o Submodule ℤ M :=
    { toFun := fun n => LinearMap.ker (LinearMap.lsmul ℤ M (2 ^ n))
      monotone' := by
        intro i j hij x hx
        simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, sm] at hx ⊢
        rw [show j = (j - i) + i by omega, pow_add, mul_zsmul, hx, zsmul_zero] }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ M) K
  refine ⟨N, fun m x hx => ?_⟩
  have mem_iff (n : ℕ) : x ∈ K n ↔ (2 ^ n : ℤ) • x = 0 := by
    change x ∈ LinearMap.ker (LinearMap.lsmul ℤ M (2 ^ n)) ↔ _
    simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, sm]
  have hmem := (mem_iff m).2 hx
  apply (mem_iff N).1
  by_cases h : m ≤ N
  · exact K.monotone h hmem
  · rwa [hN m (by omega)]

-- A compatible cocone sends each generator to a sufficiently large multiple of a later one.
lemma legs_zero (s : Cocone diagram) (n : ℕ) : s.ι.app n = 0 := by
  obtain ⟨N, hN⟩ := bounded_power_torsion s.pt
  let m := n + N
  have hnm : n ≤ m := Nat.le_add_right _ _
  let g : ZMod (2 ^ (m + 1)) →ₗ[ℤ] s.pt := (s.ι.app m).hom.hom
  have hgen (a : ℤ) : a • (1 : ZMod (2 ^ (m + 1))) = a := by
    simp [zsmul_eq_mul]
  have hold : (2 ^ (m + 1) : ℤ) • g 1 = 0 := by
    rw [← map_zsmul, hgen]
    simpa only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, map_zero] using
      congrArg g (ZMod.natCast_self (2 ^ (m + 1)))
  have hkill := hN (m + 1) _ hold
  apply FGModuleCat.hom_ext
  ext x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hn := congrArg (fun f : diagram.obj n ⟶ s.pt =>
    f.hom.hom (a : ZMod (2 ^ (n + 1)))) (s.w (homOfLE hnm))
  change g ((diagram.map (homOfLE hnm)).hom.hom _) = _ at hn
  change (s.ι.app n).hom.hom (a : ZMod (2 ^ (n + 1))) = 0
  rw [← hn, dia_cast, show m - n = N by dsimp [m]; omega, ← hgen, map_zsmul, mul_zsmul,
    hkill, zsmul_zero]

noncomputable def zeroCocone : Cocone diagram where
  pt := 0
  ι := { app := fun _ => 0 }

noncomputable def zeroColimit : IsColimit zeroCocone :=
  IsColimit.mk (fun _ => 0)
    (fun s j => by
      change (0 : diagram.obj j ⟶ (0 : C)) ≫ (0 : (0 : C) ⟶ s.pt) = s.ι.app j
      calc
        _ = 0 := zero_comp
        _ = _ := (legs_zero s j).symm)
    (fun _ f _ => (isZero_zero C).eq_of_src f 0)

lemma impossible {R : Type v} [Ring R] (F : C ⥤ ModuleCat.{v} R)
    [F.Faithful] [F.PreservesZeroMorphisms] [F.PreservesMonomorphisms]
    [PreservesColimit diagram F] : False := by
  let H := diagram ⋙ F
  have hcol := isColimitOfPreserves F zeroColimit
  let je := equivSmallModel.{v} ℕ
  let : IsFiltered (SmallModel.{v} ℕ) := IsFiltered.of_equivalence je
  let : PreservesColimitsOfShape ℕ (forget (ModuleCat.{v} R)) :=
    preservesColimitsOfShape_of_equiv je.symm _
  have htypes := isColimitOfPreserves (forget (ModuleCat R)) hcol
  -- Equality in a filtered colimit of sets is witnessed at a common later stage.
  have hinj : Function.Injective ((F.mapCocone zeroCocone).ι.app 0).hom := by
    intro x y hxy
    have he : (ConcreteCategory.hom (((forget (ModuleCat R)).mapCocone
        (F.mapCocone zeroCocone)).ι.app 0)) x =
        (ConcreteCategory.hom (((forget (ModuleCat R)).mapCocone
        (F.mapCocone zeroCocone)).ι.app 0)) y := hxy
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff
      (H ⋙ forget (ModuleCat R)) htypes).1 he
    have hfg' : (F.map (diagram.map f)).hom x = (F.map (diagram.map g)).hom y := hfg
    rw [show g = f from Subsingleton.elim _ _] at hfg'
    let : Mono (diagram.map f) := dia_mono f
    exact (ModuleCat.mono_iff_injective (F.map (diagram.map f))).1 (F.map_mono _) hfg'
  have hzero : (F.mapCocone zeroCocone).ι.app 0 = 0 := F.map_zero _ _
  rw [hzero] at hinj
  have hId : 𝟙 (F.obj (diagram.obj 0)) = 0 := by
    apply ModuleCat.hom_ext
    ext x
    exact hinj (by simp)
  have hc : 𝟙 (diagram.obj 0) = 0 := Functor.Faithful.map_injective (F := F) (by
    rw [CategoryTheory.Functor.map_id, F.map_zero, hId])
  have hone := congrArg (fun f : diagram.obj 0 ⟶ diagram.obj 0 =>
    f.hom.hom (1 : ZMod 2)) hc
  change (1 : ZMod 2) = 0 at hone
  exact one_ne_zero hone

-- Use a small model of the source category at the universe of the proposed embedding.
abbrev Witness := SmallModel.{v} (SmallModel.{0} C)

noncomputable def witnessEquiv : C ≌ Witness.{v} :=
  (equivSmallModel.{0} C).trans (equivSmallModel.{v} (SmallModel.{0} C))

noncomputable instance : Preadditive Witness.{v} :=
  Preadditive.ofFullyFaithful witnessEquiv.fullyFaithfulInverse

instance : HasFiniteProducts Witness.{v} :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence witnessEquiv.inverse⟩

noncomputable instance : Abelian Witness.{v} := abelianOfEquivalence witnessEquiv.inverse

lemma witnessImpossible {R : Type v} [Ring R] (V : Witness.{v} ⥤ ModuleCat.{v} R)
    [V.Faithful] [PreservesFiniteLimits V]
    (hfil : ∀ (J : Type v) [SmallCategory J] [IsFiltered J], PreservesColimitsOfShape J V) :
    False := by
  let je := equivSmallModel.{v} ℕ
  let : IsFiltered (SmallModel.{v} ℕ) := IsFiltered.of_equivalence je
  let : PreservesColimitsOfShape (SmallModel.{v} ℕ) V := hfil (SmallModel.{v} ℕ)
  let : PreservesColimitsOfShape ℕ V := preservesColimitsOfShape_of_equiv je.symm V
  exact impossible (witnessEquiv.functor ⋙ V)

end OMA.Mo32173

open OMA.Mo32173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) := by
  intro H
  obtain ⟨R, hR, V, _, hfaithful, hlim, _, _, hfil⟩ := H Witness
  let : PreservesFiniteLimits V := hlim
  let : V.Faithful := hfaithful
  exact witnessImpossible V hfil
