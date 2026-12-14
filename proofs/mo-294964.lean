import OMAStatements.S_mo_294964

open OMA.S_mo_294964
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace OMA.P_mo_294964

lemma empty_cover_iff {Y : Scheme.{u}} (W : Y.Etale) :
    (⊥ : Sieve W) ∈ Y.smallEtaleTopology W ↔ IsEmpty W.left := by
  have h := Scheme.ofArrows_mem_smallEtaleTopology_iff
    (Z := fun _ : Empty => W) (fun _ : Empty => 𝟙 W)
  rw [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty, Sieve.generate_bot,
    Set.iUnion_of_empty, eq_comm, Set.univ_eq_empty_iff] at h
  exact h

lemma counterexample :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (f : X ⟶ padicBase p)
      [LocallyOfFiniteType f] [QuasiCompact f],
    FlatCompletion f → HasAmpleLineBundle (specialFiber f) →
    (completionOnEtale f).IsEquivalence ∧
      ∀ (U : X.Etale) (S : Sieve U),
        S ∈ X.smallEtaleTopology U ↔
          S.functorPushforward (completionOnEtale f) ∈
            (specialFiber f).smallEtaleTopology ((completionOnEtale f).obj U)) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := CommRingCat.of (ULift.{u} ℤ_[2])
  let B := Spec R
  let r : R := 2
  let s := (Scheme.ΓSpecIso R).inv r
  let U := B.basicOpen s
  let X := U.toScheme
  let f : X ⟶ padicBase 2 := U.ι
  have hu : U = PrimeSpectrum.basicOpen r := basicOpen_eq_of_affine r
  have hf : FlatCompletion f := by
    intro n
    letI : Flat f := inferInstanceAs (Flat U.ι)
    infer_instance
  have he : IsEmpty (specialFiber f) := by
    apply Scheme.isEmpty_pullback
    change Disjoint (Set.range U.ι) (Set.range (residueInclusion 2))
    rw [Scheme.Opens.range_ι, hu]
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨y, rfl⟩ := hz'
    apply (PrimeSpectrum.mem_basicOpen r _).mp hz
    change (2 : ULift.{u} ℤ_[2]) ∈
      (PrimeSpectrum.comap (PadicInt.toZMod (p := 2)).ulift y).asIdeal
    change (PadicInt.toZMod (p := 2)).ulift (2 : ULift.{u} ℤ_[2]) ∈ y.asIdeal
    have hz0 : (PadicInt.toZMod (p := 2)).ulift (2 : ULift.{u} ℤ_[2]) = 0 := by
      apply ULift.ext
      change PadicInt.toZMod (p := 2) (2 : ℤ_[2]) = 0
      change PadicInt.toZMod (p := 2) ((2 : ℕ) : ℤ_[2]) = 0
      rw [map_natCast]
      exact ZMod.natCast_self 2
    rw [hz0]
    exact Ideal.zero_mem _
  letI : IsEmpty (specialFiber f) := he
  have ha : HasAmpleLineBundle (specialFiber f) := by
    refine ⟨⟨?_⟩, structureModule _, ?_, ?_⟩
    · rw [Set.univ_eq_empty_iff.mpr he]
      exact isCompact_empty
    · intro x
      exact isEmptyElim x
    · intro x
      exact isEmptyElim x
  letI : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType U.ι)
  letI : QuasiCompact f := inferInstanceAs (QuasiCompact (B.basicOpen s).ι)
  let W : X.Etale := Scheme.Etale.mk (𝟙 X)
  have hh := (h 2 X f hf ha).2 W (⊥ : Sieve W)
  rw [Sieve.functorPushforward_bot, empty_cover_iff, empty_cover_iff] at hh
  have he' : IsEmpty ((completionOnEtale f).obj W).left := by
    let g : ((completionOnEtale f).obj W).left ⟶ specialFiber f :=
      ((completionOnEtale f).obj W).hom
    exact ⟨fun x => he.false (g x)⟩
  have hX : IsEmpty X := hh.mpr he'
  letI : IsDomain (ULift.{u} ℤ_[2]) :=
    Function.Injective.isDomain ULift.ringEquiv ULift.ringEquiv.injective
  have hbot : (⊥ : PrimeSpectrum (ULift.{u} ℤ_[2])) ∈ U := by
    rw [hu]
    change (⊥ : PrimeSpectrum (ULift.{u} ℤ_[2])) ∈
      PrimeSpectrum.basicOpen (2 : ULift.{u} ℤ_[2])
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    change (2 : ULift.{u} ℤ_[2]) ≠ 0
    intro e
    have e' : (2 : ℤ_[2]) = 0 := congrArg ULift.down e
    norm_num at e'
  exact hX.false (⟨(⊥ : PrimeSpectrum (ULift.{u} ℤ_[2])), hbot⟩ : X)

end OMA.P_mo_294964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294964.main) :=
  OMA.P_mo_294964.counterexample
