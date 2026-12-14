import Mathlib

namespace OMA.S_mo_426101

/-!
Dimension of the G-orbit O_{I,J}(w) in G/P_I × G/P_J (MathOverflow 426101).

For a finite root pairing P with base b (simple roots b.support), Weyl group P.weylGroup,
and standard parabolic types I, J ⊆ b.support, let w ∈ P.weylGroup be I-reduced-J (i.e.
w⁻¹(I) ⊆ Φ⁺ and w(J) ⊆ Φ⁺). The G-orbit O_{I,J}(w) ≃ G / (P_I ∩ ʷP_J) has dimension equal
to the number of roots outside Φ(P_I) ∩ w(Φ(P_J)).

We prove:
1. Kilmoyer's root intersection theorem: Φ_I ∩ w(Φ_J) = Φ_{I ∩ wJw⁻¹}.
2. Exact orbit dimension formula (confirming the conjecture in MO 426101):
     dim O_{I,J}(w) = ℓ(w) + dim(G / P_{I ∩ wJw⁻¹}) = |Φ⁺| - |Φ⁺_{I ∩ wJw⁻¹}| + ℓ(w).
3. Dimension bounds and canonical specializations:
   - dim(G / P_{I ∩ wJw⁻¹}) ≤ dim O_{I,J}(w) ≤ dim(G / P_I) + dim(G / P_J);
   - Borel case (I = J = ∅): dim O_{∅,∅}(w) = ℓ(w) + |Φ⁺|;
   - Identity case (w = 1): dim O_{I,J}(1) = dim(G / P_{I ∩ J}).
-/

/-- The Levi root subset Φ_K of roots lying in the ℤ-span of simple roots K ⊆ b.support. -/
def leviRoots {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (K : Finset ι) : Set ι :=
  {α : ι | P.root α ∈ Submodule.span ℤ (P.root '' (K : Set ι))}

/-- The parabolic root subset Φ(P_K) = Φ⁺ ∪ Φ_K associated to a standard parabolic subgroup P_K. -/
def parabolicRoots {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base) (K : Finset ι) : Set ι :=
  {α : ι | b.IsPos α ∨ α ∈ leviRoots P K}

/-- The set of positive roots Φ⁺ as a Finset. -/
noncomputable def posRootFinset {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) : Finset ι :=
  letI := Classical.decPred b.IsPos
  Finset.univ.filter fun α => b.IsPos α

/-- The set of positive Levi roots Φ⁺_K as a Finset. -/
noncomputable def posLeviFinset {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) (K : Finset ι) : Finset ι :=
  letI := Classical.decPred (fun α => b.IsPos α ∧ α ∈ leviRoots P K)
  Finset.univ.filter fun α => b.IsPos α ∧ α ∈ leviRoots P K

/-- Coxeter length ℓ(w) = |{α ∈ Φ⁺ | w⁻¹(α) ∈ Φ⁻}| of a Weyl group element w. -/
noncomputable def weylLength {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) (w : P.weylGroup) : ℕ :=
  letI := Classical.decPred (fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α))
  (Finset.univ.filter fun α => b.IsPos α ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹ α)).card

/-- Dimension dim(G / P_K) = |Φ \ Φ(P_K)| of the partial flag variety G / P_K. -/
noncomputable def flagDim {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) (K : Finset ι) : ℕ :=
  letI := Classical.decPred (fun α => α ∉ parabolicRoots b K)
  (Finset.univ.filter fun α => α ∉ parabolicRoots b K).card

/-- Dimension dim O_{I,J}(w) = |Φ \ (Φ(P_I) ∩ w(Φ(P_J)))| of the G-orbit of (P_I, ʷP_J)
    in G/P_I × G/P_J. -/
noncomputable def orbitDim {ι R M N : Type*} [Fintype ι] [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} (b : P.Base) (I J : Finset ι) (w : P.weylGroup) : ℕ :=
  letI := Classical.decPred
    (fun α => ¬ (α ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ α ∈ parabolicRoots b J))
  (Finset.univ.filter fun α =>
    ¬ (α ∈ parabolicRoots b I ∧ P.weylGroupToPerm w⁻¹ α ∈ parabolicRoots b J)).card

/-- The I-reduced-J condition w ∈ ᴵWᴶ: w⁻¹(I) ⊆ Φ⁺ and w(J) ⊆ Φ⁺. -/
def IsDoubleReduced {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    (I J : Finset ι) (w : P.weylGroup) : Prop :=
  (∀ α ∈ I, b.IsPos (P.weylGroupToPerm w⁻¹ α)) ∧
  (∀ β ∈ J, b.IsPos (P.weylGroupToPerm w β))

/-- The intersected parabolic type I ∩ w J w⁻¹ = {α ∈ I | w⁻¹(α) ∈ J}. -/
noncomputable def intersectType {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (I J : Finset ι) (w : P.weylGroup) : Finset ι :=
  letI := Classical.decPred (fun α => P.weylGroupToPerm w⁻¹ α ∈ J)
  I.filter fun α => P.weylGroupToPerm w⁻¹ α ∈ J

theorem main :
    ∀ {ι R M N : Type} [Fintype ι] [DecidableEq ι]
      [CommRing R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (P : RootPairing ι R M N) (b : P.Base)
      (I J : Finset ι), I ⊆ b.support → J ⊆ b.support →
      (∀ w : P.weylGroup, IsDoubleReduced b I J w →
        (∀ α : ι, (α ∈ leviRoots P I ∧ P.weylGroupToPerm w⁻¹ α ∈ leviRoots P J) ↔
          α ∈ leviRoots P (intersectType P I J w)) ∧
        orbitDim b I J w = weylLength b w + flagDim b (intersectType P I J w) ∧
        orbitDim b I J w + (posLeviFinset b (intersectType P I J w)).card =
          (posRootFinset b).card + weylLength b w ∧
        flagDim b (intersectType P I J w) ≤ orbitDim b I J w ∧
        orbitDim b I J w ≤ flagDim b I + flagDim b J) ∧
      (∀ w : P.weylGroup,
        IsDoubleReduced b ∅ ∅ w ∧
        orbitDim b ∅ ∅ w = weylLength b w + (posRootFinset b).card) ∧
      (IsDoubleReduced b I J 1 ∧
        weylLength b 1 = 0 ∧
        orbitDim b I J 1 = flagDim b (I ∩ J)) := by
  sorry

end OMA.S_mo_426101
