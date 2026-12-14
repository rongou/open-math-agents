import OMAStatements.S_mo_224812
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Order.Zorn
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
Realize a nonabelian finite q-group as a Galois group of a fixed field in a
rational-function field, for a prime q distinct from p. Choose a maximal
intermediate field where a primitive element keeps its minimal polynomial
irreducible. Sylow fixed fields force all finite extension degrees to be
q-powers; restriction of automorphisms still surjects onto the initial
nonabelian Galois group.
-/

namespace OMA.P_mo_224812

abbrev Pol (G : Type) := MvPolynomial G ℚ
abbrev Frac (G : Type) := FractionRing (Pol G)

noncomputable def polynomialAction (G : Type) [Group G] : G →* ((Pol G) ≃+* (Pol G)) where
  toFun g := (MvPolynomial.renameEquiv ℚ (Equiv.mulLeft g)).toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    change MvPolynomial.rename (fun a : G => 1 * a) x = x
    rw [show (fun a : G => 1 * a) = id by funext a; exact one_mul a]
    exact MvPolynomial.rename_id_apply x
  map_mul' g h := by
    apply RingEquiv.ext
    intro x
    change MvPolynomial.rename (fun a : G => (g * h) * a) x =
      MvPolynomial.rename (fun a : G => g * a) (MvPolynomial.rename (fun a : G => h * a) x)
    rw [MvPolynomial.rename_rename]
    simp [Function.comp_def, mul_assoc]

theorem polynomialAction_injective (G : Type) [Group G] :
    Function.Injective (polynomialAction G) := by
  intro g h e
  have hh := DFunLike.congr_fun e (MvPolynomial.X (1 : G))
  change MvPolynomial.rename (fun a : G => g * a) (MvPolynomial.X 1) =
    MvPolynomial.rename (fun a : G => h * a) (MvPolynomial.X 1) at hh
  simpa using hh

noncomputable def fractionActionHom (G : Type) [Group G] : G →* (Frac G ≃+* Frac G) :=
  (IsFractionRing.ringEquivOfRingEquivHom (Pol G) (Frac G)).comp (polynomialAction G)

noncomputable instance fractionAction (G : Type) [Group G] : MulSemiringAction G (Frac G) :=
  MulSemiringAction.compHom (Frac G) (fractionActionHom G)

instance fractionFaithful (G : Type) [Group G] : FaithfulSMul G (Frac G) where
  eq_of_smul_eq_smul := by
    intro g h he
    apply polynomialAction_injective G
    apply IsFractionRing.ringEquivOfRingEquivHom_injective (Pol G) (Frac G)
    exact RingEquiv.ext he

noncomputable abbrev Base (G : Type) [Group G] := FixedPoints.subfield G (Frac G)

theorem finiteRealization (G : Type) [Group G] [Finite G] :
    IsGalois (Base G) (Frac G) ∧
    Module.finrank (Base G) (Frac G) = Nat.card G ∧
    Nonempty (G ≃* (Frac G ≃ₐ[Base G] Frac G)) :=
  ⟨IsGaloisGroup.isGalois G (Base G) (Frac G),
    (IsGaloisGroup.card_eq_finrank G (Base G) (Frac G)).symm,
    ⟨IsGaloisGroup.mulEquivAlgEquiv G (Base G) (Frac G)⟩⟩

end OMA.P_mo_224812

namespace OMA.P_mo_224812

structure Heis (q : ℕ) where
  x : ZMod q
  y : ZMod q
  z : ZMod q

theorem Heis.coords_ext {q : ℕ} {a b : Heis q}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

def Heis.coords (q : ℕ) : Heis q ≃ ZMod q × ZMod q × ZMod q where
  toFun a := (a.x, a.y, a.z)
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl

instance Heis.finite (q : ℕ) [NeZero q] : Finite (Heis q) :=
  Finite.of_equiv _ (Heis.coords q).symm

def Heis.mul {q : ℕ} (a b : Heis q) : Heis q :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

def Heis.one {q : ℕ} : Heis q := ⟨0, 0, 0⟩

def Heis.inv {q : ℕ} (a : Heis q) : Heis q :=
  ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

instance Heis.group (q : ℕ) : Group (Heis q) where
  one := Heis.one
  mul := Heis.mul
  inv := Heis.inv
  mul_assoc a b c := by
    change Heis.mul (Heis.mul a b) c = Heis.mul a (Heis.mul b c)
    apply Heis.coords_ext <;> simp only [Heis.mul] <;> ring
  one_mul a := by
    change Heis.mul Heis.one a = a
    apply Heis.coords_ext <;> simp [Heis.mul, Heis.one]
  mul_one a := by
    change Heis.mul a Heis.one = a
    apply Heis.coords_ext <;> simp [Heis.mul, Heis.one]
  inv_mul_cancel a := by
    change Heis.mul (Heis.inv a) a = Heis.one
    apply Heis.coords_ext <;> simp only [Heis.mul, Heis.inv, Heis.one] <;> ring

theorem Heis.card_eq (q : ℕ) [NeZero q] : Nat.card (Heis q) = q ^ 3 := by
  rw [Nat.card_congr (Heis.coords q)]
  simp [Nat.card_eq_fintype_card, ZMod.card, pow_succ, mul_assoc]

theorem Heis.not_comm (q : ℕ) [Nontrivial (ZMod q)] :
    ∃ a b : Heis q, a * b ≠ b * a := by
  refine ⟨⟨1,0,0⟩, ⟨0,1,0⟩, ?_⟩
  intro h
  have hz := congrArg Heis.z h
  change 0 + 0 + (1 : ZMod q) * 1 = 0 + 0 + 0 * 0 at hz
  simp at hz

end OMA.P_mo_224812

namespace OMA.P_mo_224812

open IntermediateField Polynomial Module

theorem galoisRankOfNoCoprimeIntermediate
    (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsGalois K E] (q : ℕ) [Fact q.Prime]
    (h : ∀ F : IntermediateField K E, ¬ q ∣ finrank K F → F = ⊥) :
    ∃ a : ℕ, finrank K E = q ^ a := by
  let P : Sylow q (E ≃ₐ[K] E) := Classical.choice inferInstance
  have hp : ¬ q ∣ finrank K (IntermediateField.fixedField (P : Subgroup (E ≃ₐ[K] E))) := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact P.not_dvd_index
  have hb := h _ hp
  have he : (P : Subgroup (E ≃ₐ[K] E)) = ⊤ := by
    rw [← IntermediateField.fixingSubgroup_fixedField (P : Subgroup (E ≃ₐ[K] E)),
      hb, IntermediateField.fixingSubgroup_bot]
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup'
  refine ⟨a, ?_⟩
  rw [← ha, he, Subgroup.card_top]
  exact (IsGalois.card_aut_eq_finrank K E).symm

theorem minimalPolyCoprime (K F W : Type*) [Field K] [Field F] [Field W]
    [Algebra K F] [Algebra F W] [Algebra K W] [IsScalarTower K F W]
    (a : W) (ha : IsIntegral K a)
    (hc : Nat.Coprime (minpoly K a).natDegree (finrank K F)) :
    minpoly F a = (minpoly K a).map (algebraMap K F) := by
  have hd : (K⟮a⟯ : IntermediateField K W).LinearDisjoint F :=
    LinearDisjoint.of_finrank_coprime (by rwa [adjoin.finrank ha])
  let : Algebra.IsAlgebraic K K⟮a⟯ := isAlgebraic_adjoin_simple ha
  have hr := hd.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hj : adjoin F (↑(K⟮a⟯ : IntermediateField K W) : Set W) = F⟮a⟯ := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      exact (show K⟮a⟯ ≤ (F⟮a⟯ : IntermediateField F W).restrictScalars K from
        (adjoin_simple_le_iff).2 (mem_adjoin_simple_self F a))
    · apply adjoin_le_iff.mpr
      exact Set.singleton_subset_iff.mpr (subset_adjoin F _ (mem_adjoin_simple_self K a))
  rw [hj] at hr
  have hd' : finrank F F⟮a⟯ = finrank K K⟮a⟯ := congrArg Cardinal.toNat hr
  rw [adjoin.finrank ha, adjoin.finrank (ha.tower_top : IsIntegral F a)] at hd'
  have hm := (minpoly.monic ha).map (algebraMap K F)
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ha.tower_top) hm
    (minpoly.dvd_map_of_isScalarTower K F a)
  rw [natDegree_map_eq_of_injective (algebraMap K F).injective, hd']

end OMA.P_mo_224812

namespace OMA.P_mo_224812

open IntermediateField Polynomial Module

theorem maximalIrreducible (K W : Type*) [Field K] [Field W] [Algebra K W]
    (p : K[X]) (hp : Irreducible p) :
    ∃ S : IntermediateField K W,
      Maximal (fun E : IntermediateField K W => Irreducible (p.map (algebraMap K E))) S := by
  classical
  let Good : Set (IntermediateField K W) := {E | Irreducible (p.map (algebraMap K E))}
  refine zorn_le₀ Good ?_
  intro c hc hchain
  by_cases hn : c.Nonempty
  · let S : IntermediateField K W := sSup c
    refine ⟨S, ?_, fun E hE => le_sSup hE⟩
    change Irreducible (p.map (algebraMap K S))
    refine ⟨?_, ?_⟩
    · exact (not_isUnit_of_natDegree_pos _ (by simpa using hp.natDegree_pos))
    · intro f g he
      let T : Finset W := f.coeffs.image Subtype.val ∪ g.coeffs.image Subtype.val
      have hTS : adjoin K (T : Set W) ≤ S := by
        apply adjoin_le_iff.mpr
        intro x hx
        have hx' : x ∈ T := hx
        rcases Finset.mem_union.mp hx' with h | h
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
          exact y.property
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
          exact y.property
      obtain ⟨E, hE, hTE⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).mp
        (adjoin_finset_isCompactElement (F := K) T) c hn hchain.directedOn hTS
      let i : E →ₐ[K] S := inclusion (le_sSup hE)
      have liftF : f ∈ lifts i.toRingHom := by
        apply (lifts_iff_coeffs_subset_range (f := i.toRingHom) f).mpr
        intro x hx
        refine ⟨⟨x.val, hTE <| subset_adjoin K _ ?_⟩, Subtype.ext rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hx)
      have liftG : g ∈ lifts i.toRingHom := by
        apply (lifts_iff_coeffs_subset_range (f := i.toRingHom) g).mpr
        intro x hx
        refine ⟨⟨x.val, hTE <| subset_adjoin K _ ?_⟩, Subtype.ext rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hx)
      obtain ⟨f', hf'⟩ := (mem_lifts (f := i.toRingHom) f).mp liftF
      obtain ⟨g', hg'⟩ := (mem_lifts (f := i.toRingHom) g).mp liftG
      have he' : p.map (algebraMap K E) = f' * g' := by
        apply map_injective i.toRingHom i.injective
        rw [Polynomial.map_mul, hf', hg', ← he, Polynomial.map_map]
        congr 1
      rcases (hc hE : Irreducible (p.map (algebraMap K E))).2 he' with hh | hh
      · exact Or.inl (hf' ▸ hh.map (mapRingHom i.toRingHom))
      · exact Or.inr (hg' ▸ hh.map (mapRingHom i.toRingHom))
  · refine ⟨⊥, ?_, fun E hE => False.elim (hn ⟨E,hE⟩)⟩
    change Irreducible (p.map (algebraMap K (⊥ : IntermediateField K W)))
    have e := (botEquiv K W).symm
    have hh := (MulEquiv.irreducible_iff (x := p) (Polynomial.mapEquiv e.toRingEquiv)).mpr hp
    change Irreducible (p.map e.toRingHom) at hh
    rwa [show e.toRingHom = algebraMap K (⊥ : IntermediateField K W) by
      apply RingHom.ext
      intro x
      change e x = _
      simpa only [Algebra.algebraMap_self_apply] using e.commutes x] at hh

end OMA.P_mo_224812

namespace OMA.P_mo_224812

open IntermediateField Polynomial Module

theorem primitiveRestrictionSurjective
    (K E S W : Type*) [Field K] [Field E] [Field S] [Field W]
    [Algebra K E] [Algebra K S] [Algebra K W] [Algebra E W] [Algebra S W]
    [IsScalarTower K E W] [IsScalarTower K S W]
    [FiniteDimensional K E] [IsGalois K E] [Normal S W]
    (a : E) (ha : K⟮a⟯ = ⊤)
    (hi : Irreducible ((minpoly K a).map (algebraMap K S))) :
    Function.Surjective (restrictRestrictAlgEquivMapHom K E S W) := by
  intro φ
  let e : E →ₐ[K] W := IsScalarTower.toAlgHom K E W
  let p := (minpoly K a).map (algebraMap K S)
  have hp : p.Monic := (minpoly.monic (IsIntegral.of_finite K a)).map _
  have hx : aeval (e a) p = 0 := by
    change aeval (e a) ((minpoly K a).map (algebraMap K S)) = 0
    rw [aeval_map_algebraMap S, ← minpoly.algHom_eq e e.injective a, minpoly.aeval]
  have hy : aeval (e (φ a)) p = 0 := by
    change aeval (e (φ a)) ((minpoly K a).map (algebraMap K S)) = 0
    rw [aeval_map_algebraMap S]
    rw [← minpoly.algHom_eq e e.injective a]
    exact ((isConjRoot_algHom_iff e).2 (isConjRoot_of_algEquiv a φ)).aeval_eq_zero
  have hmin : p = minpoly S (e (φ a)) :=
    minpoly.eq_of_irreducible_of_monic hi hy hp
  have hconj : IsConjRoot S (e (φ a)) (e a) :=
    isConjRoot_of_aeval_eq_zero ⟨p, hp, hy⟩ (hmin ▸ hx)
  obtain ⟨ρ, hρ⟩ := hconj.exists_algEquiv
  refine ⟨ρ, ?_⟩
  let θ := restrictRestrictAlgEquivMapHom K E S W ρ
  have hAt : e (θ a) = e (φ a) := by
    change algebraMap E W ((restrictRestrictAlgEquivMapHom K E S W ρ) a) = e (φ a)
    change algebraMap E W (((MulSemiringAction.toAlgEquiv K W ρ).restrictNormal E) a) = _
    rw [AlgEquiv.restrictNormal_commutes]
    exact hρ
  have hsplit (x : E) : ((minpoly K x).map (algebraMap K W)).Splits :=
    ((normal_iff.mp (inferInstance : Normal K E) x).2).of_algHom e
  have hHom : e.comp θ.toAlgHom = e.comp φ.toAlgHom :=
    (Field.primitive_element_iff_algHom_eq_of_eval' K W hsplit a).mp ha hAt
  ext x
  exact e.injective (DFunLike.congr_fun hHom x)

end OMA.P_mo_224812

namespace OMA.P_mo_224812

open IntermediateField Polynomial Module

theorem maximalNoCoprimeIntermediate
    (K W : Type*) [Field K] [Field W] [Algebra K W]
    (a : W) (ha : IsIntegral K a) (q : ℕ) [hq : Fact q.Prime] (b : ℕ)
    (S : IntermediateField K W)
    (hdeg : (minpoly K a).natDegree = q ^ b)
    (hmax : Maximal (fun T : IntermediateField K W =>
      Irreducible ((minpoly K a).map (algebraMap K T))) S)
    (F : IntermediateField S W) [FiniteDimensional S F] (hF : ¬ q ∣ finrank S F) :
    F = ⊥ := by
  let T := F.restrictScalars K
  letI : Algebra K F := ((algebraMap S F).comp (algebraMap K S)).toAlgebra
  let : IsScalarTower K S F := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K F W := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K W x = algebraMap S W (algebraMap K S x)
    exact IsScalarTower.algebraMap_apply K S W x
  have he : (minpoly K a).map (algebraMap K S) = minpoly S a := by
    exact minpoly.eq_of_irreducible_of_monic hmax.1
      (by rw [aeval_map_algebraMap S, minpoly.aeval])
      ((minpoly.monic ha).map _)
  have hc : Nat.Coprime (minpoly S a).natDegree (finrank S F) := by
    rw [← he, natDegree_map, hdeg]
    exact (hq.out.coprime_pow_of_not_dvd hF).symm
  have hgoodF : Irreducible ((minpoly K a).map (algebraMap K F)) := by
    rw [IsScalarTower.algebraMap_eq K S F, ← Polynomial.map_map, he,
      ← minimalPolyCoprime S F W a ha.tower_top hc]
    exact minpoly.irreducible (ha.tower_top : IsIntegral F a)
  have hgood : Irreducible ((minpoly K a).map (algebraMap K T)) := hgoodF
  have hST : S ≤ T := fun x hx => F.algebraMap_mem ⟨x, hx⟩
  have hTS := hmax.2 hgood hST
  apply IntermediateField.restrictScalars_injective K
  rw [restrictScalars_bot_eq_self]
  exact le_antisymm hTS hST

theorem allFiniteDegreeDividesQPower
    (S W : Type*) [Field S] [Field W] [Algebra S W] [IsAlgClosed W] [IsGalois S W]
    (q : ℕ) [Fact q.Prime]
    (hNo : ∀ F : IntermediateField S W, ∀ [FiniteDimensional S F],
      ¬ q ∣ finrank S F → F = ⊥)
    (L : Type*) [Field L] [Algebra S L] [FiniteDimensional S L] :
    ∃ a : ℕ, finrank S L ∣ q ^ a := by
  let φ : L →ₐ[S] W := IsAlgClosed.lift
  let L' := φ.fieldRange
  let : FiniteDimensional S L' := φ.toLinearMap.finiteDimensional_range
  let N := normalClosure S L' W
  have hle : L' ≤ N := fun x hx => L'.val.fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
  have hg (F : IntermediateField S N) (hf : ¬ q ∣ finrank S F) : F = ⊥ := by
    let j := N.val
    let : FiniteDimensional S (F.map j) := (F.equivMap j).toLinearEquiv.finiteDimensional
    have hm : F.map j = ⊥ := hNo _ (by rwa [← (F.equivMap j).toLinearEquiv.finrank_eq])
    exact (IntermediateField.map_injective j) (hm.trans (map_bot j).symm)
  obtain ⟨a, ha⟩ := galoisRankOfNoCoprimeIntermediate S N q hg
  refine ⟨a, ?_⟩
  rw [← ha, (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finrank_eq]
  exact finrank_dvd_of_le_right hle

end OMA.P_mo_224812

namespace OMA.P_mo_224812

open IntermediateField Polynomial Module

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 320000 in
theorem constructField (p : ℕ) (hp : p.Prime) :
    ∃ (K : Type) (_ : Field K),
      (∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
        ¬ p ∣ Module.finrank K L) ∧
      ∃ σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, σ * τ ≠ τ * σ := by
  let q : ℕ := if p = 2 then 3 else 2
  have hq : q.Prime := by
    dsimp [q]
    split <;> decide
  have hne : p ≠ q := by
    dsimp [q]
    split
    · rename_i h
      rw [h]
      decide
    · assumption
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (1 < q) := ⟨hq.one_lt⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  let G := Heis q
  let K := Base G
  let E := Frac G
  let W := AlgebraicClosure E
  let : FiniteDimensional K E := IsGaloisGroup.finiteDimensional G K E
  let : IsGalois K E := (finiteRealization G).1
  let : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  let a : W := algebraMap E W α
  have ha : IsIntegral K a :=
    (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K E W)
  have he : minpoly K a = minpoly K α :=
    minpoly.algebraMap_eq (algebraMap E W).injective α
  have hdeg : (minpoly K a).natDegree = q ^ 3 := by
    rw [he, (Field.primitive_element_iff_minpoly_natDegree_eq K α).mp hα,
      (finiteRealization G).2.1, Heis.card_eq]
  obtain ⟨S, hS⟩ := maximalIrreducible K W (minpoly K a) (minpoly.irreducible ha)
  let : IsAlgClosure S W :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) (A := W) S⟩
  have hirr : Irreducible ((minpoly K α).map (algebraMap K S)) :=
    he ▸ hS.1
  let ρ := restrictRestrictAlgEquivMapHom K E S W
  have hs : Function.Surjective ρ :=
    primitiveRestrictionSurjective K E S W α hα hirr
  have hE := (finiteRealization G).2.2
  obtain ⟨e⟩ := hE
  obtain ⟨g, h, hgh⟩ := Heis.not_comm q
  obtain ⟨x, hx⟩ := hs (e g)
  obtain ⟨y, hy⟩ := hs (e h)
  have hxy : x * y ≠ y * x := by
    intro heq
    have hh := congrArg ρ heq
    rw [map_mul, map_mul, hx, hy, ← map_mul, ← map_mul] at hh
    exact hgh (e.injective hh)
  let t := (IsAlgClosure.equiv S W (AlgebraicClosure S)).autCongr
  refine ⟨S, inferInstance, ?_, t x, t y, ?_⟩
  · intro L _ _ hL hpL
    obtain ⟨b, hb⟩ := allFiniteDegreeDividesQPower S W q
      (maximalNoCoprimeIntermediate K W a ha q 3 S hdeg hS) L
    exact hne (Nat.prime_eq_prime_of_dvd_pow hp hq (hpL.trans hb))
  · intro h'
    rw [← map_mul, ← map_mul] at h'
    exact hxy (t.injective h')

end OMA.P_mo_224812

theorem OMA.solution : type_of% @OMA.S_mo_224812.main := by
  exact OMA.P_mo_224812.constructField
