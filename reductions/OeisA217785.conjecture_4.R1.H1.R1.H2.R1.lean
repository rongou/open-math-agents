import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
import Mathlib

/-! Separate the existence of a prime with prescribed Frobenius from good
reduction of a finite set of algebraic numbers. The common denominator lets
the argument apply to nonmonic integer polynomials. -/

namespace OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1
open Polynomial NumberField

/-- Weak Chebotarev over the rationals, with a choice of residue embedding.
Changing the prime above p realizes a prescribed representative of its class. -/
def H1 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (σ : L ≃ₐ[ℚ] L) (bad : Finset ℕ), ∃ (p : ℕ) (hp : p.Prime), p ∉ bad ∧
    letI : Fact p.Prime := ⟨hp⟩
    ∃ r : 𝓞 L →+* AlgebraicClosure (ZMod p), ∀ a : 𝓞 L, r (σ • a) = r a ^ p

/-- A finite family of distinct algebraic numbers can be cleared of
denominators and stays distinct modulo every prime outside a finite set. -/
def H2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (A : Type) [Fintype A]
    (u : A ↪ L), ∃ (d : ℤ) (a : A → 𝓞 L) (bad : Finset ℕ),
    (∀ x, (a x : L) = d * u x) ∧ ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
    letI : Fact p.Prime := ⟨hp⟩
    ∀ r : 𝓞 L →+* AlgebraicClosure (ZMod p),
      (d : AlgebraicClosure (ZMod p)) ≠ 0 ∧ Function.Injective (r ∘ a)

/-- Evaluate the denominator-cleared equation in the integers before
sending it to a field where the denominator is invertible. -/
private lemma reduce_root {L E : Type} [Field L] [NumberField L] [Field E]
    (r : 𝓞 L →+* E) (P : ℤ[X]) (d : ℤ) (x : L) (a : 𝓞 L)
    (ha : (a : L) = d * x) (hx : P.eval₂ (Int.castRingHom L) x = 0)
    (hd : (d : E) ≠ 0) : P.eval₂ (Int.castRingHom E) (r a / d) = 0 := by
  let T := P.scaleRoots d
  have ht : T.eval₂ (Int.castRingHom (𝓞 L)) a = 0 := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [map_zero, hom_eval₂]
    rw [RingHom.ext_int ((algebraMap (𝓞 L) L).comp (Int.castRingHom (𝓞 L))) (Int.castRingHom L)]
    change (P.scaleRoots d).eval₂ (Int.castRingHom L) (a : L) = 0
    rw [ha]
    exact
      (scaleRoots_eval₂_eq_zero (s := d) (Int.castRingHom L) hx)
  have h := congrArg r ht
  rw [map_zero, hom_eval₂, RingHom.ext_int (r.comp _) (Int.castRingHom E)] at h
  have he := P.scaleRoots_eval₂_mul (Int.castRingHom E) (r a / d) d
  simp [hd, mul_div_cancel₀] at he
  exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left (pow_ne_zero _ hd)

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R1_H1_R1.H2 := by
  classical
  intro primeAt specialize P hpos f hsep hcycle
  obtain ⟨σ, hσ⟩ := hcycle
  let L := f.SplittingField
  let A := f.rootSet L
  have hgal : IsGalois ℚ f.SplittingField :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField)
      hsep
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := hgal
  obtain ⟨d, a, bad, ha, good⟩ := specialize L A ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨p, hp, hout, r, hr⟩ := primeAt L σ (bad ∪ Finset.Iic P.leadingCoeff.natAbs)
  let : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  let g := P.map (Int.castRingHom (ZMod p))
  obtain ⟨hd, hinj⟩ := good p hp (fun h => hout (Finset.mem_union_left _ h)) r
  let v (x : A) : E := r (a x) / d
  have hv : Function.Injective v := by
    intro x y h
    exact hinj ((div_left_inj' hd).mp h)
  have hroot (x : A) : aeval (v x) g = 0 := by
    have hx := (mem_rootSet.mp x.2).2
    change (aeval (x : L)) (P.map (Int.castRingHom ℚ)) = 0 at hx
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap ℚ L).comp _) (Int.castRingHom L)] at hx
    change aeval (v x) (P.map (Int.castRingHom (ZMod p))) = 0
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod p) E).comp _) (Int.castRingHom E)]
    exact reduce_root r P d x (a x) (ha x) hx hd
  have step (x : A) : v (σ • x) = (v x)^p := by
    have hax : a (σ • x) = σ • a x := by
      apply Subtype.ext
      change (a (σ • x) : L) = σ (a x : L)
      rw [ha, ha, map_mul, map_intCast]
      rfl
    have hdp : (d : E)^p = d := by
      simpa only [map_pow, map_intCast] using congrArg (algebraMap (ZMod p) E) (ZMod.pow_card (d : ZMod p))
    simp only [v, hax, div_pow, hdp]
    exact congrArg (fun t : E => t / d) (hr (a x))
  have cardA : Fintype.card A = P.natDegree :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans
      (natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ)
        from Int.cast_injective) P)
  obtain ⟨x⟩ : Nonempty A := Fintype.card_pos_iff.mp (cardA ▸ hpos)
  let m := minpoly (ZMod p) (v x)
  have hm : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hz (y : A) : aeval (v y) m = 0 := by
    obtain ⟨i, rfl⟩ := hσ x y
    induction i with
    | zero => simpa only [pow_zero, one_smul] using minpoly.aeval (ZMod p) (v x)
    | succ i ih =>
      rw [pow_succ', mul_smul, step]
      let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) E
      have he (t : E) : φ t = t^p := by
        simp [φ]
      rw [← he, aeval_algHom_apply φ, ih, map_zero]
  let w (y : A) : m.rootSet E := ⟨v y, mem_rootSet.mpr ⟨hm.ne_zero, hz y⟩⟩
  have hw : Function.Injective w := fun _ _ h => hv (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective w hw
  rw [cardA, Set.fintypeCard_eq_ncard] at hle
  have hmdeg := hle.trans (m.ncard_rootSet_le E)
  have hlc : ¬ (p : ℤ) ∣ P.leadingCoeff := by
    intro h
    have hP : P ≠ 0 := by rintro h; simp [h] at hpos
    have hn := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
    have hnat : p ∣ P.leadingCoeff.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hout (Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hnat)))
  have hlc' : (Int.castRingHom (ZMod p)) P.leadingCoeff ≠ 0 :=
    fun h => hlc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have heq : g.natDegree = P.natDegree := natDegree_map_eq_iff.mpr (Or.inl hlc')
  have hg : g ≠ 0 := by intro h; rw [h, natDegree_zero] at heq; omega
  have hdiv := minpoly.dvd (ZMod p) (v x) (hroot x)
  exact ⟨p, hp, hlc,
    (associated_of_dvd_of_natDegree_le hdiv hg (heq ▸ hmdeg)).irreducible hm⟩

end OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1
