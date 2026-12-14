import OMAStatements.S_arxiv_2610_04634

namespace OMA.S_arxiv_2610_04634

open Monoid.CoprodI

def coprodMap {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    (f : ∀ i, M i →* M i) : Monoid.CoprodI M →* Monoid.CoprodI M :=
  Monoid.CoprodI.lift fun i => (of : M i →* Monoid.CoprodI M).comp (f i)

theorem coprodMap_injective {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]
    (f : ∀ i, M i →* M i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (coprodMap f) := by
  classical
  -- Applying the factor maps to a reduced word preserves its sequence of indices.
  have hWord (w : Word M) :
      ∃ v : Word M, v.fstIdx = w.fstIdx ∧ v.prod = coprodMap f w.prod := by
    induction w using Word.consRecOn with
    | empty => exact ⟨Word.empty, rfl, by simp⟩
    | cons i m w hidx hm ih =>
      obtain ⟨v, he, hp⟩ := ih
      have hv : f i m ≠ 1 := fun h => hm (hf i (h.trans (map_one (f i)).symm))
      exact ⟨Word.cons (f i m) v (he ▸ hidx) hv, by simp, by simp [coprodMap, hp]⟩
  have hEmpty (w : Word M) : w.fstIdx = none → w.prod = 1 := by
    induction w using Word.consRecOn <;> simp
  apply (injective_iff_map_eq_one (coprodMap f)).2
  intro a ha
  obtain ⟨w, rfl⟩ := (Word.equiv (M := M)).symm.surjective a
  change coprodMap f w.prod = 1 at ha
  change w.prod = 1
  obtain ⟨v, he, hp⟩ := hWord w
  have hv : v = Word.empty := (Word.equiv (M := M)).symm.injective (hp.trans ha)
  exact hEmpty w (by simpa [hv, Word.fstIdx, Word.empty] using he.symm)

def factorPower (N : ℤ) (i : Bool) : FreeGroup Unit →* FreeGroup Unit :=
  FreeGroup.lift fun _ => FreeGroup.of () ^ (if i then -N else 1 : ℤ)

theorem factorPower_apply (N : ℤ) (i : Bool) (a : FreeGroup Unit) :
    factorPower N i a = a ^ (if i then -N else 1 : ℤ) := by
  obtain ⟨m, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective a
  change factorPower N i (FreeGroup.of () ^ m) =
    ((FreeGroup.of () : FreeGroup Unit) ^ m) ^ (if i then -N else 1 : ℤ)
  simp only [map_zpow, factorPower, FreeGroup.lift_apply_of, ← zpow_mul]
  rw [mul_comm]

def powerEnd (N : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h ^ (-N) else x

theorem powerEnd_injective (N : ℤ) (hN : N ≠ 0) :
    Function.Injective (powerEnd N) := by
  have hcomp :
      freeGroupEquivCoprodI.toMonoidHom.comp (powerEnd N) =
        (coprodMap (factorPower N)).comp freeGroupEquivCoprodI.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [powerEnd, coprodMap, factorPower]
  have hfac (i : Bool) : Function.Injective (factorPower N i) := by
    intro a b hab
    simp only [factorPower_apply] at hab
    exact zpow_left_injective (by cases i <;> simp [hN]) hab
  intro a b hab
  apply freeGroupEquivCoprodI.injective
  apply coprodMap_injective (factorPower N) hfac
  exact DFunLike.congr_fun hcomp a |>.symm.trans
    ((congrArg freeGroupEquivCoprodI hab).trans (DFunLike.congr_fun hcomp b))

def twistH (p : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h * x ^ p else x

def twistX (p : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h else h ^ p * x

theorem twistH_injective (p : ℤ) : Function.Injective (twistH p) := by
  have hcomp : (twistH (-p)).comp (twistH p) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [twistH, mul_assoc]
  exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

theorem twistX_injective (p : ℤ) : Function.Injective (twistX p) := by
  have hcomp : (twistX (-p)).comp (twistX p) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [twistX, ← mul_assoc]
  exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

end OMA.S_arxiv_2610_04634

open OMA.S_arxiv_2610_04634

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04634.main := by
  intro p N hN
  have hl : lowerEnd p N = (powerEnd N).comp (twistH (-p)) := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [lowerEnd, powerEnd, twistH]
  have hu : upperEnd N = (twistX 1).comp (powerEnd N) := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [upperEnd, powerEnd, twistX]
  have hword : powerEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x := by
    simp [powerEnd, ← zpow_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact (powerEnd_injective N hN).comp (twistH_injective (-p))
  · rw [hu]
    exact (twistX_injective 1).comp (powerEnd_injective N hN)
  · simp [lowerEnd, mul_inv_rev]
    group
  · simp [upperEnd, mul_inv_rev]
    group
  · intro n hn
    have hne : h * x⁻¹ * h⁻¹ * x ≠ 1 := by decide +kernel
    have himage : h ^ (-N) * x⁻¹ * h ^ N * x ≠ 1 := by
      rw [← hword, ← map_one (powerEnd N)]
      exact fun he => hne (powerEnd_injective N hN he)
    exact (IsMulTorsionFree.zpow_eq_one_iff_right himage).mp hn
