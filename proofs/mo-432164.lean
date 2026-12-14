import OMAStatements.S_mo_432164
import Mathlib

-- Credit: @pmcao
open OMA.S_mo_432164 Polynomial Finset

theorem b (P : ℤ[X]) (m p : ℕ) [NeZero m] [NeZero p] :
    (imageSet P m).card ≤ (imageSet P (m * p)).card ∧
    (imageSet P (m * p)).card ≤ p * (imageSet P m).card := by
  classical
  let f := ZMod.castHom (dvd_mul_right m p) (ZMod m)
  have c (x : ZMod (m*p)) :
      f (P.eval₂ (Int.castRingHom _) x) = P.eval₂ (Int.castRingHom _) (f x) := by
    rw [hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have e : (imageSet P (m*p)).image f = imageSet P m := by
    simp only [imageSet, image_image]
    rw [show f ∘ _ = P.eval₂ (Int.castRingHom (ZMod m)) ∘ f from funext c,
      ← image_image, image_univ_of_surjective (ZMod.castHom_surjective _)]
  constructor
  · rw [← e]
    exact card_image_le
  · let g (x : ZMod (m*p)) := (x.val / m, f x)
    calc
      _ ≤ ((range p) ×ˢ imageSet P m).card := by
        apply card_le_card_of_injOn g
        · intro x hx
          apply mem_product.mpr
          refine ⟨mem_range.mpr ?_, ?_⟩
          · apply (Nat.div_lt_iff_lt_mul (NeZero.pos m)).mpr
            simpa [Nat.mul_comm] using x.val_lt
          · rw [← e]
            exact mem_image_of_mem f hx
        · intro x _ y _ he
          have a : x.val / m = y.val / m := congrArg Prod.fst he
          have b : x.val % m = y.val % m := by
            have d : (f x).val = (f y).val := congrArg ZMod.val (congrArg Prod.snd he)
            simpa only [f, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] using d
          apply ZMod.val_injective
          rw [← Nat.mod_add_div x.val m, ← Nat.mod_add_div y.val m, a, b]
      _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_432164.main := by
  refine ⟨b, 1 + 2 * X^3, 2, 2, Nat.prime_two, by decide, ?_⟩
  simp [unitsInImage, imageSet]
  decide
