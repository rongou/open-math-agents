import OMAStatements.S_mo_119510

open OMA.S_mo_119510

namespace OMA.P_mo_119510

lemma orientation_independent {A B : Type} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B]
    (f g : A →ₗ[ℤ] B) (a a' : A ≃ₗ[ℤ] ℤ) (b b' : B ≃ₗ[ℤ] ℤ)
    (h : ∀ x, b (g x) = a x) (h' : ∀ x, b' (g x) = a' x) :
    b (f (a.symm 1)) = b' (f (a'.symm 1)) := by
  let v := a.symm 1
  let w := a'.symm 1
  let c := a w
  have hw : w = c • v := by
    apply a.injective
    simp [c, v]
  have hb : b (g v) = 1 := by rw [h]; simp [v]
  have hb' : b' (g w) = 1 := by rw [h']; simp [w]
  have hc : c * b' (g v) = 1 := by
    simpa [hw, map_smul] using hb'
  have hx : f v = b (f v) • g v := by
    apply b.injective
    simp [hb]
  have hf : b' (f v) = b (f v) * b' (g v) := by
    calc
      b' (f v) = b' (b (f v) • g v) := congrArg b' hx
      _ = _ := by simp
  change b (f v) = b' (f w)
  calc
    b (f v) = b (f v) * (c * b' (g v)) := by rw [hc, mul_one]
    _ = c * (b (f v) * b' (g v)) := by ring
    _ = c * b' (f v) := by rw [hf]
    _ = b' (f w) := by rw [hw]; simp

end OMA.P_mo_119510

theorem OMA.solution : type_of% @OMA.S_mo_119510.main := by
  intro n U origin_mem f smooth fixedPoints first second
  unfold localIntersectionNumber
  apply OMA.P_mo_119510.orientation_independent _ (inclusionOnLocalHomology U origin_mem).hom
  · exact first.compatible
  · exact second.compatible
