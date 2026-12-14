import OMAStatements.S_mo_454973

open OMA.S_mo_454973

namespace OMA.P_mo_454973

theorem aff_inv : ∀ c d x : Fin 3, c ≠ 0 → c * (c * x + d - d) = x := by decide

theorem aff_inv2 : ∀ c d y : Fin 3, c ≠ 0 → c * (c * (y - d)) + d = y := by decide

def aff (c d : Fin 3) (h : c ≠ 0) : Equiv.Perm (Fin 3) where
  toFun x := c * x + d
  invFun y := c * (y - d)
  left_inv x := aff_inv c d x h
  right_inv y := aff_inv2 c d y h

theorem aff_apply (c d : Fin 3) (h : c ≠ 0) (x : Fin 3) : aff c d h x = c * x + d := rfl

theorem t3l : ∀ x y : Fin 3, ((2 * x + y) - (x + y), 2 * (x + y) - (2 * x + y)) = (x, y) := by
  decide

theorem t3r : ∀ u v : Fin 3, ((v - u) + (2 * u - v), 2 * (v - u) + (2 * u - v)) = (u, v) := by
  decide

def T3 : Equiv.Perm (Fin 3 × Fin 3) where
  toFun p := (p.1 + p.2, 2 * p.1 + p.2)
  invFun p := (p.2 - p.1, 2 * p.1 - p.2)
  left_inv p := t3l p.1 p.2
  right_inv p := t3r p.1 p.2

theorem T3_apply (x y : Fin 3) : T3 (x, y) = (x + y, 2 * x + y) := rfl

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem lat9 : ∀ a00 a01 : Fin 3, a00 ≠ a01 → ∀ a02 : Fin 3, a00 ≠ a02 → a01 ≠ a02 →
    ∀ a10 : Fin 3, a00 ≠ a10 → ∀ a11 : Fin 3, a10 ≠ a11 → a01 ≠ a11 →
    ∀ a12 : Fin 3, a10 ≠ a12 → a11 ≠ a12 → a02 ≠ a12 →
    ∀ a20 : Fin 3, a00 ≠ a20 → a10 ≠ a20 →
    ∀ a21 : Fin 3, a20 ≠ a21 → a01 ≠ a21 → a11 ≠ a21 →
    ∀ a22 : Fin 3, a20 ≠ a22 → a21 ≠ a22 → a02 ≠ a22 → a12 ≠ a22 →
    ∀ x y : Fin 3, ![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] x y =
      a00 + (a10 - a00) * x + (a01 - a00) * y := by
  decide

theorem affine (L : Fin 3 → Fin 3 → Fin 3) (h : Latin L) :
    ∀ x y, L x y = L 0 0 + (L 1 0 - L 0 0) * x + (L 0 1 - L 0 0) * y := by
  have r : ∀ x y z, y ≠ z → L x y ≠ L x z := fun x y z hyz e => hyz (h.1 x y z e)
  have c : ∀ x y z, y ≠ z → L y x ≠ L z x := fun x y z hyz e => hyz (h.2 x y z e)
  have key := lat9 (L 0 0) (L 0 1) (r 0 0 1 (by decide)) (L 0 2) (r 0 0 2 (by decide))
    (r 0 1 2 (by decide))
    (L 1 0) (c 0 0 1 (by decide)) (L 1 1) (r 1 0 1 (by decide)) (c 1 0 1 (by decide))
    (L 1 2) (r 1 0 2 (by decide)) (r 1 1 2 (by decide)) (c 2 0 1 (by decide))
    (L 2 0) (c 0 0 2 (by decide)) (c 0 1 2 (by decide))
    (L 2 1) (r 2 0 1 (by decide)) (c 1 0 2 (by decide)) (c 1 1 2 (by decide))
    (L 2 2) (r 2 0 2 (by decide)) (r 2 1 2 (by decide)) (c 2 0 2 (by decide))
    (c 2 1 2 (by decide))
  intro x y
  rw [← key x y]
  fin_cases x <;> fin_cases y <;> rfl

theorem num : ∀ p q p' q' : Fin 3, p ≠ 0 → q ≠ 0 → p' ≠ 0 → q' ≠ 0 → p' * q ≠ p * q' →
    q' * q * p' * p = 2 ∧ q' * q * (q' * q) = 1 ∧ p * p = 1 ∧ q * q = 1 ∧ q' * q ≠ 0 := by
  decide

theorem two_bad (f : Fin 2 → Fin 2 → Fin 2) (hf : Latin f) : f 0 0 = f 1 1 := by
  have e1 : f 0 0 ≠ f 0 1 := fun e => absurd (hf.1 0 0 1 e) (by decide)
  have e2 : f 0 1 ≠ f 1 1 := fun e => absurd (hf.2 1 0 1 e) (by decide)
  revert e1 e2
  generalize f 0 0 = a
  generalize f 0 1 = b
  generalize f 1 1 = c
  revert a b c
  decide

end OMA.P_mo_454973

open OMA.P_mo_454973 Fin.CommRing in
theorem OMA.solution : type_of% @OMA.S_mo_454973.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hs : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
    refine ⟨1, ?_, fun S _ => ⟨1, 1, 1, 1, Equiv.refl _, Equiv.refl _, Or.inl rfl, Or.inl rfl, ?_⟩⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        intro _ y z _ <;> exact Subsingleton.elim y z
    · exact Equiv.ext fun p => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intro T hT
    obtain ⟨h1, h2, -, -⟩ := hT
    have e := T.injective (a₁ := (0, 0)) (a₂ := (1, 1)) (Prod.ext (two_bad _ h1) (two_bad _ h2))
    exact absurd e (by decide)
  · refine ⟨T3, ?_, fun S hS => ?_⟩
    · unfold WellMixing Latin
      decide
    · obtain ⟨hA, hB, -, -⟩ := hS
      have eA : ∀ x y, (S (x, y)).1 = (S (0, 0)).1 + ((S (1, 0)).1 - (S (0, 0)).1) * x +
          ((S (0, 1)).1 - (S (0, 0)).1) * y := affine _ hA
      have eB : ∀ x y, (S (x, y)).2 = (S (0, 0)).2 + ((S (1, 0)).2 - (S (0, 0)).2) * x +
          ((S (0, 1)).2 - (S (0, 0)).2) * y := affine _ hB
      have hα : (S (1, 0)).1 - (S (0, 0)).1 ≠ 0 :=
        sub_ne_zero.mpr (fun e => absurd (hA.2 0 1 0 e) (by decide))
      have hβ : (S (0, 1)).1 - (S (0, 0)).1 ≠ 0 :=
        sub_ne_zero.mpr (fun e => absurd (hA.1 0 1 0 e) (by decide))
      have hα' : (S (1, 0)).2 - (S (0, 0)).2 ≠ 0 :=
        sub_ne_zero.mpr (fun e => absurd (hB.2 0 1 0 e) (by decide))
      have hβ' : (S (0, 1)).2 - (S (0, 0)).2 ≠ 0 :=
        sub_ne_zero.mpr (fun e => absurd (hB.1 0 1 0 e) (by decide))
      generalize ha : (S (0, 0)).1 = a at eA hα hβ
      generalize hb : (S (0, 0)).2 = b at eB hα' hβ'
      generalize hp : (S (1, 0)).1 - a = p at eA hα
      generalize hq : (S (0, 1)).1 - a = q at eA hβ
      generalize hp' : (S (1, 0)).2 - b = p' at eB hα'
      generalize hq' : (S (0, 1)).2 - b = q' at eB hβ'
      have hort : p' * q ≠ p * q' := by
        intro h
        have e : S (q, -p) = S (0, 0) := by
          refine Prod.ext ?_ ?_
          · rw [eA q (-p), eA 0 0]
            ring
          · rw [eB q (-p), eB 0 0]
            linear_combination h
        exact hβ (congrArg Prod.fst (S.injective e))
      obtain ⟨k1, k2, kp, kq, n3⟩ := num p q p' q' hα hβ hα' hβ' hort
      refine ⟨aff 1 (-a) (by decide), aff (q' * q) (-(q' * q * b)) n3, aff p 0 hα, aff q 0 hβ,
        Equiv.refl _, Equiv.refl _, Or.inl rfl, Or.inl rfl, ?_⟩
      refine Equiv.ext fun xy => ?_
      obtain ⟨x, y⟩ := xy
      simp only [Equiv.trans_apply, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map,
        aff_apply, T3_apply]
      refine Prod.ext ?_ ?_
      · simp only
        rw [eA]
        linear_combination (-x) * kp + (-y) * kq
      · simp only
        rw [eB]
        linear_combination (-x) * k1 + (-y) * k2
