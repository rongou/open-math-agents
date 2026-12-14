import OMAStatements.S_mo_425995
import Mathlib

namespace OMA.MO425995

open OMA.S_mo_425995

open OMA.S_mo_425995

theorem abelInv_eq {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (x y : K)
    (hC : y ^ 2 = x ^ 2 * (x + 1)) (hx : x ≠ 0) (hs : y + x ≠ 0) :
    4 * ((y - x) / (y + x)) / (1 - (y - x) / (y + x)) ^ 2 = x ∧
    4 * ((y - x) / (y + x)) * (1 + (y - x) / (y + x)) / (1 - (y - x) / (y + x)) ^ 3 = y := by
  generalize hz : (y - x) / (y + x) = z
  have zs : z * (y + x) = y - x := by
    rw [← hz]
    exact div_mul_cancel₀ _ hs
  have a1 : (1 - z) * (y + x) = 2 * x := by
    rw [sub_mul, one_mul, zs]
    ring
  have a2 : (1 + z) * (y + x) = 2 * y := by
    rw [add_mul, one_mul, zs]
    ring
  have h1z : 1 - z ≠ 0 := by
    intro h
    rw [h, zero_mul] at a1
    exact mul_ne_zero h2 hx a1.symm
  constructor
  · rw [div_eq_iff (pow_ne_zero 2 h1z)]
    apply mul_right_cancel₀ (pow_ne_zero 2 hs)
    have l : 4 * z * (y + x) ^ 2 = 4 * (z * (y + x)) * (y + x) := by ring
    have r : x * (1 - z) ^ 2 * (y + x) ^ 2 = x * ((1 - z) * (y + x)) ^ 2 := by ring
    rw [l, r, zs, a1]
    linear_combination 4 * hC
  · rw [div_eq_iff (pow_ne_zero 3 h1z)]
    apply mul_right_cancel₀ (pow_ne_zero 3 hs)
    have l : 4 * z * (1 + z) * (y + x) ^ 3 =
        4 * (z * (y + x)) * ((1 + z) * (y + x)) * (y + x) := by ring
    have r : y * (1 - z) ^ 3 * (y + x) ^ 3 = y * ((1 - z) * (y + x)) ^ 3 := by ring
    rw [l, r, zs, a1, a2]
    linear_combination 8 * y * hC

theorem invFacts {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (z X Y : K) (hz : z ≠ 0)
    (hw : 1 - z ≠ 0) (Xw : X * (1 - z) ^ 2 = 4 * z)
    (Yw : Y * (1 - z) ^ 3 = 4 * z * (1 + z)) :
    Y ^ 2 = X ^ 2 * (X + 1) ∧ X ≠ 0 ∧ (Y - X) / (Y + X) = z := by
  have h4 : (4 : K) ≠ 0 := by
    have e : (4 : K) = 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have e : (8 : K) = 2 * 4 := by norm_num
    rw [e]
    exact mul_ne_zero h2 h4
  have hXne : X ≠ 0 := by
    intro h
    rw [h, zero_mul] at Xw
    exact mul_ne_zero h4 hz Xw.symm
  have d1 : (Y - X) * (1 - z) ^ 3 = 8 * z * z := by
    have e : (Y - X) * (1 - z) ^ 3 = Y * (1 - z) ^ 3 - X * (1 - z) ^ 2 * (1 - z) := by ring
    rw [e, Yw, Xw]
    ring
  have d2 : (Y + X) * (1 - z) ^ 3 = 8 * z := by
    have e : (Y + X) * (1 - z) ^ 3 = Y * (1 - z) ^ 3 + X * (1 - z) ^ 2 * (1 - z) := by ring
    rw [e, Yw, Xw]
    ring
  have hYX : Y + X ≠ 0 := by
    intro h
    rw [h, zero_mul] at d2
    exact mul_ne_zero h8 hz d2.symm
  refine ⟨?_, hXne, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 6 hw)
    have l : Y ^ 2 * (1 - z) ^ 6 = (Y * (1 - z) ^ 3) ^ 2 := by ring
    have r : X ^ 2 * (X + 1) * (1 - z) ^ 6 =
        (X * (1 - z) ^ 2) ^ 2 * (X * (1 - z) ^ 2 + (1 - z) ^ 2) := by ring
    rw [l, r, Yw, Xw]
    ring
  · rw [div_eq_iff hYX]
    apply mul_right_cancel₀ (pow_ne_zero 3 hw)
    rw [d1, mul_assoc z (Y + X) ((1 - z) ^ 3), d2]
    ring

theorem main' : 
    (∀ (K : Type) [Field K] (u v : K), u ≠ v →
      (∀ p : P1MinusTwo u v, nodalAbelMap u v p ≠ 0) ∧
      (∀ p q : P1MinusTwo u v, nodalAbelMap u v p = nodalAbelMap u v q → p = q) ∧
      (∀ z : K, z ≠ 0 →
        (z = 1 → nodalAbelMap u v none = z) ∧
        (z ≠ 1 →
          nodalAbelInvVal u v z ≠ u ∧
          nodalAbelInvVal u v z ≠ v ∧
          (nodalAbelInvVal u v z - u) / (nodalAbelInvVal u v z - v) = z)) ∧
      (∀ (a b c : K), a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ 0 →
        (c * ((u - a) / (u - b)) = c * ((v - a) / (v - b)) ↔ a = b)) ∧
      (∀ (t1 t2 : K), t1 ≠ v → t2 ≠ v → t1 ≠ t2 →
        ((t1 - u) / (t1 - v) - (t2 - u) / (t2 - v)) / (t1 - t2) =
          (u - v) / ((t1 - v) * (t2 - v)) ∧
        (u - v) / ((t1 - v) * (t2 - v)) ≠ 0)) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ t : K, OnNodalCubic (nodalCubicNorm t)) ∧
      (∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p) ∧
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.2 + p.1 ≠ 0 ∧
        nodalCubicAbel p ≠ 0 ∧
        nodalCubicAbel p ≠ 1 ∧
        nodalCubicAbelInv (nodalCubicAbel p) = p) ∧
      (∀ z : K, z ≠ 0 → z ≠ 1 →
        OnNodalCubic (nodalCubicAbelInv z) ∧
        nodalCubicAbelInv z ≠ (0, 0) ∧
        nodalCubicAbel (nodalCubicAbelInv z) = z)) ∧
    (∀ (S J Jtilde : Type) (alpha : S → J) (alphaTilde : S → Jtilde) (proj : Jtilde → J),
      (∀ s : S, proj (alphaTilde s) = alpha s) →
      (∀ s1 s2 : S, alpha s1 = alpha s2 → s1 = s2) →
      ∀ s1 s2 : S, alphaTilde s1 = alphaTilde s2 → s1 = s2) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ x y z : K, FermatQuarticSing x y z → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : Int, OnFermatQuartic x y z → x = 0 ∧ y = 0 ∧ z = 0)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ u v huv
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p
      rcases p with _ | a
      · show (1 : K) ≠ 0
        exact one_ne_zero
      · show (a.1 - u) / (a.1 - v) ≠ 0
        exact div_ne_zero (sub_ne_zero.mpr a.2.1) (sub_ne_zero.mpr a.2.2)
    · intro p q h
      rcases p with _ | a
      · rcases q with _ | b
        · rfl
        · exfalso
          have h1 : (1 : K) = (b.1 - u) / (b.1 - v) := h
          rw [eq_div_iff (sub_ne_zero.mpr b.2.2), one_mul] at h1
          exact huv (by linear_combination h1)
      · rcases q with _ | b
        · exfalso
          have h1 : (a.1 - u) / (a.1 - v) = 1 := h
          rw [div_eq_iff (sub_ne_zero.mpr a.2.2), one_mul] at h1
          exact huv (by linear_combination -h1)
        · have h1 : (a.1 - u) / (a.1 - v) = (b.1 - u) / (b.1 - v) := h
          rw [div_eq_div_iff (sub_ne_zero.mpr a.2.2) (sub_ne_zero.mpr b.2.2)] at h1
          have h2 : (a.1 - b.1) * (u - v) = 0 := by linear_combination h1
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact congrArg some (Subtype.ext (sub_eq_zero.mp h3))
          · exact absurd (sub_eq_zero.mp h3) huv
    · intro z hz
      refine ⟨fun h => ?_, fun hz1 => ?_⟩
      · show (1 : K) = z
        exact h.symm
      · have hw : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
        have hW : nodalAbelInvVal u v z * (z - 1) = z * v - u := by
          show (z * v - u) / (z - 1) * (z - 1) = z * v - u
          exact div_mul_cancel₀ _ hw
        generalize nodalAbelInvVal u v z = W at hW ⊢
        have e1 : (W - u) * (z - 1) = z * (v - u) := by
          rw [sub_mul, hW]
          ring
        have e2 : (W - v) * (z - 1) = v - u := by
          rw [sub_mul, hW]
          ring
        have hWv : W - v ≠ 0 := by
          intro h
          rw [h, zero_mul] at e2
          exact hvu e2.symm
        refine ⟨?_, sub_ne_zero.mp hWv, ?_⟩
        · intro h
          rw [h, sub_self, zero_mul] at e1
          exact mul_ne_zero hz hvu e1.symm
        · rw [div_eq_iff hWv]
          apply mul_right_cancel₀ hw
          rw [e1, mul_assoc z (W - v) (z - 1), e2]
    · intro a b c _ _ hbu hbv hc
      have hub : u - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbu)
      have hvb : v - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbv)
      constructor
      · intro h
        have h1 := mul_left_cancel₀ hc h
        rw [div_eq_div_iff hub hvb] at h1
        have h2 : (a - b) * (u - v) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact sub_eq_zero.mp h3
        · exact absurd (sub_eq_zero.mp h3) huv
      · intro h
        rw [h, div_self hub, div_self hvb]
    · intro t1 t2 h1 h2 h12
      have h1v : t1 - v ≠ 0 := sub_ne_zero.mpr h1
      have h2v : t2 - v ≠ 0 := sub_ne_zero.mpr h2
      have hd : t1 - t2 ≠ 0 := sub_ne_zero.mpr h12
      refine ⟨?_, div_ne_zero (sub_ne_zero.mpr huv) (mul_ne_zero h1v h2v)⟩
      have ea : (t1 - u) / (t1 - v) * ((t1 - v) * (t2 - v)) = (t1 - u) * (t2 - v) := by
        rw [← mul_assoc, div_mul_cancel₀ _ h1v]
      have eb : (t2 - u) / (t2 - v) * ((t1 - v) * (t2 - v)) = (t2 - u) * (t1 - v) := by
        rw [mul_comm (t1 - v) (t2 - v), ← mul_assoc, div_mul_cancel₀ _ h2v]
      rw [div_eq_div_iff hd (mul_ne_zero h1v h2v), sub_mul, ea, eb]
      ring
  · intro K _ h2
    have xne : ∀ x y : K, y ^ 2 = x ^ 2 * (x + 1) → (x, y) ≠ ((0 : K), (0 : K)) → x ≠ 0 := by
      intro x y hC hne hx0
      have hyy : y * y = 0 := by
        rw [← pow_two, hC, hx0]
        ring
      exact hne (Prod.ext hx0 (mul_self_eq_zero.mp hyy))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t
      show (t * (t ^ 2 - 1)) ^ 2 = (t ^ 2 - 1) ^ 2 * (t ^ 2 - 1 + 1)
      ring
    · intro t
      show ((t ^ 2 - 1, t * (t ^ 2 - 1)) : K × K) = (0, 0) ↔ t = 1 ∨ t = -1
      rw [Prod.mk.injEq]
      constructor
      · intro h
        have h3 : (t - 1) * (t + 1) = 0 := by linear_combination h.1
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact Or.inl (sub_eq_zero.mp h4)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h4)
      · intro h
        rcases h with rfl | rfl
        · exact ⟨by ring, by ring⟩
        · exact ⟨by ring, by ring⟩
    · intro p hC hne
      obtain ⟨x, y⟩ := p
      have hC' : y ^ 2 = x ^ 2 * (x + 1) := hC
      have hx : x ≠ 0 := xne x y hC' hne
      refine ⟨hx, ?_⟩
      have hq : (y / x) ^ 2 = x + 1 := by
        rw [div_pow, hC', div_eq_iff (pow_ne_zero 2 hx)]
        ring
      show ((y / x) ^ 2 - 1, y / x * ((y / x) ^ 2 - 1)) = (x, y)
      rw [hq, add_sub_cancel_right, div_mul_cancel₀ _ hx]
    · intro p hC hne
      obtain ⟨x, y⟩ := p
      have hC' : y ^ 2 = x ^ 2 * (x + 1) := hC
      have hx : x ≠ 0 := xne x y hC' hne
      have cube : x * x * x = 0 → False := by
        intro h3
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact hx (mul_self_eq_zero.mp h4)
        · exact hx h4
      have hs : y + x ≠ 0 := by
        intro h
        exact cube (by linear_combination (y - x) * h - hC')
      have hd : y - x ≠ 0 := by
        intro h
        exact cube (by linear_combination (y + x) * h - hC')
      obtain ⟨i1, i2⟩ := abelInv_eq h2 x y hC' hx hs
      refine ⟨hs, div_ne_zero hd hs, ?_, ?_⟩
      · intro h
        have h' : (y - x) / (y + x) = 1 := h
        rw [div_eq_iff hs, one_mul] at h'
        have h5 : (2 : K) * x = 0 := by linear_combination -h'
        exact mul_ne_zero h2 hx h5
      · show (4 * ((y - x) / (y + x)) / (1 - (y - x) / (y + x)) ^ 2,
          4 * ((y - x) / (y + x)) * (1 + (y - x) / (y + x)) /
            (1 - (y - x) / (y + x)) ^ 3) = (x, y)
        rw [i1, i2]
    · intro z hz hz1
      have hw : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
      obtain ⟨c1, c2, c3⟩ := invFacts h2 z (4 * z / (1 - z) ^ 2)
        (4 * z * (1 + z) / (1 - z) ^ 3) hz hw
        (div_mul_cancel₀ _ (pow_ne_zero 2 hw)) (div_mul_cancel₀ _ (pow_ne_zero 3 hw))
      refine ⟨c1, ?_, c3⟩
      intro h
      exact c2 (congrArg Prod.fst h)
  · intro S J Jt al alt proj h1 h2 s1 s2 h
    apply h2
    rw [← h1 s1, ← h1 s2, h]
  · intro K _ h2 x y z h
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    have key : ∀ a : K, 4 * a ^ 3 = 0 → a = 0 := by
      intro a ha
      rcases mul_eq_zero.mp ha with h5 | h5
      · exact absurd h5 h4
      · exact (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h5
    exact ⟨key x h.1, key y h.2.1, key z h.2.2⟩
  · intro x y z h
    have h' : x ^ 4 + y ^ 4 + z ^ 4 = 0 := h
    have hx : 0 ≤ x ^ 4 := by positivity
    have hy : 0 ≤ y ^ 4 := by positivity
    have hz : 0 ≤ z ^ 4 := by positivity
    have n4 : (4 : ℕ) ≠ 0 := by norm_num
    exact ⟨(pow_eq_zero_iff n4).mp (by linarith), (pow_eq_zero_iff n4).mp (by linarith),
      (pow_eq_zero_iff n4).mp (by linarith)⟩

end OMA.MO425995

theorem OMA.solution : type_of% @OMA.S_mo_425995.main := by
  exact OMA.MO425995.main'
