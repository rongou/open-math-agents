import OMAStatements.S_arxiv_2301_05329

open OMA.S_arxiv_2301_05329
open scoped BigOperators

private theorem stdNat (k a : ℕ) [NeZero k] :
    ZMod.stdAddChar (a : ZMod k) = Complex.exp (2 * Real.pi * Complex.I * a / k) := by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N := k) (a : ℤ))

private theorem stdScale (m n a : ℕ) [NeZero m] [NeZero n] [NeZero (m * n)] :
    ZMod.stdAddChar (N := m * n) ((n : ZMod (m * n)) * a) =
      ZMod.stdAddChar (a : ZMod m) := by
  rw [← Nat.cast_mul, stdNat, stdNat]
  congr 1
  push_cast
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_05329.main := by
  classical
  intro m n hm hn hmn h χ₁ χ₂ χ hp₁ hp₂ hp hprod
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime n h.symm
  let v : (ZMod n)ˣ := ZMod.unitOfCoprime m h
  let e : ZMod m × ZMod n ≃ ZMod (m * n) :=
    (Equiv.prodCongr u.mulLeft v.mulLeft).trans (ZMod.chineseRemainder h).symm.toEquiv
  have he (p : ZMod m × ZMod n) :
      e p = (n : ZMod (m * n)) * p.1.val + (m : ZMod (m * n)) * p.2.val := by
    apply (ZMod.chineseRemainder h).injective
    change (ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm
      ((n : ZMod m) * p.1, (m : ZMod n) * p.2)) = _
    rw [RingEquiv.apply_symm_apply]
    simp only [map_add, map_mul, map_natCast]
    apply Prod.ext <;> simp [ZMod.natCast_self]
  have ha (p : ZMod m × ZMod n) :
      ZMod.stdAddChar (e p) = ZMod.stdAddChar p.1 * ZMod.stdAddChar p.2 := by
    rw [he, AddChar.map_add_eq_mul, stdScale, ZMod.natCast_zmod_val]
    congr 1
    conv_rhs => rw [← ZMod.natCast_zmod_val p.2]
    rw [← Nat.cast_mul, stdNat, stdNat]
    congr 1
    push_cast
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp
    <;> ring
  have hc (p : ZMod m × ZMod n) :
      χ (e p) = χ₁ (n : ZMod m) * χ₁ p.1 *
        (χ₂ (m : ZMod n) * χ₂ p.2) := by
    rw [hprod]
    have hh : (ZMod.chineseRemainder h) (e p) =
        ((n : ZMod m) * p.1, (m : ZMod n) * p.2) := by
      change (ZMod.chineseRemainder h) ((ZMod.chineseRemainder h).symm
        ((n : ZMod m) * p.1, (m : ZMod n) * p.2)) = _
      exact RingEquiv.apply_symm_apply _ _
    rw [hh]
    simp only [map_mul]
  calc
    gaussSum χ ZMod.stdAddChar =
        ∑ p : ZMod m × ZMod n, χ (e p) * ZMod.stdAddChar (e p) := by
      exact (e.sum_comp (fun x => χ x * ZMod.stdAddChar x)).symm
    _ = ∑ p : ZMod m × ZMod n, (χ₂ (m : ZMod n) * χ₁ (n : ZMod m)) *
        ((χ₁ p.1 * ZMod.stdAddChar p.1) * (χ₂ p.2 * ZMod.stdAddChar p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hc, ha]
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      unfold gaussSum
      ring
