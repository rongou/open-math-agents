import OMAStatements.S_mo_82809

open OMA.S_mo_82809
open Complex
open scoped ComplexConjugate

namespace OMA.P_mo_82809

lemma fixed_sum (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice)
    (f : L.lattice → ℂ) (hf : ∀ l, conj (f l) = f ⟨conj l.val, h _ l.property⟩) :
    conj (∑' l, f l) = ∑' l, f l := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨conj l.val, h _ l.property⟩
      invFun := fun l => ⟨conj l.val, h _ l.property⟩
      left_inv := fun l => Subtype.ext (by simp)
      right_inv := fun l => Subtype.ext (by simp) }
  rw [Complex.conj_tsum]
  calc
    _ = ∑' l, f (e l) := tsum_congr hf
    _ = _ := e.tsum_eq f

lemma fixed_G (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (n : ℕ) :
    conj (L.G n) = L.G n := by
  unfold PeriodPair.G
  apply fixed_sum L h
  intro l
  simp

lemma fixed_x (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.weierstrassP 1) = L.weierstrassP 1 := by
  unfold PeriodPair.weierstrassP
  apply fixed_sum L h
  intro l
  simp

lemma fixed_y (L : PeriodPair) (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) :
    conj (L.derivWeierstrassP 1) = L.derivWeierstrassP 1 := by
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg, neg_inj]
  apply fixed_sum L h
  intro l
  simp [Complex.conj_ofNat]

lemma real_mem {z : ℂ} (h : conj z = z) : z ∈ Complex.ofRealHom.fieldRange := by
  exact RingHom.mem_fieldRange.mpr ⟨z.re, Complex.conj_eq_iff_re.mp h⟩

lemma discr_scale (L : PeriodPair) (t u : ℂ) :
    (curve L (t*u)).Δ = t^12 * (curve L u).Δ := by
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma eq_scale (L : PeriodPair) (t u : ℂ)
    (h : (curve L u).toAffine.Equation (markX L u) (markY L u)) :
    (curve L (t*u)).toAffine.Equation (markX L (t*u)) (markY L (t*u)) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  simp [curve, markX, markY] at h ⊢
  linear_combination t^6 * h

end OMA.P_mo_82809

open OMA.P_mo_82809

theorem OMA.solution : type_of% @OMA.S_mo_82809.main := by
  intro L F _ hc ha hm
  obtain ⟨u, hu, hell, heq, hA, hB, hX, hY⟩ := hm
  let a : ℂ := -L.g₂ / 4
  let b : ℂ := -L.g₃ / 4
  let x : ℂ := L.weierstrassP 1
  let y : ℂ := L.derivWeierstrassP 1 / 2
  have ra : conj a = a := by simp [a, PeriodPair.g₂, fixed_G L hc, Complex.conj_ofNat]
  have rb : conj b = b := by simp [b, PeriodPair.g₃, fixed_G L hc, Complex.conj_ofNat]
  have rx : conj x = x := fixed_x L hc
  have ry : conj y = y := by simp [y, fixed_y L hc, Complex.conj_ofNat]
  change u^4*a ∈ F at hA
  change u^6*b ∈ F at hB
  change u^2*x ∈ F at hX
  change u^3*y ∈ F at hY
  have hy : y ≠ 0 := by
    intro hy
    have hh := ha (-1) (by norm_num) (by norm_num [curve]) (by norm_num [markX])
      (by change (-1 : ℂ)^3*y = 1^3*y; simp [hy])
    norm_num at hh
  have hxa : x ≠ 0 ∨ a ≠ 0 := by
    by_contra! hh
    obtain ⟨hx, ha0⟩ := hh
    let z := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    have hz3 := hz.pow_eq_one
    have hz6 : z^6 = 1 := by rw [show (6 : ℕ) = 3*2 by decide, pow_mul, hz3, one_pow]
    have hz1 := ha z (hz.ne_zero (by decide))
      (by change WeierstrassCurve.mk 0 0 0 (z^4*a) (z^6*b) =
          WeierstrassCurve.mk 0 0 0 (1^4*a) (1^6*b); simp [ha0, hz6])
      (by change z^2*x = 1^2*x; simp [hx])
      (by change z^3*y = 1^3*y; simp [hz3])
    exact hz.ne_one (by decide) hz1
  have finish (t : ℂ) (ht : t ≠ 0) (htF : t ∈ F) (hr : conj (t*u) = t*u) :
      HasMarkedModel L (F ⊓ Complex.ofRealHom.fieldRange) := by
    refine ⟨t*u, mul_ne_zero ht hu, ?_, eq_scale L t u heq, ?_, ?_, ?_, ?_⟩
    · constructor
      rw [discr_scale]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ht)).mul hell.isUnit
    · change (t*u)^4*a ∈ F ⊓ Complex.ofRealHom.fieldRange
      refine ⟨?_, real_mem (by simp [hr, ra])⟩
      rw [mul_pow, mul_assoc]
      exact F.mul_mem (F.pow_mem htF _) hA
    · change (t*u)^6*b ∈ F ⊓ Complex.ofRealHom.fieldRange
      refine ⟨?_, real_mem (by simp [hr, rb])⟩
      rw [mul_pow, mul_assoc]
      exact F.mul_mem (F.pow_mem htF _) hB
    · change (t*u)^2*x ∈ F ⊓ Complex.ofRealHom.fieldRange
      refine ⟨?_, real_mem (by simp [hr, rx])⟩
      rw [mul_pow, mul_assoc]
      exact F.mul_mem (F.pow_mem htF _) hX
    · change (t*u)^3*y ∈ F ⊓ Complex.ofRealHom.fieldRange
      refine ⟨?_, real_mem (by simp [hr, ry])⟩
      rw [mul_pow, mul_assoc]
      exact F.mul_mem (F.pow_mem htF _) hY
  rcases hxa with hx | ha0
  · let t := (u^2*x)/(u^3*y)
    have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hu) hx)
      (mul_ne_zero (pow_ne_zero _ hu) hy)
    apply finish t ht (F.div_mem hX hY)
    have htu : t*u = x/y := by dsimp [t]; field_simp
    rw [htu, map_div₀, rx, ry]
  · let t := (u^3*y)/(u^4*a)
    have ht : t ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hu) hy)
      (mul_ne_zero (pow_ne_zero _ hu) ha0)
    apply finish t ht (F.div_mem hY hA)
    have htu : t*u = y/a := by dsimp [t]; field_simp
    rw [htu, map_div₀, ry, ra]
