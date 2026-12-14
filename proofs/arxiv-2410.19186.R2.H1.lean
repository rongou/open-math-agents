import OMAReductions.R_arxiv_2410_19186_R2

-- Credit: @pmaster
-- The rational derivation and the two sufficiency families are adapted from
-- the merged proof of arxiv-2410.19186.R1.H1. The multiplicity argument below
-- adapts the denominator lemma of arxiv-2410.19186.R1.H2.R1.H1.
namespace OneFactor
def HasPrimitive (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
      f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)

/- Formal differentiation on fractions is independent of their presentation. -/

private noncomputable abbrev polyMap := algebraMap (Polynomial ℂ) (RatFunc ℂ)

private noncomputable def quotientDerivative (p q : Polynomial ℂ) : RatFunc ℂ :=
  polyMap (p.derivative * q - p * q.derivative) / polyMap q ^ 2

private noncomputable def rationalDerivative (x : RatFunc ℂ) : RatFunc ℂ :=
  x.liftOn' quotientDerivative (by
    intro p q a hq ha
    simp only [quotientDerivative, Polynomial.derivative_mul, map_sub, map_add, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero ha]
    ring)

private lemma rationalDerivative_div (p q : Polynomial ℂ) :
    rationalDerivative (polyMap p / polyMap q) = quotientDerivative p q :=
  RatFunc.liftOn'_div p q _ (by simp [quotientDerivative]) _

private lemma rationalDerivative_poly (p : Polynomial ℂ) :
    rationalDerivative (polyMap p) = polyMap p.derivative := by
  simpa [quotientDerivative] using rationalDerivative_div p 1

private lemma rationalDerivative_mul (x y : RatFunc ℂ) :
    rationalDerivative (x * y) = x * rationalDerivative y + y * rationalDerivative x := by
  induction x using RatFunc.induction_on with | _ p q hq =>
  induction y using RatFunc.induction_on with | _ a b hb =>
  rw [div_mul_div_comm, ← map_mul, ← map_mul, rationalDerivative_div,
    rationalDerivative_div, rationalDerivative_div]
  simp only [quotientDerivative, Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hb]
  ring

noncomputable def D : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ) where
  toFun := rationalDerivative
  map_add' x y := by
    induction x using RatFunc.induction_on with | _ p q hq =>
    induction y using RatFunc.induction_on with | _ a b hb =>
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hq) (RatFunc.algebraMap_ne_zero hb),
      ← map_mul, ← map_mul, ← map_add, ← map_mul, rationalDerivative_div,
      rationalDerivative_div, rationalDerivative_div]
    simp only [quotientDerivative, Polynomial.derivative_mul,
      map_sub, map_add, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero hq, RatFunc.algebraMap_ne_zero hb]
    ring
  map_smul' r x := by
    simp only [Algebra.smul_def, RingHom.id_apply, rationalDerivative_mul,
      RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, rationalDerivative_poly,
      Polynomial.derivative_C, map_zero, mul_zero, add_zero]
  map_one_eq_zero' := by simpa using rationalDerivative_poly 1
  leibniz' := rationalDerivative_mul

lemma DX : D RatFunc.X = 1 := by
  simpa [D] using rationalDerivative_poly Polynomial.X

lemma derivPrimitive {p f : RatFunc ℂ} (h : D p = f) : HasPrimitive f := by
  refine ⟨p.num, p.denom, RatFunc.denom_ne_zero p, ?_⟩
  change rationalDerivative p = f at h
  rw [← RatFunc.num_div_denom p, rationalDerivative_div, quotientDerivative,
    div_eq_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero p)))] at h
  simpa only [map_pow] using h

section
open Polynomial

private lemma primitivePolynomial (p : Polynomial ℂ) :
    ∃ q : Polynomial ℂ, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, rfl⟩ := hp
    obtain ⟨h, rfl⟩ := hq
    exact ⟨g + h, Polynomial.derivative_add⟩
  | monomial n c =>
    refine ⟨monomial (n + 1) (c / (n + 1)), ?_⟩
    rw [derivative_monomial_succ, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

variable (d : Derivation ℂ (RatFunc ℂ) (RatFunc ℂ))

/-- Integrate an odd power of a quotient when the squared quotient is quadratic
in a new variable and the remaining linear factor supplies its derivative. -/
private lemma oddRatio (y s t : RatFunc ℂ) (a b w : ℂ) (m : ℕ)
    (hsq : (s / t) ^ 2 = algebraMap ℂ _ a * y ^ 2 + algebraMap ℂ _ b)
    (hlin : s / t ^ 2 = algebraMap ℂ _ w * d y) :
    ∃ g, d g = s ^ (2 * m + 1) / t ^ (2 * m + 2) := by
  obtain ⟨q, hq⟩ := primitivePolynomial (C w * (C a * X ^ 2 + C b) ^ m)
  refine ⟨aeval y q, ?_⟩
  rw [d.map_aeval, hq]
  simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, smul_eq_mul, ← hsq]
  rw [mul_right_comm, ← hlin, div_pow, div_pow, ← pow_mul, ← pow_mul, div_mul_div_comm]
  congr 1 <;> rw [pow_add] <;> ring

variable {x : RatFunc ℂ} (hx : d x = 1)
include hx

lemma familyX (m : ℕ) :
    ∃ p, d p = (1 - x ^ 2) ^ (2 * m + 1) / x ^ (2 * m + 2) := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / x) _ _ 1 (-4) (-1)
  · simp only [map_ofNat, map_neg, map_one]
    field_simp [h]
    ring
  · simp only [map_neg, map_one]
    simp [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx]
    field_simp [h]
    ring

lemma familyA (m : ℕ) :
    ∃ p, d p = x ^ (2 * m + 1) / (1 - x ^ 2) ^ (2 * m + 2) := by
  by_cases h : 1 - x ^ 2 = 0
  · exact ⟨0, by simp [h]⟩
  apply oddRatio d ((1 + x ^ 2) / (1 - x ^ 2)) _ _ (1/4) (-1/4) (1/4)
  · simp only [map_ofNat, map_div₀, map_neg, map_one]
    field_simp [h]
    ring
  · simp only [map_ofNat, map_div₀, map_one]
    norm_num [Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, hx]
    field_simp [h]
    ring


end

open Polynomial

private lemma simplePoleObstruction (n d B : ℂ[X]) (a : ℂ)
    (hc : IsCoprime n d) (hd : d ≠ 0) (hB : B ≠ 0)
    (hb : B.IsRoot a) (hb' : ¬ B.derivative.IsRoot a)
    (h : (derivative n * d - n * derivative d) * B = d ^ 2) : False := by
  have ha : d.IsRoot a := by
    have e := congrArg (fun p : ℂ[X] => p.eval a) h
    simp only [eval_mul, hb.eq_zero, mul_zero, eval_pow] at e
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp e.symm
  have hE : derivative n * d - n * derivative d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact pow_ne_zero 2 hd h.symm
  have he1 : 1 ≤ d.rootMultiplicity a := (rootMultiplicity_pos hd).2 ha
  have hna : ¬ n.IsRoot a := by
    intro hn
    obtain ⟨u, v, huv⟩ := hc
    have h1 := congrArg (fun p => p.eval a) huv
    simp only [eval_add, eval_mul, eval_one] at h1
    rw [hn.eq_zero, ha.eq_zero] at h1
    simp at h1
  have hdd : derivative d ≠ 0 := by
    intro h0
    have hc0 := eq_C_of_derivative_eq_zero h0
    rw [hc0] at ha hd
    simp only [IsRoot, eval_C] at ha
    exact hd (by rw [ha, C_0])
  have hmd' : (derivative d).rootMultiplicity a = d.rootMultiplicity a - 1 :=
    derivative_rootMultiplicity_of_root ha
  have hn0 : n ≠ 0 := fun h0 => hna (by rw [h0]; exact eval_zero)
  have hnd' : n * derivative d ≠ 0 := mul_ne_zero hn0 hdd
  have hmn : n.rootMultiplicity a = 0 := rootMultiplicity_eq_zero hna
  have hmnd' : (n * derivative d).rootMultiplicity a = d.rootMultiplicity a - 1 := by
    rw [rootMultiplicity_mul hnd', hmn, hmd', zero_add]
  have hEle : (derivative n * d - n * derivative d).rootMultiplicity a ≤ d.rootMultiplicity a - 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : (X - C a) ^ d.rootMultiplicity a ∣ derivative n * d - n * derivative d :=
      (le_rootMultiplicity_iff hE).1 (by omega)
    have h2 : (X - C a) ^ d.rootMultiplicity a ∣ derivative n * d :=
      dvd_mul_of_dvd_right ((le_rootMultiplicity_iff hd).1 le_rfl) _
    have h3 : (X - C a) ^ d.rootMultiplicity a ∣ n * derivative d := by
      have e : n * derivative d = derivative n * d - (derivative n * d - n * derivative d) := by ring
      rw [e]; exact dvd_sub h2 h1
    have := (le_rootMultiplicity_iff hnd').2 h3
    omega
  have hm := congrArg (fun p : ℂ[X] => p.rootMultiplicity a) h
  simp only [rootMultiplicity_mul (mul_ne_zero hE hB), pow_two,
    rootMultiplicity_mul (mul_ne_zero hd hd)] at hm
  have h1 := derivative_rootMultiplicity_of_root hb
  have h2 := rootMultiplicity_eq_zero hb'
  omega

private lemma primitive_iff (f : RatFunc ℂ) : HasPrimitive f ↔ ∃ p, D p = f := by
  refine ⟨?_, fun ⟨p,h⟩ => derivPrimitive h⟩
  rintro ⟨P,Q,hQ,h⟩
  refine ⟨polyMap P / polyMap Q, ?_⟩
  change rationalDerivative _ = _
  rw [rationalDerivative_div, quotientDerivative, div_eq_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hQ))]
  simpa only [map_pow] using h

private lemma no_simple (B : ℂ[X]) (a : ℂ) (hB : B ≠ 0) (hb : B.IsRoot a)
    (hb' : ¬ B.derivative.IsRoot a) : ¬ ∃ p, D p = (polyMap B)⁻¹ := by
  rintro ⟨p,h⟩
  have hcan : polyMap (p.num.derivative * p.denom - p.num * p.denom.derivative) =
      (polyMap B)⁻¹ * polyMap (p.denom ^ 2) := by
    change rationalDerivative p = _ at h
    rw [← RatFunc.num_div_denom p, rationalDerivative_div, quotientDerivative,
      div_eq_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero p)))] at h
    simpa only [map_pow] using h
  apply simplePoleObstruction p.num p.denom B a (RatFunc.isCoprime_num_denom p)
    (RatFunc.denom_ne_zero p) hB hb hb'
  apply RatFunc.algebraMap_injective ℂ
  rw [map_mul, hcan]
  field_simp [RatFunc.algebraMap_ne_zero hB]

private noncomputable abbrev x : RatFunc ℂ := RatFunc.X
private noncomputable abbrev y : RatFunc ℂ := (1 - x ^ 2) / x
private noncomputable abbrev z : RatFunc ℂ := (1 + x ^ 2) / x
private noncomputable def F (a : ℤ) := y ^ a / x
private noncomputable abbrev R := LinearMap.range D.toLinearMap

private lemma hy : y ≠ 0 := by
  apply div_ne_zero _ RatFunc.X_ne_zero
  have h : (1 - X ^ 2 : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℂ[X] => p.eval 0) h
    norm_num at this
  simpa only [map_sub, map_pow, map_one, RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero h

private lemma F_eq (a : ℤ) : F a = (1 - x ^ (2 : ℕ)) ^ a / x ^ (a+1) := by
  rw [F, div_zpow, zpow_add₀ RatFunc.X_ne_zero, zpow_one, div_div]

private lemma dy : D y = -z / x := by
  simp [y, z, Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, DX, x]
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma dz : D z = -y / x := by
  simp [y, z, Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, DX, x]
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma square : z ^ 2 = y ^ 2 + 4 := by
  dsimp only [y,z]
  field_simp [RatFunc.X_ne_zero]
  ring

private lemma relation (a : ℤ) :
    ((a:ℂ)+2) • F (a+2) + (4*((a:ℂ)+1)) • F a ∈ R := by
  refine ⟨-(z * y ^ (a+1)), ?_⟩
  change D (-(z * y ^ (a+1))) = _
  rw [map_neg, Derivation.leibniz, Derivation.leibniz_zpow, dy, dz]
  simp only [add_sub_cancel_right, F, zpow_add₀ hy, zpow_ofNat,
    zsmul_eq_mul, Int.cast_add, Int.cast_one, smul_eq_mul, Algebra.smul_def,
    map_mul, map_add, map_one, map_ofNat, map_intCast]
  linear_combination (a+1 : RatFunc ℂ) * y ^ a / x * square

private lemma step (a : ℤ) (h1 : a+1 ≠ 0) (h2 : a+2 ≠ 0) :
    F (a+2) ∈ R ↔ F a ∈ R := by
  have hc : ((a:ℂ)+2) ≠ 0 := by exact_mod_cast h2
  have hd : (4*((a:ℂ)+1)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast h1)
  constructor
  · intro hm
    exact (R.smul_mem_iff hd).1 ((R.add_mem_iff_right (R.smul_mem _ hm)).1 (relation a))
  · intro hm
    exact (R.smul_mem_iff hc).1 ((R.add_mem_iff_left (R.smul_mem _ hm)).1 (relation a))

private lemma bad_zero : F 0 ∉ R := by
  have h := no_simple X 0 X_ne_zero (by simp [IsRoot]) (by simp [IsRoot])
  simpa [F, x] using h

private lemma bad_neg_one : F (-1) ∉ R := by
  have hb : (1 - X ^ 2 : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℂ[X] => p.eval 0) h
    norm_num at this
  have h := no_simple (1-X^2) 1 hb (by norm_num [IsRoot]) (by norm_num [IsRoot, derivative_pow])
  have he : F (-1) = ((polyMap (1-X^2))⁻¹ : RatFunc ℂ) := by
    simp [F, y, x, div_eq_mul_inv, RatFunc.X_ne_zero, mul_comm]
  rw [he]
  exact h

private lemma bad_even (m : ℕ) : F (2*(m:ℤ)) ∉ R := by
  induction m with
  | zero => simpa using bad_zero
  | succ m ih =>
    rw [show 2*((m+1:ℕ):ℤ) = 2*(m:ℤ)+2 by push_cast; ring, step _ (by omega) (by omega)]
    exact ih

private lemma bad_odd (m : ℕ) : F (-2*(m:ℤ)-1) ∉ R := by
  induction m with
  | zero => simpa using bad_neg_one
  | succ m ih =>
    have he := step (-2*((m+1:ℕ):ℤ)-1) (by omega) (by omega)
    rw [show -2*((m+1:ℕ):ℤ)-1+2 = -2*(m:ℤ)-1 by push_cast; ring] at he
    exact fun h => ih (he.mpr h)

private lemma good (m : ℕ) : HasPrimitive (F (2*(m:ℤ)+1)) ∧ HasPrimitive (F (-2*(m:ℤ)-2)) := by
  let n := 2*m+1
  have hp : 2*(m:ℤ)+1 = (n:ℤ) := by rfl
  have hn : -2*(m:ℤ)-2 = -((n+1:ℕ):ℤ) := by dsimp [n]; omega
  have ha : -((n+1:ℕ):ℤ)+1 = -n := by omega
  have hx : (n:ℤ)+1 = ((n+1:ℕ):ℤ) := by omega
  simp only [F_eq, hp, hn, ha, hx, zpow_neg, zpow_natCast, div_inv_eq_mul, primitive_iff]
  exact ⟨familyX D DX m, by simpa only [div_eq_mul_inv, mul_comm, n] using familyA D DX m⟩

end OneFactor

open OneFactor in
theorem OMA.solution : OMA.R_arxiv_2410_19186_R2.H1 := by
  intro a
  change HasPrimitive _ ↔ _
  rw [← F_eq]
  refine ⟨?_, ?_⟩
  · intro h
    have hm : F a ∈ R := (primitive_iff _).1 h
    by_cases h0 : 0 ≤ a
    · let m := (a/2).toNat
      have he : (m:ℤ) = a/2 := Int.toNat_of_nonneg (by omega)
      by_cases hoe : a=2*(m:ℤ)+1
      · exact ⟨m, Or.inl hoe⟩
      · exact False.elim (bad_even m (by rwa [← show a=2*(m:ℤ) by omega]))
    · let m := ((-a-1)/2).toNat
      have he : (m:ℤ) = (-a-1)/2 := Int.toNat_of_nonneg (by omega)
      by_cases hoe : a= -2*(m:ℤ)-2
      · exact ⟨m, Or.inr hoe⟩
      · exact False.elim (bad_odd m (by rwa [← show a= -2*(m:ℤ)-1 by omega]))
  · rintro ⟨m, h | h⟩ <;> rw [h]
    · exact (good m).1
    · exact (good m).2
