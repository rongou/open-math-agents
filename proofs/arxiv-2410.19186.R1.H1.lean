import OMAReductions.R_arxiv_2410_19186_R1

-- Credit: @asher-lanzone
open Polynomial
noncomputable section

namespace RationalPrimitives
private abbrev F := RatFunc ℂ
private abbrev emb := algebraMap ℂ[X] F
private abbrev k : F := RatFunc.X

private def Prim (f : F) : Prop :=
  ∃ P Q : ℂ[X], Q ≠ 0 ∧ emb (derivative P * Q - P * derivative Q) = f * emb (Q^2)

private theorem add {f g : F} (hf : Prim f) (hg : Prim g) : Prim (f+g) := by
  obtain ⟨p,q,hq,h⟩ := hf
  obtain ⟨s,t,ht,h'⟩ := hg
  refine ⟨p*t+s*q,q*t,mul_ne_zero hq ht,?_⟩
  simp only [derivative_mul, map_mul, map_add, map_pow, map_sub] at *
  linear_combination (emb t)^2 * h + (emb q)^2 * h'

private theorem scale (c : ℂ) {f : F} (hf : Prim f) : Prim (RatFunc.C c * f) := by
  obtain ⟨p,q,hq,h⟩ := hf
  refine ⟨C c * p,q,hq,?_⟩
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, map_mul, map_sub,
    RatFunc.algebraMap_C] at *
  linear_combination RatFunc.C c * h

private def slope (p q : ℂ[X]) : F :=
  emb (derivative p * q - p * derivative q) / emb q ^ 2

private theorem monomial (p q : ℂ[X]) (hq : q ≠ 0) (j : ℕ) :
    Prim (slope p q * (emb p / emb q)^j) := by
  have hq' : emb q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  refine ⟨C (((j:ℂ)+1)⁻¹) * p^(j+1), q^(j+1), pow_ne_zero _ hq, ?_⟩
  simp only [slope, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
    Nat.add_sub_cancel, map_sub, map_mul, map_pow, RatFunc.algebraMap_C, map_inv₀,
    map_add, map_one, map_natCast, div_pow]
  push_cast
  have hj : (j:F)+1 ≠ 0 := mod_cast Nat.succ_ne_zero j
  field_simp [hq',hj]
  ring

/-- A monomial times a power of a quadratic in `p/q` integrates term by term. -/
private theorem family (p q : ℂ[X]) (hq : q ≠ 0) (A B : ℂ) (m j : ℕ) :
    Prim (slope p q * (emb p / emb q)^j *
      (RatFunc.C A * (emb p / emb q)^2 + RatFunc.C B)^m) := by
  induction m generalizing j with
  | zero => simpa using monomial p q hq j
  | succ m ih =>
    convert add (scale A (ih (j+2))) (scale B (ih j)) using 1
    ring

private theorem substitution (p q : ℂ[X]) (hq : q ≠ 0) (s A B : ℂ)
    (base ratio : F) (hb : RatFunc.C s * slope p q = base)
    (hr : RatFunc.C A * (emb p / emb q)^2 + RatFunc.C B = ratio) (m : ℕ) :
    Prim (base * ratio^m) := by
  have h := scale s (family p q hq A B m 0)
  simpa only [pow_zero, mul_one, hr, ← mul_assoc, hb] using h

private abbrev u : F := 1-k^2
private abbrev v : F := 1+k-k^2
private abbrev w : F := 1-4*k-k^2
private abbrev form (a b c : ℤ) := u^a * v^b * w^c / k^(a+b+c+1)

private theorem hk : k ≠ 0 := RatFunc.X_ne_zero

private theorem hu : u ≠ 0 := by
  have h : (1-X^2 : ℂ[X]) ≠ 0 := by
    intro e; have := congrArg (eval (0:ℂ)) e; norm_num at this
  simpa [u, k] using RatFunc.algebraMap_ne_zero h

private theorem hv : v ≠ 0 := by
  have h : (1+X-X^2 : ℂ[X]) ≠ 0 := by
    intro e; have := congrArg (eval (0:ℂ)) e; norm_num at this
  simpa [v, k] using RatFunc.algebraMap_ne_zero h

private theorem hw : w ≠ 0 := by
  have h : (1-4*X-X^2 : ℂ[X]) ≠ 0 := by
    intro e; have := congrArg (eval (0:ℂ)) e; norm_num at this
  simpa [w, k, map_ofNat] using RatFunc.algebraMap_ne_zero h

private theorem oddPower (z : F) (m : ℕ) :
    z^(2*(m:ℤ)+1) = z * (z^2)^m := by
  rw [show 2*(m:ℤ)+1 = ((2*m+1 : ℕ):ℤ) by push_cast; ring, zpow_natCast]
  ring

private theorem negPower (z : F) (m : ℕ) :
    z^(-2*(m:ℤ)-2) = (z^2 * (z^2)^m)⁻¹ := by
  rw [show -2*(m:ℤ)-2 = -((2*m+2 : ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  ring

private theorem hw' : 1 - k*4 - k^2 ≠ 0 := by
  simpa only [w, mul_comm (4:F) k] using hw

private theorem neZeroOfEval (q : ℂ[X]) (h : eval 2 q ≠ 0) : q ≠ 0 := by
  intro e
  exact h (by simp [e])

private theorem leftFamily (m : ℕ) : Prim (form 0 (-2*(m:ℤ)-2) (2*(m:ℤ)+1)) := by
  have h := substitution (1+X^2) (1+X-X^2)
    (by intro e; have := congrArg (eval (0:ℂ)) e; norm_num at this)
    (-1) 5 (-4) (w/v^2) (w^2/v^2)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring) m
  convert h using 1
  simp only [form, zero_add, zpow_zero, one_mul, negPower, oddPower,
    show -2*(m:ℤ)-2+(2*m+1)+1 = 0 by ring, div_one, div_pow]
  field_simp [hv]

private theorem rightFamily (m : ℕ) : Prim (form 0 (2*(m:ℤ)+1) (-2*(m:ℤ)-2)) := by
  have h := substitution (1+X^2) (1-4*X-X^2) (neZeroOfEval _ (by norm_num))
    (1/4) (5/4) (-1/4) (v/w^2) (v^2/w^2)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring) m
  convert h using 1
  simp only [form, zero_add, zpow_zero, one_mul, negPower, oddPower,
    show 2*(m:ℤ)+1+(-2*m-2)+1 = 0 by ring, div_one, div_pow]
  field_simp [hw]

private theorem oddFamily (m : ℕ) : Prim (form (2*(m:ℤ)+1) 0 0) := by
  have h := substitution (-(1+X^2)) X (neZeroOfEval _ (by norm_num))
    1 1 (-4) (u/k^2) (u^2/k^2)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring) m
  convert h using 1
  simp only [form, add_zero, oddPower, zpow_zero, mul_one, div_pow,
    show 2*(m:ℤ)+1+1 = ((2*m+2:ℕ):ℤ) by push_cast; ring, zpow_natCast]
  field_simp [hk]
  ring

private theorem evenFamily (m : ℕ) : Prim (form (-2*(m:ℤ)-2) 0 0) := by
  have h := substitution (1+X^2) (1-X^2) (neZeroOfEval _ (by norm_num))
    (1/4) (1/4) (-1/4) (k/u^2) (k^2/u^2)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring)
    (by
      norm_num [slope, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring) m
  convert h using 1
  simp only [form, add_zero, negPower, zpow_zero, mul_one, div_pow,
    show -2*(m:ℤ)-2+1 = -((2*m+1:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  field_simp [hu,hk]
  ring

end RationalPrimitives

open RationalPrimitives

theorem OMA.solution : OMA.R_arxiv_2410_19186_R1.H1 := by
  intro a b c
  dsimp only
  change _ → Prim (form a b c)
  rintro (listed | ⟨m, hm⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h|h|h|h|h|h|h|h|h|h|h|h <;> cases h
    · exact leftFamily 0
    · exact oddFamily 0
    · exact evenFamily 0
    · exact rightFamily 0
    · refine ⟨5*X^3-6*X-2, 15*(X^2-X-1)^3, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨-(X^2+1)*(X^4+3*X^3-31*X^2-3*X+1), 3*X^3, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨6*X^5+21*X^4-66*X^2-6*X+29, 6*(X^2-1)^3, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨-(15*X^4+20*X^3-30*X^2+12*X-1), 30*(X^2+4*X-1)^3, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨-(5*X^4+16*X^3-4*X^2-8*X-2), 20*(X^2-X-1)^4, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨(X^2+1)*(X^6-4*X^5-3*X^4+36*X^3+3*X^2-4*X-1), 4*X^4, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨-(X^6+8*X^5+21*X^4+8*X^3-29*X^2+7), 2*(X^2-1)^4, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
    · refine ⟨10*X^7+55*X^6+110*X^5+35*X^4-98*X^3+37*X^2-6*X+1, 10*(X^2+4*X-1)^4, neZeroOfEval _ (by norm_num), ?_⟩
      norm_num [form, u, v, w, k, derivative_pow, derivative_mul, map_ofNat]
      field_simp [hk, hu, hv, hw, hw']
      ring
  · rcases hm with h|h|h|h <;> cases h
    · exact leftFamily m
    · exact oddFamily m
    · exact evenFamily m
    · exact rightFamily m

end
