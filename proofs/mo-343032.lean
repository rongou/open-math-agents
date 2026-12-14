import OMAStatements.S_mo_343032
import Mathlib
open OMA.S_mo_343032 Polynomial
private lemma px : pull x = x := by simp [pull,x]
private lemma py : pull y = x*y := by simp [pull,y]
private lemma cover (f : A) : ∃ n : ℕ, ∃ g : A, pull g = x^n*f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨m,F,hF⟩ := hf
    obtain ⟨n,G,hG⟩ := hg
    refine ⟨m+n,x^n*F+x^m*G,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,px,hF,hG,pow_add]; ring
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd =>
      obtain ⟨m,F,hF⟩ := hc
      obtain ⟨k,G,hG⟩ := hd
      refine ⟨m+k,x^k*F+x^m*G,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,px,hF,hG,pow_add,map_add]; ring
    | monomial k c =>
      refine ⟨k,monomial n (monomial k c),?_⟩
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change pull (C (C c * X ^ k)) * pull x ^ n = _
      rw [map_mul C, map_pow C,map_mul,map_pow]
      change pull (C (C c)) * pull y ^ k * pull x ^ n = _
      rw [py,px]; have hc : pull (C (C c)) = C (C c) := by simp [pull]
      rw [hc]; simp [x,y,mul_pow]; ring

private lemma coeffPull (f : A) (i j : ℕ) : ((pull f).coeff (i+j)).coeff j = (f.coeff i).coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, coeff_add,hf,hg]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => simpa only [map_add, coeff_add,hc,hd]
    | monomial k c =>
      have he : pull (monomial n (monomial k c)) = monomial (k+n) (monomial k c) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        change pull (C (C c * X ^ k)) * pull x ^ n = _
        rw [map_mul C,map_pow C,map_mul,map_pow]
        change pull (C (C c)) * pull y ^ k * pull x ^ n = _
        rw [py,px]; have hc : pull (C (C c)) = C (C c) := by simp [pull]
        rw [hc]; simp [x,y,← C_mul_X_pow_eq_monomial,mul_pow,pow_add]; ring
      rw [he]; simp only [coeff_monomial]; split_ifs <;> simp_all [coeff_monomial] <;> intro h <;> exfalso <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_343032.main := by
  classical
  have hx : Irreducible x := irreducible_X
  refine ⟨?_,cover,hx,⟨by rw [px],by rw [py]; exact dvd_mul_right ..⟩,⟨1,1,one_ne_zero,one_ne_zero⟩,⟨x,1,hx.ne_zero,one_ne_zero⟩,0,1,by decide,?_⟩
  · intro f g h
    ext i j
    rw [← coeffPull f, ← coeffPull g,h]
  · intro p hp
    have h1 : multiplicity p 1 = 0 := multiplicity_eq_zero.mpr (fun h => hp.not_isUnit (isUnit_of_dvd_one h))
    simp only [canonicalDiv,h1,Nat.cast_zero,sub_zero,zero_mul,one_mul,true_and]
    by_cases h : p ∣ x
    · have hE : overOrigin p := ⟨px.symm ▸ h, py.symm ▸ dvd_mul_of_dvd_left h y⟩
      simp [E,hE, ← multiplicity_eq_of_associated_left (c := x) (hp.associated_of_dvd hx h),multiplicity_self]
    · have hE : ¬overOrigin p := fun k => h (px ▸ k.1)
      simp [E,hE,multiplicity_eq_zero.mpr h]
