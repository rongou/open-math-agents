import OMAReductions.R_oeis_a238736_R1

-- Step oeis-a238736.R1.H1: projection of the merged root proof proofs/oeis-a238736.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_oeis_a238736.
namespace A238736

open OMA.S_oeis_a238736 QuadraticAlgebra

private theorem finite_cases (p : ℕ) (hp : p ≤ 31) :
    IsBalancingWieferichPrime p ↔ p = 13 ∨ p = 31 := by
  interval_cases p <;> unfold IsBalancingWieferichPrime pellQuotient <;> decide +kernel

private theorem pell_power_cast (R : Type) [CommRing R] :
    ∀ n : ℕ, ((⟨1, 1⟩ : QuadraticAlgebra R 2 0) ^ n).im = (pell n : R)
  | 0 => by simp [pell, QuadraticAlgebra.im_one]
  | 1 => by simp [pell]
  | n + 2 => by
    let a : QuadraticAlgebra R 2 0 := ⟨1, 1⟩
    have qa : a ^ 2 = 2 * a + 1 := by
      ext <;> norm_num [a, pow_two]
    change (a ^ (n + 2)).im = _
    rw [pow_add, qa, mul_add, mul_one, mul_comm 2 a, ← mul_assoc, ← pow_succ]
    simp only [im_add, im_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add]
    change (a ^ (n + 1)).im * 2 + (a ^ n).im = _
    rw [pell_power_cast R (n+1), pell_power_cast R n, pell, Int.cast_add, Int.cast_mul]
    push_cast
    ring

private theorem pell_power (n : ℕ) :
    ((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).im = pell n := by
  simpa using pell_power_cast ℤ n

private theorem balancing_power :
    ∀ n : ℕ, ((⟨3, 2⟩ : QuadraticAlgebra ℤ 2 0) ^ n).im = 2 * balancing n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    let a : QuadraticAlgebra ℤ 2 0 := ⟨3, 2⟩
    have qa : a ^ 2 = 6 * a - 1 := by
      ext <;> norm_num [a, pow_two]
    change (a ^ (n + 2)).im = _
    rw [pow_add, qa, mul_sub, mul_one, mul_comm 6 a, ← mul_assoc, ← pow_succ]
    simp only [im_sub, im_mul, re_ofNat, im_ofNat, mul_zero, zero_mul, add_zero, zero_add]
    change (a ^ (n + 1)).im * 6 - (a ^ n).im = _
    rw [balancing_power (n+1), balancing_power n, balancing]
    ring

private theorem balancing_factor (n : ℕ) :
    balancing n = ((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).re * pell n := by
  let a : QuadraticAlgebra ℤ 2 0 := ⟨1, 1⟩
  have ha : a ^ 2 = (⟨3, 2⟩ : QuadraticAlgebra ℤ 2 0) := by
    ext <;> norm_num [a, pow_two]
  have h := balancing_power n
  rw [← ha, pow_right_comm, pow_two, im_mul, pell_power] at h
  change _ = (a ^ n).re * pell n
  linarith

private theorem pell_norm (n : ℕ) :
    (((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).re)^2 -
      2 * (pell n)^2 = (-1 : ℤ)^n := by
  let a : QuadraticAlgebra ℤ 2 0 := ⟨1, 1⟩
  have ha : a.norm = -1 := by norm_num [norm_def, a]
  have h := map_pow (norm (R := ℤ) (a := 2) (b := 0)) a n
  rw [ha, norm_def] at h
  change _ - 2 * (pell n)^2 = _
  rw [← pell_power]
  linear_combination h

private theorem pell_divisibility (p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ pell ((p : ℤ) - jacobiSym 2 p).toNat := by
  by_cases htwo : p = 2
  · subst p
    decide +kernel
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (QuadraticAlgebra (ZMod p) 2 0) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let u : QuadraticAlgebra (ZMod p) 2 0 := omega
  let a := 1 + u
  have ha : a = (⟨1, 1⟩ : QuadraticAlgebra (ZMod p) 2 0) := by
    ext <;> simp [a, u, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hu : u ^ 2 = algebraMap (ZMod p) _ 2 := by
    rw [pow_two]
    simpa [u] using (omega_mul_omega_eq_algebraMap (R := ZMod p) (a := 2) (b := 0))
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact htwo ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have he : p = 2 * (p / 2) + 1 := by
    have hpodd := hp.eq_two_or_odd.resolve_left htwo
    omega
  have hpower : u ^ p = algebraMap (ZMod p) _ (legendreSym p 2 : ZMod p) * u := by
    calc
      u ^ p = u ^ (2 * (p / 2) + 1) := congrArg (u ^ ·) he
      _ = (u ^ 2) ^ (p / 2) * u := by rw [pow_add, pow_mul, pow_one]
      _ = _ := by rw [hu, ← map_pow, legendreSym.eq_pow]; norm_num
  have hF : a ^ p = 1 + algebraMap (ZMod p) _ (legendreSym p 2 : ZMod p) * u := by
    dsimp [a]
    rw [add_pow_char, one_pow, hpower]
  have hunit : a * (u - 1) = 1 := by
    dsimp [a]
    have hu' : u ^ 2 = 2 := by exact hu
    linear_combination hu'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← pell_power_cast (ZMod p), ← ha,
    ← jacobiSym.legendreSym.to_jacobiSym p]
  rcases legendreSym.eq_one_or_neg_one p (a := 2) (by simpa using h2) with h | h
  · rw [h, Int.cast_one, map_one, one_mul] at hF
    have hs : a ^ p = a ^ (p - 1) * a := by
      rw [← pow_succ]
      exact congrArg (a ^ ·) (by have := hp.pos; omega)
    rw [hs] at hF
    have hfin := congrArg (· * (u - 1)) hF
    rw [mul_assoc, hunit, mul_one] at hfin
    have hi : ((p : ℤ) - 1).toNat = p - 1 := by omega
    rw [h, hi, hfin, QuadraticAlgebra.im_one]
  · rw [h, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul] at hF
    have hfin : a ^ (p + 1) = -1 := by
      rw [pow_succ', hF]
      dsimp [a]
      have hu' : u ^ 2 = 2 := by exact hu
      linear_combination -hu'
    have hi : ((p : ℤ) - -1).toNat = p + 1 := by omega
    rw [h, hi, hfin, im_neg, QuadraticAlgebra.im_one, neg_zero]

private theorem jacobi_eight (p : ℕ) (hp : p.Prime) (htwo : p ≠ 2) :
    jacobiSym 8 p = jacobiSym 2 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact htwo ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have he : jacobiSym 2 p = 1 ∨ jacobiSym 2 p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    exact legendreSym.eq_one_or_neg_one p (a := 2) (by simpa using h2)
  rw [show (8 : ℤ) = 2 * 2 * 2 by decide, jacobiSym.mul_left, jacobiSym.mul_left]
  rcases he with h | h <;> rw [h] <;> decide

private theorem balancing_equiv (p : ℕ) (hp : p.Prime) :
    IsBalancingWieferichPrime p ↔
      (p : ℤ) ^ 2 ∣ balancing ((p : ℤ) - jacobiSym 8 p).toNat := by
  by_cases htwo : p = 2
  · subst p
    unfold IsBalancingWieferichPrime pellQuotient
    decide +kernel
  rw [jacobi_eight p hp htwo]
  let n := ((p : ℤ) - jacobiSym 2 p).toNat
  let P := pell n
  let Q := ((⟨1, 1⟩ : QuadraticAlgebra ℤ 2 0) ^ n).re
  have hd : (p : ℤ) ∣ P := pell_divisibility p hp
  have hq : P / (p : ℤ) * (p : ℤ) = P := Int.ediv_mul_cancel hd
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p : ℤ) ∣ P / (p : ℤ) ↔ (p : ℤ) ^ 2 ∣ P := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hq, hk]
      ring
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_right_cancel₀ hp0
      rw [hq, hk]
      ring
  change (p.Prime ∧ (p : ℤ) ∣ P / (p : ℤ)) ↔ (p : ℤ) ^ 2 ∣ balancing n
  rw [and_iff_right hp, he, balancing_factor n]
  change ((p : ℤ) ^ 2 ∣ P) ↔ (p : ℤ) ^ 2 ∣ Q * P
  constructor
  · intro h
    exact dvd_mul_of_dvd_right h Q
  · intro hm
    have hP : (p : ℤ) ^ 2 ∣ P ^ 2 := pow_dvd_pow_of_dvd hd 2
    have hsub : (p : ℤ) ^ 2 ∣ (Q ^ 2 - 2 * P ^ 2) * P := by
      rw [sub_mul, show Q ^ 2 * P = Q * (Q * P) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hm Q)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hP 2) P)
    have hnorm : Q ^ 2 - 2 * P ^ 2 = (-1 : ℤ) ^ n := pell_norm n
    rw [hnorm] at hsub
    have hcancel := dvd_mul_of_dvd_right hsub ((-1 : ℤ) ^ n)
    rw [← mul_assoc, ← mul_pow] at hcancel
    simpa using hcancel

end A238736

theorem OMA.rootSolution_oeis_a238736 : type_of% @OMA.S_oeis_a238736.main :=
  ⟨fun p hp => ⟨A238736.pell_divisibility p hp, A238736.balancing_equiv p hp⟩,
    A238736.finite_cases⟩

theorem OMA.solution : OMA.R_oeis_a238736_R1.H1 :=
  OMA.rootSolution_oeis_a238736.1
