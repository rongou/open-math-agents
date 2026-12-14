import OMAStatements.S_mo_414229
import Mathlib

-- Credit: @pankajarm

namespace OMA.X414229

open Polynomial

theorem dq_sub {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * OMA.S_mo_414229.diffQuot P x y := by
  unfold OMA.S_mo_414229.diffQuot
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Polynomial.sum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := geom_sum₂_mul x y k
  linear_combination (-(P.coeff k)) * this

theorem dq_diag {R : Type*} [CommRing R] (P : Polynomial R) (y : R) :
    OMA.S_mo_414229.diffQuot P y y = (Polynomial.derivative P).eval y := by
  rw [Polynomial.derivative_eval]
  simp only [OMA.S_mo_414229.diffQuot, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ j ∈ Finset.range k, y ^ j * y ^ (k - 1 - j) = y ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem part1a {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {V : Type*} (φ : V → K) (v : V) (y : K)
    (hy : y ≠ 0) (hv : φ v = y ^ 2) :
    ∃ p1 p2 : {p : K × V // p.1 ^ 2 = φ p.2}, p1.1.2 = v ∧ p2.1.2 = v ∧ p1 ≠ p2 := by
  refine ⟨⟨(y, v), by simp [hv]⟩, ⟨(-y, v), by simp [hv]⟩, rfl, rfl, ?_⟩
  intro h
  have h' := congrArg (fun p : {p : K × V // p.1 ^ 2 = φ p.2} => p.1.1) h
  simp only at h'
  have : 2 * y = 0 := by linear_combination h'
  rcases mul_eq_zero.mp this with h3 | h3
  · exact h2 h3
  · exact hy h3

theorem part1b {K : Type*} [Field K] (P Q : Polynomial K) (hQ : Q ≠ 0) :
    P ^ 2 ≠ Polynomial.X * Q ^ 2 := by
  intro h
  have hXQ : Polynomial.X * Q ^ 2 ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero _ hQ)
  have hP : P ≠ 0 := by
    rintro rfl
    apply hXQ
    rw [← h]
    simp
  have := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ hQ),
    Polynomial.natDegree_pow, Polynomial.natDegree_X] at this
  omega

theorem part2b {R : Type*} [CommRing R] [IsDomain R] (P : Polynomial R) (x y : R)
    (hd : (Polynomial.derivative P).eval y ≠ 0) :
    (P.eval x = P.eval y ↔ x = y ∨ OMA.S_mo_414229.diffQuot P x y = 0) ∧
    ¬ (x = y ∧ OMA.S_mo_414229.diffQuot P x y = 0) := by
  have e := dq_sub P x y
  constructor
  · constructor
    · intro h
      rw [h, sub_self] at e
      rcases mul_eq_zero.mp e.symm with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr h1
    · rintro (h | h)
      · rw [h]
      · rw [h, mul_zero] at e
        exact sub_eq_zero.mp e
  · rintro ⟨rfl, h⟩
    rw [dq_diag] at h
    exact hd h

theorem part3a {R : Type*} [CommRing R] (P Q : Polynomial R) (a b : R) :
    OMA.S_mo_414229.evalDual (P + Q) a b =
      OMA.S_mo_414229.dualAdd (OMA.S_mo_414229.evalDual P a b) (OMA.S_mo_414229.evalDual Q a b) ∧
    OMA.S_mo_414229.evalDual (P * Q) a b =
      OMA.S_mo_414229.dualMul (OMA.S_mo_414229.evalDual P a b) (OMA.S_mo_414229.evalDual Q a b) := by
  simp only [OMA.S_mo_414229.evalDual, OMA.S_mo_414229.dualAdd, OMA.S_mo_414229.dualMul,
    Polynomial.eval_add, Polynomial.derivative_add, Polynomial.eval_mul, Polynomial.derivative_mul,
    Prod.mk.injEq]
  constructor
  · constructor
    · trivial
    · ring
  · constructor
    · trivial
    · ring

theorem part3b {K : Type*} [Field K] (P : Polynomial K) (a w : K)
    (hd : (Polynomial.derivative P).eval a ≠ 0) :
    ∃! b : K, OMA.S_mo_414229.evalDual P a b = (P.eval a, w) := by
  refine ⟨w / (Polynomial.derivative P).eval a, ?_, ?_⟩
  · simp only [OMA.S_mo_414229.evalDual, Prod.mk.injEq, true_and]
    field_simp
  · intro b hb
    simp only [OMA.S_mo_414229.evalDual, Prod.mk.injEq, true_and] at hb
    rw [← hb]
    field_simp

theorem part4a {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + (Polynomial.derivative P).eval a * h + h ^ 2 * r := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a h
  exact ⟨k, by rw [hk]; ring⟩

theorem part4b {R : Type*} [CommRing R] (P : Polynomial R) (a u m : R)
    (hm1 : m ∣ P.eval a) (hm2 : m ∣ (1 - (Polynomial.derivative P).eval a * u)) :
    m ∣ (OMA.S_mo_414229.newtonStep P a u - a) ∧
    m ^ 2 ∣ P.eval (OMA.S_mo_414229.newtonStep P a u) ∧
    m ^ 2 ∣ (1 - (Polynomial.derivative P).eval (OMA.S_mo_414229.newtonStep P a u) *
      OMA.S_mo_414229.newtonInvStep P (OMA.S_mo_414229.newtonStep P a u) u) := by
  obtain ⟨p, hp⟩ := hm1
  obtain ⟨q, hq⟩ := hm2
  have e1 : OMA.S_mo_414229.newtonStep P a u = a + (-(u * m * p)) := by
    simp only [OMA.S_mo_414229.newtonStep, hp]; ring
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P a (-(u * m * p))
  obtain ⟨k', hk'⟩ := Polynomial.binomExpansion (Polynomial.derivative P) a (-(u * m * p))
  simp only [OMA.S_mo_414229.newtonInvStep]
  rw [e1, hk, hk']
  refine ⟨⟨-(u * p), by ring⟩, ⟨p * q + u ^ 2 * p ^ 2 * k, ?_⟩, ?_⟩
  · rw [hp]
    linear_combination (m * p) * hq
  · set t := q + ((Polynomial.derivative (Polynomial.derivative P)).eval a * p * u
      - k' * u ^ 2 * m * p ^ 2) * u with ht
    refine ⟨t ^ 2, ?_⟩
    have h1 : 1 - ((Polynomial.derivative P).eval a +
        (Polynomial.derivative (Polynomial.derivative P)).eval a * (-(u * m * p)) +
        k' * (-(u * m * p)) ^ 2) * u = m * t := by
      rw [ht]; linear_combination hq
    linear_combination (1 - ((Polynomial.derivative P).eval a +
        (Polynomial.derivative (Polynomial.derivative P)).eval a * (-(u * m * p)) +
        k' * (-(u * m * p)) ^ 2) * u + m * t) * h1

end OMA.X414229

theorem OMA.solution : type_of% @OMA.S_mo_414229.main :=
  ⟨⟨fun h2 _ φ v y hy hv => OMA.X414229.part1a h2 φ v y hy hv,
      fun P Q hQ => OMA.X414229.part1b P Q hQ⟩,
    ⟨fun P x y => ⟨OMA.X414229.dq_sub P x y, OMA.X414229.dq_diag P y⟩,
      fun P x y hd => OMA.X414229.part2b P x y hd⟩,
    ⟨fun P Q a b => OMA.X414229.part3a P Q a b, fun P a w hd => OMA.X414229.part3b P a w hd⟩,
    ⟨fun P a h => OMA.X414229.part4a P a h,
      fun P a u m h1 h2 => OMA.X414229.part4b P a u m h1 h2⟩⟩
