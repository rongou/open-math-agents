import OMAStatements.S_mo_503833
import Mathlib

/-!
# Irreducibility reduces to the polynomial in the squared variable

The question already observes that the original polynomial is even. Its
degree-halved polynomial is obtained by iterating the pair in H1 and H2.
For prime p it has degree 2^(p-1)-1, leading coefficient -p and constant
coefficient 1. If it is irreducible, any root of its monic normalization has
field norm 1/p. This is a nonsquare rational, so the root is a nonsquare in
its simple extension. Quadratic composition then preserves irreducibility.
The reverse implication follows by composing a factorization with X^2.
The case p = 2 is proved directly; the two remaining steps split the odd
primes by their residue modulo four.

Source: https://mathoverflow.net/questions/503833
-/

namespace OMA.R_mo_503833_R1

open Polynomial OMA.S_mo_503833

private theorem iterate_pair (n : ℕ) :
    let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[n] (X - 1, 1)
    iter (n + 1) = (q.1.comp (X ^ 2), X * q.2.comp (X ^ 2)) := by
  let F := fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2)
  let Q := fun n => F^[n] (X - 1, 1)
  change iter (n + 1) = ((Q n).1.comp (X ^ 2), X * (Q n).2.comp (X ^ 2))
  have hQ (k : ℕ) : Q (k + 1) = F (Q k) := Function.iterate_succ_apply' F k _
  have hI (k : ℕ) : iter (k + 1) =
      ((iter k).1 ^ 2 - (iter k).2 ^ 2, (iter k).1 * (iter k).2) :=
    Function.iterate_succ_apply' _ k _
  induction n with
  | zero => simp [iter, Q, sub_comp]
  | succ n ih =>
      rw [hI, ih, hQ]
      change (_, _) = (_, _)
      simp only [F, sub_comp, pow_comp, mul_comp, X_comp]
      congr 1 <;> ring

private theorem pair_data (n : ℕ) :
    let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[n] (X - 1, 1)
    q.1.Monic ∧ q.2.Monic ∧ q.1.natDegree = 2 ^ n ∧ q.2.natDegree = 2 ^ n - 1 ∧
      (q.1 - X * q.2).natDegree = 2 ^ n - 1 ∧
      (q.1 - X * q.2).leadingCoeff = -(n + 1 : ℚ) ∧
      (q.1.coeff 0 = if n = 0 then -1 else 1) := by
  induction n with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.sub_self, Nat.cast_zero, zero_add]
      change (X - 1 : ℚ[X]).Monic ∧ (1 : ℚ[X]).Monic ∧
        (X - 1 : ℚ[X]).natDegree = 1 ∧ (1 : ℚ[X]).natDegree = 0 ∧
        (X - 1 - X * 1 : ℚ[X]).natDegree = 0 ∧
        (X - 1 - X * 1 : ℚ[X]).leadingCoeff = -1 ∧ (X - 1 : ℚ[X]).coeff 0 = -1
      have he : (X - 1 - X * 1 : ℚ[X]) = -1 := by ring
      rw [he]
      simp [show (X - 1 : ℚ[X]).Monic from monic_X_sub_C 1, show (X - 1 : ℚ[X]).natDegree = 1 from natDegree_X_sub_C 1]
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      let q : ℚ[X] × ℚ[X] := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[n] (X - 1, 1)
      let u := q.1
      let v := q.2
      change u.Monic ∧ v.Monic ∧ u.natDegree = 2 ^ n ∧ v.natDegree = 2 ^ n - 1 ∧
        (u - X * v).natDegree = 2 ^ n - 1 ∧ (u - X * v).leadingCoeff = -(n + 1 : ℚ) ∧
        (u.coeff 0 = if n = 0 then -1 else 1) at ih
      obtain ⟨hum,hvm,hud,hvd,hhd,hhl,huc⟩ := ih
      change (u ^ 2 - X * v ^ 2).Monic ∧ (u * v).Monic ∧
        (u ^ 2 - X * v ^ 2).natDegree = 2 ^ (n + 1) ∧
        (u * v).natDegree = 2 ^ (n + 1) - 1 ∧
        (u ^ 2 - X * v ^ 2 - X * (u * v)).natDegree = 2 ^ (n + 1) - 1 ∧
        (u ^ 2 - X * v ^ 2 - X * (u * v)).leadingCoeff = -((n + 1 : ℕ) + 1 : ℚ) ∧
        ((u ^ 2 - X * v ^ 2).coeff 0 = if n + 1 = 0 then -1 else 1)
      have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
      have hd₁ : (u ^ 2).natDegree = 2 ^ (n + 1) := by
        rw [natDegree_pow, hud, pow_succ, Nat.mul_comm 2]
      have hd₂ : (X * v ^ 2).natDegree = 2 ^ (n + 1) - 1 := by
        rw [natDegree_mul X_ne_zero (pow_ne_zero _ hvm.ne_zero), natDegree_X, natDegree_pow, hvd, pow_succ]
        omega
      have hlt : (X * v ^ 2).degree < (u ^ 2).degree := by
        rw [degree_eq_natDegree (mul_ne_zero X_ne_zero (pow_ne_zero _ hvm.ne_zero)),
          degree_eq_natDegree (pow_ne_zero _ hum.ne_zero), hd₁, hd₂]
        exact_mod_cast Nat.sub_lt (pow_pos (by decide) _) (by decide)
      have hdiff : (u ^ 2 - X * v ^ 2 - X * (u * v)) = u * (u - X * v) - X * v ^ 2 := by
        ring
      have hhn : u - X * v ≠ 0 := by
        intro h
        rw [h, leadingCoeff_zero] at hhl
        have : (0 : ℚ) ≤ n := Nat.cast_nonneg _
        linarith
      have hd₃ : (u * (u - X * v)).natDegree = 2 ^ (n + 1) - 1 := by
        rw [natDegree_mul hum.ne_zero hhn, hud, hhd, pow_succ]
        omega
      have hle : (u * (u - X * v)).degree = (X * v ^ 2).degree := by
        rw [degree_eq_natDegree (mul_ne_zero hum.ne_zero hhn),
          degree_eq_natDegree (mul_ne_zero X_ne_zero (pow_ne_zero _ hvm.ne_zero)), hd₃, hd₂]
      have hlraw : (u * (u - X * v)).leadingCoeff - (X * v ^ 2).leadingCoeff =
          -((n + 1 : ℕ) + 1 : ℚ) := by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, hum.leadingCoeff,
          hvm.leadingCoeff, leadingCoeff_X, hhl]
        push_cast
        ring
      have hneq : (u * (u - X * v)).leadingCoeff ≠ (X * v ^ 2).leadingCoeff := by
        rw [← sub_ne_zero, hlraw]
        push_cast
        have : (0 : ℚ) ≤ n := Nat.cast_nonneg _
        linarith
      have hl : (u * (u - X * v) - X * v ^ 2).leadingCoeff = -((n + 1 : ℕ) + 1 : ℚ) := by
        rw [leadingCoeff_sub_of_degree_eq hle hneq]
        exact hlraw
      refine ⟨?_, hum.mul hvm, ?_, ?_, ?_, by rw [hdiff]; exact hl, ?_⟩
      · exact (hum.pow _).sub_of_left hlt
      · exact (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)).trans hd₁
      · rw [natDegree_mul hum.ne_zero hvm.ne_zero, hud, hvd, pow_succ]
        omega
      · rw [hdiff]
        apply Eq.trans (natDegree_eq_of_degree_eq _) hd₃
        have hne : (u * (u - X * v)).leadingCoeff + (-(X * v ^ 2)).leadingCoeff ≠ 0 := by
          simpa [sub_eq_add_neg] using sub_ne_zero.mpr hneq
        rw [sub_eq_add_neg, degree_add_eq_of_leadingCoeff_add_ne_zero hne, degree_neg, hle, max_self]
      · rw [coeff_sub, coeff_X_mul_zero, sub_zero, pow_two, mul_coeff_zero, huc, if_neg (Nat.succ_ne_zero n)]
        split <;> norm_num

private theorem inverse_prime_not_square {p : ℕ} (hp : p.Prime) (z : ℚ) :
    z ^ 2 ≠ (p : ℚ)⁻¹ := by
  intro h
  have hd := congrArg Rat.den h
  rw [Rat.den_pow, Rat.inv_natCast_den_of_pos hp.pos] at hd
  exact (by decide : (2 : ℕ) ≠ 1) ((hp.pow_eq_iff.mp hd).2)

private theorem irreducibility_lift {p : ℕ} (hp : p.Prime) (f : ℚ[X])
    (hdeg : Odd f.natDegree) (hl : f.leadingCoeff = -(p : ℚ))
    (hc : f.coeff 0 = 1) : Irreducible (f.comp (X ^ 2)) ↔ Irreducible f := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hscale : IsUnit (C (-(p : ℚ))⁻¹) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by simp [hpq]))
  let m := C (-(p : ℚ))⁻¹ * f
  have hm : m.Monic := by
    unfold m Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hl, inv_mul_cancel₀ (neg_ne_zero.mpr hpq)]
  have hmd : m.natDegree = f.natDegree := natDegree_C_mul (by simp [hpq])
  have hmc : m.coeff 0 = -(p : ℚ)⁻¹ := by simp [m, mul_coeff_zero, hc]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hu
      apply h.not_isUnit
      obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp hu
      simpa using isUnit_C.mpr hr
    · intro u v huv
      have hu := h.isUnit_or_isUnit (by rw [huv, mul_comp])
      have recover (w : ℚ[X]) (hw : IsUnit (w.comp (X ^ 2))) : IsUnit w := by
        have hd := natDegree_eq_zero_of_isUnit hw
        rw [natDegree_comp, natDegree_X_pow] at hd
        have hz : w.natDegree = 0 := by omega
        have he := eq_C_of_natDegree_eq_zero hz
        rw [he, C_comp] at hw
        rwa [he]
      exact hu.imp (recover u) (recover v)
  · intro hf
    have hmi : Irreducible m := (irreducible_isUnit_mul hscale).mpr hf
    have hcomp : Irreducible (m.comp (X ^ 2)) := by
      apply Polynomial.irreducible_comp hm (monic_X_pow 2) hmi
      intro E _ _ x hx
      simp only [Polynomial.map_pow, map_X]
      apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
      intro z hz
      have hint : IsIntegral ℚ x := by
        by_contra! h
        exact hm.ne_zero (hx.symm.trans (minpoly.eq_zero h))
      letI : Algebra ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set E)) :=
        (IntermediateField.adjoin ℚ ({x} : Set E)).algebra'
      apply inverse_prime_not_square hp (Algebra.norm ℚ z)
      rw [← map_pow, hz, ← IntermediateField.adjoin.powerBasis_gen hint]
      refine (Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hint)).trans ?_
      rw [IntermediateField.adjoin.powerBasis_dim, IntermediateField.adjoin.powerBasis_gen,
        IntermediateField.minpoly_gen, hx, hmd, hdeg.neg_pow, one_pow, hmc]
      ring
    have h := (irreducible_isUnit_mul hscale).mp (by simpa [m, mul_comp] using hcomp)
    exact h

private theorem lowered_iff (p : ℕ) (hp : p.Prime) :
    let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[p - 1] (X - 1, 1)
    Irreducible (g p) ↔ Irreducible (q.1 - X * q.2) := by
  have hp₂ := hp.two_le
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have hn : n ≠ 0 := by omega
  simp only [Nat.add_sub_cancel]
  let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[n] (X - 1, 1)
  change Irreducible (g (n + 1)) ↔ Irreducible (q.1 - X * q.2)
  have he : g (n + 1) = (q.1 - X * q.2).comp (X ^ 2) := by
    unfold g
    rw [iterate_pair]
    simp only [sub_comp, mul_comp, X_comp]
    ring
  rw [he]
  obtain ⟨_, _, _, _, hd, hl, hc⟩ := pair_data n
  apply irreducibility_lift hp
  · rw [hd]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ]
    exact ⟨2 ^ k - 1, by have : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _; omega⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using hl
  · simpa [q, hn] using hc

theorem period_two : Irreducible (g 2) := by
  apply (lowered_iff 2 Nat.prime_two).mpr
  simp only [Nat.reduceSub, Function.iterate_one]
  have he : ((X - 1) ^ 2 - X * 1 ^ 2 - X * ((X - 1) * 1) : ℚ[X]) =
      C (-2) * (X - C (1 / 2)) := by
    have hc : (C (1 / 2) : ℚ[X]) * 2 = 1 := by
      rw [← C_ofNat, ← map_mul]
      norm_num
    calc
      _ = (1 - 2 * X : ℚ[X]) := by ring
      _ = _ := by rw [map_neg, C_ofNat]; linear_combination -hc
  rw [he]
  apply (irreducible_isUnit_mul (isUnit_C.mpr (by norm_num))).mpr
  exact irreducible_X_sub_C _

/-- The lowered polynomial for primes congruent to one modulo four. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 →
    let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[p - 1] (X - 1, 1)
    Irreducible (q.1 - X * q.2)

/-- The lowered polynomial for primes congruent to three modulo four. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    let q := (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - X * q.2 ^ 2, q.1 * q.2))^[p - 1] (X - 1, 1)
    Irreducible (q.1 - X * q.2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_503833.main := by
  intro h₁ h₂ p hp
  rcases hp.eq_two_or_odd with rfl | ho
  · exact period_two
  · apply (lowered_iff p hp).mpr
    have hCases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    exact hCases.elim (h₁ p hp) (h₂ p hp)

theorem iff_lower_degree : (H1 ∧ H2) ↔ type_of% @OMA.S_mo_503833.main := by
  refine ⟨fun h => main h.1 h.2, fun h => ⟨?_, ?_⟩⟩
  · intro p hp _
    exact (lowered_iff p hp).mp (h p hp)
  · intro p hp _
    exact (lowered_iff p hp).mp (h p hp)

end OMA.R_mo_503833_R1
