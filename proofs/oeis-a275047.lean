import OMAStatements.S_oeis_a275047
import Mathlib

/-!
# Proof of OEIS A275047

Proves Peter Bala's iterated exponential-diagonal supercongruences
`A(i, n * p^r) == A(i, n * p^(r-1)) (mod p^(3*r))` for all `i >= 2`, primes `p >= 5`,
and positive integers `n, r`, starting from `A(1, n) = binomial(3n, n)^2 * binomial(2n, n)`.
-/

namespace DeBruijnTernary

variable {ι : Type*}
open Finset
open scoped Nat

def z9 (n : ℕ) : ℕ := (3 * n).choose n * (2 * n).choose n

theorem z60 (n : ℕ) : 0 < z9 n :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

theorem z43 (n : ℕ) : z9 n * (n !) ^ 3 = (3 * n) ! := by
  have h₁ := Nat.add_choose_mul_factorial_mul_factorial (2 * n) n
  have h₂ := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [show 2 * n + n = 3 * n by omega, mul_right_comm] at h₁
  rw [show n + n = 2 * n by omega] at h₂
  unfold z9
  calc
    _ = (3 * n).choose n * (n ! * ((2 * n).choose n * n ! * n !)) := by ring
    _ = _ := by rw [h₂, ← mul_assoc, h₁]


def C3 (n : ℕ) : ℕ := (3 * n).choose n

theorem z148 (n : ℕ) : 0 < C3 n := Nat.choose_pos (by omega)

theorem z67 (n : ℕ) : C3 n * n ! * (2 * n) ! = (3 * n) ! := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n (2 * n)
  rw [show n + 2 * n = 3 * n by omega] at h
  unfold C3
  rw [← Nat.choose_symm (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n by omega]
  exact h

def z4 (n : ℕ) : ℕ := C3 n * z9 n

theorem z154 (n : ℕ) : 0 < z4 n := Nat.mul_pos (z148 n) (z60 n)

theorem z139 (n : ℕ) : (z4 n : ℚ) = OMA.S_oeis_a275047.base n := by
  unfold z4 C3 z9 OMA.S_oeis_a275047.base
  push_cast
  ring

theorem quotient_sum (s : Finset ι) (a : ι → ℕ) (q : ℕ) :
    (∑ i ∈ s, a i) / q =
      (∑ i ∈ s, a i / q) + (∑ i ∈ s, a i % q) / q := by
  have decomp : (∑ i ∈ s, a i) =
      (∑ i ∈ s, a i % q) + (∑ i ∈ s, a i / q) * q := by
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.mod_add_div' (a i) q).symm)
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [decomp, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hq), add_comm]

theorem z63 (s : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hdiv : q ∣ ∑ i ∈ s, a i)
    (h : ∃ i ∈ s, ¬q ∣ a i) : 0 < (∑ i ∈ s, a i % q) / q := by
  obtain ⟨i, hi, hai⟩ := h
  have hp : 0 < ∑ i ∈ s, a i % q :=
    (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hai)).trans_le
      (single_le_sum (fun j _ => Nat.zero_le (a j % q)) hi)
  have hrem (u : Finset ι) : (∑ j ∈ u, a j % q) % q = (∑ j ∈ u, a j) % q := by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      simp only [sum_cons]
      calc
        _ = (a i % q + (∑ j ∈ s, a j % q) % q) % q := by rw [Nat.add_mod_mod]
        _ = _ := by rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]
  have he := Nat.mod_add_div (∑ j ∈ s, a j % q) q
  rw [hrem s, Nat.mod_eq_zero_of_dvd hdiv, zero_add] at he
  by_contra! hzero
  simp [Nat.eq_zero_of_le_zero hzero] at he
  omega

end DeBruijnTernary

namespace DeBruijnTernary

open PowerSeries Finset
open scoped Nat PowerSeries
open PowerSeries.derivative

noncomputable abbrev z1 (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (exp ℚ).subst f

theorem z47 {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n (z1 f) =
      ∑ k ∈ range (n+1), (1 / (k.factorial : ℚ)) * coeff n (f^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])

theorem z18 {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff (z1 f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, z47 hf]
  simp

theorem z19 {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ (z1 f) = derivative ℚ f * z1 f := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf), derivative_exp, mul_comm]

theorem z79 {a f g : ℚ⟦X⟧}
    (hf : derivative ℚ f = a*f) (hg : derivative ℚ g = a*g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁ := congrArg (coeff n) hf
      have h₂ := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n, coeff ij.1 a * coeff ij.2 g := by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have := mem_antidiagonal.mp hij; omega)]
      rw [hsum, ← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity : (n+1 : ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))

theorem z26 {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) :
    z1 (f+g) = z1 f * z1 g := by
  have hc : constantCoeff (f+g) = 0 := by simp [hf, hg]
  apply z79 (a := derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using z19 hc
  · rw [Derivation.leibniz, z19 hf, z19 hg]
    ring
  · simp [z18 hc, z18 hf, z18 hg]

theorem z49 {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq : q ≠ 0) :
    (z1 f).expand q hq = z1 (f.expand q hq) := by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)

def z25 : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => (z4 j : ℚ) / (j : ℚ)

@[simp] theorem baseLog_constant : constantCoeff z25 = 0 := by
  simp [z25]

theorem z21 {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    z1 (C (c : ℚ) * f) = z1 f ^ c := by
  induction c with
  | zero =>
    rw [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul,
      z26 (by simp [hf]) hf, ih, pow_succ]

noncomputable def z46 (c n : ℕ) : ℚ :=
  coeff n (z1 (C ((c * n : ℕ) : ℚ) * z25)) / (c : ℚ)

end DeBruijnTernary

namespace DeBruijnTernary

open PowerSeries Finset
open scoped PowerSeries

noncomputable section

private theorem z162 : z1 (0 : ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f := exp ℚ)).trans (by simp)

private theorem z155 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    z1 (-g) * z1 g = 1 := by
  rw [← z26 (by simp [hg]) hg, neg_add_cancel, z162]

private def z17 (g : ℚ⟦X⟧) : ℚ⟦X⟧ := X * z1 (-g)

private theorem z16 (g : ℚ⟦X⟧) : constantCoeff (z17 g) = 0 := by
  simp [z17]

private theorem z130 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    coeff 1 (z17 g) = 1 := by
  unfold z17
  rw [← z18 (f := -g) (by simp [hg])]
  simpa only [zero_add, pow_one, coeff_zero_eq_constantCoeff] using
    coeff_X_pow_mul (z1 (-g)) 1 0

private theorem z82 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    derivative ℚ (z1 g ^ n) =
      C (n : ℚ) * (derivative ℚ g * z1 g ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [derivative_pow, z19 hg]
  rw [← map_natCast (C : ℚ →+* ℚ⟦X⟧) n]
  have ht : z1 g ^ (n-1) * z1 g = z1 g ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc
    _ = C (n : ℚ) * (derivative ℚ g * (z1 g ^ (n-1) * z1 g)) := by ring
    _ = _ := by rw [ht]

private theorem z41 (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
    rw [mul_comm, Nat.cast_add, Nat.cast_one]

private theorem z153 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) (m : ℕ) :
    coeff m (z1 g ^ m * (1 - X * derivative ℚ g)) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [if_neg hm, mul_sub, mul_one, map_sub]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have he := z41 (z1 g ^ m) m
  rw [z82 hg, show (X : ℚ⟦X⟧) *
      (C (m : ℚ) * (derivative ℚ g * z1 g ^ m)) =
      C (m : ℚ) * (z1 g ^ m * (X * derivative ℚ g)) by ring,
    coeff_C_mul] at he
  exact sub_eq_zero.mpr (mul_left_cancel₀ hmQ he).symm

private theorem z51 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0)
    {n k : ℕ} (hk : k ≤ n) :
    coeff n (z17 g ^ k * (z1 g ^ n * (1 - X * derivative ℚ g))) =
      if k = n then 1 else 0 := by
  have hc := z155 hg
  have hpow : z1 (-g)^k * z1 g ^ n = z1 g ^ (n-k) := by
    rw [show n = k+(n-k) by omega, pow_add]
    rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
    congr 1
    omega
  unfold z17
  rw [mul_pow, mul_assoc, ← mul_assoc (z1 (-g)^k), hpow,
    coeff_X_pow_mul', if_pos hk, z153 hg]
  congr 1
  ext
  omega

private theorem z102 {g F : ℚ⟦X⟧} {d n : ℕ}
    (hd : d ≤ n) :
    coeff d (F.subst (z17 g)) =
      ∑ k ∈ range (n+1), coeff k F * coeff d (z17 g ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' (z16 g))]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hdk : (d : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show d < k by omega)
  have hp := PowerSeries.coeff_of_lt_order d
    (hdk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ (z16 g)))
  exact hk (by simp [hp])

/-- Coefficient extraction after the substitution `x ↦ x exp(-g)`. -/
private theorem z129 {g F : ℚ⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (F.subst (z17 g) * (z1 g ^ n * (1 - X * derivative ℚ g))) =
      coeff n F := by
  let W := z1 g ^ n * (1 - X * derivative ℚ g)
  change coeff n (F.subst (z17 g) * W) = coeff n F
  rw [coeff_mul]
  trans ∑ k ∈ range (n+1), coeff k F * coeff n (z17 g ^ k * W)
  · simp only [coeff_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro ij hij
    have hh := mem_antidiagonal.mp hij
    rw [z102 (by omega : ij.1 ≤ n), sum_mul]
    apply sum_congr rfl
    intro k hk
    ring
  · rw [sum_eq_single n]
    · rw [show W = _ from rfl, z51 hg (le_refl n), if_pos rfl, mul_one]
    · intro k hk hne
      have hle : k ≤ n := by rw [mem_range] at hk; omega
      rw [show W = _ from rfl, z51 hg hle, if_neg hne, mul_zero]
    · simp


private def z64 (g : ℚ⟦X⟧) (hg : constantCoeff g = 0) : ℚ⟦X⟧ :=
  (z17 g).substInvOfIsUnit (by rw [z130 hg]; exact isUnit_one)

private theorem z44 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    constantCoeff (z64 g hg) = 0 :=
  constantCoeff_substInvOfIsUnit _ _

private theorem z115 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    (z17 g).subst (z64 g hg) = X :=
  subst_substInvOfIsUnit_right _ (z16 g) _

private theorem z113 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    (z64 g hg).subst (z17 g) = X :=
  subst_substInvOfIsUnit_left _ (z16 g) _

private def z12 (L : ℚ⟦X⟧) (hL : constantCoeff L = 0) (c : ℕ) : ℚ⟦X⟧ :=
  L.subst (z64 (C (c : ℚ)*L) (by simp [hL]))

private theorem z23 {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    constantCoeff (z12 L hL c) = 0 :=
  constantCoeff_subst_eq_zero (z44 (by simp [hL])) L hL

private theorem z40 {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    (z12 L hL c).subst (z17 (C (c : ℚ)*L)) = L := by
  unfold z12
  have ha := HasSubst.of_constantCoeff_zero' (z44 (g := C (c : ℚ)*L) (by simp [hL]))
  have hb := HasSubst.of_constantCoeff_zero' (z16 (C (c : ℚ)*L))
  rw [subst_comp_subst_apply ha hb, z113 (by simp [hL])]
  simp

/-- Lagrange's coefficient identity for the particular exponential reversion. -/
private theorem z80 {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) {c n : ℕ}
    (hc : c ≠ 0) (hn : n ≠ 0) :
    coeff n (z12 L hL c) =
      coeff n (z1 (C ((c*n : ℕ) : ℚ)*L)) / ((c*n : ℕ) : ℚ) := by
  let g := C (c : ℚ)*L
  have hg : constantCoeff g = 0 := by simp [g, hL]
  let E := z1 g
  let W := E^n
  have hW : W = z1 (C ((c*n : ℕ) : ℚ)*L) := by
    dsimp [W, E]
    rw [← z21 hg, Nat.cast_mul, mul_comm (c : ℚ), map_mul, mul_assoc]
  have h₀ := z129 (F := z12 L hL c) hg n
  change coeff n ((z12 L hL c).subst (z17 (C (c : ℚ)*L)) *
    (W * (1-X*derivative ℚ g))) = _ at h₀
  rw [z40 hL] at h₀
  have hD : derivative ℚ W = C (n : ℚ) * (derivative ℚ g * W) :=
    z82 hg n
  have hform : X * derivative ℚ (L*W) =
      X * (derivative ℚ L * W) + C (n : ℚ) * ((L*W)*(X*derivative ℚ g)) := by
    rw [Derivation.leibniz, hD]
    ring
  have hcoef := congrArg (coeff n) hform
  rw [z41, map_add, coeff_C_mul] at hcoef
  have hLcoef : (n : ℚ) * coeff n (z12 L hL c) = coeff n (X * (derivative ℚ L * W)) := by
    rw [← h₀, ← mul_assoc, mul_sub, mul_one, map_sub]
    linarith
  have hgD : derivative ℚ g = C (c : ℚ) * derivative ℚ L := by
    dsimp [g]
    rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have hX : X * derivative ℚ W =
      C (n : ℚ) * (C (c : ℚ) * (X * (derivative ℚ L * W))) := by
    rw [hD, hgD]
    ring
  have hXcoef := congrArg (coeff n) hX
  rw [z41, coeff_C_mul, coeff_C_mul, ← hLcoef] at hXcoef
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have he := mul_left_cancel₀ hnQ hXcoef
  rw [← hW, Nat.cast_mul]
  apply (eq_div_iff (mul_ne_zero hcQ hnQ)).2
  calc
    _ = (c : ℚ) * ((n : ℚ) * coeff n (z12 L hL c)) := by ring
    _ = _ := he.symm


private theorem z83 {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    Function.Injective (PowerSeries.subst (z17 g) : ℚ⟦X⟧ → ℚ⟦X⟧) := by
  intro f h he
  have hd := congrArg (PowerSeries.subst (z64 g hg) : ℚ⟦X⟧ → ℚ⟦X⟧) he
  have hP := HasSubst.of_constantCoeff_zero' (z16 g)
  have hI := HasSubst.of_constantCoeff_zero' (z44 hg)
  rw [subst_comp_subst_apply hP hI, subst_comp_subst_apply hP hI,
    z115 hg] at hd
  simpa using hd

private theorem z87 {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) (c : ℕ) :
    z12 (z12 L hL c) (z23 hL c) 1 =
      z12 L hL (c+1) := by
  let H := z12 L hL c
  let B := z12 H (z23 hL c) 1
  let Pc := z17 (C (c : ℚ)*L)
  let PH := z17 (C (1 : ℚ)*H)
  let PN := z17 (C (((c+1 : ℕ) : ℚ))*L)
  have hPc := HasSubst.of_constantCoeff_zero' (z16 (C (c : ℚ)*L))
  have hPH := HasSubst.of_constantCoeff_zero' (z16 (C (1 : ℚ)*H))
  have hH : H.subst Pc = L := z40 hL c
  have hB : B.subst PH = H := by
    exact z40 (z23 hL c) 1
  have he : PH.subst Pc = PN := by
    change (X * z1 (-(C (1 : ℚ)*H))).subst Pc =
      X * z1 (-(C (((c+1 : ℕ) : ℚ))*L))
    have hneg : constantCoeff (-(C (1 : ℚ)*H)) = 0 := by
      simp [H, z23 hL c]
    rw [subst_mul hPc, subst_X hPc, subst_comp_subst_apply
      (HasSubst.of_constantCoeff_zero' hneg) hPc]
    have hh : (-(C (1 : ℚ)*H)).subst Pc = -L := by
      rw [map_one, one_mul, ← coe_substAlgHom hPc, map_neg, coe_substAlgHom, hH]
    rw [hh]
    change (X * z1 (-(C (c : ℚ)*L))) * z1 (-L) = _
    rw [mul_assoc, ← z26 (by simp [hL]) (by simp [hL])]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    congr 2
    ring
  change B = z12 L hL (c+1)
  apply z83 (g := C (((c+1 : ℕ) : ℚ))*L) (by simp [hL])
  change B.subst PN = _
  rw [z40 hL, ← he, ← subst_comp_subst_apply hPH hPc, hB, hH]

/-- The logarithmic series used to form one exponential transform. -/
def z8 (a : ℕ → ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => a n / (n : ℚ)

theorem z20 (a : ℕ → ℚ) : constantCoeff (z8 a) = 0 := by
  simp [z8]

/-- The literal transform from the OEIS definitions. -/
def z48 (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  coeff n ((z1 (z8 a))^n)

private theorem z117 (a : ℕ → ℚ) :
    z8 (z48 a) = z12 (z8 a) (z20 a) 1 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, z20, z23]
  rw [z80 (z20 a) (by decide) hn]
  simp only [z8, coeff_mk, z48, one_mul]
  change coeff n ((z1 (z8 a))^n) / (n : ℚ) =
    coeff n (z1 (C (n : ℚ)*z8 a)) / (n : ℚ)
  rw [z21 (z20 a)]

/-- Iterating the transform on the z9 multinomial coefficients. -/
def z11 : ℕ → ℕ → ℚ
  | 0 => fun n => z4 n
  | k+1 => z48 (z11 k)

private theorem z112 (k : ℕ) :
    z8 (z11 (k+1)) = z12 z25 baseLog_constant (k+1) := by
  induction k with
  | zero =>
    rw [z11, z117]
    rfl
  | succ k ih =>
    rw [z11, z117]
    have he : z8 (z11 (k+1)) = z12 z25 baseLog_constant (k+1) := ih
    convert z87 baseLog_constant (k+1) using 2

/-- The exact closed form for every positive iterate and positive index. -/
theorem z32 {c n : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    z11 c n = z46 c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
  have h := congrArg (coeff n) (z112 k)
  have h' := z80 baseLog_constant (Nat.succ_ne_zero k) hn
  rw [h'] at h
  simp only [z8, coeff_mk, Nat.cast_mul] at h
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hkQ : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold z46
  push_cast at *
  field_simp at h ⊢
  nlinarith


end

end DeBruijnTernary

namespace DeBruijnTernary

open Finset

namespace PrimeUnitFactorials

def z6 (p q : ℕ) : Finset ℕ :=
  (range q).filter fun i => ¬p ∣ i

theorem z5 {p q i : ℕ} :
    i ∈ z6 p q ↔ i < q ∧ ¬p ∣ i := by simp [z6]

def z7 (p q k : ℕ) : ℕ := ∏ i ∈ z6 p q, (i + k*q)

def z2 (p n : ℕ) : ℕ := ∏ i ∈ z6 p n, i

theorem z56 {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    z2 p (q*(k+1)) = z2 p (q*k) * z7 p q k := by
  have hsplit : z6 p (q*(k+1)) =
      z6 p (q*k) ∪ ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    ext i
    simp only [z5, mem_filter, mem_union, mem_Ico]
    have hle : q*k ≤ q*(k+1) := by rw [Nat.mul_succ]; omega
    omega
  have hdisj : Disjoint (z6 p (q*k))
      ((Ico (q*k) (q*(k+1))).filter (fun i => ¬p ∣ i)) := by
    apply disjoint_left.2
    simp only [z5, mem_filter, mem_Ico]
    omega
  unfold z2
  rw [hsplit, prod_union hdisj, z7]
  congr 1
  rw [Nat.mul_succ]
  apply prod_nbij (fun i => i - q*k)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    apply z5.mpr
    refine ⟨by omega, ?_⟩
    intro hd
    have he := Nat.sub_add_cancel hi.1.1
    exact hi.2 (he ▸ Nat.dvd_add hd (hq.mul_right k))
  · intro i hi j hj he
    have hi' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hj' := mem_Ico.mp (mem_filter.mp (Finset.mem_coe.mp hj)).1
    change i - q*k = j - q*k at he
    omega
  · intro i hi
    have hi' := z5.mp (Finset.mem_coe.mp hi)
    refine ⟨i+q*k, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact fun hd => hi'.2 ((Nat.dvd_add_iff_left (m := i) (hq.mul_right k)).2 hd)
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    rw [mul_comm k q, Nat.sub_add_cancel hi.1.1]

theorem z15 {p q : ℕ} (hq : p ∣ q) (k : ℕ) :
    (z2 p (q*k) : ZMod q) = (z7 p q 0 : ZMod q)^k := by
  induction k with
  | zero => simp [z2, z6]
  | succ k ih =>
    rw [z56 hq, Nat.cast_mul, ih, pow_succ]
    have hcast (j : ℕ) : (z7 p q j : ZMod q) =
        ∏ i ∈ z6 p q, (i : ZMod q) := by
      unfold z7
      rw [Nat.cast_prod]
      apply prod_congr rfl
      intro i hi
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast k, hcast 0]

theorem z22 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬p ∣ z2 p n := by
  unfold z2
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (z5.mp hi).2 hid

theorem z133 {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*(n+1)).factorial = (p*n).factorial * z7 p p n * (p*(n+1)) := by
  have hset : z6 p p = Ico 1 p := by
    ext i
    rw [z5, mem_Ico]
    constructor
    · rintro ⟨hi, hd⟩
      exact ⟨Nat.pos_of_ne_zero fun hz => hd (hz ▸ dvd_zero _), hi⟩
    · rintro ⟨hi, hil⟩
      exact ⟨hil, fun hd => (Nat.not_le_of_lt hil) (Nat.le_of_dvd hi hd)⟩
  have hprod : z7 p p n = ∏ j ∈ Ico (p*n+1) (p*(n+1)), j := by
    unfold z7
    rw [hset, Nat.mul_succ]
    apply prod_nbij (fun j => j+p*n)
    · intro i hi
      have h := mem_Ico.mp hi
      exact mem_Ico.mpr (by omega)
    · intro i _ j _ he
      change i+p*n = j+p*n at he
      omega
    · intro j hj
      have h := mem_Ico.mp hj
      refine ⟨j-p*n, mem_Ico.mpr (by omega), ?_⟩
      change j-p*n+p*n = j
      omega
    · intro i _
      rw [mul_comm p n]
  let b := p*(n+1)
  have hb : b = p*n+p := Nat.mul_succ p n
  have hfirst : 1 ≤ p*n+1 := by omega
  have hsecond : p*n+1 ≤ b := by omega
  rw [hprod, ← prod_Ico_id_eq_factorial (p*n)]
  change b.factorial = (∏ j ∈ Ico 1 (p*n+1), j) * (∏ j ∈ Ico (p*n+1) b, j) * b
  rw [prod_Ico_consecutive _ hfirst hsecond,
    ← prod_Ico_succ_top (f := fun j : ℕ => j) (by omega : 1 ≤ b), prod_Ico_id_eq_factorial]

theorem z10 {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (p*n).factorial = p^n * n.factorial * z2 p (p*n) := by
  induction n with
  | zero => simp [z2, z6]
  | succ n ih =>
    rw [z133 hp, ih, pow_succ, z56 (dvd_refl p),
      Nat.factorial_succ]
    ring

end PrimeUnitFactorials

open PrimeUnitFactorials

private theorem z106 {p : ℕ} (hp : 0 < p) (n : ℕ) :
    z9 (p*n) * (z2 p (p*n))^3 =
      z9 n * z2 p (p*(3*n)) := by
  have hpow : p^(3*n) = (p^n)^3 := by rw [← pow_mul, Nat.mul_comm n 3]
  have he := z43 (p*n)
  rw [show 3*(p*n) = p*(3*n) by ring, z10 hp (3*n)] at he
  nth_rw 1 [z10 hp n] at he
  rw [← z43 n, hpow] at he
  have h' : (p^n)^3 * n.factorial^3 * (z9 (p*n) * z2 p (p*n)^3) =
      (p^n)^3 * n.factorial^3 * (z9 n * z2 p (p*(3*n))) := by
    linear_combination he
  have hpos : 0 < (p^n)^3 * n.factorial^3 := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- The difference under prime scaling is divisible by every prime power
that divides the scaled index. -/
theorem z151 {p n s : ℕ} (hp : p.Prime) (hn : p^s ∣ n) :
    ((p : ℤ)^(s+1)) ∣ (z9 (p*n) : ℤ) - (z9 n : ℤ) := by
  let q := p^(s+1)
  let R := ZMod q
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmod : (z2 p (p*(3*n)) : R) = (z2 p (p*n) : R)^3 := by
    obtain ⟨k, rfl⟩ := hn
    have h₁ : p*(p^s*k) = q*k := by dsimp [q]; rw [pow_succ']; ring
    have h₂ : p*(3*(p^s*k)) = q*(3*k) := by dsimp [q]; rw [pow_succ']; ring
    rw [h₁, h₂, z15 hq, z15 hq,
      ← pow_mul, Nat.mul_comm k 3]
  have hu : IsUnit (z2 p (p*n) : R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _)).2 (z22 hp _)
  have hh := congrArg (fun x : ℕ => (x : R)) (z106 hp.pos n)
  change ((z9 (p*n)*z2 p (p*n)^3 : ℕ) : R) =
    ((z9 n*z2 p (p*(3*n)) : ℕ) : R) at hh
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hmod, mul_comm (z9 n : R)] at hh
  have hz : (z9 (p*n) : R) = (z9 n : R) := by
    exact (hu.pow 3).mul_right_cancel (hh.trans (mul_comm _ _))
  have he : (((z9 (p*n) : ℤ) - (z9 n : ℤ) : ℤ) : R) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 he
  simpa only [q, Nat.cast_pow] using hd


private theorem z143 {p : ℕ} (hp : 0 < p) (n : ℕ) :
    C3 (p * n) * (z2 p (p * n) * z2 p (p * (2 * n))) =
      C3 n * z2 p (p * (3 * n)) := by
  have hpow : p ^ (3 * n) = p ^ n * p ^ (2 * n) := by rw [← pow_add]; congr 1; omega
  have he := z67 (p * n)
  rw [show 3 * (p * n) = p * (3 * n) by ring, show 2 * (p * n) = p * (2 * n) by ring,
    z10 hp (3 * n)] at he
  nth_rw 1 [z10 hp n] at he
  nth_rw 1 [z10 hp (2 * n)] at he
  rw [← z67 n, hpow] at he
  have h' : (p ^ n * p ^ (2 * n) * n.factorial * (2 * n).factorial) *
      (C3 (p * n) * (z2 p (p * n) * z2 p (p * (2 * n)))) =
      (p ^ n * p ^ (2 * n) * n.factorial * (2 * n).factorial) *
      (C3 n * z2 p (p * (3 * n))) := by
    linear_combination he
  have hpos : 0 < p ^ n * p ^ (2 * n) * n.factorial * (2 * n).factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

theorem z161 {p n s : ℕ} (hp : p.Prime) (hn : p ^ s ∣ n) :
    ((p : ℤ) ^ (s + 1)) ∣ (C3 (p * n) : ℤ) - (C3 n : ℤ) := by
  let q := p ^ (s + 1)
  let R := ZMod q
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmod : (z2 p (p * (3 * n)) : R) =
      (z2 p (p * n) : R) * (z2 p (p * (2 * n)) : R) := by
    obtain ⟨k, rfl⟩ := hn
    have h₁ : p * (p ^ s * k) = q * k := by dsimp [q]; rw [pow_succ']; ring
    have h₂ : p * (2 * (p ^ s * k)) = q * (2 * k) := by dsimp [q]; rw [pow_succ']; ring
    have h₃ : p * (3 * (p ^ s * k)) = q * (3 * k) := by dsimp [q]; rw [pow_succ']; ring
    rw [h₁, h₂, h₃, z15 hq, z15 hq,
      z15 hq, ← pow_add, show k + 2 * k = 3 * k by ring]
  have hu : IsUnit ((z2 p (p * n) : R) * (z2 p (p * (2 * n)) : R)) :=
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _)).2 (z22 hp _)).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _)).2 (z22 hp _))
  have hh := congrArg (fun x : ℕ => (x : R)) (z143 hp.pos n)
  change ((C3 (p * n) * (z2 p (p * n) * z2 p (p * (2 * n))) : ℕ) : R) =
    ((C3 n * z2 p (p * (3 * n)) : ℕ) : R) at hh
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hmod, mul_comm (C3 n : R)] at hh
  have hz : (C3 (p * n) : R) = (C3 n : R) :=
    hu.mul_right_cancel (hh.trans (mul_comm _ _))
  have he : (((C3 (p * n) : ℤ) - (C3 n : ℤ) : ℤ) : R) = 0 := by
    push_cast
    exact sub_eq_zero.mpr hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 he
  simpa only [q, Nat.cast_pow] using hd

theorem z150 {p n s : ℕ} (hp : p.Prime) (hn : p ^ s ∣ n) :
    ((p : ℤ) ^ (s + 1)) ∣ (z4 (p * n) : ℤ) - (z4 n : ℤ) := by
  have h1 := z161 hp hn
  have h2 := z151 hp hn
  have heq : (z4 (p * n) : ℤ) - (z4 n : ℤ) =
      ((C3 (p * n) : ℤ) - (C3 n : ℤ)) * (z9 (p * n) : ℤ) +
        (C3 n : ℤ) * ((z9 (p * n) : ℤ) - (z9 n : ℤ)) := by
    unfold z4
    push_cast
    ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

end DeBruijnTernary

/-! The formal Dieudonné–Dwork integrality argument at an arbitrary prime. -/

namespace DeBruijnTernary.PrimeLocal

variable {ι : Type*}

open PowerSeries Finset
open scoped PowerSeries Nat
variable {p : ℕ} [Fact p.Prime]

/-- A lower bound on the valuation, allowing zero as well. -/
def z3 (p : ℕ) (k : ℤ) (x : ℚ) : Prop := x = 0 ∨ k ≤ padicValRat p x

theorem z50 (p : ℕ) (k : ℤ) : z3 p k 0 := Or.inl rfl

omit [Fact p.Prime] in
theorem z28 {x : ℚ} {k l : ℤ} (hkl : k ≤ l) (hx : z3 p l x) : z3 p k x :=
  hx.imp_right (hkl.trans ·)

theorem z54 {x y : ℚ} {k : ℤ} (hx : z3 p k x) (hy : z3 p k y) :
    z3 p k (x+y) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h : x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

omit [Fact p.Prime] in
theorem z152 {x : ℚ} {k : ℤ} (hx : z3 p k x) : z3 p k (-x) := by
  rcases hx with rfl | hx
  · simp [z3]
  · exact Or.inr (by rwa [padicValRat.neg])

theorem z160 {x y : ℚ} {k : ℤ} (hx : z3 p k x) (hy : z3 p k y) :
    z3 p k (x-y) := by
  simpa only [sub_eq_add_neg] using z54 hx (z152 hy)

theorem z13 {x y : ℚ} {k l : ℤ} (hx : z3 p k x) (hy : z3 p l y) :
    z3 p (k+l) (x*y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [z3]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [z3]
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))

theorem z103 {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, z3 p k (f i)) :
    z3 p k (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [z3]
  | cons i s hi ih =>
    rw [sum_cons]
    exact z54 (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem z147 (s : Finset ι) (f : ι → ℚ) (k : ι → ℤ)
    (hf : ∀ i ∈ s, z3 p (k i) (f i)) :
    z3 p (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [z3]
  | cons i s hi ih =>
    rw [prod_cons, sum_cons]
    exact z13 (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))

theorem z33 {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, z3 p u (coeff i f))
    (hg : ∀ i ≤ n, z3 p v (coeff i g)) :
    z3 p (u+v) (coeff n (f*g)) := by
  rw [coeff_mul]
  apply z103
  intro ij hij
  have h := mem_antidiagonal.mp hij
  exact z13 (hf ij.1 (by omega)) (hg ij.2 (by omega))

theorem z72 {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf : ∀ i ≤ n, z3 p u (coeff i f)) (k : ℕ) :
    z3 p ((k : ℤ)*u) (coeff n (f^k)) := by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
      split <;> simp [z3]
  | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact z33 (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf

/-- Exponentiating a series whose coefficients are divisible by three to order
`u ≥ 1` preserves that order after subtracting one. -/
theorem z37 {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, z3 p u (coeff i f))
    (n : ℕ) : z3 p u (coeff n (z1 f - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, z18 hf0, z3]
  rw [map_sub, coeff_one, if_neg hn, sub_zero, z47 hf0]
  apply z103
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one, hn, z3]
  have hfact : z3 p (-(padicValNat p (k !) : ℤ)) (1 / (k ! : ℚ)) := by
    right
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  have hbound := z13 hfact (z72 (n := n) (fun i _ => hf i) k)
  apply z28 _ hbound
  have hval := padicValNat_factorial_lt_of_ne_zero (p := p) hk0
  have hl : (padicValNat p (k !) : ℤ) ≤ (k : ℤ)-1 := by omega
  have hmul : (k : ℤ) - 1 ≤ ((k : ℤ) - 1)*u := by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k : ℤ)-1 by omega))
  linarith

def z29 (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | z3 p 0 q}
  zero_mem' := z50 p 0
  one_mem' := by simp [z3]
  add_mem' := z54
  neg_mem' := z152
  mul_mem' := by
    intro x y hx hy
    change z3 p 0 (x*y)
    simpa only [add_zero] using z13 hx hy

theorem z132 {x : ℚ} (hx : z3 p 0 x) : ¬p ∣ x.den := by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p := p.Prime)).not_dvd_one
  intro hd
  have hnum : ¬p ∣ x.num.natAbs := by
    intro hnum
    have hg := Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p := p.Prime)).not_dvd_one hg
  have hv := one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x, padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega

private def z31 (x : z29 p) : ZMod p := (x.val.num : ZMod p) / (x.val.den : ZMod p)

private theorem z24 (x : z29 p) : (x.val.den : ZMod p) ≠ 0 :=
  fun h => z132 x.property ((ZMod.natCast_eq_zero_iff _ _).1 h)

private theorem z127 (x y : z29 p) :
    z31 (x*y) = z31 x * z31 y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.mul_num_den' x.val y.val)
  push_cast at he
  have h₁ := z24 x
  have h₂ := z24 y
  have h₃ := z24 (x*y)
  change (((x.val*y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold z31
  change (((x.val*y.val).num : ℤ) : ZMod p) / ((x.val*y.val).den : ZMod p) = _
  field_simp
  linear_combination he

private theorem z126 (x y : z29 p) :
    z31 (x+y) = z31 x + z31 y := by
  have he := congrArg (fun i : ℤ => (i : ZMod p)) (Rat.add_num_den' x.val y.val)
  push_cast at he
  have h₁ := z24 x
  have h₂ := z24 y
  have h₃ := z24 (x+y)
  change (((x.val+y.val).den : ℕ) : ZMod p) ≠ 0 at h₃
  unfold z31
  change (((x.val+y.val).num : ℤ) : ZMod p) / ((x.val+y.val).den : ZMod p) = _
  field_simp
  linear_combination he

def z65 (p : ℕ) [Fact p.Prime] : z29 p →+* ZMod p where
  toFun := z31
  map_zero' := by
    change (((0 : ℚ).num : ℤ) : ZMod p) / ((0 : ℚ).den : ZMod p) = 0
    simp
  map_one' := by
    change (((1 : ℚ).num : ℤ) : ZMod p) / ((1 : ℚ).den : ZMod p) = 1
    simp
  map_add' := z126
  map_mul' := z127

theorem reduction_of_nat_fraction {a b : ℕ} (hb : ¬p ∣ b) (x : z29 p)
    (hx : x.val = (a : ℚ)/(b : ℚ)) :
    z65 p x = (a : ZMod p)/(b : ZMod p) := by
  have hbQ : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hb (e ▸ dvd_zero p))
  have hbZ : (b : ZMod p) ≠ 0 :=
    fun h => hb ((ZMod.natCast_eq_zero_iff b p).1 h)
  apply (eq_div_iff hbZ).2
  have hmul : x * (b : z29 p) = (a : z29 p) := by
    apply Subtype.ext
    change x.val*(b : ℚ) = (a : ℚ)
    rw [hx, div_mul_cancel₀ _ hbQ]
  simpa only [map_mul, map_natCast] using congrArg (z65 p) hmul

theorem z71 (x : z29 p) (hx : z65 p x = 0) :
    z3 p 1 x.val := by
  rcases eq_or_ne x.val 0 with h0 | h0
  · exact Or.inl h0
  right
  change (x.val.num : ZMod p) / (x.val.den : ZMod p) = 0 at hx
  have hn : (x.val.num : ZMod p) = 0 := (div_eq_zero_iff.mp hx).resolve_right (z24 x)
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  have hna : p ∣ x.val.num.natAbs := by
    have hcast : (p : ℤ) ∣ (x.val.num.natAbs : ℤ) := Int.dvd_natAbs.mpr hd
    exact_mod_cast hcast
  have hnum : x.val.num.natAbs ≠ 0 := by
    intro hz
    exact h0 (Rat.zero_of_num_zero (Int.natAbs_eq_zero.mp hz))
  have hval := one_le_padicValNat_of_dvd hnum hna
  rw [padicValRat_def p x.val, padicValInt, padicValNat.eq_zero_of_not_dvd (z132 x.property)]
  omega

private theorem z163 (x : ZMod p) : x^p = x := ZMod.pow_card x

private theorem z128 {f : ℚ⟦X⟧} (hf : ∀ i, z3 p 0 (coeff i f)) (n : ℕ) :
    z3 p 1 (coeff n (f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  let g : (z29 p)⟦X⟧ := PowerSeries.mk (fun i => ⟨coeff i f, hf i⟩)
  have hg : g.map (z29 p).subtype = f := by
    ext i
    simp [g]
  have h : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (z65 p) = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand]
    have hF : ((g.map (z65 p)).expand p (Fact.out (p := p.Prime)).ne_zero).map (frobenius (ZMod p) p) =
        (g.map (z65 p))^p := by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p := p.Prime)).ne_zero
    have hF' : frobenius (ZMod p) p = RingHom.id (ZMod p) := by
      ext x
      exact z163 x
    rw [hF', PowerSeries.map_id] at hF
    change ((g.map (z65 p)).expand p (Fact.out (p := p.Prime)).ne_zero) = _ at hF
    rw [hF, sub_self]
  have hn := congrArg (coeff n) h
  rw [coeff_map, map_zero] at hn
  have ho := z71 _ hn
  have hMap : (g^p - g.expand p (Fact.out (p := p.Prime)).ne_zero).map (z29 p).subtype =
      f^p - f.expand p (Fact.out (p := p.Prime)).ne_zero := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hg]
  rw [← hMap, coeff_map]
  exact ho


/-- A coefficient at the first possible degree of the left factor sees
only the constant coefficient of the right factor. -/
private theorem z134 {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : ∀ i < n, coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, ← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h := mem_antidiagonal.mp hp
    have hlt : p.1 < n := by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp


private theorem z105 {f g : ℚ⟦X⟧} {n : ℕ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ j < n, coeff j f = coeff j g) (k : ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k : ℚ) := by
  rw [← (Commute.all f g).mul_geom_sum₂ k, z134 (by
    intro j hj
    simp [hfg j hj]), map_sub]
  simp [hf, hg]

/-- The integrality direction of the formal Dieudonné–Dwork criterion
at three, expressed in terms of the multiplicative identity. -/
theorem z86 {F G : ℚ⟦X⟧}
    (hF : constantCoeff F = 1)
    (hG : ∀ j, z3 p 1 (coeff j (G-1)))
    (he : F^p = F.expand p (Fact.out (p := p.Prime)).ne_zero * G)
    (n : ℕ) : z3 p 0 (coeff n F) := by
  have hp1 := (Fact.out (p := p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff, hF, z3]
    let f : ℚ⟦X⟧ := PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf : ∀ j, z3 p 0 (coeff j f) := by
      intro j
      by_cases hj : j < n
      · simpa [f, hj] using ih j hj
      · simp [f, hj, z3]
    have hf0 : constantCoeff f = 1 := by
      simp [f, Nat.pos_of_ne_zero hn, coeff_zero_eq_constantCoeff, hF]
    have hf3 := z128 hf n
    have h3eq : z3 p 1 (coeff n (F^p - F.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
      rw [he, ← mul_sub_one]
      simpa only [zero_add] using z33 (f := F.expand p (Fact.out (p := p.Prime)).ne_zero) (g := G-1) (n := n)
        (fun i hi => (show z3 p 0 (coeff i (F.expand p (Fact.out (p := p.Prime)).ne_zero)) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0 : i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact z50 p _)) (fun j _ => hG j)
    have hE : coeff n (F.expand p (Fact.out (p := p.Prime)).ne_zero) = coeff n (f.expand p (Fact.out (p := p.Prime)).ne_zero) := by
      rw [coeff_expand, coeff_expand]
      split <;> simp [f, Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff := z160 h3eq hf3
    simp only [map_sub, hE, sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub, z105 (k := p) hF hf0 (by
      intro i hi
      simp [f, hi])] at hdiff
    simp only [f, coeff_mk, lt_irrefl, if_false, sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · simpa [hc] using z50 p 0
    right
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
    have hval := hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ, padicValRat.self hp1] at hval
    omega

end DeBruijnTernary.PrimeLocal

namespace DeBruijnTernary

open PowerSeries
open scoped PowerSeries Nat

private theorem z99 {x : ℚ} (h : ∀ p : ℕ, p.Prime → PrimeLocal.z3 p 0 x) :
    ∃ z : ℤ, x = (z : ℚ) := by
  refine ⟨x.num, (Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  exact PrimeLocal.z132 (h p hp) hpdiv

private theorem z108 {p k : ℕ} [Fact p.Prime] {z : ℤ}
    (hd : (p : ℤ)^k ∣ z) : PrimeLocal.z3 p k (z : ℚ) := by
  obtain ⟨w, rfl⟩ := hd
  rcases eq_or_ne w 0 with rfl | hw
  · simp [PrimeLocal.z3]
  right
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hv : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  push_cast
  rw [padicValRat.mul (pow_ne_zero _ hp) hv, padicValRat.pow,
    padicValRat.self (Fact.out (p := p.Prime)).one_lt, mul_one, padicValRat.of_int]
  omega


private theorem z107 (p : ℕ) [Fact p.Prime] (j : ℕ) :
    PrimeLocal.z3 p 1 (coeff j
      (C (p : ℚ)*z25 - z25.expand p (Fact.out (p := p.Prime)).ne_zero)) := by
  have hp := Fact.out (p := p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff, baseLog_constant, PrimeLocal.z3]
  rw [map_sub, coeff_C_mul, coeff_expand]
  by_cases hd : p ∣ j
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul hj
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left _ hp.pos]
    simp only [z25, coeff_mk, Nat.cast_mul]
    have hrewrite : (p : ℚ) * ((z4 (p*m) : ℚ) / ((p : ℚ)*(m : ℚ))) -
        (z4 m : ℚ) / (m : ℚ) =
        ((z4 (p*m) : ℚ) - (z4 m : ℚ)) * (m : ℚ)⁻¹ := by field_simp
    rw [hrewrite]
    have vd := z108 (z150 hp (pow_padicValNat_dvd (p := p) (n := m)))
    push_cast at vd
    have vm : PrimeLocal.z3 p (-(padicValNat p m : ℤ)) (m : ℚ)⁻¹ := by
      right
      rw [padicValRat.inv, padicValRat.of_nat]
    apply PrimeLocal.z28 _ (PrimeLocal.z13 vd vm)
    norm_num
  · rw [if_neg hd, sub_zero]
    simp only [z25, coeff_mk]
    have hvj : padicValNat p j = 0 := padicValNat.eq_zero_of_not_dvd hd
    have hv : PrimeLocal.z3 p 0 (j : ℚ)⁻¹ := by
      right; rw [padicValRat.inv, padicValRat.of_nat, hvj]; simp
    have hpower : PrimeLocal.z3 p 1 (p : ℚ) :=
      Or.inr (le_of_eq (padicValRat.self hp.one_lt).symm)
    have hbaseNat : PrimeLocal.z3 p 0 (z4 j : ℚ) := by
      right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
    rw [div_eq_mul_inv]
    simpa only [zero_add, add_zero] using PrimeLocal.z13 hpower
      (PrimeLocal.z13 hbaseNat hv)

theorem z57 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PrimeLocal.z3 p 0 (coeff n (z1 z25)) := by
  let F := z1 z25
  let d := C (p : ℚ) * z25 - z25.expand p (Fact.out (p := p.Prime)).ne_zero
  have hd : constantCoeff d = 0 := by simp [d, baseLog_constant]
  refine PrimeLocal.z86 (F := F) (G := z1 d)
    (z18 baseLog_constant)
    (fun j => PrimeLocal.z37 (by decide) hd (z107 p) j) ?_ n
  change z1 z25 ^ p =
    F.expand p (Fact.out (p := p.Prime)).ne_zero * z1 d
  rw [← z21 baseLog_constant p,
    z49 baseLog_constant,
    ← z26 (by simp [baseLog_constant]) hd]
  congr 1
  simp [d]

private theorem z84 :
    X * derivative ℚ z25 =
      (PowerSeries.mk fun n => if n = 0 then 0 else (z4 n : ℚ)) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
  simp only [z25, coeff_mk, Nat.succ_ne_zero, if_false]
  field_simp
  norm_cast

/-- Every positive iterate takes integer values at positive indices. -/
theorem z55 {c n : ℕ} (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ z : ℤ, z11 c n = (z : ℚ) := by
  let E := z1 z25
  let B : ℚ⟦X⟧ := PowerSeries.mk fun j => if j = 0 then 0 else (z4 j : ℚ)
  let W := E^(c*n)
  have he : z11 c n = coeff n (B*W) := by
    rw [z32 hc hn, z46, z21 baseLog_constant]
    change coeff n W / (c : ℚ) = coeff n (B*W)
    have hWderiv : derivative ℚ W =
        C ((c*n : ℕ) : ℚ) * (derivative ℚ z25 * W) := by
      dsimp [W, E]
      rw [← z21 baseLog_constant]
      rw [z19 (by simp [baseLog_constant]), Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, mul_assoc]
    have hweighted : X * derivative ℚ W = C ((c*n : ℕ) : ℚ) * (B*W) := by
      rw [hWderiv]
      calc
        _ = C ((c*n : ℕ) : ℚ) * ((X*derivative ℚ z25)*W) := by ring
        _ = _ := by rw [z84]
    have h := congrArg (coeff n) hweighted
    have heuler (f : ℚ⟦X⟧) :
        coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative, Nat.cast_succ, mul_comm]
    rw [heuler, coeff_C_mul, Nat.cast_mul, mul_comm (c : ℚ), mul_assoc] at h
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    exact (div_eq_iff hcQ).2 ((mul_left_cancel₀ hnQ h).trans (mul_comm _ _))
  rw [he]
  apply z99
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hB (j : ℕ) : PrimeLocal.z3 p 0 (coeff j B) := by
    simp only [B, coeff_mk]
    split
    · exact PrimeLocal.z50 p _
    · right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
  have hW (j : ℕ) : PrimeLocal.z3 p 0 (coeff j W) := by
    simpa only [mul_zero] using PrimeLocal.z72 (f := E) (n := j)
      (fun i _ => z57 p i) (c*n)
  simpa only [zero_add] using PrimeLocal.z33 (n := n) (fun i _ => hB i) (fun j _ => hW j)


end DeBruijnTernary

namespace DeBruijnTernary

variable {ι : Type*}

open Finset PrimeUnitFactorials

def z14 (p t : ℕ) : ℕ := 3*t+2 + if p = 3 then 0 else 1

private theorem z125 (p : ℕ) [NeZero p] (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    let R := ZMod (p ^ t)
    (3 : R) * ∑ u : Rˣ, (((u⁻¹ : Rˣ) : R) ^ 2) = 0 := by
  dsimp
  let R := ZMod (p ^ t)
  have htwo : IsUnit (2 : R) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)
  let v : Rˣ := htwo.unit
  have hv : (v : R) = 2 := htwo.unit_spec
  let f : Rˣ → R := fun u => ((u : R) ^ 2)
  have hchange : (∑ u : Rˣ, f (v * u)) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.mulLeft v) (by simp) (fun _ _ => rfl)
  simp only [f, Units.val_mul, hv, mul_pow, ← mul_sum] at hchange
  have h : (3 : R) * ∑ u : Rˣ, f u = 0 := by
    linear_combination hchange
  have hinv : (∑ u : Rˣ, f u⁻¹) = ∑ u : Rˣ, f u := by
    exact sum_equiv (Equiv.inv (Rˣ)) (by simp) (fun _ _ => rfl)
  rw [← hinv] at h
  exact h

private theorem z59 (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t : ℕ) (ht : 0 < t) :
    (3 : ZMod (p ^ t)) * ∑ i ∈ z6 p (p ^ t), ((i : ZMod (p ^ t))⁻¹) ^ 2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let q := p ^ t
  let R := ZMod q
  let unitAt (u : Rˣ) : ℕ := ((u : R)).val
  have hsum : (∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2) =
      ∑ i ∈ z6 p q, ((i : R)⁻¹)^2 := by
    apply sum_nbij unitAt
    · intro u _
      apply z5.mpr
      refine ⟨ZMod.val_lt _, ?_⟩
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).1 (by
        rw [ZMod.natCast_zmod_val]
        exact u.isUnit)
    · intro u _ v _ huv
      apply Units.ext
      change unitAt u = unitAt v at huv
      have hcast := congrArg (fun k : ℕ => (k : R)) huv
      change ((↑((u : R)).val : R)) = ((↑((v : R)).val : R)) at hcast
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    · intro i hi
      obtain ⟨hin, hi3⟩ := z5.mp hi
      have hunit : IsUnit (i : R) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 hi3
      refine ⟨hunit.unit, mem_univ _, ?_⟩
      simp only [unitAt, hunit.unit_spec, ZMod.val_natCast_of_lt hin]
    · intro u _
      change ((u⁻¹ : Rˣ) : R)^2 = ((↑((u : R)).val : R)⁻¹)^2
      rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]
  change (3 : R) * ∑ i ∈ z6 p q, ((i : R)⁻¹)^2 = 0
  rw [← hsum]
  exact z125 p hp hodd t ht

private theorem z74 {R : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) (x : R) (hx : x^2 = 0) :
    ∏ i ∈ s, (1 + x * a i) = 1 + x * ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [prod_cons, sum_cons, ih]
    linear_combination (a i * ∑ j ∈ s, a j) * hx


private theorem z38 {p q i : ℕ} (hq : p ∣ q) (hi : i ∈ z6 p q) :
    q - i ∈ z6 p q := by
  rw [z5] at hi ⊢
  have hi0 : i ≠ 0 := fun h => hi.2 (h ▸ dvd_zero _)
  refine ⟨by omega, ?_⟩
  intro hd
  have h := Nat.dvd_sub hq hd
  have he : q - (q - i) = i := by omega
  exact hi.2 (he ▸ h)

private theorem z69 {R : Type*} [CommMonoid R]
    {p q : ℕ} (hq : p ∣ q) (f : ℕ → R) :
    ∏ i ∈ z6 p q, f (q - i) = ∏ i ∈ z6 p q, f i := by
  apply prod_nbij (q - ·)
  · exact fun _ => z38 hq
  · intro i hi j hj he
    have hi' := (z5.mp hi).1
    have hj' := (z5.mp hj).1
    change q - i = q - j at he
    omega
  · intro i hi
    exact ⟨q - i, z38 hq hi, by
      have := (z5.mp hi).1
      change q - (q - i) = i
      omega⟩
  · intro _ _
    rfl

private theorem z121 {p q : ℕ} (hp : p.Prime) (hq : p ∣ q) (k : ℕ) :
    ¬p ∣ z7 p q k := by
  unfold z7
  intro hd
  obtain ⟨i, hi, hid⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  exact (z5.mp hi).2
    ((Nat.dvd_add_iff_left (m := i) (hq.mul_left k)).2 hid)

private theorem z141 {n m : ℕ} (hm : m ∣ n) {x : ZMod n} (hx : IsUnit x) :
    ZMod.castHom hm (ZMod m) x⁻¹ = (ZMod.castHom hm (ZMod m) x)⁻¹ := by
  obtain ⟨u, rfl⟩ := hx
  let f := ZMod.castHom hm (ZMod m)
  change f ((u : ZMod n)⁻¹) = (f ↑u)⁻¹
  rw [ZMod.inv_coe_unit]
  change ((Units.map f.toMonoidHom u)⁻¹ : (ZMod m)ˣ).val =
    ((Units.map f.toMonoidHom u).val)⁻¹
  rw [ZMod.inv_coe_unit]

private theorem z94 (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ z14 p t)
    (z7 p q k : R)^2 = (z7 p q 0 : R)^2 := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ z14 p t
  let R := ZMod m
  let Q := ZMod q
  have qprime : p ∣ q := by simp [q, pow_succ]
  have hqm : q ∣ m := pow_dvd_pow p (by dsimp [z14]; split <;> omega)
  let reduce : R →+* Q := ZMod.castHom hqm Q
  let a : ℕ → R := fun i => (i : R) * ((q - i : ℕ) : R)
  let S : R := ∑ i ∈ z6 p q, (a i)⁻¹
  have ha : ∀ i ∈ z6 p q, IsUnit (a i) := by
    intro i hi
    have hn := (z5.mp hi).2
    have hn' := (z5.mp (z38 qprime hi)).2
    exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [z14]; split <;> omega)).2 hn).mul
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [z14]; split <;> omega)).2 hn')
  have hreduce : reduce S = -∑ i ∈ z6 p q, ((i : Q)⁻¹)^2 := by
    rw [show S = ∑ i ∈ z6 p q, (a i)⁻¹ from rfl, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hiq := (z5.mp hi).1
    have hcomp : ((q - i : ℕ) : Q) = -(i : Q) := by
      rw [Nat.cast_sub hiq.le, ZMod.natCast_self, zero_sub]
    have himul : (i : Q) * (i : Q)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow
        hp (Nat.succ_pos _)).2 (z5.mp hi).2)
    change ZMod.castHom hqm Q (a i)⁻¹ = _
    rw [z141 hqm (ha i hi)]
    unfold a
    rw [map_mul, map_natCast, map_natCast, hcomp]
    apply (ZMod.inv_eq_of_mul_eq_one q _ _)
    calc
      _ = ((i : Q) * (i : Q)⁻¹)^2 := by ring
      _ = 1 := by rw [himul, one_pow]
  have hredThree : (3 : Q) * reduce S = 0 := by
    rw [hreduce, mul_neg, z59 p hp hodd t.succ (Nat.succ_pos _), neg_zero]
  have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : ((S.val : ℕ) : R) = S := ZMod.natCast_zmod_val S
  have hdiv : q ∣ 3 * S.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hr : reduce S = (S.val : Q) := by
      calc
        reduce S = reduce (S.val : R) := congrArg reduce hv.symm
        _ = _ := map_natCast reduce _
    rwa [← hr]
  let u := if p = 3 then t else t+1
  have hvsub : p^u ∣ S.val := by
    by_cases hp3 : p = 3
    · have hs : p * p ^ t ∣ p * S.val := by
        simpa only [q, pow_succ', hp3] using hdiv
      simpa [u, hp3] using Nat.dvd_of_mul_dvd_mul_left hp.pos hs
    · have hp3cop : (p^ (t+1)).Coprime 3 := by
        apply Nat.Coprime.pow_left
        apply hp.coprime_iff_not_dvd.2
        intro hd
        have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
        omega
      simpa [u, hp3, q] using hp3cop.dvd_of_dvd_mul_left hdiv
  have hsqS : (q : R)^2 * S = 0 := by
    rw [← hv, ← Nat.cast_pow, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).2
    have hm : m = q^2 * p^u := by
      dsimp [m, q, u, z14]
      rw [← pow_mul, ← pow_add]
      congr 1
      split <;> omega
    obtain ⟨v, he⟩ := hvsub
    refine ⟨v, ?_⟩
    calc
      q ^ 2 * S.val = q ^ 2 * (p ^ u * v) := congrArg (fun z => q^2 * z) he
      _ = (q ^ 2 * p ^ u) * v := by ring
      _ = m * v := congrArg (fun z => z * v) hm.symm
  let x : R := (q : R)^2 * (k : R) * ((k : R) + 1)
  have hx2 : x^2 = 0 := by
    have hpow : (q : R)^4 = 0 := by
      rw [← Nat.cast_pow]
      apply (ZMod.natCast_eq_zero_iff _ _).2
      change p ^ z14 p t ∣ (p ^ (t+1))^4
      rw [← pow_mul]
      exact pow_dvd_pow p (by dsimp [z14]; split <;> omega)
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1))^2 * hpow
  have hxS : x * S = 0 := by
    dsimp [x]
    linear_combination ((k : R) * ((k : R) + 1)) * hsqS
  have hblock (j : ℕ) : (z7 p q j : R)^2 =
      ∏ i ∈ z6 p q, ((i : R) + (j : R) * (q : R)) *
        (((q-i : ℕ) : R) + (j : R) * (q : R)) := by
    have hcast : (z7 p q j : R) =
        ∏ i ∈ z6 p q, ((i : R) + (j : R) * (q : R)) := by
      unfold z7
      rw [Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_mul]
    rw [hcast, pow_two, prod_mul_distrib]
    rw [z69 qprime (fun i => (i : R) + (j : R) * (q : R))]
  change (z7 p q k : R)^2 = (z7 p q 0 : R)^2
  rw [hblock, hblock]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  calc
    _ = ∏ i ∈ z6 p q, a i * (1 + x * (a i)⁻¹) := by
      apply prod_congr rfl
      intro i hi
      have hadd : ((q-i : ℕ) : R) + (i : R) = (q : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (z5.mp hi).1.le]
      have hu := ZMod.mul_inv_of_unit (a i) (ha i hi)
      dsimp [a, x] at *
      linear_combination ((k : R) * (q : R)) * hadd -
        ((q : R)^2 * (k : R) * ((k : R) + 1)) * hu
    _ = _ := by rw [prod_mul_distrib, z74 _ _ _ hx2, hxS, add_zero, mul_one]

theorem z110 (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p ^ (t + 1)
    let R := ZMod (p ^ z14 p t)
    (z7 p q k : R) = (z7 p q 0 : R) := by
  dsimp
  let q := p ^ (t + 1)
  let m := p ^ z14 p t
  let R := ZMod m
  have hq : p ∣ q := by simp [q, pow_succ]
  have hmodp : (z7 p q k : ZMod p) = (z7 p q 0 : ZMod p) := by
    unfold z7
    rw [Nat.cast_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    push_cast
    have hz : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [hz]
    simp
  have hsum : IsUnit ((z7 p q k : R) + (z7 p q 0 : R)) := by
    rw [← Nat.cast_add]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by dsimp [z14]; split <;> omega)).2
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at hz
    rw [hmodp, ← two_mul] at hz
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).1 h
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hz' := (mul_eq_zero.mp hz).resolve_left htwo
    exact z121 hp hq 0 ((ZMod.natCast_eq_zero_iff _ _).1 hz')
  have he := z94 p hp hodd t k
  change (z7 p q k : R) = (z7 p q 0 : R)
  have hz : ((z7 p q k : R) - (z7 p q 0 : R)) *
      ((z7 p q k : R) + (z7 p q 0 : R)) = 0 := by
    change (z7 p q k : R)^2 = (z7 p q 0 : R)^2 at he
    linear_combination he
  exact sub_eq_zero.mp (hsum.mul_right_cancel (hz.trans (zero_mul _).symm))


private theorem z39 (p : ℕ) (hp : p.Prime) (hodd : 3 ≤ p) (t k : ℕ) :
    let q := p^(t+1)
    let R := ZMod (p^z14 p t)
    (z2 p (q*k) : R) = (z7 p q 0 : R)^k := by
  dsimp
  let q := p^(t+1)
  let R := ZMod (p^z14 p t)
  have hq : p ∣ q := dvd_pow_self _ (Nat.succ_ne_zero t)
  change (z2 p (q*k) : R) = (z7 p q 0 : R)^k
  induction k with
  | zero => simp [z2, z6]
  | succ k ih =>
    have hs : (z7 p q k : R) = (z7 p q 0 : R) :=
      z110 p hp hodd t k
    rw [z56 hq, Nat.cast_mul, ih, hs, pow_succ]

private theorem z111 {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (p*(a+b)).choose (p*a) * (z2 p (p*a)*z2 p (p*b)) =
      (a+b).choose a * z2 p (p*(a+b)) := by
  have he := Nat.add_choose_mul_factorial_mul_factorial (p*b) (p*a)
  rw [show p*b+p*a = p*(a+b) by ring, z10 hp a,
    z10 hp b, z10 hp (a+b), pow_add] at he
  have hs := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [Nat.add_comm b a] at hs
  rw [← hs] at he
  have h' : (p^a*p^b*a.factorial*b.factorial) *
      ((p*(a+b)).choose (p*a) * (z2 p (p*a)*z2 p (p*b))) =
      (p^a*p^b*a.factorial*b.factorial) * ((a+b).choose a * z2 p (p*(a+b))) := by
    linear_combination he
  have hpos : 0 < p^a*p^b*a.factorial*b.factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos h'

private theorem z77 {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    let R := ZMod (p^z14 p t)
    (z2 p (p*(a+b)) : R) =
      (z2 p (p*a) : R) * (z2 p (p*b) : R) := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  dsimp
  have he (k : ℕ) : p*(p^t*k) = p^(t+1)*k := by rw [pow_succ']; ring
  rw [← mul_add, he, he, he, z39 p hp hp3,
    z39 p hp hp3, z39 p hp hp3, pow_add]

/-- A two-z17 binomial ratio after dividing both arguments by an odd prime. -/
theorem z36 {p t a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : p^t ∣ a) (hb : p^t ∣ b) :
    PrimeLocal.z3 p (z14 p t)
      (((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ)-1) := by
  have : Fact p.Prime := ⟨hp⟩
  let A := z2 p (p*(a+b))
  let B := z2 p (p*a)*z2 p (p*b)
  let M := p^z14 p t
  have hBnot : ¬p ∣ B := by
    intro hd
    exact (hp.dvd_mul.mp hd).elim (z22 hp _) (z22 hp _)
  have hB : B ≠ 0 := fun h => hBnot (h ▸ dvd_zero _)
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have hs : ((a+b).choose a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have he : ((p*(a+b)).choose (p*a) : ℚ) / ((a+b).choose a : ℚ) = (A : ℚ)/(B : ℚ) := by
    apply (div_eq_div_iff hs hBq).2
    exact_mod_cast (z111 hp.pos a b).trans (mul_comm _ _)
  have hz : (A : ZMod M) = (B : ZMod M) := by
    rw [Nat.cast_mul]
    exact z77 hp hp3 ha hb
  have hdiv : (M : ℤ) ∣ (A : ℤ)-(B : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1
    push_cast
    exact sub_eq_zero.mpr hz
  obtain ⟨z, hz⟩ := hdiv
  have hf : (A : ℚ)/(B : ℚ)-1 = (M : ℚ)*(z : ℚ)/(B : ℚ) := by
    have hzq : (A : ℚ)-(B : ℚ) = (M : ℚ)*(z : ℚ) := by exact_mod_cast hz
    rw [← hzq, sub_div, div_self hBq]
  rw [he, hf]
  by_cases hzero : z = 0
  · simp [hzero, PrimeLocal.z3]
  · right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hM : (M : ℚ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ hp.ne_zero : M ≠ 0)
    have hBval : padicValRat p (B : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hBnot, Nat.cast_zero]
    rw [padicValRat.div (mul_ne_zero hM hzq) hBq, padicValRat.mul hM hzq, hBval]
    have hMval : padicValRat p (M : ℚ) = (z14 p t : ℤ) := by
      dsimp [M]
      rw [Nat.cast_pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
    rw [hMval, padicValRat.of_int]
    omega

/-- The inverse squares of all units modulo a prime power sum to zero
after z65 to the prime field, for primes at least five. -/
theorem sum_reduced_inv_sq (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) {t : ℕ} (ht : 0 < t) :
    ∑ i ∈ z6 p (p^t), ((i : ZMod p)⁻¹)^2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let red : ZMod (p^t) →+* ZMod p := ZMod.castHom (dvd_pow_self p ht.ne') _
  have h := congrArg red (z59 p hp (by omega) t ht)
  rw [map_zero, map_mul, map_ofNat, map_sum] at h
  have hmap : ∀ i ∈ z6 p (p^t),
      red (((i : ZMod (p^t))⁻¹)^2) = ((i : ZMod p)⁻¹)^2 := by
    intro i hi
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp ht).2 (z5.mp hi).2
    rw [map_pow]
    change (ZMod.castHom _ (ZMod p) ((i : ZMod (p^t))⁻¹))^2 = _
    rw [z141 _ hu, map_natCast]
  rw [sum_congr rfl hmap] at h
  have hn : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact (mul_eq_zero.mp h).resolve_left hn


end DeBruijnTernary

namespace AperyOdd
open Finset PowerSeries
open scoped PowerSeries
open DeBruijnTernary (z1 z26)
open DeBruijnTernary.PrimeLocal
variable {ι : Type*} {p : ℕ} [Fact p.Prime]

def z156 (p n r j : ℕ) : ℚ := (n : ℚ) * (p : ℚ)^r / (j : ℚ)

theorem z137 {s : Finset ι} {A B : ι → ℚ} {w : ι → ℤ} {t : ℤ}
    (ha : ∀ i ∈ s, z3 p (w i) (A i))
    (hb : ∀ i ∈ s, z3 p (w i) (B i))
    (hd : ∀ i ∈ s, z3 p (w i+t) (A i-B i)) :
    z3 p ((∑ i ∈ s, w i)+t) ((∏ i ∈ s, A i)-(∏ i ∈ s, B i)) := by
  induction s using cons_induction with
  | empty => simp [z3]
  | cons i s hi ih =>
    let a := ∏ j ∈ s, A j
    let b := ∏ j ∈ s, B j
    rw [prod_cons, prod_cons, sum_cons]
    change z3 p _ (A i*a-B i*b)
    have he : A i*a-B i*b = (A i-B i)*a+B i*(a-b) := by ring
    rw [he]
    have h1 := z13 (hd i (mem_cons_self _ _))
      (z147 s A w (fun j hj => ha j (mem_cons_of_mem hj)))
    have h2 := z13 (hb i (mem_cons_self _ _))
      (ih (fun j hj => ha j (mem_cons_of_mem hj)) (fun j hj => hb j (mem_cons_of_mem hj))
        (fun j hj => hd j (mem_cons_of_mem hj)))
    exact z54
      (by simpa only [add_right_comm] using h1)
      (by simpa only [add_assoc] using h2)

/-- Tuple estimate before dividing by the exponential factorial. -/
theorem z34 {f : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hf : ∀ i, z3 p u (coeff i f))
    (n : ℕ) : z3 p 0 (coeff n (z1 f)) := by
  have hd := z28 (by omega : 0 ≤ u) (z37 hu hf0 hf n)
  have h1 : z3 p 0 (coeff n (1 : ℚ⟦X⟧)) := by
    by_cases he : n = 0 <;> simp [coeff_one,he,z3]
  rw [map_sub] at hd
  have h := z54 hd h1
  rwa [sub_add_cancel] at h

theorem z75 {f g : ℚ⟦X⟧} {u : ℤ}
    (hu : 1 ≤ u) (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0)
    (hg : ∀ i, z3 p 0 (coeff i (z1 g)))
    (h : ∀ i, z3 p u (coeff i (f-g)))
    (n : ℕ) : z3 p u (coeff n (z1 f - z1 g)) := by
  have hd0 : constantCoeff (f-g) = 0 := by simp [hf0,hg0]
  have hd : z1 f = z1 (f-g)*z1 g := by
    rw [← z26 hd0 hg0, sub_add_cancel]
  rw [hd, ← sub_one_mul]
  simpa only [add_zero] using z33
    (fun i _ => z37 hu hd0 h i)
    (fun i _ => hg i) (n := n)

end AperyOdd

/-! Relative z9 multinomial congruences and the carry bound away from three. -/

namespace DeBruijnTernary.OddPrime

variable {ι : Type*}

open Finset
open DeBruijnTernary.PrimeLocal
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

private theorem z85 {x y : ℚ} {k : ℤ} (hk : 0 ≤ k)
    (hx : PrimeLocal.z3 p k (x-1)) (hy : PrimeLocal.z3 p k (y-1)) :
    PrimeLocal.z3 p k (x*y-1) := by
  have h0 : PrimeLocal.z3 p 0 x := by
    rw [← sub_add_cancel x 1]
    exact PrimeLocal.z54 (PrimeLocal.z28 hk hx) (by simp [PrimeLocal.z3])
  rw [show x*y-1=x*(y-1)+(x-1) by ring]
  exact PrimeLocal.z54 (by simpa only [zero_add] using PrimeLocal.z13 h0 hy) hx

/-- Both binomial factors retain the same relative precision. -/
theorem z96 {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^t ∣ n) :
    PrimeLocal.z3 p (3*((t : ℤ)+1))
      ((z9 (p*n) : ℚ)/(z9 n : ℚ)-1) := by
  have h₁ := z36 hp (by omega) hn (hn.mul_left 2)
  have h₂ := z36 hp (by omega) hn hn
  rw [show n+2*n=3*n by omega,show p*(3*n)=3*(p*n) by ring] at h₁
  rw [show n+n=2*n by omega,show p*(2*n)=2*(p*n) by ring] at h₂
  have h := z85 (Int.natCast_nonneg (z14 p t)) h₁ h₂
  simp only [z14,if_neg (show p ≠ 3 by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one] at h
  have he : (3 : ℤ)*(t+1)=3*(t : ℤ)+2+1 := by ring
  rw [he]
  simpa [z9,Nat.cast_mul,mul_div_mul_comm] using h


omit [Fact p.Prime] in
theorem z157 {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p ^ t ∣ n) :
    PrimeLocal.z3 p (3 * ((t : ℤ) + 1))
      ((C3 (p * n) : ℚ) / (C3 n : ℚ) - 1) := by
  have h₁ := z36 hp (by omega) hn (hn.mul_left 2)
  rw [show n + 2 * n = 3 * n by omega, show p * (3 * n) = 3 * (p * n) by ring] at h₁
  simp only [z14, if_neg (show p ≠ 3 by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at h₁
  have he : (3 : ℤ) * (t + 1) = 3 * (t : ℤ) + 2 + 1 := by ring
  rw [he]
  simpa [C3] using h₁

theorem z123 {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p ^ t ∣ n) :
    PrimeLocal.z3 p (3 * ((t : ℤ) + 1))
      ((z4 (p * n) : ℚ) / (z4 n : ℚ) - 1) := by
  have h1 := z157 hp hp5 hn
  have h2 := z96 hp hp5 hn
  have h := z85 (by positivity : (0 : ℤ) ≤ 3 * ((t : ℤ) + 1)) h1 h2
  simpa [z4, Nat.cast_mul, mul_div_mul_comm] using h

private theorem z58 (j : ℕ) :
    padicValNat p (C3 j) + padicValNat p (j !) + padicValNat p ((2 * j) !) = padicValNat p ((3 * j) !) := by
  have he := congrArg (padicValNat p) (z67 j)
  rw [padicValNat.mul (mul_ne_zero (z148 j).ne' (Nat.factorial_ne_zero j)) (Nat.factorial_ne_zero (2 * j)),
    padicValNat.mul (z148 j).ne' (Nat.factorial_ne_zero j)] at he
  exact he

theorem z98 (j : ℕ) :
    padicValNat p (C3 (p * j)) = padicValNat p (C3 j) := by
  have h := z58 (p := p) (p * j)
  have he := z58 (p := p) j
  rw [show 3 * (p * j) = p * (3 * j) by ring, show 2 * (p * j) = p * (2 * j) by ring,
    padicValNat_factorial_mul (p := p) (3 * j), padicValNat_factorial_mul (p := p) (2 * j),
    padicValNat_factorial_mul (p := p) j] at h
  omega

private theorem z27 (j : ℕ) :
    padicValNat p (z9 j) + 3*padicValNat p (j !) = padicValNat p ((3*j) !) := by
  have he := congrArg (padicValNat p) (z43 j)
  change padicValNat p (z9 j * (j !)^3) = padicValNat p ((3*j) !) at he
  rw [padicValNat.mul (z60 j).ne' (pow_ne_zero _ (Nat.factorial_ne_zero j)),
    padicValNat.pow] at he
  exact he

theorem z76 (j : ℕ) :
    padicValNat p (z9 (p*j)) = padicValNat p (z9 j) := by
  have h := z27 (p := p) (p*j)
  have he := z27 (p := p) j
  rw [show 3*(p*j)=p*(3*j) by ring,
    padicValNat_factorial_mul (p := p) (3*j),padicValNat_factorial_mul (p := p) j] at h
  omega

/-- Absolute precision includes the valuation of the smaller multinomial. -/
theorem central_delta {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p^t ∣ n) :
    PrimeLocal.z3 p (3*((t : ℤ)+1)+(padicValNat p (z9 n) : ℤ))
      ((z9 (p*n) : ℚ)-(z9 n : ℚ)) := by
  have hs : (z9 n : ℚ) ≠ 0 := by exact_mod_cast (z60 n).ne'
  have h0 : PrimeLocal.z3 p (padicValNat p (z9 n) : ℤ) (z9 n : ℚ) :=
    Or.inr (by rw [padicValRat.of_nat])
  have he : (z9 (p*n) : ℚ)-(z9 n : ℚ) =
      ((z9 (p*n) : ℚ)/(z9 n : ℚ)-1)*(z9 n : ℚ) := by field_simp
  rw [he]
  exact PrimeLocal.z13 (z96 hp hp5 hn) h0

theorem z68 {j b : ℕ} (hb : Nat.log p (3*j) < b) :
    padicValNat p (z9 j) =
      ∑ k ∈ Ico 1 b, (3*(j%p^k))/p^k := by
  have h := z27 (p := p) j
  rw [padicValNat_factorial (p := p) hb,
    padicValNat_factorial (p := p)
      ((Nat.log_mono_right (show j ≤ 3*j by omega)).trans_lt hb)] at h
  have he (k : ℕ) : (3*j)/p^k = 3*(j/p^k)+(3*(j%p^k))/p^k := by
    have hq : 0 < p^k := pow_pos (Fact.out (p := p.Prime)).pos _
    have hj : 3*j = 3*(j%p^k)+(3*(j/p^k))*p^k := by
      conv_lhs => rw [← Nat.mod_add_div' j (p^k)]
      ring
    rw [hj,Nat.add_mul_div_right _ _ hq,add_comm]
  simp_rw [he,sum_add_distrib,← mul_sum] at h
  omega

private def z120 (q j : ℕ) : ℕ := (3*(j%q))/q

private def z52 (s : Finset ι) (a : ι → ℕ) (q : ℕ) : Finset ι :=
  s.filter fun i => ¬q ∣ a i

/-- A positive remainder at a place forces at least two active parts,
and at least one multinomial contribution if exactly two are active. -/
private theorem z119 (s : Finset ι) (a : ι → ℕ) {q : ℕ}
    (hq0 : 0 < q) (hdiv : q ∣ ∑ i ∈ s, a i) (hex : ∃ i ∈ s, ¬q ∣ a i) :
    3 ≤ (z52 s a q).card + ∑ i ∈ s, z120 q (a i) := by
  classical
  let u := z52 s a q
  have hsumpos := z63 s a hdiv hex
  have hqsum : q ≤ ∑ i ∈ s, a i%q := by
    have h : 1 ≤ (∑ i ∈ s, a i%q)/q := hsumpos
    simpa using (Nat.le_div_iff_mul_le hq0).1 h
  have hsumeq : (∑ i ∈ u, a i%q) = ∑ i ∈ s, a i%q := by
    unfold u z52
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : q ∣ a i <;> simp [hi,Nat.mod_eq_zero_of_dvd]
  rw [← hsumeq] at hqsum
  by_cases h3 : 3 ≤ u.card
  · exact h3.trans (Nat.le_add_right _ _)
  have h2 : 2 ≤ u.card := by
    by_contra! hh
    by_cases he : u.card = 0
    · have hempty := card_eq_zero.mp he
      simp [hempty] at hqsum
      omega
    · obtain ⟨i,hi⟩ := card_eq_one.mp (show u.card = 1 by omega)
      rw [hi,sum_singleton] at hqsum
      have := Nat.mod_lt (a i) hq0
      omega
  have hu : u.card = 2 := by omega
  have hsum : 1 ≤ ∑ i ∈ s, z120 q (a i) := by
    by_contra! hh
    have hz : ∑ i ∈ s, z120 q (a i) = 0 := by omega
    have hz' := sum_eq_zero_iff_of_nonneg (fun i hi => Nat.zero_le (z120 q (a i))) |>.mp hz
    obtain ⟨i,j,hij,hu'⟩ := card_eq_two.mp hu
    have hi : i ∈ s := (mem_filter.mp (show i ∈ u by simp [hu'])).1
    have hj : j ∈ s := (mem_filter.mp (show j ∈ u by simp [hu'])).1
    have hi' : 3*(a i%q) < q := (Nat.div_eq_zero_iff.mp (hz' i hi)).resolve_left hq0.ne'
    have hj' : 3*(a j%q) < q := (Nat.div_eq_zero_iff.mp (hz' j hj)).resolve_left hq0.ne'
    rw [hu',sum_insert (by simp [hij]),sum_singleton] at hqsum
    omega
  change 3 ≤ u.card + _
  omega



private theorem z142 (s : Finset ι) (a : ι → ℕ) {r : ℕ}
    (hpos : ∀ i ∈ s, a i ≠ 0) :
    (∑ i ∈ s, (r-padicValNat p (a i))) =
      ∑ k ∈ Ico 1 (r+1), (z52 s a (p^k)).card := by
  classical
  have hs (k : ℕ) : (z52 s a (p^k)).card =
      ∑ i ∈ s, (if padicValNat p (a i) < k then 1 else 0 : ℕ) := by
    unfold z52
    rw [← sum_filter_add_sum_filter_not s (fun i => p^k ∣ a i)]
    rw [sum_filter]
    have he : (∑ i ∈ s, if p^k ∣ a i then (if padicValNat p (a i) < k then 1 else 0 : ℕ) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      by_cases hh : p^k ∣ a i
      · have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hh
        simp [hh, not_lt_of_ge h]
      · simp [hh]
    have hf : (∑ i ∈ s.filter (fun i => ¬p^k ∣ a i),
        (if padicValNat p (a i) < k then 1 else 0 : ℕ)) = (s.filter (fun i => ¬p^k ∣ a i)).card := by
      calc
        _ = ∑ _i ∈ s.filter (fun i => ¬p^k ∣ a i), (1 : ℕ) := by
          apply sum_congr rfl
          intro i hi
          have hm := mem_filter.mp hi
          have hh : padicValNat p (a i) < k := by
            by_contra! h
            exact hm.2 ((padicValNat_dvd_iff_le (hpos i hm.1)).2 h)
          simp [hh]
        _ = _ := by simp
    rw [he,zero_add,hf]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have hs : (Ico 1 (r+1)).filter (fun k => padicValNat p (a i) < k) =
      Ico (padicValNat p (a i)+1) (r+1) := by
    ext k
    simp only [mem_filter,mem_Ico]
    omega
  rw [hs]
  simp only [sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  omega

private theorem z118 (s : Finset ι) (a : ι → ℕ) {r : ℕ}
    (hpos : ∀ i ∈ s, a i ≠ 0) :
    (∑ k ∈ Ico 1 (r+1), ((z52 s a (p^k)).card + ∑ i ∈ s, z120 (p^k) (a i))) ≤
      ∑ i ∈ s, ((r-padicValNat p (a i))+padicValNat p (z9 (a i))) := by
  rw [sum_add_distrib,sum_add_distrib,z142 s a hpos,sum_comm (s := Ico 1 (r+1))]
  gcongr with i hi
  let b := max (r+1) (Nat.log p (3*a i)+1)
  have hb : Nat.log p (3*a i) < b :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  rw [z68 hb]
  apply sum_le_sum_of_subset
  intro k hk
  rw [mem_Ico] at hk ⊢
  exact ⟨hk.1,hk.2.trans_le (le_max_left _ _)⟩

/-- Carries in the multinomial factors supply the third power at each
active place, with enough surplus to absorb the exponential factorial. -/
theorem z114 (s : Finset ι) (a : ι → ℕ) {r t : ℕ}
    (hp5 : 5 ≤ p) (ht : t < r)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hdiv : p^r ∣ ∑ j ∈ s, a j)
    (hlow : ∀ i ∈ s, padicValNat p (a i) < r)
    (hmin : ∃ j ∈ s, padicValNat p (a j) = t) :
    3*(r-t)+padicValNat p (s.card !) ≤
      ∑ i ∈ s, ((r-padicValNat p (a i))+padicValNat p (z9 (a i))) := by
  classical
  let g : ℕ → ℕ := fun k => (z52 s a (p^k)).card + ∑ i ∈ s, z120 (p^k) (a i)
  have hlevel : ∀ k, t < k → k ≤ r → 3 ≤ g k := by
    intro k htk hkr
    obtain ⟨i,hi,hval⟩ := hmin
    have hex : ¬p^k ∣ a i := by
      intro hd
      have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hd
      omega
    exact z119 s a (pow_pos (Fact.out (p := p.Prime)).pos _)
      ((pow_dvd_pow p hkr).trans hdiv) ⟨i,hi,hex⟩
  have hlocal : 3*(r-(t+1)) ≤ ∑ k ∈ Ico 1 r, g k := by
    calc
      3*(r-(t+1)) = ∑ k ∈ Ico (t+1) r, (3 : ℕ) := by
        simp [Nat.card_Ico,mul_comm]
      _ ≤ ∑ k ∈ Ico (t+1) r, g k := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_Ico.mp hk
        exact hlevel k (by omega) (by omega)
      _ ≤ _ := sum_le_sum_of_subset (by intro k hk; simp only [mem_Ico] at hk ⊢; omega)
  have hactive : z52 s a (p^r) = s := by
    unfold z52
    apply filter_true_of_mem
    intro i hi hd
    have h := (padicValNat_dvd_iff_le (hpos i hi)).1 hd
    exact (not_lt_of_ge h) (hlow i hi)
  have hm : 2 ≤ s.card := by
    obtain ⟨i,hi,_⟩ := hmin
    by_contra! h
    have he : s.card = 1 := by
      have := card_pos.mpr ⟨i,hi⟩
      omega
    obtain ⟨j,hj⟩ := card_eq_one.mp he
    rw [hj,sum_singleton] at hdiv
    have hmem : j ∈ s := by simp [hj]
    exact (not_lt_of_ge ((padicValNat_dvd_iff_le (hpos j hmem)).1 hdiv)) (hlow j hmem)
  have hfact := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show s.card ≠ 0 by omega)
  have hfour : 4*padicValNat p (s.card !) ≤ (p-1)*padicValNat p (s.card !) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlast : 3+padicValNat p (s.card !) ≤ g r := by
    by_cases h2 : s.card = 2
    · have hv : padicValNat p (s.card !) = 0 := by omega
      simpa only [hv,add_zero] using hlevel r ht le_rfl
    · have h3 : 3 ≤ s.card := by omega
      change _ ≤ (z52 s a (p^r)).card + _
      rw [hactive]
      omega
  have hfull : (∑ k ∈ Ico 1 (r+1), g k) = (∑ k ∈ Ico 1 r, g k)+g r := by
    exact sum_Ico_succ_top (f := g) (by omega : 1 ≤ r)
  have hbound := z118 (p := p) s a (r := r) hpos
  change (∑ k ∈ Ico 1 (r+1), g k) ≤ _ at hbound
  rw [hfull] at hbound
  omega


end DeBruijnTernary.OddPrime


namespace DeBruijnTernary.OddPrime

open Finset
open scoped Nat
variable {ι : Type*} {p : ℕ} [Fact p.Prime]

theorem z45 (j : ℕ) :
    padicValNat p (z4 (p * j)) = padicValNat p (z4 j) := by
  unfold z4
  rw [padicValNat.mul (z148 _).ne' (z60 _).ne',
    padicValNat.mul (z148 _).ne' (z60 _).ne',
    z98, z76]

theorem z95 {n t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : p ^ t ∣ n) :
    PrimeLocal.z3 p (3 * ((t : ℤ) + 1) + (padicValNat p (z4 n) : ℤ))
      ((z4 (p * n) : ℚ) - (z4 n : ℚ)) := by
  have hs : (z4 n : ℚ) ≠ 0 := by exact_mod_cast (z154 n).ne'
  have h0 : PrimeLocal.z3 p (padicValNat p (z4 n) : ℤ) (z4 n : ℚ) :=
    Or.inr (by rw [padicValRat.of_nat])
  have he : (z4 (p * n) : ℚ) - (z4 n : ℚ) =
      ((z4 (p * n) : ℚ) / (z4 n : ℚ) - 1) * (z4 n : ℚ) := by field_simp
  rw [he]
  exact PrimeLocal.z13 (z123 hp hp5 hn) h0

theorem z91 (s : Finset ι) (a : ι → ℕ) {r t : ℕ}
    (hp5 : 5 ≤ p) (ht : t < r)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hdiv : p ^ r ∣ ∑ j ∈ s, a j)
    (hlow : ∀ i ∈ s, padicValNat p (a i) < r)
    (hmin : ∃ j ∈ s, padicValNat p (a j) = t) :
    3 * (r - t) + padicValNat p (s.card !) ≤
      ∑ i ∈ s, ((r - padicValNat p (a i)) + padicValNat p (z4 (a i))) := by
  have hct := z114 (p := p) s a hp5 ht hpos hdiv hlow hmin
  refine hct.trans (sum_le_sum fun i _ => ?_)
  have hval : padicValNat p (z9 (a i)) ≤ padicValNat p (z4 (a i)) := by
    unfold z4
    rw [padicValNat.mul (z148 _).ne' (z60 _).ne']
    exact Nat.le_add_left _ _
  omega

end DeBruijnTernary.OddPrime

namespace DeBruijnTernary.OddPrime

variable {ι : Type*}

open Finset
open scoped Nat

variable {p : ℕ} [Fact p.Prime]

def z124 (p n r j : ℕ) : ℚ :=
  AperyOdd.z156 p n r j * (z4 j : ℚ)

def z159 (p n r j : ℕ) : ℚ :=
  if p ∣ j then AperyOdd.z156 p n r j * (z4 (j/p) : ℚ) else 0

omit [Fact p.Prime] in
theorem z100 (j : ℕ) : PrimeLocal.z3 p (padicValNat p j : ℤ) (j : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat])

private theorem z109 (n r j : ℕ) :
    PrimeLocal.z3 p ((padicValNat p n : ℤ)+(r : ℤ)-padicValNat p j) (AperyOdd.z156 p n r j) := by
  have hp := Fact.out (p := p.Prime)
  have hv : PrimeLocal.z3 p (r : ℤ) ((p : ℚ)^r) := by
    right
    rw [padicValRat.pow,padicValRat.self hp.one_lt,mul_one]
  have hi : PrimeLocal.z3 p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  unfold AperyOdd.z156
  rw [div_eq_mul_inv]
  exact PrimeLocal.z13 (PrimeLocal.z13 (z100 n) hv) hi

def z62 (p n r j : ℕ) : ℤ :=
  (padicValNat p n : ℤ)+(r : ℤ)-padicValNat p j + padicValNat p (z4 j)

theorem z135 (n r j : ℕ) : PrimeLocal.z3 p (z62 p n r j) (z124 p n r j) :=
  PrimeLocal.z13 (z109 n r j) (z100 (z4 j))

private theorem z101 {j : ℕ} (hd : p ∣ j) :
    padicValNat p (z4 (j/p)) = padicValNat p (z4 j) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (Fact.out (p := p.Prime)).pos,z45]

theorem z158 (n r j : ℕ) : PrimeLocal.z3 p (z62 p n r j) (z159 p n r j) := by
  unfold z159
  split_ifs with hd
  · have h := PrimeLocal.z13 (z109 (p := p) n r j) (z100 (z4 (j/p)))
    rw [z101 hd] at h
    exact h
  · exact PrimeLocal.z50 _ _

private theorem z78 {j : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ j) (hj : j ≠ 0) :
    PrimeLocal.z3 p (3*(padicValNat p j : ℤ)+padicValNat p (z4 j))
      ((z4 j : ℚ)-(z4 (j/p) : ℚ)) := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≠ 0 := right_ne_zero_of_mul hj
  rw [Nat.mul_div_cancel_left _ hp.pos,padicValNat.mul hp.ne_zero hk,padicValNat_self,
    z45]
  have h := z95 (p := p) hp hp5 (pow_padicValNat_dvd (p := p) (n := k))
  simp only [Nat.cast_add, Nat.cast_one]
  convert h using 1
  ring

private theorem z97 {n r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : p ∣ j) (hj : j ≠ 0) :
    PrimeLocal.z3 p (z62 p n r j+3*(padicValNat p j : ℤ))
      (z124 p n r j-z159 p n r j) := by
  unfold z124 z159
  rw [if_pos hd,← mul_sub]
  have h := PrimeLocal.z13 (z109 (p := p) n r j)
    (z78 hp hp5 hd hj)
  convert h using 1
  dsimp [z62]
  ring

/-- A term in the low-degree exponential expansion after division by its factorial. -/
theorem z140 {n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ j ∈ s, a j ≠ 0) (hsum : 0 < ∑ j ∈ s, a j)
    (hdiv : p^r ∣ ∑ j ∈ s, a j) (hlow : ∀ j ∈ s, padicValNat p (a j) < r) :
    PrimeLocal.z3 p ((padicValNat p n : ℤ)+3*(r : ℤ))
      (((∏ j ∈ s, z124 p n r (a j))-(∏ j ∈ s, z159 p n r (a j)))/(s.card.factorial : ℚ)) := by
  classical
  have hs : s.Nonempty := by
    by_contra! h
    simp [h] at hsum
  let v : ι → ℕ := fun j => padicValNat p (a j)
  obtain ⟨i,hi,hmin⟩ := exists_min_image s v hs
  let t := v i
  let h := padicValNat p n
  let M := s.card
  have ht : t < r := hlow i hi
  have hmin' : ∀ j ∈ s, t ≤ padicValNat p (a j) := hmin
  let A : ι → ℚ := fun i => z124 p n r (a i)
  let B : ι → ℚ := fun i => z159 p n r (a i)
  let w : ι → ℤ := fun i => z62 p n r (a i)
  let w₀ : ι → ℕ := fun i => (r-padicValNat p (a i))+padicValNat p (z4 (a i))
  have hW : 3*(r-t)+padicValNat p (M !) ≤ ∑ j ∈ s, w₀ j :=
    z91 s a hp5 ht hpos hdiv hlow ⟨i,hi,rfl⟩
  have hw : (∑ j ∈ s, w j) = (M : ℤ)*h + ((∑ j ∈ s, w₀ j) : ℤ) := by
    have he : ∀ j ∈ s, w j = (h : ℤ)+(w₀ j : ℤ) := by
      intro j hj
      dsimp [w,w₀,h,z62]
      rw [Nat.cast_sub (Nat.le_of_lt (hlow j hj))]
      ring
    rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hM : 1 ≤ M := card_pos.mpr hs
  have hh : (h : ℤ) ≤ (M : ℤ)*h := by
    have hm1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
    simpa using mul_le_mul_of_nonneg_right hm1 (Int.natCast_nonneg h)
  have hW' := Int.ofNat_le.mpr hW
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.le_of_lt ht),
    Nat.cast_sum,Nat.cast_ofNat] at hW'
  have hinv : PrimeLocal.z3 p (-(padicValNat p (M !) : ℤ)) (M ! : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv,padicValRat.of_nat]
  have ha : ∀ j ∈ s, PrimeLocal.z3 p (w j) (A j) := fun j _ => z135 n r (a j)
  have hb : ∀ j ∈ s, PrimeLocal.z3 p (w j) (B j) := fun j _ => z158 n r (a j)
  change PrimeLocal.z3 p ((h : ℤ)+3*(r : ℤ)) (((∏ j ∈ s, A j)-(∏ j ∈ s, B j))/(M ! : ℚ))
  by_cases ht0 : t = 0
  · have hnd : ¬p ∣ a i := by
      intro hd
      have hev := one_le_padicValNat_of_dvd (hpos i hi) hd
      change 1 ≤ t at hev
      omega
    have hbi : B i=0 := by simp [B,z159,hnd]
    rw [prod_eq_zero hi hbi,sub_zero,div_eq_mul_inv]
    apply PrimeLocal.z28 _ (PrimeLocal.z13 (PrimeLocal.z147 s A w ha) hinv)
    rw [hw]
    omega
  · have hd : ∀ j ∈ s, PrimeLocal.z3 p (w j+3*(t : ℤ)) (A j-B j) := by
      intro j hj
      have hv := hmin' j hj
      have hpj : p ∣ a j := by
        have he : p^1 ∣ a j := (padicValNat_dvd_iff_le (hpos j hj)).2 (by omega)
        simpa using he
      apply PrimeLocal.z28 _ (z97 hp hp5 hpj (hpos j hj))
      change w j+3*(t : ℤ) ≤ w j+3*(padicValNat p (a j) : ℤ)
      omega
    rw [div_eq_mul_inv]
    apply PrimeLocal.z28 _ (PrimeLocal.z13 (AperyOdd.z137 ha hb hd) hinv)
    rw [hw]
    omega


end DeBruijnTernary.OddPrime

namespace DeBruijnTernary.OddPrime

open PowerSeries Finset
open scoped PowerSeries Nat

variable {p : ℕ} [Fact p.Prime]

def z35 (p n r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if p^r ∣ j then 0 else z124 p n r j

def z70 (p n r : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if p^r ∣ j then 0 else z159 p n r j

theorem z116 {n r D : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hD : p^r ∣ D) :
    PrimeLocal.z3 p ((padicValNat p n : ℤ) + 3*r)
      (coeff D (z1 (z35 p n r)) - coeff D (z1 (z70 p n r))) := by
  have ha : constantCoeff (z35 p n r) = 0 := by simp [z35]
  have hb : constantCoeff (z70 p n r) = 0 := by simp [z70]
  by_cases hD0 : D = 0
  · subst D
    rw [z47 ha, z47 hb]
    simp [PrimeLocal.z3]
  rw [z47 ha, z47 hb, ← sum_sub_distrib]
  apply PrimeLocal.z103
  intro M _
  rw [coeff_pow, coeff_pow, mul_sum, mul_sum, ← sum_sub_distrib]
  apply PrimeLocal.z103
  intro a ham
  have hs : (∑ j ∈ range M, a j) = D := (mem_finsuppAntidiag.mp ham).1
  by_cases hall : ∀ j ∈ range M, ¬ p^r ∣ a j
  · have hpos : ∀ j ∈ range M, 0 < a j := by
      intro j hj
      exact Nat.pos_of_ne_zero (fun hz => hall j hj (hz ▸ dvd_zero _))
    have hlow : ∀ j ∈ range M, padicValNat p (a j) < r := by
      intro j hj
      by_contra! hv
      exact hall j hj ((padicValNat_dvd_iff_le (hpos j hj).ne').2 hv)
    have haa : (∏ j ∈ range M, coeff (a j) (z35 p n r)) = ∏ j ∈ range M, z124 p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [z35, hall j hj]
    have hbb : (∏ j ∈ range M, coeff (a j) (z70 p n r)) = ∏ j ∈ range M, z159 p n r (a j) := by
      apply prod_congr rfl
      intro j hj
      simp [z70, hall j hj]
    rw [haa, hbb, ← mul_sub, one_div, mul_comm ((M.factorial : ℚ)⁻¹), ← div_eq_mul_inv]
    simpa only [card_range] using z140 (n := n) hp hp5 (range M) a (fun j hj => (hpos j hj).ne')
      (hs ▸ Nat.pos_of_ne_zero hD0) (hs ▸ hD) hlow
  · push Not at hall
    obtain ⟨j, hj, hd⟩ := hall
    have haa : (∏ i ∈ range M, coeff (a i) (z35 p n r)) = 0 :=
      prod_eq_zero hj (by simp [z35, hd])
    have hbb : (∏ i ∈ range M, coeff (a i) (z70 p n r)) = 0 :=
      prod_eq_zero hj (by simp [z70, hd])
    rw [haa, hbb, mul_zero, sub_zero]
    exact PrimeLocal.z50 _ _


private theorem z136 {j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    PrimeLocal.z3 p (3*((padicValNat p j : ℤ)+1))
      ((z4 (p^k*j) : ℚ)-(z4 j : ℚ)) := by
  induction k with
  | zero => simp [PrimeLocal.z3]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h := z95 (p := p) hp hp5
      ((pow_padicValNat_dvd (p := p) (n := j)).mul_left (p^k))
    have hd := PrimeLocal.z28
      (show 3*((padicValNat p j : ℤ)+1) ≤
        3*((padicValNat p j : ℤ)+1)+padicValNat p (z4 (p^k*j)) by omega) h
    convert PrimeLocal.z54 hd ih using 1
    ring

def z30 (p n r : ℕ) : ℚ⟦X⟧ :=
  mk fun j => (n : ℚ) * (z4 (p^r*j) : ℚ) / (j : ℚ)

@[simp] theorem highCore_constant (p n r : ℕ) : constantCoeff (z30 p n r) = 0 := by
  simp [z30]

theorem z149 (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.z3 p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff j (z30 p n (r+1)-z30 p n r)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,PrimeLocal.z3]
  simp only [map_sub,z30,coeff_mk,pow_succ',mul_assoc]
  have he : (n : ℚ)*(z4 (p*(p^r*j)) : ℚ)/(j : ℚ) -
      (n : ℚ)*(z4 (p^r*j) : ℚ)/(j : ℚ) =
      (n : ℚ)*((z4 (p*(p^r*j)) : ℚ)-(z4 (p^r*j) : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hd : p^(r+padicValNat p j) ∣ p^r*j := by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ pow_padicValNat_dvd
  have h := z95 (p := p) hp hp5 hd
  have hv : PrimeLocal.z3 p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  have hh := PrimeLocal.z13 (PrimeLocal.z13 (z100 (p := p) n) h) hv
  simp only [Nat.cast_add] at hh
  exact PrimeLocal.z28 (by omega) hh

theorem z93 (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.z3 p 1 (coeff j (z30 p n r - C (n : ℚ)*z25)) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [coeff_zero_eq_constantCoeff,PrimeLocal.z3]
  simp only [map_sub, z30, coeff_mk, coeff_C_mul, z25]
  have he : (n : ℚ)*(z4 (p^r*j) : ℚ)/(j : ℚ) -
      (n : ℚ)*((z4 j : ℚ)/(j : ℚ)) =
      (n : ℚ)*((z4 (p^r*j) : ℚ)-(z4 j : ℚ))*(j : ℚ)⁻¹ := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  have hv : PrimeLocal.z3 p (-(padicValNat p j : ℤ)) (j : ℚ)⁻¹ := by
    right
    rw [padicValRat.inv, padicValRat.of_nat]
  exact PrimeLocal.z28 (by omega) (PrimeLocal.z13 (PrimeLocal.z13 (z100 (p := p) n)
    (z136 (j := j) hp hp5 r)) hv)

theorem z88 (n r j : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    PrimeLocal.z3 p 0 (coeff j (z1 (z30 p n r))) := by
  let L := C (n : ℚ)*z25
  let d := z30 p n r - L
  have hL : constantCoeff L = 0 := by simp [L]
  have hd : constantCoeff d = 0 := by simp [d,hL]
  have he : z1 (z30 p n r) = z1 d * z1 L := by
    rw [← z26 hd hL]
    simp [d]
  rw [he]
  have hpow (j : ℕ) : PrimeLocal.z3 p 0 (coeff j (z1 L)) := by
    rw [z21 baseLog_constant]
    simpa only [mul_zero] using PrimeLocal.z72
      (n := j) (u := 0) (fun i _ => z57 p i) n
  simpa only [add_zero] using PrimeLocal.z33 (n := j)
    (fun i _ => AperyOdd.z34 (by decide) hd
      (fun k => z93 n r k hp hp5) i)
    (fun i _ => hpow i)

private theorem z122 (n r j : ℕ) :
    PrimeLocal.z3 p 0 (coeff j (z1 (z35 p n r))) := by
  have hz : constantCoeff (z35 p n r) = 0 := by simp [z35]
  apply AperyOdd.z34 (u := 1) (by decide) hz
  intro i
  simp only [z35, coeff_mk]
  split_ifs with hd
  · exact PrimeLocal.z50 _ _
  have hi : i ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  have hv : padicValNat p i < r := by
    by_contra! he
    exact hd ((padicValNat_dvd_iff_le hi).2 he)
  apply PrimeLocal.z28 _ (z135 n r i)
  unfold z62
  omega

private def z53 (p n r : ℕ) : ℚ⟦X⟧ := mk (z124 p n r)

private def z104 (p n r : ℕ) : ℚ⟦X⟧ := mk (z159 p n r)

omit [Fact p.Prime] in
private theorem z66 (n r : ℕ) :
    z53 p n r = C ((n*p^r : ℕ) : ℚ) * z25 := by
  ext j
  simp only [z53,z124,AperyOdd.z156,z25,coeff_mk,coeff_C_mul,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv]
  ring

private theorem z81 (n r : ℕ) :
    z104 p n (r+1) = (z53 p n r).expand p (Fact.out (p := p.Prime)).ne_zero := by
  have hp := Fact.out (p := p.Prime)
  ext j
  simp only [coeff_expand,z104,z53,coeff_mk,z159,z124,AperyOdd.z156]
  split_ifs with h
  · obtain ⟨m,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul,pow_succ]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  · rfl

private theorem z90 (n r j : ℕ) :
    z124 p n r (p^r*j) = coeff j (z30 p n r) := by
  simp only [z124,AperyOdd.z156,z30,coeff_mk,Nat.cast_mul,Nat.cast_pow]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  field_simp

private theorem z131 (n r j : ℕ) :
    z159 p n (r+1) (p^(r+1)*j) = coeff j (z30 p n r) := by
  have h := congrArg (coeff (p*(p^r*j))) (z81 (p := p) n r)
  rw [coeff_expand_mul] at h
  rw [pow_succ',mul_assoc]
  simp only [z104,z53,coeff_mk] at h
  rw [h]
  exact z90 n r j

private theorem z138 (n r : ℕ) :
    z53 p n r =
      (z30 p n r).expand (p^r) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
         + z35 p n r := by
  ext j
  simp only [z53,map_add,coeff_expand,z35,coeff_mk]
  split_ifs with hd
  · rw [← z90, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem z145 (n r : ℕ) :
    z104 p n (r+1) =
      (z30 p n r).expand (p^(r+1)) (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero)
        + z70 p n (r+1) := by
  ext j
  simp only [z104,map_add,coeff_expand,z70,coeff_mk]
  split_ifs with hd
  · rw [← z131, Nat.mul_div_cancel' hd,add_zero]
  · simp

private theorem z92 {H A B : ℚ⟦X⟧} {q d : ℕ} {v : ℤ}
    (hq : q ≠ 0) (hd : q ∣ d)
    (hH : ∀ i, PrimeLocal.z3 p 0 (coeff i H))
    (hAB : ∀ j, q ∣ j → PrimeLocal.z3 p v (coeff j (A-B))) :
    PrimeLocal.z3 p v (coeff d (H.expand q hq*(A-B))) := by
  rw [coeff_mul]
  apply PrimeLocal.z103
  intro ij hij
  have ht := mem_antidiagonal.mp hij
  rw [coeff_expand]
  split_ifs with hi
  · have hj : q ∣ ij.2 := by
      rw [← ht] at hd
      exact (Nat.dvd_add_iff_right hi).2 hd
    simpa only [zero_add] using PrimeLocal.z13 (hH _) (hAB _ hj)
  · simp [PrimeLocal.z3]

private theorem z144 (n r D : ℕ)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hD : p^(r+1) ∣ D) :
    PrimeLocal.z3 p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff D
      (z1 (z53 p n (r+1)) - z1 (z104 p n (r+1)))) := by
  let q := p^(r+1)
  have hq : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  let a := z30 p n (r+1)
  let b := z30 p n r
  let f := z35 p n (r+1)
  let g := z70 p n (r+1)
  have ha : constantCoeff a = 0 := highCore_constant _ _ _
  have hb : constantCoeff b = 0 := highCore_constant _ _ _
  have hf : constantCoeff f = 0 := by simp [f,z35]
  have hg : constantCoeff g = 0 := by simp [g,z70]
  rw [z138,z145]
  change PrimeLocal.z3 p _ (coeff D (z1 (a.expand q hq+f)-z1 (b.expand q hq+g)))
  rw [z26 (by simp [ha]) hf, z26 (by simp [hb]) hg,
    ← z49 ha,← z49 hb]
  let A := z1 a
  let B := z1 b
  let F := z1 f
  let G := z1 g
  have he : A.expand q hq*F-B.expand q hq*G =
      (A-B).expand q hq*F+B.expand q hq*(F-G) := by
    rw [map_sub]
    ring
  change PrimeLocal.z3 p _ (coeff D (A.expand q hq*F-B.expand q hq*G))
  rw [he,map_add]
  apply PrimeLocal.z54
  · have hv (j : ℕ) : PrimeLocal.z3 p ((padicValNat p n : ℤ)+3*((r : ℤ)+1)) (coeff j ((A-B).expand q hq)) := by
      rw [coeff_expand]
      split
      · exact AperyOdd.z75 (by omega) ha hb
          (fun i => z88 n r i hp hp5)
          (fun i => z149 n r i hp hp5) _
      · exact PrimeLocal.z50 _ _
    simpa only [add_zero] using PrimeLocal.z33 (n := D)
      (fun i _ => hv i) (fun j _ => z122 (p := p) n (r+1) j)
  · refine z92 hq hD (fun j => z88 n r j hp hp5) (fun j hj => ?_)
    have h := z116 (n := n) hp hp5 hj
    simpa only [F,G,f,g,Nat.cast_add,Nat.cast_one,map_sub] using h

theorem z61 {c n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : c ≠ 0) :
    PrimeLocal.z3 p (3*((r : ℤ)+1))
      (z46 c (n*p^(r+1)) - z46 c (n*p^r)) := by
  have hcn : c*n ≠ 0 ∨ n = 0 := by
    rcases eq_or_ne n 0 with h | h
    · exact Or.inr h
    · exact Or.inl (mul_ne_zero hc h)
  rcases hcn with hn | hn
  · have h := z144 (c*n) r (n*p^(r+1)) hp hp5 (dvd_mul_left _ _)
    have hE (f : ℚ⟦X⟧) :
        coeff (n*p^(r+1)) (f.expand p hp.ne_zero) = coeff (n*p^r) f := by
      rw [show n*p^(r+1) = p*(n*p^r) by rw [pow_succ]; ring, coeff_expand_mul]
    rw [map_sub, z81, ← z49 (show constantCoeff (z53 p (c*n) r) = 0 by simp [z66]), hE] at h
    rw [z66, z66] at h
    have hfactor (j : ℕ) : c*n*p^j = c*(n*p^j) := by ring
    rw [hfactor, hfactor] at h
    unfold z46
    rw [← sub_div, div_eq_mul_inv]
    have hv : PrimeLocal.z3 p (-(padicValNat p c : ℤ)) (c : ℚ)⁻¹ := by
      right; rw [padicValRat.inv, padicValRat.of_nat]
    apply PrimeLocal.z28 _ (PrimeLocal.z13 h hv)
    have hcnv : padicValNat p (c*n) = padicValNat p c + padicValNat p n :=
      padicValNat.mul hc (right_ne_zero_of_mul hn)
    rw [hcnv, Nat.cast_add]
    omega
  · simp [hn, PrimeLocal.z3]

/-- The source congruence in the form of an integer witness at primes at least five. -/
theorem z42 {c n r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ k : ℤ, z11 c (n*p^(r+1)) - z11 c (n*p^r) =
      (p : ℚ)^(3*(r+1)) * (k : ℚ) := by
  obtain ⟨a, ha⟩ := z55 hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero : p^(r+1) ≠ 0))
  obtain ⟨b, hb⟩ := z55 hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero : p^r ≠ 0))
  have ht := z61 (n := n) (r := r) hp hp5 hc
  rw [← z32 hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)),
    ← z32 hc (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero))] at ht
  rw [ha, hb, ← Int.cast_sub] at ht ⊢
  unfold PrimeLocal.z3 at ht
  rcases ht with hz | hz
  · simp [hz]
  have hs : a-b ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, padicValRat.zero] at hz
    omega
  have hnat : (a-b).natAbs ≠ 0 := fun h => hs (Int.natAbs_eq_zero.mp h)
  rw [padicValRat.of_int, padicValInt] at hz
  have hle : 3*(r+1) ≤ padicValNat p (a-b).natAbs := by omega
  have hd := (padicValNat_dvd_iff_le hnat).2 hle
  have hd' : (p : ℤ)^(3*(r+1)) ∣ a-b := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  obtain ⟨k, hk⟩ := hd'
  exact ⟨k, by exact_mod_cast hk⟩


end DeBruijnTernary.OddPrime


namespace DeBruijnTernary

open PowerSeries Finset
open scoped PowerSeries

private theorem z89 (u : ℕ → ℚ) :
    X * derivative ℚ (z8 u) = PowerSeries.mk fun k => if k = 0 then 0 else u k := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul, coeff_derivative]
  simp only [z8, coeff_mk, Nat.succ_ne_zero, if_false]
  have hkq : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hkq]

private theorem z146 {u : ℕ → ℚ} {F : ℚ⟦X⟧}
    (h0 : constantCoeff F = 1)
    (hd : X * derivative ℚ F = F * (PowerSeries.mk fun k => if k = 0 then 0 else u k)) :
    F = z1 (z8 u) := by
  let G := z1 (z8 u)
  have hG0 : constantCoeff G = 1 := z18 (z20 u)
  have hGd : X * derivative ℚ G = G * (PowerSeries.mk fun k => if k = 0 then 0 else u k) := by
    dsimp [G]
    rw [z19 (z20 u)]
    calc
      X * (derivative ℚ (z8 u) * z1 (z8 u))
          = z1 (z8 u) * (X * derivative ℚ (z8 u)) := by ring
      _ = _ := by rw [z89 u]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0.trans hG0.symm
    | succ m =>
      have h₁ := congrArg (coeff (m + 1)) hd
      have h₂ := congrArg (coeff (m + 1)) hGd
      rw [z41, coeff_mul] at h₁ h₂
      have hsum : (∑ ij ∈ antidiagonal (m + 1), coeff ij.1 F *
            coeff ij.2 (PowerSeries.mk fun k => if k = 0 then 0 else u k)) =
          ∑ ij ∈ antidiagonal (m + 1), coeff ij.1 G *
            coeff ij.2 (PowerSeries.mk fun k => if k = 0 then 0 else u k) := by
        apply sum_congr rfl
        intro ij hij
        have hlt := mem_antidiagonal.mp hij
        by_cases h2 : ij.2 = 0
        · simp [h2]
        · rw [ih ij.1 (by omega)]
      rw [hsum, ← h₂] at h₁
      exact mul_left_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0) h₁

private theorem z73 (A : ℕ → ℕ → ℚ) (E : ℕ → ℚ⟦X⟧)
    (hA1 : ∀ n : ℕ, A 1 n = OMA.S_oeis_a275047.base n)
    (hE : ∀ i : ℕ, 1 ≤ i → constantCoeff (E i) = 1 ∧
      X * derivative ℚ (E i) = E i * (PowerSeries.mk fun k => if k = 0 then 0 else A i k))
    (hA_succ : ∀ i n : ℕ, 1 ≤ i → A (i + 1) n = coeff n ((E i) ^ n)) :
    ∀ c n : ℕ, 1 ≤ n → A (c + 1) n = z11 c n := by
  intro c
  induction c with
  | zero =>
    intro n _
    rw [hA1 n, ← z139 n]
    rfl
  | succ c ih =>
    intro n hn
    rw [hA_succ (c + 1) n (by omega)]
    have he := z146 (hE (c + 1) (by omega)).1 (hE (c + 1) (by omega)).2
    have hlog : z8 (A (c + 1)) = z8 (z11 c) := by
      ext k
      cases k with
      | zero => simp [z8]
      | succ k => simp only [z8, coeff_mk, ih (k + 1) (by omega)]
    rw [he, hlog]
    rfl

end DeBruijnTernary

open DeBruijnTernary in
theorem OMA.solution : type_of% @OMA.S_oeis_a275047.main := by
  intro A E hA1 hE hA_succ i hi p hp hp5 n hn r hr
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hc_ne : c + 1 ≠ 0 := Nat.succ_ne_zero c
  have h1 : A ((c + 1) + 1) (n * p ^ (k + 1)) = z11 (c + 1) (n * p ^ (k + 1)) :=
    z73 A E hA1 hE hA_succ (c + 1) (n * p ^ (k + 1))
      (Nat.mul_pos hn (pow_pos hp.pos _))
  have h2 : A ((c + 1) + 1) (n * p ^ k) = z11 (c + 1) (n * p ^ k) :=
    z73 A E hA1 hE hA_succ (c + 1) (n * p ^ k)
      (Nat.mul_pos hn (pow_pos hp.pos _))
  rw [show c + 2 = (c + 1) + 1 by omega, show k + 1 - 1 = k by omega, h1, h2]
  let _ : Fact p.Prime := ⟨hp⟩
  exact DeBruijnTernary.OddPrime.z42 hp hp5 hc_ne hn.ne'
