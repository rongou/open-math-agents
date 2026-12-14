import OMAReductions.R_mo_491655_R1_H2_R1

/-!
# Theorem R at x = 2 for Sun's weighted congruence (mo-491655.R1.H2.R1.H1)

Proves `∀ N > 0, (N : ℤ) ∣ ∑ n < N, ∑ i, j ≤ n, (40n + 14 - 10(i + j)) C(n,i)^2 C(n,j)^2 C(i+j,i) 2^(i+j)`
using an explicit 3-variable integer Laurent polynomial certificate `(U, V, Z, R)` such that:
- `R = 14 - D_u U - D_v V - D_z Z`, and
- `(40 - R) Λ + R - 10 x Λ_x = U D_u Λ + V D_v Λ + Z D_z Λ`,
yielding exact telescoping `term n = F (n + 1) - F n` with `F (n + 1) = (n + 1) * period (R * Λ^n)`.
-/

section
open Finset LaurentPolynomial AddMonoidAlgebra
open scoped BigOperators

private abbrev L1 := LaurentPolynomial ℤ
private abbrev L2 := LaurentPolynomial L1
private abbrev L3 := LaurentPolynomial L2

private noncomputable def ct {R : Type} [CommRing R] : LaurentPolynomial R →+ R :=
  (Finsupp.applyAddHom (0 : ℤ)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma ct_apply {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct f = f.coeff 0 := rfl

private lemma ct_intCast {R : Type} [CommRing R] (z : ℤ) : ct (z : LaurentPolynomial R) = (z : R) := by
  rw [show (z : LaurentPolynomial R) = C (z : R) by simp, ← single_eq_C, ct_apply,
    coeff_single, Finsupp.single_apply]
  simp

private lemma ct_C_right {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) :
    ct (f * C r) = ct f * r := by
  rw [← single_eq_C]
  exact AddMonoidAlgebra.coeff_mul_single_zero _ _ _

private lemma ct_C_left {R : Type} [CommRing R] (r : R) (f : LaurentPolynomial R) :
    ct (C r * f) = r * ct f := by
  rw [mul_comm, ct_C_right, mul_comm]

private lemma coeff_pos {R : Type} [CommRing R] (n i : ℕ) :
    (((1 + T 1 : LaurentPolynomial R) ^ n).coeff (i : ℤ)) = (n.choose i : R) := by
  let p : Polynomial R := (1 + Polynomial.X) ^ n
  have h : (Polynomial.toLaurent p : LaurentPolynomial R) = (1 + T 1) ^ n := by simp [p]
  rw [← h, coeff_toLaurent]
  change (Finsupp.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) p.toFinsupp.coeff) (Nat.castEmbedding i) = _
  rw [Finsupp.mapDomain_apply Nat.castEmbedding.injective]
  exact Polynomial.coeff_one_add_X_pow R n i

private lemma shift {R : Type} [CommRing R] (f : LaurentPolynomial R) (r : R) (i : ℕ) :
    ct (f * (C r * T (-(i : ℤ)))) = f.coeff i * r := by
  rw [← single_eq_C_mul_T, ct_apply, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

private noncomputable def binBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (1 + C u * T (-1))

private noncomputable def derivBlock {R : Type} [CommRing R] (u : R) : LaurentPolynomial R :=
  (1 + T 1) * (C u * T (-1))

private lemma block_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ct (binBlock u ^ n) = ∑ i ∈ range (n + 1), (n.choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)),
    add_pow (C u * T (-1)) 1, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_pow, T_pow, mul_neg_one, one_pow, mul_one]
  have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
  rw [hc]
  rw [show C u ^ i * T (-(i : ℤ)) * C (n.choose i : R) =
      C (u ^ i * (n.choose i : R)) * T (-(i : ℤ)) by rw [map_mul, map_pow]; ring,
    shift, coeff_pos]
  ring

private lemma derivBlock_ct {R : Type} [CommRing R] (u : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * ct (derivBlock u * binBlock u ^ n) =
      ∑ i ∈ range (n + 2), (i : R) * ((n + 1).choose i : R) ^ 2 * u ^ i := by
  classical
  dsimp only [derivBlock, binBlock]
  rw [mul_pow, add_comm (1 : LaurentPolynomial R) (C u * T (-1)), add_pow (C u * T (-1)) 1]
  have rearrange : (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
      ((1 + T 1) ^ n * ∑ i ∈ range (n + 1), (C u * T (-1)) ^ i * 1 ^ (n - i) * ((n.choose i : ℕ) : LaurentPolynomial R)) =
      ∑ i ∈ range (n + 1), (1 + T 1) ^ (n + 1) *
        (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have hc : ((n.choose i : ℕ) : LaurentPolynomial R) = C (n.choose i : R) := by simp
    rw [one_pow, mul_one, hc]
    have ht : (T (-1) : LaurentPolynomial R) * T (-1) ^ i = T (-((i + 1 : ℕ) : ℤ)) := by
      rw [T_pow, mul_neg_one, ← T_add]
      congr 1
      omega
    have hpow : (C u : LaurentPolynomial R) * C u ^ i = C (u ^ (i + 1)) := by
      rw [← pow_succ', map_pow]
    calc
      (1 + T 1 : LaurentPolynomial R) * (C u * T (-1)) *
          ((1 + T 1) ^ n * ((C u * T (-1)) ^ i * C (n.choose i : R)))
        = ((1 + T 1) * (1 + T 1) ^ n) * ((C u * C u ^ i) * (T (-1) * T (-1) ^ i) * C (n.choose i : R)) := by
          rw [mul_pow]; ring
      _ = (1 + T 1) ^ (n + 1) * (C (u ^ (i + 1) * (n.choose i : R)) * T (-((i + 1 : ℕ) : ℤ))) := by
          rw [← pow_succ', hpow, ht, map_mul]; ring
  rw [rearrange, map_sum, Finset.mul_sum]
  symm
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i _
  rw [shift, coeff_pos]
  have hch := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n i)
  push_cast at hch
  calc
    ((i + 1 : ℕ) : R) * ((n + 1).choose (i + 1) : R) ^ 2 * u ^ (i + 1)
      = (((n + 1).choose (i + 1) : R) * ((i : R) + 1)) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by push_cast; ring
    _ = ((n : R) + 1) * (n.choose i : R) * ((n + 1).choose (i + 1) : R) * u ^ (i + 1) := by rw [← hch]
    _ = ((n + 1 : ℕ) : R) * (((n + 1).choose (i + 1) : R) * (u ^ (i + 1) * (n.choose i : R))) := by push_cast; ring

private lemma mixed_ct {R : Type} [CommRing R] (i j : ℕ) :
    ct ((1 + T 1 : LaurentPolynomial R) ^ i * (1 + T (-1)) ^ j) = ((i + j).choose i : R) := by
  have hm : (1 + T (-1) : LaurentPolynomial R) = (1 + T 1) * T (-1) := by
    rw [add_mul, one_mul, ← T_add]
    norm_num [T_zero, add_comm]
  rw [hm, mul_pow, T_pow, mul_neg_one, ← mul_assoc, ← pow_add]
  have hh := shift (R := R) ((1 + T 1) ^ (i + j)) 1 j
  simp only [map_one, one_mul, mul_one] at hh
  rw [hh, coeff_pos, Nat.choose_symm_add (a := i) (b := j)]

private noncomputable def period : L3 →+ ℤ := ct.comp (ct.comp ct)

private lemma period_intCast (z : ℤ) : period (z : L3) = z := by
  change ct (ct (ct (z : L3))) = z
  simp only [ct_intCast, Int.cast_id]

private lemma period_z_mul (c : ℤ) (f : L3) : period ((c : L3) * f) = c * period f := by
  rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul]

private lemma period_nat_mul (n : ℕ) (f : L3) : period ((n : L3) * f) = (n : ℤ) * period f := by
  rw [← Int.cast_natCast n, period_z_mul]

private noncomputable def zp : L1 := 2 * (1 + T 1)
private noncomputable def zm : L1 := 2 * (1 + T (-1))
private noncomputable def lam : L3 := binBlock (C zp) * C (binBlock zm)
private noncomputable def lamX : L3 :=
  derivBlock (C zp) * C (binBlock zm) + binBlock (C zp) * C (derivBlock zm)

private noncomputable def Xterm (n i j : ℕ) : ℤ :=
  ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)

private lemma scalar_ct {R : Type} [CommRing R] (c : ℕ) (u : LaurentPolynomial R) :
    ct ((c : LaurentPolynomial R) * u) = (c : R) * ct u := by
  rw [show (c : LaurentPolynomial R) = C (c : R) by simp, ct_C_left]

private lemma period_lam_pow (n : ℕ) :
    period (lam ^ n) = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Xterm n i j := by
  change ct (ct (ct (lam ^ n))) = _
  dsimp only [lam]
  rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow, ct_C_right, block_ct]
  rw [Finset.sum_mul, map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  have h1 : ((n.choose i : L2) ^ 2 * C zp ^ i) * binBlock zm ^ n =
      C ((n.choose i : L1) ^ 2 * zp ^ i) * binBlock zm ^ n := by simp
  rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
  apply sum_congr rfl
  intro j _
  let m := n.choose i ^ 2 * n.choose j ^ 2 * 2 ^ (i + j)
  have hm : ((n.choose i : L1) ^ 2 * zp ^ i) * ((n.choose j : L1) ^ 2 * zm ^ j) =
      (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
    simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hm, scalar_ct, mixed_ct]
  simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma period_lamX_lam_pow (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) * period (lamX * lam ^ n) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), ((i : ℤ) + j) * Xterm (n + 1) i j := by
  have hsplit : lamX * lam ^ n =
      (derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1)) +
      (binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n) := by
    dsimp only [lamX, lam]
    rw [mul_pow (binBlock (C zp)) (C (binBlock zm)) n, ← map_pow]
    simp only [pow_succ, map_mul]
    ring
  rw [hsplit, map_add, mul_add]
  have hpart1 : ((n + 1 : ℕ) : ℤ) * period ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (i : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct ((derivBlock (C zp) * binBlock (C zp) ^ n) * C (binBlock zm ^ (n + 1))))) = _
    rw [ct_C_right]
    have hct1 : ((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n) =
        ∑ i ∈ range (n + 2), (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i := derivBlock_ct (C zp) n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (ct (ct (derivBlock (C zp) * binBlock (C zp) ^ n) * binBlock zm ^ (n + 1))) =
        ct (ct ((((n + 1 : ℕ) : L2) * ct (derivBlock (C zp) * binBlock (C zp) ^ n)) * binBlock zm ^ (n + 1))) := by
      have hc : (((n + 1 : ℕ) : L2)) = C ((n + 1 : ℕ) : L1) := by simp
      rw [mul_assoc, hc, ct_C_left, show ((n + 1 : ℕ) : L1) = C ((n + 1 : ℕ) : ℤ) by simp, ct_C_left]
    rw [hmul, hct1, Finset.sum_mul, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    have h1 : (i : L2) * ((n + 1).choose i : L2) ^ 2 * C zp ^ i =
        C ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left, block_ct, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := i * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : ((i : L1) * ((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hpart2 : ((n + 1 : ℕ) : ℤ) * period ((binBlock (C zp) ^ (n + 1)) * C (derivBlock zm * binBlock zm ^ n)) =
      ∑ i ∈ range (n + 2), ∑ j ∈ range (n + 2), (j : ℤ) * Xterm (n + 1) i j := by
    change ((n + 1 : ℕ) : ℤ) * ct (ct (ct (binBlock (C zp) ^ (n + 1) * C (derivBlock zm * binBlock zm ^ n)))) = _
    rw [ct_C_right, block_ct, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have h1 : ((n + 1).choose i : L2) ^ 2 * C zp ^ i = C (((n + 1).choose i : L1) ^ 2 * zp ^ i) := by simp
    rw [h1, ct_C_left]
    have hct2 : ((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n) =
        ∑ j ∈ range (n + 2), (j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j := derivBlock_ct zm n
    have hmul : ((n + 1 : ℕ) : ℤ) * ct (((n + 1).choose i : L1) ^ 2 * zp ^ i * ct (derivBlock zm * binBlock zm ^ n)) =
        ct ((((n + 1).choose i : L1) ^ 2 * zp ^ i) * (((n + 1 : ℕ) : L1) * ct (derivBlock zm * binBlock zm ^ n))) := by
      have hc : (((n + 1 : ℕ) : L1)) = C ((n + 1 : ℕ) : ℤ) := by simp
      rw [← mul_left_comm, hc, ct_C_left]
    rw [hmul, hct2, Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro j _
    let m := j * (n + 1).choose i ^ 2 * (n + 1).choose j ^ 2 * 2 ^ (i + j)
    have hm : (((n + 1).choose i : L1) ^ 2 * zp ^ i) * ((j : L1) * ((n + 1).choose j : L1) ^ 2 * zm ^ j) =
        (m : L1) * ((1 + T 1) ^ i * (1 + T (-1)) ^ j) := by
      simp only [m, zp, zm, mul_pow, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hm, scalar_ct, mixed_ct]
    simp only [m, Xterm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-! ### Euler derivations on L3 -/

private noncomputable def derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k ((k : R) * f.coeff k)

private lemma derivL_coeff {R : Type} [CommRing R] (f : LaurentPolynomial R) (m : ℤ) :
    (derivL f).coeff m = (m : R) * f.coeff m := by
  classical
  dsimp only [derivL]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma derivL_add {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f + g) = derivL f + derivL g := by
  ext m
  simp only [derivL_coeff, coeff_add, Finsupp.add_apply, mul_add]

private lemma derivL_zero {R : Type} [CommRing R] : derivL (0 : LaurentPolynomial R) = 0 := by
  ext m
  simp [derivL_coeff, coeff_zero]

private lemma derivL_single {R : Type} [CommRing R] (k : ℤ) (r : R) :
    derivL (single k r) = single k ((k : R) * r) := by
  ext m
  rw [derivL_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma T_eq_single {R : Type} [CommRing R] (k : ℤ) :
    (T k : LaurentPolynomial R) = single k 1 := by
  rw [single_eq_C_mul_T, map_one, one_mul]

private lemma derivL_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivL (f * g) = derivL f * g + f * derivL g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [derivL_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, derivL_add, derivL_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [derivL_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, derivL_add, derivL_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      ext m
      rw [single_mul_single, derivL_coeff, coeff_add,
        derivL_single, derivL_single, single_mul_single, single_mul_single,
        Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; push_cast; ring
      · simp

private lemma derivL_T {R : Type} [CommRing R] (k : ℤ) :
    derivL (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := by
  conv_lhs => rw [T_eq_single]
  rw [derivL_single, mul_one, show (k : LaurentPolynomial R) = C (k : R) by simp,
    single_eq_C_mul_T]

private lemma derivL_C {R : Type} [CommRing R] (r : R) :
    derivL (C r) = 0 := by
  rw [← single_eq_C, derivL_single]
  simp

private lemma derivL_one {R : Type} [CommRing R] :
    derivL (1 : LaurentPolynomial R) = 0 := by
  rw [← map_one C]
  exact derivL_C 1

private lemma ct_derivL {R : Type} [CommRing R] (f : LaurentPolynomial R) : ct (derivL f) = 0 := by
  rw [ct_apply, derivL_coeff]
  simp

private noncomputable def derivLHom {R : Type} [CommRing R] :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := derivL
  map_zero' := derivL_zero
  map_add' := derivL_add

private lemma derivLHom_mul {R : Type} [CommRing R] (f g : LaurentPolynomial R) :
    derivLHom (f * g) = derivLHom f * g + f * derivLHom g := derivL_mul f g

private lemma derivLHom_T {R : Type} [CommRing R] (k : ℤ) :
    derivLHom (T k : LaurentPolynomial R) = (k : LaurentPolynomial R) * T k := derivL_T k

private lemma derivLHom_C {R : Type} [CommRing R] (r : R) :
    derivLHom (C r) = 0 := derivL_C r

private lemma derivLHom_one {R : Type} [CommRing R] :
    derivLHom (1 : LaurentPolynomial R) = 0 := derivL_one

private noncomputable def liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  ∑ k ∈ f.coeff.support, single k (d (f.coeff k))

private lemma liftD_coeff {R : Type} [CommRing R] (d : R →+ R)
    (f : LaurentPolynomial R) (m : ℤ) :
    (liftD d f).coeff m = d (f.coeff m) := by
  classical
  dsimp only [liftD]
  rw [coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma liftD_add {R : Type} [CommRing R] (d : R →+ R) (f g : LaurentPolynomial R) :
    liftD d (f + g) = liftD d f + liftD d g := by
  ext m; simp [liftD_coeff, d.map_add, coeff_add]

private lemma liftD_zero {R : Type} [CommRing R] (d : R →+ R) :
    liftD d (0 : LaurentPolynomial R) = 0 := by
  ext m; simp [liftD_coeff, coeff_zero]

private noncomputable def liftDHom {R : Type} [CommRing R] (d : R →+ R) :
    LaurentPolynomial R →+ LaurentPolynomial R where
  toFun := liftD d
  map_zero' := liftD_zero d
  map_add' := liftD_add d

private lemma liftD_single {R : Type} [CommRing R] (d : R →+ R) (k : ℤ) (r : R) :
    liftD d (single k r) = single k (d r) := by
  ext m
  rw [liftD_coeff, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp [map_zero]

private lemma liftD_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftD d (f * g) = liftD d f * g + f * liftD d g := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [liftD_zero]
  | add f1 f2 ih1 ih2 =>
    rw [add_mul, liftD_add, liftD_add, add_mul, ih1, ih2]; ring
  | single k1 r1 =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [liftD_zero]
    | add g1 g2 ih1 ih2 =>
      rw [mul_add, liftD_add, liftD_add, mul_add, ih1, ih2]; ring
    | single k2 r2 =>
      rw [single_mul_single, liftD_single, liftD_single, liftD_single,
        single_mul_single, single_mul_single, hleib]
      ext m
      rw [coeff_add, Finsupp.add_apply, coeff_single, coeff_single, coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp

private lemma liftD_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftD d (T k) = 0 := by
  rw [T_eq_single, liftD_single, hd1]; simp

private lemma liftD_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftD d (C r) = C (d r) := by
  rw [← single_eq_C, ← single_eq_C, liftD_single]

private lemma liftDHom_mul {R : Type} [CommRing R] (d : R →+ R)
    (hleib : ∀ a b : R, d (a * b) = d a * b + a * d b) (f g : LaurentPolynomial R) :
    liftDHom d (f * g) = liftDHom d f * g + f * liftDHom d g := liftD_mul d hleib f g

private lemma liftDHom_T {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) (k : ℤ) :
    liftDHom d (T k) = 0 := liftD_T d hd1 k

private lemma liftDHom_C {R : Type} [CommRing R] (d : R →+ R) (r : R) :
    liftDHom d (C r) = C (d r) := liftD_C d r

private lemma liftDHom_one {R : Type} [CommRing R] (d : R →+ R) (hd1 : d 1 = 0) :
    liftDHom d 1 = 0 := by
  rw [← T_zero]; exact liftDHom_T d hd1 0

private lemma ct_liftD {R : Type} [CommRing R] (d : R →+ R) (f : LaurentPolynomial R) :
    ct (liftD d f) = d (ct f) :=
  liftD_coeff d f 0

private noncomputable def Du : L3 →+ L3 := derivLHom
private noncomputable def Dv : L3 →+ L3 := liftDHom derivLHom
private noncomputable def Dz : L3 →+ L3 := liftDHom (liftDHom derivLHom)

private lemma Du_mul (f g : L3) : Du (f * g) = Du f * g + f * Du g := derivLHom_mul f g
private lemma Dv_mul (f g : L3) : Dv (f * g) = Dv f * g + f * Dv g :=
  liftDHom_mul derivLHom derivLHom_mul f g
private lemma Dz_mul (f g : L3) : Dz (f * g) = Dz f * g + f * Dz g :=
  liftDHom_mul (liftDHom derivLHom) (liftDHom_mul derivLHom derivLHom_mul) f g

private lemma period_Du (f : L3) : period (Du f) = 0 := by
  change ct (ct (ct (derivL f))) = 0
  rw [ct_derivL, map_zero, map_zero]

private lemma period_Dv (f : L3) : period (Dv f) = 0 := by
  change ct (ct (ct (liftD derivLHom f))) = 0
  rw [ct_liftD]
  change ct (ct (derivL (ct f))) = 0
  rw [ct_derivL, map_zero]

private lemma period_Dz (f : L3) : period (Dz f) = 0 := by
  change ct (ct (ct (liftD (liftDHom derivLHom) f))) = 0
  rw [ct_liftD]
  change ct (ct (liftD derivLHom (ct f))) = 0
  rw [ct_liftD]
  change ct (derivL (ct (ct f))) = 0
  exact ct_derivL _

private lemma D_mul_pow_succ (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b)
    (P a : L3) (n : ℕ) :
    d (P * a ^ (n + 1)) = (d P * a + ((n + 1 : ℕ) : L3) * P * d a) * a ^ n := by
  have hpow : ∀ k : ℕ, d (a ^ (k + 1)) = ((k + 1 : ℕ) : L3) * d a * a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' a (k + 1), hleib, ih]
      push_cast; ring
  rw [hleib, hpow n, show a ^ (n + 1) = a * a ^ n by rw [pow_succ']]
  ring

private noncomputable def u₀ : L3 := T 1
private noncomputable def ui : L3 := T (-1)
private noncomputable def v₀ : L3 := C (T 1)
private noncomputable def vi : L3 := C (T (-1))
private noncomputable def z₀ : L3 := C (C (T 1))
private noncomputable def zi : L3 := C (C (T (-1)))

private lemma u_inv : u₀ * ui = 1 := by dsimp [u₀, ui]; rw [← T_add]; norm_num [T_zero]
private lemma v_inv : v₀ * vi = 1 := by dsimp [v₀, vi]; rw [← map_mul, ← T_add]; norm_num [T_zero]
private lemma z_inv : z₀ * zi = 1 := by dsimp [z₀, zi]; rw [← map_mul, ← map_mul, ← T_add]; norm_num [T_zero]

private lemma Du_u0 : Du u₀ = u₀ := by
  dsimp [Du, u₀]; rw [derivLHom_T]; simp
private lemma Du_ui : Du ui = -ui := by
  dsimp [Du, ui]; rw [derivLHom_T]; simp
private lemma Du_v0 : Du v₀ = 0 := derivLHom_C (T 1 : L2)
private lemma Du_vi : Du vi = 0 := derivLHom_C (T (-1) : L2)
private lemma Du_z0 : Du z₀ = 0 := derivLHom_C (C (T 1 : L1) : L2)
private lemma Du_zi : Du zi = 0 := derivLHom_C (C (T (-1) : L1) : L2)
private lemma Du_one : Du 1 = 0 := derivLHom_one

private lemma Dv_one : Dv 1 = 0 := liftDHom_one derivLHom derivLHom_one
private lemma Dv_u0 : Dv u₀ = 0 := liftDHom_T derivLHom derivLHom_one 1
private lemma Dv_ui : Dv ui = 0 := liftDHom_T derivLHom derivLHom_one (-1)
private lemma Dv_v0 : Dv v₀ = v₀ := by
  dsimp [Dv, v₀]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_vi : Dv vi = -vi := by
  dsimp [Dv, vi]; rw [liftDHom_C, derivLHom_T]; simp
private lemma Dv_z0 : Dv z₀ = 0 := by
  dsimp [Dv, z₀]; rw [liftDHom_C, derivLHom_C, map_zero]
private lemma Dv_zi : Dv zi = 0 := by
  dsimp [Dv, zi]; rw [liftDHom_C, derivLHom_C, map_zero]

private lemma Dz_one : Dz 1 = 0 :=
  liftDHom_one (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one)
private lemma Dz_u0 : Dz u₀ = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) 1
private lemma Dz_ui : Dz ui = 0 :=
  liftDHom_T (liftDHom derivLHom) (liftDHom_one derivLHom derivLHom_one) (-1)
private lemma Dz_v0 : Dz v₀ = 0 := by
  dsimp [Dz, v₀]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_vi : Dz vi = 0 := by
  dsimp [Dz, vi]; rw [liftDHom_C, liftDHom_T _ derivLHom_one, map_zero]
private lemma Dz_z0 : Dz z₀ = z₀ := by
  dsimp [Dz, z₀]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp
private lemma Dz_zi : Dz zi = -zi := by
  dsimp [Dz, zi]; rw [liftDHom_C, liftDHom_C, derivLHom_T]; simp

private lemma D_nat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) : d (n : L3) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih, hd1]

private lemma D_ofNat_zero (d : L3 →+ L3) (hd1 : d 1 = 0) (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat]
  exact D_nat_zero d hd1 n

private lemma D_sq (d : L3 →+ L3) (hleib : ∀ a b, d (a * b) = d a * b + a * d b) (x : L3) :
    d (x ^ 2) = 2 * x * d x := by
  rw [sq, hleib]; ring

/-! ### Abstract Commutative Ring Polynomial Algebra for Certificate -/

private def lam_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (u + 2 * (1 + z)) * (1 + v) * (z * v + 2 * (z + 1))

private def lamX_p {R : Type} [CommRing R] (u v z : R) : R :=
  (1 + u) * (2 * (1 + z)) * ((1 + v) * (z * v + 2 * (z + 1))) +
  (1 + u) * (u + 2 * (1 + z)) * ((1 + v) * (2 * (z + 1)))

private def DuL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z + 3 * u ^ 2 * v * z + 2 * u ^ 2 * v + 2 * u ^ 2 * z + 2 * u ^ 2 -
  2 * v ^ 2 * z ^ 2 - 2 * v ^ 2 * z - 6 * v * z ^ 2 - 10 * v * z - 4 * v -
  4 * z ^ 2 - 8 * z - 4

private def DvL_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v ^ 2 * z - 2 * u ^ 2 * z - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 +
  3 * u * v ^ 2 * z - 4 * u * z ^ 2 - 10 * u * z - 6 * u + 2 * v ^ 2 * z ^ 2 +
  2 * v ^ 2 * z - 4 * z ^ 2 - 8 * z - 4

private def DzL_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v - 2 * u ^ 2 + 2 * u * v ^ 2 * z ^ 2 + 6 * u * v * z ^ 2 -
  6 * u * v + 4 * u * z ^ 2 - 6 * u + 2 * v ^ 2 * z ^ 2 + 6 * v * z ^ 2 -
  4 * v + 4 * z ^ 2 - 4

private def U_p {R : Type} [CommRing R] (u v z : R) : R :=
  -u ^ 2 * v * z + 2 * u ^ 2 * v + 16 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u +
  12 * v ^ 2 * z ^ 2 + 20 * v * z ^ 2 + 34 * v * z + 4 * v + 32 * z + 32

private def V_p {R : Type} [CommRing R] (u v z : R) : R :=
  -13 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 - 16 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v +
  12 * z ^ 2 - 20 * z - 32

private def Z_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 12 * u ^ 2 * v -
  6 * u * v ^ 2 * z - 2 * u * v * z ^ 2 - 18 * u * v * z - 16 * u * v

private def R_p {R : Type} [CommRing R] (u v z : R) : R :=
  u ^ 2 * v * z - 14 * u ^ 2 * v - 16 * u ^ 2 + 13 * u * v ^ 2 * z +
  2 * u * v * z ^ 2 + 14 * u * v * z - 16 * u * v - 6 * u * z - 22 * u +
  6 * v ^ 2 * z ^ 2 + 16 * v ^ 2 * z + 20 * v * z ^ 2 + 34 * v * z + 4 * v +
  12 * z ^ 2 + 12 * z

private def DuU_p {R : Type} [CommRing R] (u v z : R) : R :=
  -2 * u ^ 2 * v * z + 4 * u ^ 2 * v + 32 * u ^ 2 + 12 * u * v ^ 2 * z ^ 2 +
  20 * u * v * z ^ 2 + 30 * u * v * z + 6 * u * v + 32 * u * z + 48 * u

private def DvV_p {R : Type} [CommRing R] (u v z : R) : R :=
  -26 * u * v ^ 2 * z - 18 * u * v * z - 22 * u * v + 12 * v ^ 2 * z ^ 2 -
  32 * v ^ 2 * z + 18 * v * z ^ 2 - 36 * v * z - 32 * v

private def DzZ_p {R : Type} [CommRing R] (u v z : R) : R :=
  -6 * u ^ 2 * v ^ 2 * z - 12 * u ^ 2 * v * z - 6 * u * v ^ 2 * z -
  4 * u * v * z ^ 2 - 18 * u * v * z

private lemma lam_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi)) =
      lam_p u v z := by
  dsimp [lam_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma lamX_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi))) = lamX_p u v z := by
  dsimp [lamX_p]
  calc
    (u * v * z) * ((1 + u) * (2 * (1 + z) * ui) * ((1 + v) * (1 + 2 * (1 + zi) * vi)) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * ((1 + v) * (2 * (1 + zi) * vi)))
      = (1 + u) * (2 * (1 + z) * (u * ui)) * ((1 + v) * (z * v + 2 * (z + z * zi) * (v * vi))) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * ((1 + v) * (2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DuL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * (((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))) = DuL_p u v z := by
  dsimp [DuL_p]
  calc
    (u * v * z) * ((u * (1 + 2 * (1 + z) * ui) + (1 + u) * (-2 * (1 + z) * ui)) *
        (1 + v) * (1 + 2 * (1 + zi) * vi))
      = (u * (u + 2 * (1 + z) * (u * ui)) + (1 + u) * (-2 * (1 + z) * (u * ui))) *
        (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DvL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi)) = DvL_p u v z := by
  dsimp [DvL_p]
  calc
    (u * v * z) * ((1 + u) * (1 + 2 * (1 + z) * ui) * v * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * (1 + zi) * vi))
      = (1 + u) * (u + 2 * (1 + z) * (u * ui)) *
        (v * (z * v + 2 * (z + z * zi) * (v * vi)) + (1 + v) * (-2 * (z + z * zi) * (v * vi))) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma DzL_clear {R : Type} [CommRing R] (u ui v vi z zi : R)
    (hu : u * ui = 1) (hv : v * vi = 1) (hz : z * zi = 1) :
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi)) = DzL_p u v z := by
  dsimp [DzL_p]
  calc
    (u * v * z) * ((1 + u) * (2 * z * ui) * (1 + v) * (1 + 2 * (1 + zi) * vi) +
        (1 + u) * (1 + 2 * (1 + z) * ui) * (1 + v) * (-2 * zi * vi))
      = (1 + u) * (2 * z * (u * ui)) * (1 + v) * (z * v + 2 * (z + z * zi) * (v * vi)) +
        (1 + u) * (u + 2 * (1 + z) * (u * ui)) * (1 + v) * (-2 * (z * zi) * (v * vi)) := by ring
    _ = _ := by rw [hu, hv, hz]; ring

private lemma poly_eq1 {R : Type} [CommRing R] (u v z : R) :
    -(DuU_p u v z - U_p u v z) - (DvV_p u v z - V_p u v z) - (DzZ_p u v z - Z_p u v z) +
      14 * (u * v * z) = R_p u v z := by
  dsimp [DuU_p, U_p, DvV_p, V_p, DzZ_p, Z_p, R_p]
  ring

private lemma poly_eq2 {R : Type} [CommRing R] (u v z : R) :
    40 * (u * v * z) * lam_p u v z - R_p u v z * lam_p u v z + (u * v * z) * R_p u v z -
      10 * (u * v * z) * lamX_p u v z =
    U_p u v z * DuL_p u v z + V_p u v z * DvL_p u v z + Z_p u v z * DzL_p u v z := by
  dsimp [lam_p, lamX_p, DuL_p, DvL_p, DzL_p, U_p, V_p, Z_p, R_p]
  ring

/-! ### Specialize to L3 -/

private noncomputable def uvz : L3 := u₀ * v₀ * z₀
private noncomputable def uvzi : L3 := ui * vi * zi

private lemma uvz_inv : uvz * uvzi = 1 := by
  dsimp [uvz, uvzi]
  calc
    u₀ * v₀ * z₀ * (ui * vi * zi) = (u₀ * ui) * (v₀ * vi) * (z₀ * zi) := by ring
    _ = 1 := by rw [u_inv, v_inv, z_inv]; ring

private lemma uvzi_mul_uvz : uvzi * uvz = 1 :=
  (mul_comm uvzi uvz).trans uvz_inv

private lemma eq_of_uvz_mul_eq {a b : L3} (h : uvz * a = uvz * b) : a = b := by
  have h1 := congrArg (uvzi * ·) h
  simpa only [← mul_assoc, uvzi_mul_uvz, one_mul] using h1

private lemma eq_of_uvz_sq_mul_eq {a b : L3} (h : uvz ^ 2 * a = uvz ^ 2 * b) : a = b := by
  apply eq_of_uvz_mul_eq
  apply eq_of_uvz_mul_eq
  simpa only [sq, mul_assoc] using h

private lemma lam_eq_expr :
    lam = (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * (1 + v₀) * (1 + 2 * (1 + zi) * vi) := by
  dsimp [lam, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

private lemma lamX_eq_expr :
    lamX = (1 + u₀) * (2 * (1 + z₀) * ui) * ((1 + v₀) * (1 + 2 * (1 + zi) * vi)) +
      (1 + u₀) * (1 + 2 * (1 + z₀) * ui) * ((1 + v₀) * (2 * (1 + zi) * vi)) := by
  dsimp [lamX, derivBlock, binBlock, zp, zm, u₀, ui, v₀, vi, z₀, zi]
  simp only [map_add, map_mul, map_one, map_ofNat]

private lemma lam_eq : lam = uvzi * lam_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lam_eq_expr]
  exact lam_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma lamX_eq : lamX = uvzi * lamX_p u₀ v₀ z₀ := by
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul, lamX_eq_expr]
  exact lamX_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Du_lam_eq : Du lam = uvzi * DuL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Du (1 + u₀) = u₀ := by rw [map_add, Du_one, Du_u0, zero_add]
  have hf2 : Du (1 + 2 * (1 + z₀) * ui) = -2 * (1 + z₀) * ui := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_z0, Du_ui]
    ring
  have hf3 : Du (1 + v₀) = 0 := by rw [map_add, Du_one, Du_v0, add_zero]
  have hf4 : Du (1 + 2 * (1 + zi) * vi) = 0 := by
    rw [map_add, Du_one, zero_add, Du_mul, Du_mul, D_ofNat_zero _ Du_one 2,
      map_add, Du_one, Du_zi, Du_vi]
    ring
  rw [Du_mul, Du_mul, Du_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DuL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dv_lam_eq : Dv lam = uvzi * DvL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dv (1 + u₀) = 0 := by rw [map_add, Dv_one, Dv_u0, add_zero]
  have hf2 : Dv (1 + 2 * (1 + z₀) * ui) = 0 := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_z0, Dv_ui]
    ring
  have hf3 : Dv (1 + v₀) = v₀ := by rw [map_add, Dv_one, Dv_v0, zero_add]
  have hf4 : Dv (1 + 2 * (1 + zi) * vi) = -2 * (1 + zi) * vi := by
    rw [map_add, Dv_one, zero_add, Dv_mul, Dv_mul, D_ofNat_zero _ Dv_one 2,
      map_add, Dv_one, Dv_zi, Dv_vi]
    ring
  rw [Dv_mul, Dv_mul, Dv_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DvL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private lemma Dz_lam_eq : Dz lam = uvzi * DzL_p u₀ v₀ z₀ := by
  rw [lam_eq_expr]
  have hf1 : Dz (1 + u₀) = 0 := by rw [map_add, Dz_one, Dz_u0, add_zero]
  have hf2 : Dz (1 + 2 * (1 + z₀) * ui) = 2 * z₀ * ui := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_z0, Dz_ui]
    ring
  have hf3 : Dz (1 + v₀) = 0 := by rw [map_add, Dz_one, Dz_v0, add_zero]
  have hf4 : Dz (1 + 2 * (1 + zi) * vi) = -2 * zi * vi := by
    rw [map_add, Dz_one, zero_add, Dz_mul, Dz_mul, D_ofNat_zero _ Dz_one 2,
      map_add, Dz_one, Dz_zi, Dz_vi]
    ring
  rw [Dz_mul, Dz_mul, Dz_mul, hf1, hf2, hf3, hf4]
  simp only [mul_zero, zero_mul, zero_add, add_zero]
  apply eq_of_uvz_mul_eq
  rw [← mul_assoc uvz uvzi, uvz_inv, one_mul]
  exact DzL_clear u₀ ui v₀ vi z₀ zi u_inv v_inv z_inv

private noncomputable def Ucert : L3 := uvzi * U_p u₀ v₀ z₀
private noncomputable def Vcert : L3 := uvzi * V_p u₀ v₀ z₀
private noncomputable def Zcert : L3 := uvzi * Z_p u₀ v₀ z₀
private noncomputable def Rcert : L3 := uvzi * R_p u₀ v₀ z₀

private lemma Du_uvzi : Du uvzi = -uvzi := by
  dsimp [uvzi]; rw [Du_mul, Du_mul, Du_ui, Du_vi, Du_zi]; ring

private lemma Dv_uvzi : Dv uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dv_mul, Dv_mul, Dv_ui, Dv_vi, Dv_zi]; ring

private lemma Dz_uvzi : Dz uvzi = -uvzi := by
  dsimp [uvzi]; rw [Dz_mul, Dz_mul, Dz_ui, Dz_vi, Dz_zi]; ring

private lemma Du_U_num : Du (U_p u₀ v₀ z₀) = DuU_p u₀ v₀ z₀ := by
  dsimp [U_p, DuU_p]
  simp only [map_add, map_neg, Du_mul, D_sq Du Du_mul, Du_u0, Du_v0, Du_z0,
    D_ofNat_zero _ Du_one]
  ring

private lemma Dv_V_num : Dv (V_p u₀ v₀ z₀) = DvV_p u₀ v₀ z₀ := by
  dsimp [V_p, DvV_p]
  simp only [map_add, map_sub, map_neg, Dv_mul, D_sq Dv Dv_mul, Dv_u0, Dv_v0, Dv_z0,
    D_ofNat_zero _ Dv_one]
  ring

private lemma Dz_Z_num : Dz (Z_p u₀ v₀ z₀) = DzZ_p u₀ v₀ z₀ := by
  dsimp [Z_p, DzZ_p]
  simp only [map_sub, map_neg, Dz_mul, D_sq Dz Dz_mul, Dz_u0, Dz_v0, Dz_z0,
    D_ofNat_zero _ Dz_one]
  ring

private lemma eq1_cert : (14 : L3) - Du Ucert - Dv Vcert - Dz Zcert = Rcert := by
  have hU : Du Ucert = uvzi * (Du (U_p u₀ v₀ z₀) - U_p u₀ v₀ z₀) := by
    dsimp [Ucert]; rw [Du_mul, Du_uvzi]; ring
  have hV : Dv Vcert = uvzi * (Dv (V_p u₀ v₀ z₀) - V_p u₀ v₀ z₀) := by
    dsimp [Vcert]; rw [Dv_mul, Dv_uvzi]; ring
  have hZ : Dz Zcert = uvzi * (Dz (Z_p u₀ v₀ z₀) - Z_p u₀ v₀ z₀) := by
    dsimp [Zcert]; rw [Dz_mul, Dz_uvzi]; ring
  rw [hU, hV, hZ, Du_U_num, Dv_V_num, Dz_Z_num]
  dsimp [Rcert]
  apply eq_of_uvz_mul_eq
  calc
    uvz * (14 - uvzi * (DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - uvzi * (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
        uvzi * (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀))
      = (uvz * uvzi) * (-(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀)) + 14 * uvz := by ring
    _ = -(DuU_p u₀ v₀ z₀ - U_p u₀ v₀ z₀) - (DvV_p u₀ v₀ z₀ - V_p u₀ v₀ z₀) -
          (DzZ_p u₀ v₀ z₀ - Z_p u₀ v₀ z₀) + 14 * uvz := by rw [uvz_inv, one_mul]
    _ = R_p u₀ v₀ z₀ := poly_eq1 u₀ v₀ z₀
    _ = (uvz * uvzi) * R_p u₀ v₀ z₀ := by rw [uvz_inv, one_mul]
    _ = uvz * (uvzi * R_p u₀ v₀ z₀) := by ring

private lemma eq2_cert :
    (40 - Rcert) * lam + Rcert - 10 * lamX = Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam := by
  rw [Du_lam_eq, Dv_lam_eq, Dz_lam_eq, lam_eq, lamX_eq]
  dsimp [Ucert, Vcert, Zcert, Rcert]
  apply eq_of_uvz_sq_mul_eq
  calc
    uvz ^ 2 * ((40 - uvzi * R_p u₀ v₀ z₀) * (uvzi * lam_p u₀ v₀ z₀) + uvzi * R_p u₀ v₀ z₀ -
        10 * (uvzi * lamX_p u₀ v₀ z₀))
      = 40 * uvz * (uvz * uvzi) * lam_p u₀ v₀ z₀ - (uvz * uvzi) ^ 2 * R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ +
        uvz * (uvz * uvzi) * R_p u₀ v₀ z₀ - 10 * uvz * (uvz * uvzi) * lamX_p u₀ v₀ z₀ := by ring
    _ = 40 * uvz * lam_p u₀ v₀ z₀ - R_p u₀ v₀ z₀ * lam_p u₀ v₀ z₀ + uvz * R_p u₀ v₀ z₀ -
        10 * uvz * lamX_p u₀ v₀ z₀ := by rw [uvz_inv]; ring
    _ = U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀ := poly_eq2 u₀ v₀ z₀
    _ = (uvz * uvzi) ^ 2 * (U_p u₀ v₀ z₀ * DuL_p u₀ v₀ z₀ + V_p u₀ v₀ z₀ * DvL_p u₀ v₀ z₀ +
        Z_p u₀ v₀ z₀ * DzL_p u₀ v₀ z₀) := by rw [uvz_inv]; ring
    _ = uvz ^ 2 * (uvzi * U_p u₀ v₀ z₀ * (uvzi * DuL_p u₀ v₀ z₀) +
        uvzi * V_p u₀ v₀ z₀ * (uvzi * DvL_p u₀ v₀ z₀) +
        uvzi * Z_p u₀ v₀ z₀ * (uvzi * DzL_p u₀ v₀ z₀)) := by ring

private noncomputable def H1_summand (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) * Xterm n i j

private noncomputable def F_tel : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℤ) * period (Rcert * lam ^ n)

private lemma H1_summand_eq_tel (n : ℕ) : H1_summand n = F_tel (n + 1) - F_tel n := by
  cases n with
  | zero =>
    have h0 : H1_summand 0 = 14 := by simp [H1_summand, Xterm]
    have hpR : period Rcert = 14 := by
      rw [← eq1_cert, map_sub, map_sub, map_sub, period_Du, period_Dv, period_Dz]
      simp only [sub_zero]
      exact period_intCast 14
    simp [h0, F_tel, hpR]
  | succ m =>
    have hs : H1_summand (m + 1) =
        (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) -
        10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) := by
      rw [period_lam_pow (m + 1), period_lamX_lam_pow m]
      dsimp only [H1_summand]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    have htel : F_tel (m + 2) - F_tel (m + 1) =
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) := by
      dsimp only [F_tel]
      have hl : period (((m + 2 : ℕ) : L3) * Rcert * lam ^ (m + 1)) =
          ((m + 2 : ℕ) : ℤ) * period (Rcert * lam ^ (m + 1)) := by
        rw [mul_assoc, period_nat_mul]
      have hr : period (((m + 1 : ℕ) : L3) * Rcert * lam ^ m) =
          ((m + 1 : ℕ) : ℤ) * period (Rcert * lam ^ m) := by
        rw [mul_assoc, period_nat_mul]
      rw [← hl, ← hr, ← map_sub]
      congr 1
      rw [show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
      ring
    have hdiff :
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) -
        period ((((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) = 0 := by
      rw [← map_sub]
      have hpoly :
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
          (((m + 2 : ℕ) : L3) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m) =
          Du (Ucert * lam ^ (m + 1)) + Dv (Vcert * lam ^ (m + 1)) + Dz (Zcert * lam ^ (m + 1)) := by
        rw [D_mul_pow_succ Du Du_mul Ucert lam m, D_mul_pow_succ Dv Dv_mul Vcert lam m,
          D_mul_pow_succ Dz Dz_mul Zcert lam m]
        have h1' : Du Ucert + Dv Vcert + Dz Zcert = 14 - Rcert := by
          have := eq1_cert
          grind
        have h2' := eq2_cert
        have hm2 : ((m + 2 : ℕ) : L3) = ((m + 1 : ℕ) : L3) + 1 := by push_cast; ring
        rw [hm2]
        calc
          (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m -
              ((((m + 1 : ℕ) : L3) + 1) * Rcert * lam - ((m + 1 : ℕ) : L3) * Rcert) * lam ^ m)
            = ((14 - Rcert) * lam + ((m + 1 : ℕ) : L3) * ((40 - Rcert) * lam + Rcert - 10 * lamX)) * lam ^ m := by ring
          _ = ((Du Ucert + Dv Vcert + Dz Zcert) * lam +
                ((m + 1 : ℕ) : L3) * (Ucert * Du lam + Vcert * Dv lam + Zcert * Dz lam)) * lam ^ m := by
              rw [h1', h2']
          _ = (Du Ucert * lam + ((m + 1 : ℕ) : L3) * Ucert * Du lam) * lam ^ m +
              (Dv Vcert * lam + ((m + 1 : ℕ) : L3) * Vcert * Dv lam) * lam ^ m +
              (Dz Zcert * lam + ((m + 1 : ℕ) : L3) * Zcert * Dz lam) * lam ^ m := by ring
      rw [hpoly, map_add, map_add, period_Du, period_Dv, period_Dz]
      ring
    have hlhs : H1_summand (m + 1) =
        period (((40 * ((m + 1 : ℕ) : L3) + 14) * lam - 10 * ((m + 1 : ℕ) : L3) * lamX) * lam ^ m) := by
      rw [hs]
      have h40 : ((40 * ((m + 1 : ℕ) : ℤ) + 14 : ℤ) : L3) = 40 * ((m + 1 : ℕ) : L3) + 14 := by
        push_cast; rfl
      have h10 : ((10 * ((m + 1 : ℕ) : ℤ) : ℤ) : L3) = 10 * ((m + 1 : ℕ) : L3) := by
        push_cast; rfl
      have ha : (40 * ((m + 1 : ℕ) : ℤ) + 14) * period (lam ^ (m + 1)) =
          period ((40 * ((m + 1 : ℕ) : L3) + 14) * lam * lam ^ m) := by
        rw [← period_z_mul (40 * ((m + 1 : ℕ) : ℤ) + 14), h40,
          show lam ^ (m + 1) = lam * lam ^ m by rw [pow_succ']]
        exact congrArg period (by ring)
      have hb : 10 * (((m + 1 : ℕ) : ℤ) * period (lamX * lam ^ m)) =
          period (10 * ((m + 1 : ℕ) : L3) * lamX * lam ^ m) := by
        rw [← mul_assoc, ← period_z_mul (10 * ((m + 1 : ℕ) : ℤ)), h10]
        exact congrArg period (by ring)
      rw [ha, hb, ← map_sub]
      exact congrArg period (by ring)
    rw [hlhs, htel]
    linarith [hdiff]

end

theorem OMA.solution : OMA.R_mo_491655_R1_H2_R1.H1 := by
  intro N hN
  have hsum : ∑ n ∈ Finset.range N, H1_summand n = F_tel N := by
    simp_rw [H1_summand_eq_tel]
    rw [Finset.sum_range_sub F_tel N, F_tel]
    ring
  have hgoal : (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (40 * (n : ℤ) + 14 - 10 * ((i : ℤ) + j)) *
        ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i * 2 ^ (i + j) : ℕ) : ℤ)) =
      ∑ n ∈ Finset.range N, H1_summand n := rfl
  rw [hgoal, hsum]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact ⟨period (Rcert * lam ^ k), rfl⟩
