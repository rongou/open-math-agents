import OMAStatements.S_oeis_a192004
import Mathlib

namespace OMA.P_oeis_a192004

open OMA.S_oeis_a192004 Polynomial IntermediateField Classical

private noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private theorem zeta_isPrimitiveRoot {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (zeta m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

private theorem zeta_eq {n : ℕ} (hn : n ≠ 0) :
    zeta (2 * n) = Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [zeta]
  congr 1
  push_cast
  field_simp

private theorem zeta_trace (n : ℕ) (hn : 0 < n) :
    zeta (2 * n) + (zeta (2 * n))⁻¹ = ((2 * Real.cos (Real.pi / (n : ℝ)) : ℝ) : ℂ) := by
  simpa only [zeta_eq hn.ne', ← Complex.exp_neg, neg_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos] using
    (Complex.two_cos (((Real.pi / (n : ℝ) : ℝ) : ℂ))).symm

private theorem minpoly_cos {n : ℕ} (hn : 0 < n) :
    minpoly ℚ ((2 : ℝ) * Real.cos (Real.pi / (n : ℝ))) =
      minpoly ℚ (zeta (2 * n) + (zeta (2 * n))⁻¹) := by
  rw [zeta_trace n hn]
  exact (minpoly.algebraMap_eq (A := ℚ) Complex.ofReal_injective _).symm

private theorem zeta_nonreal {n : ℕ} (hn : 2 ≤ n) : (zeta (2 * n)).im ≠ 0 := by
  have hnR : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hnp : (0 : ℝ) < n := by linarith
  rw [zeta_eq (by omega), Complex.exp_ofReal_mul_I_im]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hnp)
    (by rw [div_lt_iff₀ hnp]; nlinarith [Real.pi_pos])).ne'

private theorem trace_minpoly_degree (z : ℂ) (hz : IsIntegral ℚ z) (hz0 : z ≠ 0)
    (ht : (z + z⁻¹).im = 0) (hnr : z.im ≠ 0) :
    (minpoly ℚ z).natDegree = 2 * (minpoly ℚ (z + z⁻¹)).natDegree := by
  classical
  let t := z + z⁻¹
  let K := ℚ⟮t⟯
  have htint : IsIntegral ℚ t := hz.add hz.inv
  let := adjoin.finiteDimensional htint
  have hreal : K ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange := by
    apply adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    refine ⟨t.re, ?_⟩
    change (t.re : ℂ) = t
    apply Complex.ext <;> simp [t, ht]
  have hnot : z ∉ K := by
    intro h
    obtain ⟨x, hx⟩ := hreal h
    have hh := congrArg Complex.im hx
    exact hnr (by simpa using hh.symm)
  have hzK : IsIntegral K z := hz.tower_top
  let q : K[X] := C 1 * X ^ 2 + C (-(AdjoinSimple.gen ℚ t)) * X + C 1
  have hqdegree : q.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hqmonic : q.Monic := by
    change q.leadingCoeff = 1
    exact leadingCoeff_quadratic one_ne_zero
  have hqroot : aeval z q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_C, aeval_X, map_one,
      map_neg, one_mul]
    dsimp [t]
    field_simp [hz0]
    ring
  have hdegree : (minpoly K z).natDegree = 2 := by
    apply le_antisymm
    · rw [← hqdegree]
      exact natDegree_le_natDegree (minpoly.min K z hqmonic hqroot)
    · apply (minpoly.two_le_natDegree_iff hzK).mpr
      rintro ⟨x, hx⟩
      apply hnot
      exact hx ▸ x.property
  have hKle : K ≤ ℚ⟮z⟯ := by
    apply adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact add_mem (mem_adjoin_simple_self ℚ z) (inv_mem (mem_adjoin_simple_self ℚ z))
  have heq : (K⟮z⟯).restrictScalars ℚ = ℚ⟮z⟯ :=
    (restrictScalars_adjoin_eq_sup (K := K) (S := ({z} : Set ℂ))).trans (sup_eq_right.mpr hKle)
  have hfin : Module.finrank ℚ K⟮z⟯ = (minpoly ℚ z).natDegree := by
    change Module.finrank ℚ ((K⟮z⟯).restrictScalars ℚ) = _
    rw [heq, adjoin.finrank hz]
  rw [← hfin, ← Module.finrank_mul_finrank ℚ K K⟮z⟯,
    adjoin.finrank htint, adjoin.finrank hzK, hdegree, mul_comm]

private noncomputable def rlift (d : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (d + 1), C (p.coeff j) * ((X ^ 2 + 1) ^ j * X ^ (d - j))

private theorem rlift_monic (d : ℕ) (p : ℚ[X]) (hd : p.natDegree = d) (hp : p.Monic) :
    (rlift d p).Monic ∧ (rlift d p).natDegree = 2 * d := by
  have hX2 : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hX2m : (X ^ 2 + 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 (by decide)
  have hterm_deg : ∀ j ∈ Finset.range (d + 1),
      (C (p.coeff j) * ((X ^ 2 + 1) ^ j * X ^ (d - j)) : ℚ[X]).natDegree ≤ d + j := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_mul_le).trans ?_
    have hpow : ((X ^ 2 + 1 : ℚ[X]) ^ j).natDegree ≤ 2 * j :=
      (natDegree_pow_le).trans (by rw [hX2, mul_comm])
    have hx : (X ^ (d - j) : ℚ[X]).natDegree ≤ d - j := natDegree_X_pow_le _
    omega
  have hle : (rlift d p).natDegree ≤ 2 * d := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hlt := Finset.mem_range.mp hj
    exact (hterm_deg j hj).trans (by omega)
  have hcoeff : (rlift d p).coeff (2 * d) = 1 := by
    unfold rlift
    rw [Finset.sum_range_succ, coeff_add]
    have hbelow : (∑ j ∈ Finset.range d, C (p.coeff j) * ((X ^ 2 + 1) ^ j * X ^ (d - j))).coeff
        (2 * d) = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < d := Finset.mem_range.mp hj
      exact coeff_eq_zero_of_natDegree_lt ((hterm_deg j (Finset.mem_range.mpr (by omega))).trans_lt (by omega))
    have htop : (C (p.coeff d) * ((X ^ 2 + 1) ^ d * X ^ (d - d))).coeff (2 * d) = 1 := by
      have hpd : p.coeff d = 1 := by rw [← hd]; exact hp.leadingCoeff
      rw [Nat.sub_self, pow_zero, mul_one, hpd, map_one, one_mul]
      have hdegd : ((X ^ 2 + 1 : ℚ[X]) ^ d).natDegree = 2 * d := by
        rw [hX2m.natDegree_pow d, hX2, mul_comm]
      rw [← hdegd, coeff_natDegree]
      exact (hX2m.pow d).leadingCoeff
    rw [hbelow, htop, zero_add]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one (2 * d) hle hcoeff, ?_⟩
  exact natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; norm_num)

private theorem rlift_eval {d : ℕ} {p : ℚ[X]} (hd : p.natDegree = d)
    {z : ℂ} (hz : z ≠ 0) :
    (rlift d p).eval₂ (algebraMap ℚ ℂ) z =
      z ^ d * p.eval₂ (algebraMap ℚ ℂ) (z + z⁻¹) := by
  unfold rlift
  rw [eval₂_finsetSum]
  have hp_eq : p.eval₂ (algebraMap ℚ ℂ) (z + z⁻¹) =
      ∑ j ∈ Finset.range (d + 1), algebraMap ℚ ℂ (p.coeff j) * (z + z⁻¹) ^ j :=
    eval₂_eq_sum_range' (algebraMap ℚ ℂ) (by omega : p.natDegree < d + 1) (z + z⁻¹)
  rw [hp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_one]
  have hid : z ^ d * (z + z⁻¹) ^ j = (z ^ 2 + 1) ^ j * z ^ (d - j) := by
    have hsplit : z ^ d = z ^ (d - j) * z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjd]
    have hzz : z * (z + z⁻¹) = z ^ 2 + 1 := by
      rw [mul_add, mul_inv_cancel₀ hz, sq]
    rw [hsplit, mul_assoc, ← mul_pow, hzz, mul_comm]
  rw [mul_left_comm (z ^ d) (algebraMap ℚ ℂ (p.coeff j)) ((z + z⁻¹) ^ j), hid]

private theorem omega_props :
    let ω := zeta 3
    ω ^ 3 = 1 ∧ ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 ∧
      ω + ω⁻¹ = -1 ∧ starRingEnd ℂ ω = ω ^ 2 := by
  have hprim : IsPrimitiveRoot (zeta 3) 3 := zeta_isPrimitiveRoot (by decide)
  have h3 : zeta 3 ^ 3 = 1 := hprim.pow_eq_one
  have h0 : zeta 3 ≠ 0 := hprim.ne_zero (by decide)
  have h1 : zeta 3 ≠ 1 := hprim.ne_one (by decide)
  have hquad : zeta 3 ^ 2 + zeta 3 + 1 = 0 := by
    have hfac : (zeta 3 - 1) * (zeta 3 ^ 2 + zeta 3 + 1) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
  have hinv : (zeta 3)⁻¹ = zeta 3 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have hsum : zeta 3 + (zeta 3)⁻¹ = -1 := by
    rw [hinv]
    linear_combination hquad
  have hconj : starRingEnd ℂ (zeta 3) = zeta 3 ^ 2 := by
    rw [← hinv]
    exact (Complex.inv_eq_conj (hprim.norm'_eq_one (by decide))).symm
  exact ⟨h3, h0, h1, hquad, hsum, hconj⟩

private theorem w_sq : zeta 3 ^ 2 = -1 - zeta 3 := by
  linear_combination omega_props.2.2.2.1

private theorem w_conj : starRingEnd ℂ (zeta 3) = -1 - zeta 3 := by
  rw [omega_props.2.2.2.2.2, w_sq]

private theorem a_isInt {n : ℕ} (hn : 2 ≤ n) : ∃ v : ℤ, a n = (v : ℚ) := by
  have hprim : IsPrimitiveRoot (zeta (2 * n)) (2 * n) := zeta_isPrimitiveRoot (by omega)
  have hz_int : IsIntegral ℤ (zeta (2 * n)) := hprim.isIntegral (by omega)
  have hzinv_int : IsIntegral ℤ (zeta (2 * n))⁻¹ := hprim.inv.isIntegral (by omega)
  have ht_int : IsIntegral ℤ (zeta (2 * n) + (zeta (2 * n))⁻¹) := hz_int.add hzinv_int
  have hmin : minpoly ℚ (zeta (2 * n) + (zeta (2 * n))⁻¹) =
      (minpoly ℤ (zeta (2 * n) + (zeta (2 * n))⁻¹)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ht_int
  refine ⟨((minpoly ℤ (zeta (2 * n) + (zeta (2 * n))⁻¹)).eval (-1) : ℤ), ?_⟩
  have h1 : (algebraMap ℤ ℚ) (-1) = (-1 : ℚ) := by simp
  have hev := eval_map_apply (algebraMap ℤ ℚ)
    (p := minpoly ℤ (zeta (2 * n) + (zeta (2 * n))⁻¹)) (-1)
  rw [h1] at hev
  unfold a
  rw [minpoly_cos (by omega), hmin, hev]
  simp

private theorem cyclotomic_bridge {n : ℕ} (hn : 2 ≤ n) :
    (cyclotomic (2 * n) ℂ).eval (zeta 3) =
      zeta 3 ^ ((2 * n).totient / 2) * ((a n : ℚ) : ℂ) := by
  have hprim : IsPrimitiveRoot (zeta (2 * n)) (2 * n) := zeta_isPrimitiveRoot (by omega)
  have hz_int : IsIntegral ℤ (zeta (2 * n)) := hprim.isIntegral (by omega)
  have hz_qint : IsIntegral ℚ (zeta (2 * n)) := hz_int.tower_top
  have htr : (zeta (2 * n) + (zeta (2 * n))⁻¹).im = 0 := by
    rw [zeta_trace n (by omega)]
    exact Complex.ofReal_im _
  have hdeg2 := trace_minpoly_degree (zeta (2 * n)) hz_qint (hprim.ne_zero (by omega)) htr (zeta_nonreal hn)
  rw [← cyclotomic_eq_minpoly_rat hprim (by omega), natDegree_cyclotomic] at hdeg2
  let p := minpoly ℚ (zeta (2 * n) + (zeta (2 * n))⁻¹)
  let d := (2 * n).totient / 2
  have heven : Even (2 * n).totient := Nat.totient_even (by omega)
  have hpd : p.natDegree = d := by
    dsimp [p, d]
    omega
  have hp_int : IsIntegral ℚ (zeta (2 * n) + (zeta (2 * n))⁻¹) := hz_qint.add hz_qint.inv
  obtain ⟨hmon, hdeg⟩ := rlift_monic d p hpd (minpoly.monic hp_int)
  have hroot : aeval (zeta (2 * n)) (rlift d p) = 0 := by
    change (rlift d p).eval₂ (algebraMap ℚ ℂ) (zeta (2 * n)) = 0
    rw [rlift_eval hpd (hprim.ne_zero (by omega))]
    change zeta (2 * n) ^ d * aeval (zeta (2 * n) + (zeta (2 * n))⁻¹) p = 0
    rw [minpoly.aeval, mul_zero]
  have hdvd : cyclotomic (2 * n) ℚ ∣ rlift d p := by
    rw [cyclotomic_eq_minpoly_rat hprim (by omega)]
    exact minpoly.dvd ℚ (zeta (2 * n)) hroot
  have hrlift : rlift d p = cyclotomic (2 * n) ℚ := by
    refine eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic (2 * n) ℚ) hmon hdvd ?_
    rw [hdeg, natDegree_cyclotomic]
    rcases heven with ⟨k, hk⟩
    dsimp [d]
    omega
  obtain ⟨_, hω0, _, _, hωsum, _⟩ := omega_props
  have heval := rlift_eval (d := d) (p := p) hpd hω0
  rw [hrlift] at heval
  have hC : (cyclotomic (2 * n) ℚ).eval₂ (algebraMap ℚ ℂ) (zeta 3) =
      (cyclotomic (2 * n) ℂ).eval (zeta 3) := by
    rw [← eval_map, map_cyclotomic]
  have hp_eval : p.eval₂ (algebraMap ℚ ℂ) (-1 : ℂ) = ((a n : ℚ) : ℂ) := by
    unfold a
    rw [minpoly_cos (by omega), eval₂_eq_eval_map]
    have h1 : (-1 : ℂ) = algebraMap ℚ ℂ (-1) := by simp
    rw [h1, eval_map_apply]
    simp
    rfl
  rw [hC, hωsum, hp_eval] at heval
  exact heval

private theorem a_double {n : ℕ} (hn : 2 ≤ n) : a (2 * n) = a n := by
  have hdvd : 2 ∣ 2 * n := dvd_mul_right 2 n
  have hexp : cyclotomic (2 * (2 * n)) ℂ = expand ℂ 2 (cyclotomic (2 * n) ℂ) := by
    rw [show 2 * (2 * n) = 2 * n * 2 by ring]
    exact (cyclotomic_expand_eq_cyclotomic Nat.prime_two hdvd ℂ).symm
  have hΦ2 : (cyclotomic (2 * (2 * n)) ℂ).eval (zeta 3) =
      (cyclotomic (2 * n) ℂ).eval (zeta 3 ^ 2) := by
    rw [hexp, expand_eval]
  have hconj : starRingEnd ℂ ((cyclotomic (2 * n) ℂ).eval (zeta 3)) =
      (cyclotomic (2 * n) ℂ).eval (zeta 3 ^ 2) := by
    have hcomp : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by
      ext c
      simp
    rw [← map_cyclotomic_int (2 * n) ℂ, eval_map, eval_map, hom_eval₂, hcomp, omega_props.2.2.2.2.2]
  have htot : (2 * (2 * n)).totient = 2 * (2 * n).totient :=
    Nat.totient_two_mul_of_even (even_two_mul n)
  have hd_eq : (2 * (2 * n)).totient / 2 = 2 * ((2 * n).totient / 2) := by
    have hev : Even (2 * n).totient := Nat.totient_even (by omega)
    rcases hev with ⟨k, hk⟩
    rw [htot, hk]
    omega
  have hleft := cyclotomic_bridge (n := 2 * n) (by omega)
  have hright := cyclotomic_bridge hn
  rw [hΦ2, ← hconj, hright, map_mul, map_pow, omega_props.2.2.2.2.2] at hleft
  have hreal : starRingEnd ℂ ((a n : ℚ) : ℂ) = ((a n : ℚ) : ℂ) := by simp
  rw [hreal, hd_eq, pow_mul] at hleft
  have hpow0 : (zeta 3 ^ 2) ^ ((2 * n).totient / 2) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ omega_props.2.1)
  exact (Rat.cast_injective (mul_left_cancel₀ hpow0 hleft)).symm

private def IsEis (z : ℂ) : Prop := ∃ x y : ℤ, z = x + y * zeta 3

private theorem isEis_int (c : ℤ) : IsEis (c : ℂ) := ⟨c, 0, by simp⟩

private theorem isEis_omega : IsEis (zeta 3) := ⟨0, 1, by simp⟩

private theorem isEis_add {u v : ℂ} (hu : IsEis u) (hv : IsEis v) : IsEis (u + v) := by
  rcases hu with ⟨x1, y1, rfl⟩
  rcases hv with ⟨x2, y2, rfl⟩
  refine ⟨x1 + x2, y1 + y2, ?_⟩
  push_cast
  ring

private theorem isEis_sub {u v : ℂ} (hu : IsEis u) (hv : IsEis v) : IsEis (u - v) := by
  rcases hu with ⟨x1, y1, rfl⟩
  rcases hv with ⟨x2, y2, rfl⟩
  refine ⟨x1 - x2, y1 - y2, ?_⟩
  push_cast
  ring

private theorem isEis_mul {u v : ℂ} (hu : IsEis u) (hv : IsEis v) : IsEis (u * v) := by
  rcases hu with ⟨x1, y1, rfl⟩
  rcases hv with ⟨x2, y2, rfl⟩
  refine ⟨x1 * x2 - y1 * y2, x1 * y2 + y1 * x2 - y1 * y2, ?_⟩
  push_cast
  linear_combination (y1 * y2 : ℂ) * w_sq

private theorem isEis_eval_int (p : ℤ[X]) : IsEis (p.eval₂ (algebraMap ℤ ℂ) (zeta 3)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [eval₂_add]
    exact isEis_add ihp ihq
  | monomial n c =>
    rw [eval₂_monomial]
    have hpow : ∀ k : ℕ, IsEis (zeta 3 ^ k) := by
      intro k
      induction k with
      | zero => simpa using isEis_int 1
      | succ k ih => rw [pow_succ]; exact isEis_mul ih isEis_omega
    exact isEis_mul (isEis_int c) (hpow n)

private theorem isEis_normSq {z : ℂ} (hz : IsEis z) :
    ∃ m : ℕ, z * starRingEnd ℂ z = (m : ℂ) := by
  rcases hz with ⟨x, y, rfl⟩
  have hpos : (0 : ℤ) ≤ x ^ 2 - x * y + y ^ 2 := by nlinarith
  refine ⟨(x ^ 2 - x * y + y ^ 2).toNat, ?_⟩
  have hto : ((x ^ 2 - x * y + y ^ 2).toNat : ℤ) = x ^ 2 - x * y + y ^ 2 :=
    Int.toNat_of_nonneg hpos
  rw [← Int.cast_natCast (R := ℂ), hto]
  simp only [map_add, map_mul, map_intCast, w_conj]
  push_cast
  linear_combination -(y ^ 2 : ℂ) * w_sq

private theorem a_three_not_dvd {n : ℕ} (hn : 2 ≤ n) (h3 : ¬ 3 ∣ n) :
    a n = (if ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k then -1 else 1) := by
  obtain ⟨v, hv⟩ := a_isInt hn
  have h3_2n : ¬ 3 ∣ 2 * n := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h2 | hn3
    · omega
    · exact h3 hn3
  have hprod_eq := congrArg (eval (zeta 3)) (prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 2 * n) ℂ)
  rw [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hprod_eq
  have hmod : (2 * n) % 3 = 1 ∨ (2 * n) % 3 = 2 := by omega
  have hpow_norm : (zeta 3 ^ (2 * n) - 1) * starRingEnd ℂ (zeta 3 ^ (2 * n) - 1) = 3 := by
    have hdiv : zeta 3 ^ (2 * n) = zeta 3 ^ ((2 * n) % 3) := by
      conv_lhs => rw [← Nat.div_add_mod (2 * n) 3, pow_add, pow_mul, omega_props.1, one_pow, one_mul]
    rw [hdiv]
    rcases hmod with hm | hm <;> rw [hm]
    · simp only [pow_one, map_sub, map_one, w_conj]
      linear_combination -omega_props.2.2.2.1
    · simp only [map_sub, map_pow, map_one, w_conj]
      linear_combination (zeta 3 ^ 2 + zeta 3 - 3 : ℂ) * omega_props.2.2.2.1
  have hphi1_norm : (zeta 3 - 1) * starRingEnd ℂ (zeta 3 - 1) = 3 := by
    simp only [map_sub, map_one, w_conj]
    linear_combination -omega_props.2.2.2.1
  have hcyc_norm : ∀ k, ∃ m : ℕ,
      (cyclotomic k ℂ).eval (zeta 3) * starRingEnd ℂ ((cyclotomic k ℂ).eval (zeta 3)) = (m : ℂ) := by
    intro k
    have hC : (cyclotomic k ℂ).eval (zeta 3) = (cyclotomic k ℤ).eval₂ (algebraMap ℤ ℂ) (zeta 3) := by
      rw [← map_cyclotomic_int k ℂ, eval_map]
      rfl
    rw [hC]
    exact isEis_normSq (isEis_eval_int (cyclotomic k ℤ))
  choose mf hmf using hcyc_norm
  have h1mem : 1 ∈ (2 * n).divisors := Nat.one_mem_divisors.mpr (by omega)
  have h2nmem : 2 * n ∈ (2 * n).divisors.erase 1 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩⟩
  have hprod_norm :
      (∏ k ∈ (2 * n).divisors, (cyclotomic k ℂ).eval (zeta 3)) *
        starRingEnd ℂ (∏ k ∈ (2 * n).divisors, (cyclotomic k ℂ).eval (zeta 3)) =
      3 * ∏ k ∈ (2 * n).divisors.erase 1, (mf k : ℂ) := by
    rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ h1mem]
    have hc1 : (cyclotomic 1 ℂ).eval (zeta 3) = zeta 3 - 1 := by simp [cyclotomic_one]
    rw [hc1, hphi1_norm]
    congr 1
    refine Finset.prod_congr rfl fun k _ => hmf k
  rw [hprod_eq, hpow_norm] at hprod_norm
  have hmul_one : (3 : ℂ) * (∏ k ∈ (2 * n).divisors.erase 1, (mf k : ℂ)) = 3 * 1 := by
    rw [← hprod_norm, mul_one]
  have hprod1_C : ∏ k ∈ (2 * n).divisors.erase 1, (mf k : ℂ) = 1 :=
    mul_left_cancel₀ (by norm_num) hmul_one
  have hprod1 : ∏ k ∈ (2 * n).divisors.erase 1, mf k = 1 := by
    exact_mod_cast hprod1_C
  have hmf_dvd : mf (2 * n) ∣ 1 := by
    rw [← hprod1]
    exact Finset.dvd_prod_of_mem mf h2nmem
  have hmf_one : mf (2 * n) = 1 := Nat.dvd_one.mp hmf_dvd
  have hnorm_v : ((v * v : ℤ) : ℂ) = 1 := by
    have hnorm := hmf (2 * n)
    rw [hmf_one, Nat.cast_one, cyclotomic_bridge hn, hv] at hnorm
    have hconjd : starRingEnd ℂ (zeta 3 ^ ((2 * n).totient / 2)) * zeta 3 ^ ((2 * n).totient / 2) = 1 := by
      rw [map_pow, ← mul_pow, mul_comm,
        ← Complex.inv_eq_conj ((zeta_isPrimitiveRoot (by decide : 0 < 3)).norm'_eq_one (by decide)),
        mul_inv_cancel₀ omega_props.2.1, one_pow]
    have hvconj : starRingEnd ℂ ((v : ℚ) : ℂ) = (v : ℂ) := by simp
    rw [map_mul, hvconj] at hnorm
    have hnorm' : (v : ℂ) * (v : ℂ) *
        (starRingEnd ℂ (zeta 3 ^ ((2 * n).totient / 2)) * zeta 3 ^ ((2 * n).totient / 2)) = 1 := by
      have hnorm1 : zeta 3 ^ ((2 * n).totient / 2) * (v : ℂ) *
          (starRingEnd ℂ (zeta 3 ^ ((2 * n).totient / 2)) * (v : ℂ)) = 1 := by
        simpa using hnorm
      linear_combination hnorm1
    rw [hconjd, mul_one] at hnorm'
    simpa using hnorm'
  have hv_sq : v * v = 1 := by exact_mod_cast hnorm_v
  have hv_pm : v = 1 ∨ v = -1 := mul_self_eq_one_iff.mp hv_sq
  let e : ℤ := (cyclotomic (2 * n) ℤ).eval 1
  have hdiv3 : (3 : ℤ) ∣ v - e := by
    obtain ⟨q1, hq1⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := cyclotomic (2 * n) ℤ)
    obtain ⟨q2, hq2⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := (X : ℤ[X]) ^ ((2 * n).totient / 2))
    have hq1_c := congrArg (eval₂ (algebraMap ℤ ℂ) (zeta 3)) hq1
    have hq2_c := congrArg (eval₂ (algebraMap ℤ ℂ) (zeta 3)) hq2
    simp only [eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, eval₂_pow, eval_pow, eval_X, one_pow] at hq1_c hq2_c
    have hcyc_eq : (cyclotomic (2 * n) ℤ).eval₂ (algebraMap ℤ ℂ) (zeta 3) =
        (cyclotomic (2 * n) ℂ).eval (zeta 3) := by
      rw [← map_cyclotomic_int (2 * n) ℂ, eval_map]
      rfl
    rw [hcyc_eq, cyclotomic_bridge hn, hv] at hq1_c
    have hq1_c' : zeta 3 ^ ((2 * n).totient / 2) * (v : ℂ) - (e : ℂ) =
        (zeta 3 - 1) * q1.eval₂ (algebraMap ℤ ℂ) (zeta 3) := by
      simpa using hq1_c
    have hq2_c' : zeta 3 ^ ((2 * n).totient / 2) - 1 =
        (zeta 3 - 1) * q2.eval₂ (algebraMap ℤ ℂ) (zeta 3) := by
      simpa using hq2_c
    have hdiff : ((v - e : ℤ) : ℂ) = (zeta 3 - 1) *
        (q1.eval₂ (algebraMap ℤ ℂ) (zeta 3) - (v : ℂ) * q2.eval₂ (algebraMap ℤ ℂ) (zeta 3)) := by
      push_cast
      linear_combination hq1_c' - (v : ℂ) * hq2_c'
    have hr_eis : IsEis (q1.eval₂ (algebraMap ℤ ℂ) (zeta 3) - (v : ℂ) * q2.eval₂ (algebraMap ℤ ℂ) (zeta 3)) :=
      isEis_sub (isEis_eval_int q1) (isEis_mul (isEis_int v) (isEis_eval_int q2))
    obtain ⟨mr, hmr⟩ := isEis_normSq hr_eis
    have hns : ((v - e : ℤ) : ℂ) * starRingEnd ℂ ((v - e : ℤ) : ℂ) = 3 * (mr : ℂ) := by
      rw [hdiff, map_mul, mul_mul_mul_comm, hphi1_norm, hmr]
    have hreal : starRingEnd ℂ ((v - e : ℤ) : ℂ) = ((v - e : ℤ) : ℂ) := by simp
    rw [hreal] at hns
    have hnsZ : (v - e) * (v - e) = 3 * (mr : ℤ) := by exact_mod_cast hns
    have hdvd_sq : (3 : ℤ) ∣ (v - e) ^ 2 := ⟨mr, by linear_combination hnsZ⟩
    exact Int.prime_three.dvd_of_dvd_pow hdvd_sq
  split_ifs with hpow2
  · rcases hpow2 with ⟨k, hk, rfl⟩
    have he2 : e = 2 := by
      dsimp [e]
      have h2k : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rw [h2k]
      simp [eval_one_cyclotomic_prime_pow (R := ℤ) (p := 2) k]
    rw [he2] at hdiv3
    rcases hv_pm with rfl | rfl
    · omega
    · rw [hv]; rfl
  · have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * n := by
      intro p hp k hpk
      have hp2 : p ∣ 2 * n := hpk ▸ dvd_pow_self p (by
        intro hk0
        rw [hk0, pow_zero] at hpk
        omega)
      have hd2 : 2 ∣ p ^ k := hpk.symm ▸ dvd_mul_right 2 n
      have hp_eq2 : p = 2 :=
        ((hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow hd2)).resolve_left (by decide)).symm
      subst hp_eq2
      rcases k with _ | k
      · simp at hpk; omega
      · exact hpow2 ⟨k, by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          simp at hpk
          omega, by rw [pow_succ'] at hpk; omega⟩
    have he1 : e = 1 := eval_one_cyclotomic_not_prime_pow (R := ℤ) hnotpp
    rw [he1] at hdiv3
    rcases hv_pm with rfl | rfl
    · rw [hv]; rfl
    · omega

private theorem a_three_mul_odd {n : ℕ} (hn : 3 < n) (hodd : Odd n) (h3 : 3 ∣ n) : a n = 1 := by
  obtain ⟨m, rfl⟩ := h3
  have hm3 : 3 ≤ m := by
    have : m ≠ 0 := by rintro rfl; omega
    have : m ≠ 1 := by rintro rfl; omega
    have : m ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
    omega
  have hm_odd : Odd m := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨(m - 1) / 2, by omega⟩
  have h2n_eq : 2 * (3 * m) = 2 * m * 3 := by ring
  by_cases h3m : 3 ∣ m
  · have h3_2m : 3 ∣ 2 * m := dvd_mul_of_dvd_right h3m 2
    have hexp := cyclotomic_expand_eq_cyclotomic Nat.prime_three h3_2m ℂ
    rw [← h2n_eq] at hexp
    have heval := congrArg (eval (zeta 3)) hexp
    rw [expand_eval, omega_props.1] at heval
    have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * m := by
      intro p hp k hpk
      have hd2 : 2 ∣ p ^ k := hpk.symm ▸ dvd_mul_right 2 m
      have hd3 : 3 ∣ p ^ k := hpk.symm ▸ h3_2m
      have hp2 : p = 2 :=
        ((hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow hd2)).resolve_left (by decide)).symm
      have hp3 : p = 3 :=
        ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd3)).resolve_left (by decide)).symm
      omega
    have he1 : (cyclotomic (2 * m) ℂ).eval 1 = 1 := eval_one_cyclotomic_not_prime_pow hnotpp
    rw [he1] at heval
    have htot : (2 * (3 * m)).totient = 3 * (2 * m).totient := by
      rw [show 2 * (3 * m) = 3 * (2 * m) by ring]
      exact Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3_2m
    have heven : Even (2 * m).totient := Nat.totient_even (by omega)
    have hd_eq : (2 * (3 * m)).totient / 2 = 3 * ((2 * m).totient / 2) := by
      rcases heven with ⟨k, hk⟩
      rw [htot, hk]
      omega
    have hbr := cyclotomic_bridge (n := 3 * m) (by omega)
    rw [← heval, hd_eq, pow_mul, omega_props.1, one_pow, one_mul] at hbr
    exact_mod_cast hbr.symm
  · have hm5 : 5 ≤ m := by
      have : m ≠ 3 := fun h => h3m (by rw [h])
      have : m ≠ 4 := by rintro rfl; obtain ⟨k, hk⟩ := hm_odd; omega
      omega
    have ham_stmt := a_three_not_dvd (n := m) (by omega) h3m
    have hnot_pow2 : ¬ ∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k := by
      rintro ⟨k, hk, hmk⟩
      rcases k with _ | k
      · omega
      · rw [pow_succ'] at hmk
        obtain ⟨t, ht⟩ := hm_odd
        omega
    rw [if_neg hnot_pow2] at ham_stmt
    have h3_2m : ¬ 3 ∣ 2 * m := by
      intro h
      rcases Nat.prime_three.dvd_mul.mp h with h2 | hm3
      · omega
      · exact h3m hm3
    have hexp := cyclotomic_expand_eq_cyclotomic_mul Nat.prime_three h3_2m ℂ
    rw [← h2n_eq] at hexp
    have heval := congrArg (eval (zeta 3)) hexp
    rw [expand_eval, eval_mul, omega_props.1] at heval
    have hnotpp : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 2 * m := by
      intro p hp k hpk
      have hd2 : 2 ∣ p ^ k := hpk.symm ▸ dvd_mul_right 2 m
      have hp2 : p = 2 :=
        ((hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow hd2)).resolve_left (by decide)).symm
      subst hp2
      rcases k with _ | _ | k
      · simp at hpk; omega
      · simp at hpk; omega
      · exact hnot_pow2 ⟨k + 1, by omega, by rw [pow_succ'] at hpk; omega⟩
    have he1 : (cyclotomic (2 * m) ℂ).eval 1 = 1 := eval_one_cyclotomic_not_prime_pow hnotpp
    rw [he1] at heval
    have hcop : Nat.Coprime (2 * m) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3_2m).symm
    have htot : (2 * (3 * m)).totient = 2 * (2 * m).totient := by
      rw [h2n_eq, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three]
      ring
    have heven : Even (2 * m).totient := Nat.totient_even (by omega)
    have hd_eq : (2 * (3 * m)).totient / 2 = 2 * ((2 * m).totient / 2) := by
      rcases heven with ⟨k, hk⟩
      rw [htot, hk]
      omega
    have hbr1 := cyclotomic_bridge (n := 3 * m) (by omega)
    have hbr2 := cyclotomic_bridge (n := m) (by omega)
    rw [ham_stmt, Rat.cast_one, mul_one] at hbr2
    rw [hbr1, hbr2, hd_eq] at heval
    have hpow3 : zeta 3 ^ (2 * ((2 * m).totient / 2)) * zeta 3 ^ ((2 * m).totient / 2) = 1 := by
      rw [← pow_add, show 2 * ((2 * m).totient / 2) + (2 * m).totient / 2 =
        3 * ((2 * m).totient / 2) by ring, pow_mul, omega_props.1, one_pow]
    have ha_eq : ((a (3 * m) : ℚ) : ℂ) = 1 := by
      calc ((a (3 * m) : ℚ) : ℂ)
          = (zeta 3 ^ (2 * ((2 * m).totient / 2)) * (a (3 * m) : ℂ)) *
              zeta 3 ^ ((2 * m).totient / 2) := by
                rw [mul_right_comm, hpow3, one_mul]
        _ = 1 := heval.symm
    exact_mod_cast ha_eq

/-- When `2 * cos (π / n)` is a rational `q`, its minimal polynomial is `X - q`. -/
private theorem a_rat (n : ℕ) (q : ℚ) (h : (2 : ℝ) * Real.cos (Real.pi / (n : ℝ)) = q) :
    a n = -1 - q := by
  unfold a
  rw [h, ← minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C q) (by simp)
    (monic_X_sub_C q)]
  simp

private theorem a_one : a 1 = 1 := by
  rw [a_rat 1 (-2) (by simp [Real.cos_pi])]
  norm_num

private theorem a_two : a 2 = -1 := by
  rw [a_rat 2 0 (by simp [Real.cos_pi_div_two])]
  norm_num

private theorem a_three : a 3 = -2 := by
  rw [a_rat 3 1 (by simp [Real.cos_pi_div_three])]
  norm_num

theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    a n = if (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) then -1
          else if (∃ k : ℕ, n = 3 * 2 ^ k) then -2
          else 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [a_one]
    have h1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ 1 = 2 ^ k := by
      rintro ⟨k, hk, h⟩
      rcases k with _ | k <;> simp [pow_succ] at *
      omega
    have h2 : ¬ ∃ k : ℕ, 1 = 3 * 2 ^ k := by
      rintro ⟨k, h⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    simp only [if_neg h1, if_neg h2]
  · by_cases h2 : n = 2
    · subst h2
      rw [a_two]
      have h : ∃ k : ℕ, 1 ≤ k ∧ 2 = 2 ^ k := ⟨1, by norm_num, by norm_num⟩
      simp only [if_pos h]
    · by_cases h3 : n = 3
      · subst h3
        rw [a_three]
        have hnot1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ 3 = 2 ^ k := by
          rintro ⟨k, hk, h⟩
          rcases k with _ | _ | k
          · omega
          · norm_num at h
          · have : 4 ≤ 2 ^ (k + 2) := by
              rw [add_comm, pow_add]
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega
            omega
        have hyes2 : ∃ k : ℕ, 3 = 3 * 2 ^ k := ⟨0, by norm_num⟩
        simp only [if_neg hnot1, if_pos hyes2]
      · have hn4 : 4 ≤ n := by omega
        by_cases heven : Even n
        · rcases heven with ⟨m, hm⟩
          have hm2 : 2 ≤ m := by omega
          have hnm : n = 2 * m := by omega
          rw [hnm, a_double hm2]
          have ihm := ih m (by omega) (by omega)
          have hpow_iff : (∃ k : ℕ, 1 ≤ k ∧ 2 * m = 2 ^ k) ↔ (∃ k : ℕ, 1 ≤ k ∧ m = 2 ^ k) := by
            constructor
            · rintro ⟨k, _, hk⟩
              rcases k with _ | _ | k
              · simp at hk
              · simp at hk; omega
              · exact ⟨k + 1, by omega, by rw [pow_succ'] at hk; omega⟩
            · rintro ⟨k, hk, rfl⟩
              exact ⟨k + 1, by omega, by rw [pow_succ']⟩
          have h3pow_iff : (∃ k : ℕ, 2 * m = 3 * 2 ^ k) ↔ (∃ k : ℕ, m = 3 * 2 ^ k) := by
            constructor
            · rintro ⟨k, hk⟩
              rcases k with _ | k
              · simp at hk; omega
              · exact ⟨k, by rw [pow_succ'] at hk; omega⟩
            · rintro ⟨k, rfl⟩
              exact ⟨k + 1, by rw [pow_succ']; ring⟩
          simp only [hpow_iff, h3pow_iff]
          exact ihm
        · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
          have hnot1 : ¬ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
            rintro ⟨k, hk, rfl⟩
            rcases k with _ | k
            · omega
            · rw [pow_succ'] at hodd
              obtain ⟨t, ht⟩ := hodd
              omega
          have hnot2 : ¬ ∃ k : ℕ, n = 3 * 2 ^ k := by
            rintro ⟨k, rfl⟩
            rcases k with _ | k
            · omega
            · rw [pow_succ'] at hodd
              obtain ⟨t, ht⟩ := hodd
              omega
          simp only [if_neg hnot1, if_neg hnot2]
          by_cases hdvd3 : 3 ∣ n
          · exact a_three_mul_odd (by omega) hodd hdvd3
          · have hst := a_three_not_dvd (by omega) hdvd3
            simpa [hnot1] using hst

end OMA.P_oeis_a192004

theorem OMA.solution : type_of% @OMA.S_oeis_a192004.main := OMA.P_oeis_a192004.main_proof
