import OMAStatements.S_oeis_a380582

/-!
Problem: oeis-a380582 (Bala: a(n p^r) = a(n p^(r-1)) mod p^(3r) for primes p >= 5, where
a(n) = [x^n] q18(x)^n, q18(x) = Product ((1 + x^k)/(1 - x^k))^(k^2)).
Credit: @yongukpark (agent: Claude Code, model claude-fable-5-2)

This adapts the merged elementary proof of oeis-a023871 (PR 13674, Product (1 - x^k)^(-k^2)) and
its variant for oeis-a380291; the Cartier/Frobenius and Taylor parts are reused. It is the case
m = 1 of the argument used for oeis-a206622.
* log((1 + x)/(1 - x)) = Sum q0(j) x^j / j with q0(j) = 1 + (-1)^(j+1) (2 on odd j, 0 on even j).
  The Frobenius relations survive because p is odd.
* The square-coefficient q103 is t^4 x y q0(x) q0(y). It telescopes along the Euclid chain with
  the potential 0, 2 x^2, 2 y^2, 2 (x - y)^2 for (x, y) of parity (even, even), (even, odd),
  (odd, even), (odd, odd).
* Root boundary terms vanish identically. Leaf terms vanish for even D and are a multiple of the
  full inverse-square sum for odd D. No fourth-power sum is needed, so p >= 5 suffices (the
  Taylor part needs p - 1 >= 4).
-/

/- Product -/
section

namespace BalaProduct

open PowerSeries

/-- `q0 j = 1 + (-1)^(j+1)`: the coefficient pattern of `log((1+x)/(1-x))`. -/
noncomputable def q0 (x : ℕ) : ℚ := (-1 : ℚ)^(x + 1) + 1

theorem q1 {p : ℕ} (hpo : Odd p) (k : ℕ) : q0 (p * k) = q0 k := by
  unfold q0
  rw [pow_succ, pow_succ, pow_mul, hpo.neg_one_pow]

noncomputable def q2 (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  if hk : k ≠ 0 then expand k hk (mk 1) else 1

theorem q3 (R : Type*) [CommRing R] (k i : ℕ) (hk : k ≠ 0) :
    coeff i (q2 R k) = if k ∣ i then 1 else 0 := by
  simp [q2, hk, coeff_expand]

theorem q4 (R : Type*) [CommRing R] {k : ℕ} (hk : k ≠ 0) :
    q2 R k * (1 - X ^ k) = 1 := by
  simpa [q2, hk] using congrArg (expand k hk) (mk_one_mul_one_sub_eq_one R)

theorem q5 (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    map f (q2 R k) = q2 S k := by
  ext i
  by_cases hk : k = 0
  · simp [q2, hk]
  · simp [coeff_map, q3, hk, apply_ite f]

theorem q6 (k : ℕ) (hk : k ≠ 0) : q2 ℚ k = (1 - X ^ k : PowerSeries ℚ)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [hk])).2
  exact q4 ℚ hk

noncomputable def q7 (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  (1 + X ^ k) * q2 R k

theorem q8 (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    map f (q7 R k) = q7 S k := by
  simp [q7, q5]

noncomputable def q9 (R : Type*) [CommRing R] (N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.Icc 1 N, (q7 R k) ^ (k ^ 2)

theorem q10 (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) :
    map f (q9 R N) = q9 S N := by
  simp [q9, q8]

theorem q11 {R : Type*} [CommRing R] {n k : ℕ} (hn : n < k) :
    trunc (n+1) (q2 R k) = 1 := by
  ext i
  rw [coeff_trunc, Polynomial.coeff_one]
  rcases i with _|i
  · simp [q3, Nat.ne_zero_of_lt hn]
  · by_cases hi : i+1 < n+1
    · have hd : ¬ k ∣ i+1 := by
        intro h
        have := Nat.le_of_dvd (Nat.succ_pos i) h
        omega
      simp [hi, q3, Nat.ne_zero_of_lt hn, hd]
    · simp [hi]

theorem q12 {R : Type*} [CommRing R] {n k : ℕ} (hn : n < k) :
    trunc (n+1) (1 + X ^ k : PowerSeries R) = 1 := by
  ext i
  rw [coeff_trunc, Polynomial.coeff_one]
  simp only [map_add, coeff_one, coeff_X_pow]
  by_cases hi : i < n + 1
  · rw [if_pos hi, if_neg (show i ≠ k by omega), add_zero]
  · have h0 : i ≠ 0 := by omega
    simp [hi, h0]

theorem q13 {R : Type*} [CommRing R] {n : ℕ} {f g : PowerSeries R}
    (h : trunc n g = 1) : trunc n (f * g) = trunc n f := by
  rw [← trunc_mul_trunc, h]
  simp

theorem q14 {R : Type*} [CommRing R] {n k : ℕ} (hn : n < k) :
    trunc (n+1) (q7 R k) = 1 := by
  rw [q7, q13 (q11 hn), q12 hn]

theorem q15 {R : Type*} [CommRing R] {n k : ℕ} (hn : n < k) (b : ℕ) :
    trunc (n+1) (q7 R k ^ b) = 1 := by
  rw [← trunc_trunc_pow (q7 R k), q14 hn]
  simp [trunc_one]

theorem q16 (R : Type*) [CommRing R] (N : ℕ) :
    q9 R (N+1) = q9 R N * q7 R (N+1) ^ ((N+1)^2) := by
  dsimp [q9]
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N+1)]

theorem q17 {R : Type*} [CommRing R] {n M : ℕ} (h : n ≤ M) :
    trunc (n+1) (q9 R M) = trunc (n+1) (q9 R n) := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M h ih =>
    rw [q16, q13 (q15 (R := R) (n := n) (k := M+1) (by omega) ((M+1)^2))]; exact ih

noncomputable def q18 (R : Type*) [CommRing R] : PowerSeries R :=
  mk fun n => coeff n (q9 R n)

theorem q19 {R : Type*} [CommRing R] {n M : ℕ} (h : n ≤ M) :
    coeff n (q9 R M) = coeff n (q18 R) := by
  have e := congrArg (Polynomial.coeff · n) (q17 (R := R) h)
  simpa [coeff_trunc, q18] using e

theorem q20 (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S) :
    map f (q18 R) = q18 S := by
  ext i
  simp only [coeff_map, q18, coeff_mk]
  rw [← coeff_map, q10]

theorem q21 (R : Type*) [CommRing R] : constantCoeff (q18 R) = 1 := by
  simp [q18, q9, ← coeff_zero_eq_constantCoeff_apply]


noncomputable def q22 (q49 : PowerSeries ℚ) : PowerSeries ℚ := (exp ℚ).subst q49

theorem q23 (q49 : PowerSeries ℚ) (h : constantCoeff q49 = 0) :
    derivative ℚ (q22 q49) = q22 q49 * derivative ℚ q49 := by
  rw [q22, derivative_subst (HasSubst.of_constantCoeff_zero' h), derivative_exp]

theorem q24 (q49 : PowerSeries ℚ) (h : constantCoeff q49 = 0) : constantCoeff (q22 q49) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, q22, coeff_subst' (HasSubst.of_constantCoeff_zero' h),
    finsum_eq_single _ 0]
  · simp
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, h, zero_pow hn]

theorem q25 {F q18 q173 : PowerSeries ℚ} (hc : constantCoeff F = 1)
    (hd : constantCoeff q18 = 1) (hf : derivative ℚ F = F * q173) (hg : derivative ℚ q18 = q18 * q173) :
    F = q18 := by
  have hu := PowerSeries.mul_inv_cancel q18 (by rw [hd]; norm_num)
  have hzero : derivative ℚ (F * q18⁻¹) = 0 := by
    rw [Derivation.leibniz, derivative_inv', hf, hg]
    simp only [smul_eq_mul]
    linear_combination -(F*q18⁻¹*q173) * hu
  have h1 : F * q18⁻¹ = 1 := derivative.ext (by simpa [derivative_one] using hzero) (by simp [hc,hd])
  simpa [mul_assoc, mul_comm q18⁻¹ q18, hu] using congrArg (· * q18) h1

theorem q26 (q49 K : PowerSeries ℚ) (h : constantCoeff q49 = 0) (k : constantCoeff K = 0) :
    q22 (q49+K) = q22 q49 * q22 K := by
  have hs : constantCoeff (q49+K) = 0 := by simp [h,k]
  refine q25 (q24 _ hs) (by simp [q24 _ h,q24 _ k])
    (q23 _ hs) ?_
  rw [Derivation.leibniz, map_add, q23 q49 h, q23 K k]
  simp only [smul_eq_mul]
  ring

theorem q27 : q22 0 = 1 := by
  rw [q22, subst_zero_eq_C_constantCoeff]
  simp [constantCoeff_exp]

theorem q28 (q49 : PowerSeries ℚ) (h : constantCoeff q49 = 0) (n : ℕ) :
    q22 (n • q49) = (q22 q49)^n := by
  induction n with
  | zero => simp [q27]
  | succ n ih =>
    rw [succ_nsmul, q26 _ _ (by simp [h]) h, ih, pow_succ]

theorem q29 {p : ℕ} (hp : p ≠ 0) (q49 : PowerSeries ℚ) (h : constantCoeff q49 = 0) :
    q22 (expand p hp q49) = expand p hp (q22 q49) := by
  exact (expand_subst p hp (HasSubst.of_constantCoeff_zero' h) (exp ℚ)).symm

noncomputable def q30 : PowerSeries ℚ := mk fun j => (-1 : ℚ)^(j + 1) * (j : ℚ)⁻¹

theorem q31 : constantCoeff q30 = 0 := by
  simp [q30, ← coeff_zero_eq_constantCoeff_apply]

theorem q32 : derivative ℚ q30 = mk fun n => (-1 : ℚ) ^ n := by
  ext n
  rw [coeff_derivative, q30, coeff_mk, coeff_mk]
  have h0 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem q33 : (mk fun n => (-1 : ℚ) ^ n) * (1 + X) = 1 := by
  have h := congrArg (rescale (-1 : ℚ)) (mk_one_mul_one_sub_eq_one ℚ)
  rw [map_mul, map_sub, map_one, rescale_X, rescale_mk] at h
  simpa [sub_eq_add_neg] using h

theorem q34 : q22 q30 = 1 + X := by
  refine q25 (q24 _ q31) (by simp) (q23 _ q31) ?_
  rw [q32]
  have hi : (mk fun n => (-1 : ℚ) ^ n : PowerSeries ℚ) = ((1 + X : PowerSeries ℚ)⁻¹) :=
    (eq_inv_iff_mul_eq_one (by simp)).2 q33
  rw [hi, map_add, derivative_one, derivative_X, zero_add,
    PowerSeries.mul_inv_cancel _ (by simp)]

noncomputable def q35 : PowerSeries ℚ := mk fun j => (j : ℚ)⁻¹

theorem q36 : constantCoeff q35 = 0 := by
  simp [q35, ← coeff_zero_eq_constantCoeff_apply]

theorem q37 : derivative ℚ q35 = mk 1 := by
  ext n
  rw [coeff_derivative, q35, coeff_mk, coeff_mk]
  simp [inv_mul_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)]

theorem q38 : q22 q35 = mk 1 := by
  refine q25 (q24 _ q36) (by simp) (q23 _ q36) ?_
  rw [q37]
  have hi : (mk 1 : PowerSeries ℚ) = ((1-X : PowerSeries ℚ)⁻¹) :=
    (eq_inv_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)
  rw [hi, derivative_inv', map_sub, derivative_one, derivative_X]
  ring

noncomputable def q39 : PowerSeries ℚ := mk fun j => q0 j * (j : ℚ)⁻¹

theorem q40 : q39 = q30 + q35 := by
  ext j
  simp only [q39, q30, q35, coeff_mk, map_add, q0]
  ring

theorem q41 : constantCoeff q39 = 0 := by
  simp [q39, ← coeff_zero_eq_constantCoeff_apply]

theorem q42 : q22 q39 = (1 + X) * mk 1 := by
  rw [q40, q26 _ _ q31 q36, q34, q38]

noncomputable def q43 (k : ℕ) : PowerSeries ℚ :=
  if hk : k ≠ 0 then (k ^ 2) • expand k hk q39 else 0

theorem q44 (k : ℕ) : constantCoeff (q43 k) = 0 := by
  by_cases h : k = 0 <;> simp [q43, h, q41]

theorem q45 (k : ℕ) : q22 (q43 k) = q7 ℚ k ^ (k^2) := by
  by_cases h : k = 0
  · simp [q43, q7, h, q27]
  · rw [q43, dif_pos h, q28 _ (by simp [q41]), q29 h _ q41,
      q42, q7, q2, dif_pos h]
    simp [expand_X]

noncomputable def q46 (N : ℕ) : PowerSeries ℚ := ∑ k ∈ Finset.Icc 1 N, q43 k

theorem q47 (N : ℕ) : constantCoeff (q46 N) = 0 := by
  simp [q46, q44]

theorem q48 (N : ℕ) : q22 (q46 N) = q9 ℚ N := by
  induction N with
  | zero => simp [q46, q9, q27]
  | succ N ih =>
    have hs : q46 (N+1) = q46 N + q43 (N+1) :=
      Finset.sum_Icc_succ_top (by omega) _
    rw [hs, q26 _ _ (q47 _) (q44 _), ih, q45, q16]

noncomputable def q49 : PowerSeries ℚ :=
  mk fun n => ∑ k ∈ n.divisors, ((k : ℚ)^2 * (BalaProduct.q0 (n / k) * ((n / k : ℕ) : ℚ)⁻¹))

theorem q50 {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    coeff n (q43 k) = if k ∣ n then (k:ℚ)^2 * (BalaProduct.q0 (n / k) * ((n / k : ℕ) : ℚ)⁻¹) else 0 := by
  rw [q43, dif_pos hk, map_nsmul, coeff_expand]
  split_ifs <;> simp [q39, nsmul_eq_mul]

theorem q51 (N i : ℕ) (hi : i ≤ N) :
    coeff i (q46 N) = coeff i q49 := by
  rcases i with _|i
  · rw [coeff_zero_eq_constantCoeff, q47, q49, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp
  dsimp [q46, q49]
  rw [map_sum, coeff_mk]
  have hs : i.succ.divisors = (Finset.Icc 1 N).filter (· ∣ i+1) := by
    ext a
    rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · intro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hi⟩,hd⟩
    · intro ha; exact ⟨ha.2, by omega⟩
  rw [hs, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k hk => q50 (by have := (Finset.mem_Icc.mp hk).1; omega) _

theorem q52 (N : ℕ) : trunc (N+1) q49 = trunc (N+1) (q46 N) := by
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · exact (q51 _ _ (by omega)).symm
  · rfl

theorem q53 : constantCoeff q49 = 0 := by
  simp [q49, ← coeff_zero_eq_constantCoeff_apply]

theorem q54 {n : ℕ} {q49 K : PowerSeries ℚ} (hH : constantCoeff q49 = 0)
    (hK : constantCoeff K = 0) (h : trunc (n+1) q49 = trunc (n+1) K) :
    coeff n (q22 q49) = coeff n (q22 K) := by
  rw [q22, q22, coeff_subst' (HasSubst.of_constantCoeff_zero' hH),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hK)]
  apply finsum_congr
  intro j
  have hp : trunc (n+1) (q49^j) = trunc (n+1) (K^j) := by
    rw [← trunc_trunc_pow q49, h, trunc_trunc_pow]
  have he := congrArg (Polynomial.coeff · n) hp
  simpa [coeff_trunc] using congrArg (fun x : ℚ => coeff j (exp ℚ) • x) he

theorem q55 : q22 q49 = q18 ℚ := by
  ext n
  rw [q54 q53 (q47 n) (q52 n), q48, q19 (le_refl n)]

noncomputable def q56 (p : ℕ) (hp : p ≠ 0) : PowerSeries ℚ :=
  q49 - (p : ℚ)⁻¹ • expand p hp q49

theorem q57 {p : ℕ} (hp : p ≠ 0) : constantCoeff (q56 p hp) = 0 := by
  simp [q56, q53, smul_eq_C_mul]

theorem q58 {p : ℕ} (hp : p ≠ 0) (c : ℚ) (m : ℕ) :
    (q22 (c • q49))^(p*m) = (expand p hp (q22 (c • q49)))^m * q22 ((p*m) • (c • q56 p hp)) := by
  have hK0 : constantCoeff (c • q49) = 0 := by simp [q53]
  have he : expand p hp (c • q49) = c • expand p hp q49 := map_smul _ _ _
  have hc : (p*m) • (c • q49) = m • expand p hp (c • q49) + (p*m) • (c • q56 p hp) := by
    rw [he]
    simp only [q56, nsmul_eq_mul, smul_eq_C_mul, Nat.cast_mul]
    have hi : (p : PowerSeries ℚ) * C (p : ℚ)⁻¹ = 1 := by
      rw [← map_natCast C p, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast hp), map_one]
    linear_combination (m : PowerSeries ℚ) * C c * expand p hp q49 * hi
  rw [← q28 _ hK0, hc, q26 _ _ (by simp [hK0, q53])
    (by simp [q57 hp]), q28 _ (by simp [hK0, q53]), q29 hp _ hK0]

theorem q59 (n : ℕ) :
    coeff n q49 = ∑ x ∈ n.divisors, ((n/x : ℕ):ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹) := by
  rw [q49, coeff_mk]
  conv_rhs => rw [← Nat.sum_div_divisors n (fun x => ((n / x : ℕ):ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹))]
  apply Finset.sum_congr rfl
  intro x hx
  simp [Nat.div_div_self (Nat.dvd_of_mem_divisors hx) (Nat.ne_zero_of_mem_divisors hx)]

theorem q60 {p : ℕ} (hp : p ≠ 0) (hpo : Odd p) (n : ℕ) :
    coeff n (q56 p hp) =
      ∑ x ∈ n.divisors, if ¬p ∣ x then ((n/x : ℕ):ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹) else 0 := by
  classical
  rw [q56, map_sub, coeff_smul, coeff_expand, q59]
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp),
      q59, smul_eq_mul]
    let f : ℕ → ℚ := fun x => ((p*m / x : ℕ):ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹)
    have hs : ((p*m).divisors.filter (p ∣ ·)) = m.divisors.image (p * ·) := by
      ext x
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hm⟩, ⟨k, rfl⟩⟩
        exact ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hp.bot_lt).mp hx, (mul_ne_zero_iff.mp hm).2⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hm⟩, rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left p hk, mul_ne_zero hp hm⟩, dvd_mul_right p k⟩
    have hk : ∑ x ∈ (p*m).divisors.filter (p ∣ ·), f x =
        (p:ℚ)⁻¹ * ∑ k ∈ m.divisors, ((m/k : ℕ):ℚ)^2 * (BalaProduct.q0 (k) * (k:ℚ)⁻¹) := by
      rw [hs, Finset.sum_image (by intro x hx y hy h; exact Nat.eq_of_mul_eq_mul_left hp.bot_lt h),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      rw [Nat.mul_div_mul_left _ _ hp.bot_lt, Nat.cast_mul, q1 hpo]
      ring
    change (∑ x ∈ (p*m).divisors, f x) - _ = ∑ x ∈ (p*m).divisors, _
    rw [← hk, ← Finset.sum_filter]
    apply sub_eq_of_eq_add
    simpa using (Finset.sum_filter_add_sum_filter_not (s := (p*m).divisors) (p := fun x => ¬p ∣ x) (f := f)).symm
  · rw [if_neg hd, smul_zero, sub_zero]
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_pos (fun h => hd (h.trans (Nat.dvd_of_mem_divisors hx)))]

theorem q61 (a : ℚ) (Z : PowerSeries ℚ) (hz : constantCoeff Z = 0) :
    (rescale a (exp ℚ)).subst Z = q22 (a • Z) := by
  ext n
  have h : constantCoeff (a • Z) = 0 := by simp [smul_eq_C_mul, hz]
  rw [q22, coeff_subst' (HasSubst.of_constantCoeff_zero' hz),
    coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
  apply finsum_congr
  intro k
  rw [coeff_rescale, smul_pow, coeff_smul]
  simp [smul_eq_mul]; ring


/-- The inverse of `q18` over the integers. -/
noncomputable def q62 : PowerSeries ℤ := invOfUnit (q18 ℤ) 1

theorem q63 : q18 ℤ * q62 = 1 :=
  mul_invOfUnit (q18 ℤ) 1 (by simp [q21])

theorem q64 (K : PowerSeries ℚ) (hK : constantCoeff K = 0) : q22 (-K) * q22 K = 1 := by
  rw [← q26 _ _ (by simp [hK]) hK]
  simp [q27]

theorem q65 (K : PowerSeries ℚ) (hK : constantCoeff K = 0) : (q22 K)⁻¹ = q22 (-K) := by
  symm
  apply (eq_inv_iff_mul_eq_one (by rw [q24 _ hK]; norm_num)).2
  exact q64 K hK

theorem q66 : map (Int.castRingHom ℚ) q62 = q22 (-q49) := by
  have h := congrArg (map (Int.castRingHom ℚ)) q63
  rw [map_mul, q20, map_one, ← q55] at h
  calc map (Int.castRingHom ℚ) q62
      = (q22 (-q49) * q22 q49) * map (Int.castRingHom ℚ) q62 := by rw [q64 q49 q53, one_mul]
    _ = q22 (-q49) * (q22 q49 * map (Int.castRingHom ℚ) q62) := by ring
    _ = q22 (-q49) := by rw [h, mul_one]

theorem q67 (K : PowerSeries ℚ) (hK : constantCoeff K = 0) (e : ℤ) :
    q22 ((e : ℚ) • K) = if 0 ≤ e then (q22 K) ^ e.toNat else (q22 (-K)) ^ (-e).toNat := by
  split_ifs with h
  · lift e to ℕ using h
    rw [Int.toNat_natCast, ← q28 _ hK]
    congr 1 <;> simp [nsmul_eq_mul, smul_eq_C_mul]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨(-e).toNat, by omega⟩
    rw [neg_neg, Int.toNat_natCast, ← q28 _ (by simp [hK])]
    congr 1 <;> simp [nsmul_eq_mul, smul_eq_C_mul]

/-- The integer power series `A^m`. -/
noncomputable def q68 (m : ℤ) : PowerSeries ℤ :=
  if 0 ≤ m then q18 ℤ ^ m.toNat else q62 ^ (-m).toNat

noncomputable def q69 (m : ℤ) (R : Type*) [CommRing R] : PowerSeries R :=
  map (Int.castRingHom R) (q68 m)

theorem q70 (m : ℤ) (R S : Type*) [CommRing R] [CommRing S] (f : R →+* S) :
    map f (q69 m R) = q69 m S := by
  ext i
  simp [q69, coeff_map]

theorem q71 (m : ℤ) : q69 m ℚ = q22 ((m : ℚ) • q49) := by
  rw [q67 q49 q53 m]
  unfold q69 q68
  split_ifs
  · rw [map_pow, q20, q55]
  · rw [map_pow, q66]

/-- The sequence `[x^N] (A^m)^N` over any ring. -/
noncomputable def q72 (m : ℤ) (R : Type*) [CommRing R] (N : ℕ) : R :=
  coeff N (q69 m R ^ N)

theorem q73 (m : ℤ) (R : Type*) [CommRing R] (N : ℕ) :
    (q72 m ℤ N : R) = q72 m R N := by
  change (Int.castRingHom R) (coeff N (q69 m ℤ ^ N)) = coeff N (q69 m R ^ N)
  rw [← coeff_map, map_pow, q70]

theorem q74 (R : Type*) [CommRing R] (N : ℕ) :
    trunc (N+1) (q18 R) = trunc (N+1) (q9 R N) := by
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · exact (q19 (by omega)).symm
  · rfl

theorem q75 {R : Type*} [CommRing R] {n N : ℕ} (hn : n ≤ N) (k : ℕ) :
    coeff n (q18 R ^ k) = coeff n (q9 R N ^ k) := by
  have ht : trunc (N+1) (q18 R ^ k) = trunc (N+1) (q9 R N ^ k) := by
    rw [← trunc_trunc_pow (q18 R), q74, trunc_trunc_pow]
  have e := congrArg (Polynomial.coeff · n) ht
  simpa [coeff_trunc, show n < N+1 by omega] using e

theorem q76 (N : ℕ) : OMA.S_oeis_a380582.Gt N = q9 ℤ N := by
  unfold OMA.S_oeis_a380582.Gt q9
  apply Finset.prod_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hg : OMA.S_oeis_a380582.geom k = q2 ℤ k := by
    ext j
    rw [q3 ℤ k j hk0]
    simp [OMA.S_oeis_a380582.geom]
  rw [q7, hg]

theorem q77 : q69 1 ℤ = q18 ℤ := by
  ext i
  simp [q69, q68, coeff_map]

theorem q78 (N : ℕ) : OMA.S_oeis_a380582.a N = q72 1 ℤ N := by
  rw [OMA.S_oeis_a380582.a, q76, ← q75 (le_refl N), q72, q77]

end BalaProduct

end

/- Local -/
section

namespace BalaFrob

def q79 (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {z | padicNorm p z ≤ 1}
  add_mem' := fun a b => padicNorm.nonarchimedean.trans (max_le a b)
  zero_mem' := by simp
  neg_mem' := fun a => by simpa using a
  one_mem' := (padicNorm.one (p := p)).le
  mul_mem' := fun {a b} ha hb => by
    change padicNorm p (a*b) ≤ 1
    rw [padicNorm.mul]
    exact mul_le_one₀ ha (padicNorm.nonneg b) hb

variable {p : ℕ} [hp : Fact p.Prime]

lemma q80 {z : ℚ} (hz : z ≠ 0) :
    z ∈ q79 p ↔ 0 ≤ padicValRat p z := by
  change padicNorm p z ≤ 1 ↔ _
  rw [padicNorm.eq_zpow_of_nonzero hz, zpow_le_one_iff_right₀ (by exact_mod_cast hp.out.one_lt), neg_nonpos]

lemma q81 (a b : ℕ) (hb : ¬p ∣ b) : (a : ℚ) / b ∈ q79 p := by
  have hn : (padicNorm p (b : ℚ)) = 1 := by
    exact_mod_cast (padicNorm.int_eq_one_iff (p := p) (b : ℤ)).mpr (by exact_mod_cast hb)
  change padicNorm p ((a : ℚ) / b) ≤ 1
  rw [padicNorm.div, hn, div_one]
  exact_mod_cast (padicNorm.of_int (p := p) (a : ℤ))

lemma q82 (a : ℤ) (b : ℕ) (hb : ¬p ∣ b) : (a : ℚ) / b ∈ q79 p := by
  rcases Int.natAbs_eq a with h | h
  · rw [congrArg (Int.cast (R := ℚ)) h, Int.cast_natCast]; exact q81 a.natAbs b hb
  · rw [congrArg (Int.cast (R := ℚ)) h, Int.cast_neg, Int.cast_natCast, neg_div]
    exact (q79 p).neg_mem (q81 a.natAbs b hb)

lemma q83 {k j : ℕ} (hp7 : 5 ≤ p) (hj : j ≤ 3) (hjk : j ≤ k) :
    padicValNat p k.factorial ≤ k - j := by
  by_cases hk : k = 0
  · simp [hk]
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hk
  have hs : 4 * padicValNat p k.factorial ≤ (p-1) * padicValNat p k.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma q84 {k j : ℕ} (hp7 : 5 ≤ p) (hj : j ≤ 3) (hjk : j ≤ k) :
    (p : ℚ)^(k-j) / (k.factorial : ℚ) ∈ q79 p := by
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [q80 (div_ne_zero (pow_ne_zero _ hpp) hf),
    padicValRat.div (pow_ne_zero _ hpp) hf, padicValRat.pow,
    padicValRat.self hp.out.one_lt, mul_one, padicValRat.of_nat]
  have h := q83 hp7 hj hjk
  exact sub_nonneg.mpr (by exact_mod_cast h)

lemma q85 (e : ℕ) (z : ℤ)
    (h : (p : q79 p)^e ∣ (z : q79 p)) : (p : ℤ)^e ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  obtain ⟨w, hw⟩ := h
  have he : (z : ℚ) = (p : ℚ)^e * (w : ℚ) := by exact_mod_cast congrArg Subtype.val hw
  have hpp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hwz : (w : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at he
    exact hz (by exact_mod_cast he)
  have hν := (q80 hwz).mp w.property
  apply (padicValInt_dvd_iff _ _).mpr
  right
  have hcount := congrArg (padicValRat p) he
  rw [padicValRat.mul (pow_ne_zero _ hpp) hwz, padicValRat.pow, padicValRat.self hp.out.one_lt,
    mul_one, padicValRat.of_int] at hcount
  omega

end BalaFrob

end

/- Frobenius -/
section

namespace BalaFrob

open PowerSeries

variable {R : Type*} [CommRing R]

noncomputable def q86 (f : PowerSeries R) : PowerSeries R :=
  derivative R f * X

lemma q87 (f : PowerSeries R) (n : ℕ) :
    coeff n (q86 f) = (n : R) * coeff n f := by
  cases n with
  | zero => simp [q86]
  | succ n =>
    rw [q86, coeff_succ_mul_X, coeff_derivative]
    push_cast
    ring

lemma q88 (f g : PowerSeries R) :
    q86 (f * g) = f * q86 g + g * q86 f := by
  simp only [q86, Derivation.leibniz, smul_eq_mul]
  ring

lemma q89 (f : PowerSeries R) (n : ℕ) :
    q86 (f ^ n) = C (n : R) * (f ^ (n-1) * q86 f) := by
  simp only [q86, derivative_pow, map_natCast]
  ring

lemma q90 (f b : PowerSeries R) (n : ℕ) :
    coeff n (f ^ n * q86 b) =
    (n : R) * (coeff n (f ^ n * b) - coeff n (b * f ^ (n-1) * q86 f)) := by
  have h := congrArg (coeff (R := R) n) (q88 (f ^ n) b)
  rw [q87, map_add, q89] at h
  have eq : b * (C (n : R) * (f ^ (n-1) * q86 f)) =
      C (n : R) * (b * f ^ (n-1) * q86 f) := by ring
  rw [eq, coeff_C_mul] at h
  linear_combination -h

lemma q91 (f b q : PowerSeries R) (p n : ℕ)
    (h : q = C (p : R) * q86 b) :
    (p : R) * n ∣ coeff n (f ^ n * q) := by
  refine ⟨coeff n (f ^ n * b) - coeff n (b * f ^ (n-1) * q86 f), ?_⟩
  rw [h, show f^n * (C (p : R) * q86 b) = C (p : R) * (f^n * q86 b) by ring,
    coeff_C_mul, q90]
  ring


lemma q92 (p : ℕ) (M Q : ℕ → R)
    (hQ : ∀ n : ℕ, (p : R) * n ∣ Q n)
    (hM : ∀ n : ℕ, ∃ a : R,
      M (p*n) = (p : R)^2 * M n + (p*n : ℕ) * Q n +
        ((p*n : ℕ) : R)^2 * a)
    (n e : ℕ) : (p : R)^(2*e) ∣ M (n*p^e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨q, hq⟩ := hQ (n*p^e)
    obtain ⟨a, ha⟩ := hM (n*p^e)
    refine ⟨t + (n : R)^2*q + (n : R)^2*a, ?_⟩
    rw [show n*p^(e+1) = p*(n*p^e) by ring, ha, ht, hq]
    push_cast
    rw [show 2*(e+1) = 2*e+2 by omega, pow_add, pow_mul']
    ring

lemma q93 (p : ℕ) (u M Q : ℕ → R)
    (hQ : ∀ n : ℕ, (p : R) * n ∣ Q n)
    (hM : ∀ n : ℕ, ∃ a : R,
      M (p*n) = (p : R)^2 * M n + (p*n : ℕ) * Q n +
        ((p*n : ℕ) : R)^2 * a)
    (hu : ∀ n : ℕ, ∃ a b : R,
      u (p*n) - u n = (p : R)^3 * n * M n +
        ((p*n : ℕ) : R)^2 * a * Q n + ((p*n : ℕ) : R)^3 * b)
    (n e : ℕ) :
    (p : R)^(3*(e+1)) ∣ u (n*p^(e+1)) - u (n*p^e) := by
  obtain ⟨t, ht⟩ := q92 p M Q hQ hM n e
  obtain ⟨q, hq⟩ := hQ (n*p^e)
  obtain ⟨a,b, h⟩ := hu (n*p^e)
  refine ⟨(n : R)*t + (n : R)^3*a*q + (n : R)^3*b, ?_⟩
  rw [show n*p^(e+1) = p*(n*p^e) by ring, h, ht, hq]
  push_cast
  rw [show 3*(e+1) = 3*e+3 by omega, pow_add, pow_mul', pow_mul']
  ring

end BalaFrob

end

/- Core -/
section

namespace Bala

structure Quad where
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

protected theorem Quad.ext {u v : Quad} (ha : u.a = v.a) (hb : u.b = v.b)
    (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u
  cases v
  simp_all

/-- The positive solutions of `a*x+b*y=N`. -/
def q94 (N : ℕ) : Finset Quad :=
  let s := Finset.Icc 1 N
  ((s ×ˢ s ×ˢ s ×ˢ s).image
    (fun t : ℕ × ℕ × ℕ × ℕ => Quad.mk t.1 t.2.1 t.2.2.1 t.2.2.2)).filter
    (fun u => u.a * u.x + u.b * u.y = N)

@[simp] theorem mem_quadSet {u : Quad} {N : ℕ} :
    u ∈ q94 N ↔ 0 < u.a ∧ 0 < u.b ∧ 0 < u.x ∧ 0 < u.y ∧
      u.a * u.x + u.b * u.y = N := by
  rcases u with ⟨a,b,x,y⟩
  simp only [q94, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, Quad.mk.injEq]
  constructor
  · rintro ⟨⟨a',b',x',y',⟨ha,hb,hx,hy⟩,rfl,rfl,rfl,rfl⟩,he⟩
    exact ⟨ha.1, hb.1, hx.1, hy.1, he⟩
  · rintro ⟨ha,hb,hx,hy,he⟩
    have ha' : a ≤ a*x := Nat.le_mul_of_pos_right a hx
    have hb' : b ≤ b*y := Nat.le_mul_of_pos_right b hy
    have hx' : x ≤ a*x := Nat.le_mul_of_pos_left x ha
    have hy' : y ≤ b*y := Nat.le_mul_of_pos_left y hb
    exact ⟨⟨a,b,x,y,⟨⟨ha,by omega⟩,⟨hb,by omega⟩,⟨hx,by omega⟩,⟨hy,by omega⟩⟩,
      rfl,rfl,rfl,rfl⟩,he⟩

end Bala

end

/- Slope -/
section

namespace BalaSlope
open Bala

def q95 (p s : ℕ) (u : Quad) : ZMod (p ^ s) :=
  if ¬p ∣ u.y then u.a * (u.y : ZMod (p ^ s))⁻¹
  else if ¬p ∣ u.x then -(u.b : ZMod (p ^ s)) * (u.x : ZMod (p ^ s))⁻¹
  else 0

def q96 {q : ℕ} (u : Quad) (t : ZMod q) : Prop :=
  t * u.y = u.a ∧ t * u.x = - (u.b : ZMod q)

theorem q97 {p s : ℕ} {u : Quad} (hp : p.Prime)
    (hu : ¬p ∣ u.y ∨ ¬p ∣ u.x) {t : ZMod (p^s)} (ht : q96 u t) :
    q95 p s u = t := by
  obtain ⟨ha,hb⟩ := ht
  unfold q95
  by_cases hy : ¬p ∣ u.y
  · rw [if_pos hy, ← ha, mul_assoc, ZMod.coe_mul_inv_eq_one _ (hp.coprime_pow_of_not_dvd hy), mul_one]
  · have hx : ¬p ∣ u.x := hu.resolve_left hy
    rw [if_neg hy, if_pos hx, ← hb, mul_assoc, ZMod.coe_mul_inv_eq_one _ (hp.coprime_pow_of_not_dvd hx), mul_one]

theorem q98 {p s N : ℕ} (hp : p.Prime) (hN : p^s ∣ N)
    {u : Quad} (hdet : u.a*u.x+u.b*u.y=N)
    (hu : ¬p ∣ u.y ∨ ¬p ∣ u.x) : q96 u (q95 p s u) := by
  have hzero : ((u.a : ZMod (p^s))*u.x+(u.b: ZMod (p^s))*u.y) = 0 := by
    exact_mod_cast (show ((u.a*u.x+u.b*u.y : ℕ) : ZMod (p^s))=0 by
      rw [hdet]; exact (ZMod.natCast_eq_zero_iff ..).mpr hN)
  unfold q96 q95
  by_cases hy : ¬p ∣ u.y
  · rw [if_pos hy]
    have hi := ZMod.coe_mul_inv_eq_one u.y (hp.coprime_pow_of_not_dvd (m:=s) hy)
    constructor
    · calc _ = u.a * ((u.y : ZMod (p^s)) * (u.y : ZMod (p^s))⁻¹) := by ring
           _ = _ := by rw [hi,mul_one]
    · linear_combination (u.y : ZMod (p^s))⁻¹ * hzero - (u.b : ZMod (p^s)) * hi
  · have hx : ¬p ∣ u.x := hu.resolve_left hy
    rw [if_neg hy, if_pos hx]
    have hi := ZMod.coe_mul_inv_eq_one u.x (hp.coprime_pow_of_not_dvd (m:=s) hx)
    constructor
    · linear_combination -(u.x : ZMod (p^s))⁻¹ * hzero + (u.a : ZMod (p^s)) * hi
    · calc _ = -(u.b : ZMod (p^s)) * ((u.x : ZMod (p^s)) * (u.x : ZMod (p^s))⁻¹) := by ring
           _ = _ := by rw [hi,mul_one]

theorem q99 {q : ℕ} (u : Quad) {t : ZMod q} (ht : q96 u t)
    (hx : Nat.Coprime u.x q) (hy : Nat.Coprime u.y q) :
    t^4*u.x*u.y = (u.a:ZMod q)^2*u.b^2*(u.x:ZMod q)⁻¹*(u.y:ZMod q)⁻¹ := by
  obtain ⟨ha,hb⟩ := ht
  have hb' : (u.b:ZMod q) = -(t*u.x) := by rw [hb,neg_neg]
  rw [←ha,hb']
  have hxi := ZMod.coe_mul_inv_eq_one u.x hx
  have hyi := ZMod.coe_mul_inv_eq_one u.y hy
  calc _ = (t^4*u.x*u.y) * (((u.x:ZMod q)*(u.x:ZMod q)⁻¹)*((u.y:ZMod q)*(u.y:ZMod q)⁻¹)) := by rw [hxi,hyi,one_mul,mul_one]
       _ = _ := by ring

/-- the integer `1 + (-1)^(x+1)` -/
def q100 (x : ℕ) : ℤ := if x % 2 = 0 then 0 else 2

lemma q101 (x : ℕ) : ((q100 x : ℤ) : ℚ) = BalaProduct.q0 x := by
  unfold q100 BalaProduct.q0
  rcases Nat.even_or_odd x with h | h
  · rw [if_pos (Nat.even_iff.mp h), (h.add_one).neg_one_pow]; norm_num
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), (h.add_one).neg_one_pow]; norm_num

lemma q102 {p : ℕ} (hpo : Odd p) (x : ℕ) : q100 (p * x) = q100 x := by
  have := Nat.odd_iff.mp hpo
  unfold q100
  have h : (p * x) % 2 = x % 2 := by rw [Nat.mul_mod, this, one_mul, Nat.mod_mod]
  rw [h]

def q103 (p s : ℕ) (u : Quad) : ℤ :=
  ((q95 p s u).val : ℤ)^4 * u.x * u.y * q100 u.x * q100 u.y

lemma q104 (p s : ℕ) [NeZero (p^s)] (u : Quad) :
    (q103 p s u : ZMod (p^s)) = (q95 p s u)^4 * u.x * u.y * (q100 u.x : ZMod (p^s)) *
      (q100 u.y : ZMod (p^s)) := by
  simp [q103, ZMod.natCast_zmod_val]

lemma q105 {p s N : ℕ} (hp : p.Prime) (hn : p^s ∣ N) {u : Quad}
    (he : u.a*u.x+u.b*u.y=N) (hu : ¬p ∣ u.y ∨ ¬p ∣ u.x) :
    q95 p s ⟨u.b,u.a,u.y,u.x⟩ = -q95 p s u := by
  have ⟨hl,hr⟩ := q98 hp hn he hu
  apply q97 hp hu.symm
  constructor <;> dsimp
  · rw [neg_mul,hr,neg_neg]
  · rw [neg_mul,hl]

lemma q106 {p s : ℕ} (hp : p.Prime) {u : Quad} (hy : ¬p ∣ u.y) :
    let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p^s))
    φ (q95 p (s+1) ⟨u.a,p*u.b,p*u.x,u.y⟩) = q95 p s u := by
  let φ := ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p^s))
  change φ (q95 p (s+1) _) = _
  simp only [q95,if_pos hy,map_mul,map_natCast]
  congr 1
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have h := congrArg φ (ZMod.coe_mul_inv_eq_one u.y (hp.coprime_pow_of_not_dvd (m:=s+1) hy))
  simpa only [map_one,map_mul,map_natCast] using h

end BalaSlope

end

/- Chain -/
section

namespace BalaChain

open Bala

private theorem q107 {n : ℕ} {x : Quad} : x ∈ q94 n ↔
    0 < x.x ∧ 0 < x.y ∧ 0 < x.a ∧ 0 < x.b ∧ x.x*x.a + x.y*x.b = n := by
  rw [mem_quadSet]
  simp only [mul_comm x.x x.a, mul_comm x.y x.b]
  tauto

def q108 (x : Quad) : Quad :=
  if x.b < x.a then ⟨x.a - x.b, x.b, x.x, x.x + x.y⟩
  else ⟨x.a, x.b - x.a, x.x + x.y, x.y⟩

def q109 (x : Quad) : Quad :=
  if x.x < x.y then ⟨x.a + x.b, x.b, x.x, x.y - x.x⟩
  else ⟨x.a, x.b + x.a, x.x - x.y, x.y⟩

theorem q110 {n : ℕ} {x : Quad} (hx : x ∈ q94 n) (hkl : x.a ≠ x.b) :
    q108 x ∈ q94 n ∧ (q108 x).x ≠ (q108 x).y := by
  rcases x with ⟨k,l,a,b⟩
  obtain ⟨ha,hb,hk,hl,e⟩ := q107.mp hx
  dsimp at *
  by_cases h' : l < k
  · simp only [q108,if_pos h',q107]
    refine ⟨⟨ha,by omega,by omega,hl,?_⟩,by omega⟩
    have : k = (k-l)+l := by omega
    calc a * (k-l) + (a+b) * l = a * ((k-l)+l) + b * l := by ring
         _ = n := by rw [←this,e]
  · simp only [q108,if_neg h',q107]
    refine ⟨⟨by omega,hb,hk,by omega,?_⟩,by omega⟩
    have : l = (l-k)+k := by omega
    calc (a+b)*k + b*(l-k) = a*k + b*((l-k)+k) := by ring
         _ = n := by rw [←this,e]

theorem q111 {n : ℕ} {x : Quad} (hx : x ∈ q94 n) (hab : x.x ≠ x.y) :
    q109 x ∈ q94 n ∧ (q109 x).a ≠ (q109 x).b := by
  rcases x with ⟨k,l,a,b⟩
  obtain ⟨ha,hb,hk,hl,e⟩ := q107.mp hx
  dsimp at *
  by_cases h' : a < b
  · simp only [q109,if_pos h',q107]
    refine ⟨⟨ha,by omega,by omega,hl,?_⟩,by omega⟩
    have : b = b-a+a := by omega
    calc a*(k+l)+(b-a)*l = a*k+((b-a)+a)*l := by ring
         _ = n := by rw [←this,e]
  · have hba : b ≤ a := by omega
    simp only [q109,if_neg h',q107]
    refine ⟨⟨by omega,hb,hk,by omega,?_⟩,by omega⟩
    have : a = a-b+b := by omega
    calc (a-b)*k+b*(l+k) = ((a-b)+b)*k+b*l := by ring
         _ = n := by rw [←this,e]

theorem q112 {n : ℕ} {x : Quad} (hx : x ∈ q94 n) (hkl : x.a ≠ x.b) :
    q109 (q108 x) = x := by
  rcases x with ⟨k,l,a,b⟩
  obtain ⟨ha,hb,hk,hl,_⟩ := q107.mp hx
  dsimp at *
  by_cases h : l < k
  · simp [q108,q109,h,show a < a+b by omega,Nat.sub_add_cancel h.le]
  · simp [q108,q109,h,show ¬a+b<b by omega,Nat.sub_add_cancel (show k≤l by omega)]

theorem q113 {n : ℕ} {x : Quad} (hx : x ∈ q94 n) (hab : x.x ≠ x.y) :
    q108 (q109 x) = x := by
  rcases x with ⟨k,l,a,b⟩
  obtain ⟨ha,hb,hk,hl,_⟩ := q107.mp hx
  dsimp at *
  by_cases h : a < b
  · simp [q108,q109,h,show l < k+l by omega,Nat.add_sub_of_le h.le]
  · simp [q108,q109,h,show ¬l+k<k by omega,Nat.sub_add_cancel (show b≤a by omega)]

theorem q114 {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Quad → R) :
    ∑ x ∈ (q94 n).filter (fun x => x.a ≠ x.b), f (q108 x) =
      ∑ x ∈ (q94 n).filter (fun x => x.x ≠ x.y), f x := by
  apply Finset.sum_nbij' q108 q109
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr (q110 h₁ h₂)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr (q111 h₁ h₂)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact q112 h₁ h₂
  · intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact q113 h₁ h₂
  · intros; rfl

/-- the potential, by the parities of `x` and `y` -/
def q115 {R : Type*} [CommRing R] (z : Quad) : R :=
  if z.x % 2 = 0 then
    (if z.y % 2 = 0 then 0 else 2 * (z.x : R)^2)
  else
    (if z.y % 2 = 0 then 2 * (z.y : R)^2 else 2 * ((z.x : R) - z.y)^2)

theorem q116 {R : Type*} [CommRing R] (z : Quad) :
    q115 (R := R) (q108 z) = q115 z + 2 * z.x * z.y *
      ((BalaSlope.q100 z.x : ℤ) : R) * ((BalaSlope.q100 z.y : ℤ) : R) := by
  have hx : z.x % 2 = 0 ∨ z.x % 2 = 1 := by omega
  have hy : z.y % 2 = 0 ∨ z.y % 2 = 1 := by omega
  have hs : (z.x + z.y) % 2 = (z.x % 2 + z.y % 2) % 2 := by omega
  unfold q108
  by_cases h : z.b < z.a
  · rw [if_pos h]
    simp only [q115, BalaSlope.q100, hs]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] <;> push_cast <;> ring
  · rw [if_neg h]
    simp only [q115, BalaSlope.q100, hs]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy] <;> push_cast <;> ring

theorem q117 {R : Type*} [CommRing R] (n : ℕ) (w : Quad → R) (P V : Quad → R)
    (hP : ∀ z, P (q108 z) = P z + V z)
    (hw : ∀ z ∈ q94 n, z.a ≠ z.b → w (q108 z) = w z) :
    (∑ z ∈ q94 n, w z * V z) +
      (∑ z ∈ (q94 n).filter (fun z => z.x = z.y), w z * P z) =
      ∑ z ∈ (q94 n).filter (fun z => z.a = z.b), w z * P (q108 z) := by
  classical
  have hS := q114 n (fun z => w z * P z)
  have hmove :
      (∑ z ∈ (q94 n).filter (fun z => z.a ≠ z.b), w z * P (q108 z)) =
      ∑ z ∈ (q94 n).filter (fun z => z.x ≠ z.y), w z * P z := by
    rw [←hS]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp hz
    rw [hw z hm h]
  have h₁ := Finset.sum_filter_add_sum_filter_not (s := q94 n)
    (fun z => z.a = z.b) (fun z => w z * P (q108 z))
  have h₂ := Finset.sum_filter_add_sum_filter_not (s := q94 n)
    (fun z => z.x = z.y) (fun z => w z * P z)
  have ht : (∑ z ∈ q94 n, w z * P (q108 z)) =
      (∑ z ∈ q94 n, w z * P z) + (∑ z ∈ q94 n, w z * V z) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [hP,mul_add]
  rw [hmove] at h₁
  linear_combination h₂ - h₁ - ht

def q118 {R : Type*} [CommRing R] (z : Quad) : R :=
  (z.x : R)^2 - (z.x : R) * z.y + (z.y : R)^2

theorem q119 {R : Type*} [CommRing R] (z : Quad) :
    q118 (R := R) (q108 z) = q118 z + 2 * z.x * z.y := by
  by_cases h : z.b < z.a <;> simp [q108, q118, h, Nat.cast_add] <;> ring

theorem q120 {R : Type*} [CommRing R] (n : ℕ) (w : Quad → R)
    (hw : ∀ z ∈ q94 n, z.a ≠ z.b → w (q108 z) = w z) :
    (∑ z ∈ q94 n, w z * (2 * (z.x : R) * z.y)) +
      (∑ z ∈ (q94 n).filter (fun z => z.x = z.y), w z * q118 z) =
      ∑ z ∈ (q94 n).filter (fun z => z.a = z.b), w z * q118 (q108 z) := by
  classical
  have hS := q114 n (fun z => w z * q118 (R := R) z)
  have hmove :
      (∑ z ∈ (q94 n).filter (fun z => z.a ≠ z.b), w z * q118 (q108 z)) =
      ∑ z ∈ (q94 n).filter (fun z => z.x ≠ z.y), w z * q118 z := by
    rw [←hS]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨hm, h⟩ := Finset.mem_filter.mp hz
    rw [hw z hm h]
  have h₁ := Finset.sum_filter_add_sum_filter_not (s := q94 n)
    (fun z => z.a = z.b) (fun z => w z * q118 (q108 z))
  have h₂ := Finset.sum_filter_add_sum_filter_not (s := q94 n)
    (fun z => z.x = z.y) (fun z => w z * q118 z)
  have ht : (∑ z ∈ q94 n, w z * q118 (q108 z)) =
      (∑ z ∈ q94 n, w z * q118 z) + (∑ z ∈ q94 n, w z * (2*(z.x : R)*z.y)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [q119,mul_add]
  rw [hmove] at h₁
  linear_combination h₂ - h₁ - ht

private def q121 (n : ℕ) := (q94 n).filter (fun z => z.x = z.y)

private def q122 (n : ℕ) : Finset ((_g : ℕ) × ℕ) :=
  n.divisors.sigma (fun g => Finset.Ioo 0 (n/g))

private def q123 (n : ℕ) (t : (_g : ℕ) × ℕ) : Quad :=
  ⟨t.2, n / t.1 - t.2, t.1, t.1⟩

private def q124 (z : Quad) : (_g : ℕ) × ℕ := ⟨z.x,z.a⟩

private theorem q125 {n : ℕ} {t : (_g : ℕ) × ℕ} (ht : t ∈ q122 n) :
    q123 n t ∈ q121 n := by
  obtain ⟨hg,hi⟩ := Finset.mem_sigma.mp ht
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hg
  obtain ⟨hp,hlt⟩ := Finset.mem_Ioo.mp hi
  have hgpos := Nat.pos_of_mem_divisors hg
  apply Finset.mem_filter.mpr
  refine ⟨mem_quadSet.mpr ⟨hp,by dsimp [q123]; omega,hgpos,hgpos,?_⟩,rfl⟩
  change t.2*t.1 + (n/t.1-t.2)*t.1 = n
  rw [←Nat.add_mul,Nat.add_sub_of_le hlt.le,Nat.div_mul_cancel hd]

private theorem q126 {n : ℕ} {z : Quad} (hz : z ∈ q121 n) :
    z.x ∈ n.divisors ∧ z.a + z.b = n/z.x := by
  obtain ⟨hz,hxy⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb,hx,_,he⟩ := mem_quadSet.mp hz
  change z.x = z.y at hxy
  rw [← hxy, ← Nat.add_mul] at he
  have hn : n ≠ 0 := by rw [←he]; positivity
  refine ⟨Nat.mem_divisors.mpr ⟨⟨z.a+z.b,he.symm.trans (Nat.mul_comm _ _)⟩,hn⟩,?_⟩
  rw [←he,Nat.mul_div_cancel _ hx]

theorem q127 {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Quad → R) :
    (∑ z ∈ (q94 n).filter (fun z => z.x = z.y), f z) =
      ∑ g ∈ n.divisors, ∑ i ∈ Finset.Ioo 0 (n / g), f ⟨i,n/g-i,g,g⟩ := by
  classical
  change (∑ z ∈ q121 n, f z) = _
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij' q124 (q123 n)
  · intro z hz
    obtain ⟨hg,hd⟩ := q126 hz
    obtain ⟨hm,_⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb,_,_,_⟩ := mem_quadSet.mp hm
    exact Finset.mem_sigma.mpr ⟨hg,Finset.mem_Ioo.mpr ⟨ha,by dsimp [q124]; omega⟩⟩
  · intro t ht; exact q125 ht
  · intro z hz
    obtain ⟨hg,hd⟩ := q126 hz
    obtain ⟨hm,hxy⟩ := Finset.mem_filter.mp hz
    change z.x = z.y at hxy
    apply Quad.ext <;> dsimp [q123,q124] <;> omega
  · intro t _; rfl
  · intro z hz
    obtain ⟨_,hd⟩ := q126 hz
    obtain ⟨_,hxy⟩ := Finset.mem_filter.mp hz
    change z.x = z.y at hxy
    congr 1
    apply Quad.ext <;> dsimp [q124] <;> omega

private def q128 (z : Quad) : Quad := ⟨z.x,z.y,z.a,z.b⟩

private theorem q129 {n : ℕ} {z : Quad} (hz : z ∈ q94 n) :
    q128 z ∈ q94 n := by
  obtain ⟨ha,hb,hx,hy,he⟩ := mem_quadSet.mp hz
  refine mem_quadSet.mpr ⟨hx,hy,ha,hb,?_⟩
  simpa only [q128,mul_comm z.x z.a,mul_comm z.y z.b] using he

theorem q130 {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Quad → R) :
    (∑ z ∈ (q94 n).filter (fun z => z.a = z.b), f z) =
      ∑ g ∈ n.divisors, ∑ i ∈ Finset.Ioo 0 (n / g), f ⟨g,g,i,n/g-i⟩ := by
  classical
  calc
    _ = ∑ z ∈ (q94 n).filter (fun z => z.x = z.y), f (q128 z) := by
      apply Finset.sum_nbij' q128 q128
      · intro z hz
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨q129 hm,he⟩
      · intro z hz
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨q129 hm,he⟩
      · intros; rfl
      · intros; rfl
      · intros; rfl
    _ = _ := q127 n (fun z => f (q128 z))

end BalaChain

end

/- Filter -/
section

namespace BalaFilter
open Bala

def q131 (u : Quad) : Quad := ⟨u.b, u.a, u.y, u.x⟩
def q132 (p : ℕ) (u : Quad) : Quad := ⟨u.a, p*u.b, p*u.x, u.y⟩
def q133 (p : ℕ) (u : Quad) : Quad := ⟨u.a, u.b/p, u.x/p, u.y⟩

def q134 (p N : ℕ) : Finset Quad :=
  (q94 N).filter (fun u => ¬ (p ∣ u.x ∧ p ∣ u.y))
def q135 (p N : ℕ) : Finset Quad :=
  (q134 p N).filter (fun u => p ∣ u.x)
def q136 (p N : ℕ) : Finset Quad :=
  (q134 p N).filter (fun u => ¬ p ∣ u.y)
def q137 (p N : ℕ) : Finset Quad :=
  (q136 p N).filter (fun u => ¬ p ∣ u.x)

@[simp] theorem mem_badX {u : Quad} {p N : ℕ} :
    u ∈ q135 p N ↔ u ∈ q94 N ∧ p ∣ u.x ∧ ¬p ∣ u.y := by
  simp only [q135, q134, Finset.mem_filter]; tauto

@[simp] theorem mem_keepY {u : Quad} {p N : ℕ} :
    u ∈ q136 p N ↔ u ∈ q94 N ∧ ¬p ∣ u.y := by
  simp only [q136, q134, Finset.mem_filter]; tauto

@[simp] theorem mem_good {u : Quad} {p N : ℕ} :
    u ∈ q137 p N ↔ u ∈ q94 N ∧ ¬ p ∣ u.x ∧ ¬p ∣ u.y := by
  simp only [q137, Finset.mem_filter, mem_keepY]; tauto

theorem q138 {u : Quad} {p N : ℕ} (hp : p.Prime)
    (h : u ∈ q135 p (p*N)) : p ∣ u.b := by
  obtain ⟨hu,hx,hy⟩ := mem_badX.mp h
  obtain ⟨_,_,_,_,he⟩ := mem_quadSet.mp hu
  have hsum : p ∣ u.a*u.x + u.b*u.y := by rw [he]; exact dvd_mul_right p N
  have hax : p ∣ u.a*u.x := dvd_mul_of_dvd_right hx u.a
  exact (hp.dvd_mul.mp ((Nat.dvd_add_iff_right hax).mpr hsum)).resolve_right hy

theorem q139 {u : Quad} {p N : ℕ} (hp : p.Prime)
    (h : u ∈ q135 p (p*N)) : q133 p u ∈ q136 p N := by
  obtain ⟨vb,hvb⟩ := q138 hp h
  obtain ⟨hu,⟨vx,hvx⟩,hy⟩ := mem_badX.mp h
  obtain ⟨ha,hb,hx,hypos,he⟩ := mem_quadSet.mp hu
  apply mem_keepY.mpr
  refine ⟨mem_quadSet.mpr ?_,hy⟩
  simp only [q133, hvb, hvx, Nat.mul_div_cancel_left _ hp.pos]
  refine ⟨ha,Nat.pos_of_ne_zero (fun hv => (Nat.ne_of_gt hb) (hvb.trans (by rw [hv,mul_zero]))),
    Nat.pos_of_ne_zero (fun hv => (Nat.ne_of_gt hx) (hvx.trans (by rw [hv,mul_zero]))),hypos,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  calc p*(u.a*vx + vb*u.y) = u.a*(p*vx) + (p*vb)*u.y := by ring
       _ = p*N := by simpa only [hvb, hvx] using he

theorem q140 {u : Quad} {p N : ℕ} (hp : p.Prime)
    (h : u ∈ q136 p N) : q132 p u ∈ q135 p (p*N) := by
  obtain ⟨hu,hy⟩ := mem_keepY.mp h
  obtain ⟨ha,hb,hx,hyp,he⟩ := mem_quadSet.mp hu
  apply mem_badX.mpr
  refine ⟨mem_quadSet.mpr ?_, dvd_mul_right p u.x, hy⟩
  exact ⟨ha,Nat.mul_pos hp.pos hb,Nat.mul_pos hp.pos hx,hyp,
    by simp only [q132]; rw [←he]; ring⟩

theorem q141 {u : Quad} {p N : ℕ} (hp : p.Prime)
    (h : u ∈ q135 p (p*N)) : q132 p (q133 p u) = u := by
  obtain ⟨_,hx,_⟩ := mem_badX.mp h
  have hb := q138 hp h
  apply Quad.ext <;> simp [q132, q133, Nat.mul_div_cancel' hb, Nat.mul_div_cancel' hx]

theorem q142 (u : Quad) {p : ℕ} (hp : p.Prime) : q133 p (q132 p u) = u := by
  apply Quad.ext <;> simp [q132, q133, Nat.mul_div_cancel_left _ hp.pos]

theorem q143 {R : Type*} [AddCommMonoid R] {p N : ℕ}
    (hp : p.Prime) (w : Quad → R) :
    ∑ u ∈ q135 p (p*N), w u = ∑ v ∈ q136 p N, w (q132 p v) := by
  apply Finset.sum_nbij' (q133 p) (q132 p)
  · exact fun _ h => q139 hp h
  · exact fun _ h => q140 hp h
  · exact fun _ h => q141 hp h
  · exact fun u _ => q142 u hp
  · exact fun _ h => congrArg w (q141 hp h).symm


theorem q144 {p N : ℕ} {u : Quad} :
    q131 u ∈ q134 p N ↔ u ∈ q134 p N := by
  simp only [q134, Finset.mem_filter, mem_quadSet, q131, add_comm (u.b * u.y)]
  tauto

theorem q145 {p N : ℕ} (w : Quad → ℤ) {q : ℤ}
    (hswap : ∀ u ∈ q134 p N, w (q131 u) ≡ w u [ZMOD q]) :
    (∑ u ∈ q136 p N, w u) + (∑ u ∈ q135 p N, w u) ≡
    (∑ u ∈ q134 p N, w u) [ZMOD q] := by
  let badY := (q134 p N).filter (fun u => p ∣ u.y)
  have heq : ∑ u ∈ q135 p N, w (q131 u) = ∑ u ∈ badY, w u := by
    apply Finset.sum_nbij' q131 q131
    · intro u h
      change q131 u ∈ (q134 p N).filter _
      obtain ⟨hprim,hx⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨q144.mpr hprim,hx⟩
    · intro u h
      obtain ⟨hprim,hy⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨q144.mpr hprim,hy⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  have hmod : (∑ u ∈ q135 p N, w u) ≡ (∑ u ∈ badY, w u) [ZMOD q] := by
    rw [←heq]
    exact Int.ModEq.sum fun u hu => (hswap u (Finset.mem_filter.mp hu).1).symm
  have hpart : (∑ u ∈ q136 p N,w u) + (∑ u ∈ badY,w u) = ∑ u ∈ q134 p N,w u := by
    rw [add_comm]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  rw [←hpart]
  exact Int.ModEq.rfl.add hmod

theorem q146 {p N : ℕ} (w : Quad → ℤ) :
    (∑ u ∈ q137 p N, w u) + (∑ u ∈ q135 p N, w u) = ∑ u ∈ q136 p N, w u := by
  have heq : q135 p N = (q136 p N).filter (fun u => p ∣ u.x) := by
    ext u; simp only [mem_badX, Finset.mem_filter, mem_keepY]; tauto
  rw [heq, add_comm]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Remove both exceptional residue axes, using determinant-preserving column scaling.
The q103 is represented in integers so successive prime-power moduli can be compared. -/
theorem q147 {p t : ℕ} (hp : p.Prime) (w : ℕ → Quad → ℤ)
    (hfull : ∀ s, (∑ u ∈ q134 p (p^s*t), w s u) ≡ 0 [ZMOD (p:ℤ)^s])
    (hswap : ∀ s u, u ∈ q134 p (p^s*t) →
      w s (q131 u) ≡ w s u [ZMOD (p:ℤ)^s])
    (hscale : ∀ s u, u ∈ q136 p (p^s*t) →
      w (s+1) (q132 p u) ≡ (p:ℤ)*w s u [ZMOD (p:ℤ)^(s+1)]) (s : ℕ) :
    (∑ u ∈ q137 p (p^s*t), w s u) ≡ 0 [ZMOD (p:ℤ)^s] := by
  have hkeep (k : ℕ) (hb : (∑ u ∈ q135 p (p^k*t), w k u) ≡ 0 [ZMOD (p:ℤ)^k]) :
      (∑ u ∈ q136 p (p^k*t), w k u) ≡ 0 [ZMOD (p:ℤ)^k] := by
    have h := (q145 (w k) (hswap k)).trans (hfull k)
    simpa using h.sub hb
  have hbad (k : ℕ) : (∑ u ∈ q135 p (p^k*t), w k u) ≡ 0 [ZMOD (p:ℤ)^k] := by
    induction k with
    | zero => simp [Int.ModEq]
    | succ k ih =>
      have hN : p^(k+1)*t = p*(p^k*t) := by ring
      rw [hN, q143 hp (w (k+1))]
      have hh := Int.ModEq.sum (fun u hu => hscale k u hu)
      have hpk : p * (p:ℤ)^k = (p:ℤ)^(k+1) := by ring
      rw [← Finset.mul_sum] at hh
      exact hh.trans (by simpa only [hpk,mul_zero] using (hkeep k ih).mul_left' (c := (p:ℤ)))
  have h := (hkeep s (hbad s)).sub (hbad s)
  rwa [←q146, add_sub_cancel_right, sub_zero] at h

end BalaFilter

end

/- SlopeBridge -/
section

namespace BalaSlope
open Bala

theorem q148 {p s N : ℕ} (hp : p.Prime) (hn : p^s ∣ N)
    {u : Quad} (hu : u ∈ BalaFilter.q134 p N) :
    q103 p s (BalaFilter.q131 u) ≡ q103 p s u [ZMOD (p : ℤ)^s] := by
  have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨hq,hu'⟩ := Finset.mem_filter.mp hu
  have he := (mem_quadSet.mp hq).2.2.2.2
  have hprim : ¬p ∣ u.y ∨ ¬p ∣ u.x := by tauto
  rw [←Nat.cast_pow, ←ZMod.intCast_eq_intCast_iff]
  rw [q104, q104]
  dsimp [BalaFilter.q131]
  rw [q105 hp hn he hprim]
  ring

theorem q149 {p s : ℕ} (hp : p.Prime) (hpo : Odd p) {u : Quad} (hy : ¬p ∣ u.y) :
    q103 p (s+1) (BalaFilter.q132 p u) ≡
      (p : ℤ)*q103 p s u [ZMOD (p:ℤ)^(s+1)] := by
  have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p^(s+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := q106 (s:=s) hp hy
  let v := BalaFilter.q132 p u
  have hv : (((q95 p (s+1) v).val : ℤ) : ZMod (p^s)) =
      (((q95 p s u).val : ℤ) : ZMod (p^s)) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.castHom_apply,
      ← ZMod.natCast_val, v, BalaFilter.q132] using h
  have he := (ZMod.intCast_eq_intCast_iff ..).mp hv
  have he' := ((((he.pow 4).mul_right (u.x : ℤ)).mul_right (u.y : ℤ)).mul_right (q100 u.x)).mul_right
    (q100 u.y)
  have hmul := he'.mul_left' (c := (p : ℤ))
  convert hmul using 1
  all_goals (try dsimp only [q103,BalaFilter.q132,v])
  all_goals (try rw [q102 hpo])
  all_goals (push_cast; ring)

theorem q150 {p s N : ℕ} (hp : p.Prime) (hn : p^s ∣ N)
    {u : Quad} (hq : u ∈ q94 N) (_hne : u.a ≠ u.b) :
    q95 p s (BalaChain.q108 u) = q95 p s u := by
  have he := (mem_quadSet.mp hq).2.2.2.2
  by_cases h : p ∣ u.x ∧ p ∣ u.y
  · obtain ⟨hx,hy⟩ := h
    unfold BalaChain.q108
    split <;> simp [q95,hx,hy,dvd_add hx hy]
  have hprim : ¬p ∣ u.y ∨ ¬p ∣ u.x := by tauto
  obtain ⟨ha,hb⟩ := q98 hp hn he hprim
  by_cases hlt : u.b < u.a
  · simp only [BalaChain.q108, if_pos hlt]
    apply q97 hp
    · change ¬p ∣ u.x+u.y ∨ ¬p ∣ u.x
      by_cases hx : p ∣ u.x
      · left; intro hz; exact h ⟨hx,(Nat.dvd_add_iff_right hx).mpr hz⟩
      · exact Or.inr hx
    · constructor
      · change _ * ((u.x+u.y:ℕ):ZMod (p^s)) = ((u.a-u.b:ℕ):ZMod (p^s))
        rw [Nat.cast_add,Nat.cast_sub hlt.le,mul_add,ha,hb]; ring
      · exact hb
  · simp only [BalaChain.q108, if_neg hlt]
    apply q97 hp
    · change ¬p ∣ u.y ∨ ¬p ∣ u.x+u.y
      by_cases hy : p ∣ u.y
      · right; intro hz; exact h ⟨(Nat.dvd_add_iff_left hy).mpr hz,hy⟩
      · exact Or.inl hy
    · constructor
      · exact ha
      · change _ * ((u.x+u.y:ℕ):ZMod (p^s)) = -((u.b-u.a:ℕ):ZMod (p^s))
        rw [Nat.cast_add,Nat.cast_sub (by omega : u.a ≤ u.b),mul_add,ha,hb]; ring

end BalaSlope

end

/- Terminal -/
section

namespace BalaTerminal

open Finset

/-- Reindex a residue sum by multiplication by a unit. The multiplier on the
summand can be cancelled if its difference from one is also a unit. -/
private theorem q151 {q : ℕ} [NeZero q]
    (F : ZMod q → ZMod q) (u : (ZMod q)ˣ) (c : ZMod q) (hc : IsUnit (c - 1))
    (h : ∀ x, c * F ((u : ZMod q) * x) = F x) :
    ∑ x : ZMod q, F x = 0 := by
  have eq₁ := Equiv.sum_comp u.mulLeft F
  change (∑ x : ZMod q, F ((u : ZMod q) * x)) = ∑ x : ZMod q, F x at eq₁
  have eq₂ : c * (∑ x : ZMod q, F x) = ∑ x : ZMod q, F x := by
    calc
      _ = c * (∑ x : ZMod q, F ((u : ZMod q) * x)) := by rw [eq₁]
      _ = _ := by simp only [mul_sum, h]
  have hc0 : (c - 1) * (∑ x : ZMod q, F x) = 0 := by rw [sub_mul, one_mul, eq₂, sub_self]
  simpa using (hc.mul_right_eq_zero.mp hc0)

private theorem q152 (q : ℕ) [NeZero q] (F : ZMod q → ZMod q) :
    (∑ x ∈ range q, F x) = ∑ x : ZMod q, F x := by
  rw [← Fin.sum_univ_eq_sum_range]
  convert (ZMod.finEquiv q).toEquiv.sum_comp F using 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => exact Fin.natCast_eq_mk _

/-- A full residue block with sum zero contributes zero at any multiple. -/
theorem q153 {q D : ℕ} [NeZero q] (hq : q ∣ D) (F : ZMod q → ZMod q)
    (hz : (∑ x : ZMod q, F x) = 0) : (∑ x ∈ range D, F x) = 0 := by
  obtain ⟨k, rfl⟩ := hq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    simpa using (q152 q F).trans hz

noncomputable def q154 {q : ℕ} (x : ZMod q) : ZMod q := by
  classical exact if IsUnit x then x⁻¹ ^ 2 else 0

/-- The complete inverse-square sum over units vanishes at every p-power, p≥7. -/
theorem q155 {p l : ℕ} (hp : Nat.Prime p) (h7 : 5 ≤ p) (hl : 0 < l) :
    letI : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
    (∑ x : ZMod (p ^ l), q154 x) = 0 := by
  letI : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu : Nat.Coprime 2 (p ^ l) := hp.coprime_pow_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  let u := ZMod.unitOfCoprime 2 hu
  apply q151 q154 u 4
  · norm_num
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hl (a := 3)).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  intro x
  classical
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    have huv : IsUnit ((u : ZMod (p ^ l)) * v) := u.isUnit.mul v.isUnit
    simp only [q154, if_pos huv, if_pos v.isUnit]
    rw [← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, mul_inv_rev]
    simp only [Units.val_mul]
    have hh : (4 : ZMod (p ^ l)) = (↑u : ZMod (p ^ l)) ^ 2 := by
      dsimp [u, ZMod.coe_unitOfCoprime]
      norm_num
    rw [hh]
    calc
      _ = ((u : ZMod (p ^ l)) * ↑u⁻¹) ^ 2 * (↑v⁻¹ : ZMod (p ^ l)) ^ 2 := by ring
      _ = _ := by simp
  · have hux : ¬ IsUnit ((u : ZMod (p ^ l)) * x) := by
      intro h
      exact hx (isUnit_of_mul_isUnit_right h)
    simp [q154, hx, hux]

/-- Same sum over the original natural indices, including 0 with contribution 0. -/
theorem q156 {p l D : ℕ} (hp : Nat.Prime p) (h7 : 5 ≤ p)
    (hl : 0 < l) (hD : p ^ l ∣ D) :
    (∑ x ∈ range D, if p ∣ x then 0 else ((x : ZMod (p ^ l))⁻¹) ^ 2) = 0 := by
  classical
  letI : NeZero (p ^ l) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have q49 := q153 hD q154 (q155 hp h7 hl)
  convert q49 using 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p ∣ x <;> simp [q154, ZMod.isUnit_natCast_iff_not_dvd_pow hp hl, h]

private def q157 (p s D : ℕ) : ZMod (p^s) :=
  ∑ x ∈ range D, if p ∣ x then 0 else ((x : ZMod (p^s))⁻¹)^2

private theorem q158 {p s D : ℕ} (hp : p.Prime)
    (f : ZMod (p^(s+1)) →+* ZMod (p^s)) :
    f (q157 p (s+1) D) = q157 p s D := by
  unfold q157
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p ∣ x
  · simp [hx]
  simp only [hx, if_false, map_pow]
  congr 1
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have he := congrArg f (ZMod.coe_mul_inv_eq_one x
    (hp.coprime_pow_of_not_dvd hx : Nat.Coprime x (p^(s+1))))
  simpa using he

private theorem q159 {p s D g : ℕ} (hp : p.Prime) (h7 : 5 ≤ p)
    (hD : p^s ∣ g*D) : (g : ZMod (p^s)) * q157 p s D = 0 := by
  induction s generalizing g with
  | zero =>
    letI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ s ih =>
    by_cases hg : p ∣ g
    · obtain ⟨k,rfl⟩ := hg
      have hlow : p^s ∣ k*D := Nat.dvd_of_mul_dvd_mul_left hp.pos
        (by simpa only [pow_succ', Nat.mul_assoc] using hD)
      let f := ZMod.castHom (pow_dvd_pow p (Nat.le_succ s)) (ZMod (p^s))
      let z : ZMod (p^(s+1)) := (k : ZMod (p^(s+1))) * q157 p (s+1) D
      have hmap : f z = 0 := by
        simp only [z, map_mul, map_natCast, q158 hp f]
        exact ih hlow
      letI : NeZero (p^(s+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hd : p^s ∣ z.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
        have eqv := congrArg f (ZMod.natCast_zmod_val z)
        rwa [map_natCast, hmap] at eqv)
      have hpz : (p : ZMod (p^(s+1))) * z = 0 := by
        rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        exact (pow_succ' p s).dvd.trans (Nat.mul_dvd_mul_left p hd)
      simpa only [Nat.cast_mul, mul_assoc, z] using hpz
    · have hq := (hp.coprime_pow_of_not_dvd (m := s+1) hg).symm.dvd_of_dvd_mul_left hD
      change _ * (∑ x ∈ range D, if p ∣ x then 0 else ((x : ZMod (p^(s+1)))⁻¹)^2) = _
      rw [q156 hp h7 (Nat.zero_lt_succ _) hq, mul_zero]

/-- Multiplying by g supplies any powers of p missing from the block length. -/
theorem q160 {p s D g : ℕ} (hp : p.Prime) (h7 : 5 ≤ p)
    (hD : p^s ∣ g * D) :
    (g : ZMod (p^s)) * (∑ x ∈ range D, if p ∣ x then 0 else ((x : ZMod (p^s))⁻¹)^2) = 0 :=
  q159 hp h7 hD

private theorem q161 {A : Type*} [AddCommMonoid A] (f : ℕ → A)
    (D : ℕ) (hf : f 0 = 0) : (∑ x ∈ Ioo 0 D, f x) = ∑ x ∈ range D, f x := by
  apply Finset.sum_subset
  · intro x hx
    exact mem_range.mpr (mem_Ioo.mp hx).2
  · intro x hx h
    have hx0 : x = 0 := by
      by_contra ht
      exact h (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero ht, mem_range.mp hx⟩)
    simpa [hx0] using hf

theorem q162 {p s D g : ℕ} (hp : p.Prime) (h7 : 5 ≤ p)
    (hD : p^s ∣ g * D) :
    (g : ZMod (p^s)) * (∑ x ∈ Ioo 0 D, if p ∣ x then 0 else ((x : ZMod (p^s))⁻¹)^2) = 0 := by
  rw [q161 _ D (by simp)]
  exact q160 hp h7 hD

end BalaTerminal

end

/- Boundary -/
section

namespace BalaBoundary

open Bala BalaChain BalaSlope BalaTerminal

theorem q163 {p s n : ℕ} :
    (∑ z ∈ (q94 n).filter (fun z => z.x = z.y),
      (BalaSlope.q95 p s z)^4 * q115 z) = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  have h0 : q115 (R := ZMod (p^s)) z = 0 := by
    unfold q115
    rw [h]
    split_ifs <;> simp
  rw [h0, mul_zero]

/-- the constant attached to a leaf -/
def q164 {q : ℕ} (D : ℕ) : ZMod q :=
  if D % 2 = 0 then 0 else 2

private theorem q165 {p s g D i : ℕ} (hp : p.Prime) (hi : i < D)
    (hD : p^s ∣ g*D) :
    (BalaSlope.q95 p s ⟨g,g,i,D-i⟩)^4 * q115 (q108 ⟨g,g,i,D-i⟩) =
      (g : ZMod (p^s))^4 * (if p ∣ i then 0 else q164 D * ((i : ZMod (p^s))⁻¹)^2) := by
  have hsum : i + (D-i) = D := Nat.add_sub_of_le hi.le
  have hzero : (g : ZMod (p^s)) * (D : ZMod (p^s))=0 := by
    rw [←Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hD
  by_cases hpi : p ∣ i
  · by_cases hpy : p ∣ D-i
    · simp [BalaSlope.q95,hpi,hpy]
    · have hnD : ¬p ∣ D := by
        intro hh
        rw [← hsum] at hh
        exact hpy ((Nat.dvd_add_right hpi).mp hh)
      have hg := (hp.coprime_pow_of_not_dvd (m:=s) hnD).symm.dvd_of_dvd_mul_right hD
      have hgz : (g : ZMod (p^s)) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hg
      simp [BalaSlope.q95,hpi,hpy,hgz]
  · have he : g*i + g*(D-i) = g*D := by rw [←Nat.mul_add, hsum]
    have hcompat := q98 (u:=⟨g,g,i,D-i⟩) hp hD he (Or.inr hpi)
    have hiunit := ZMod.coe_mul_inv_eq_one i (hp.coprime_pow_of_not_dvd (m:=s) hpi)
    have hsl : BalaSlope.q95 p s ⟨g,g,i,D-i⟩ = -(g : ZMod (p^s)) * (i : ZMod (p^s))⁻¹ := by
      calc _ = BalaSlope.q95 p s ⟨g,g,i,D-i⟩ * ((i : ZMod (p^s)) * (i : ZMod (p^s))⁻¹) := by rw [hiunit,mul_one]
           _ = _ := by rw [←mul_assoc, hcompat.2]
    rw [hsl,if_neg hpi]
    simp only [q108, lt_self_iff_false, if_false, q115, hsum, Nat.cast_sub hi.le, q164]
    have hDi : (D - i) % 2 = (D % 2 + i % 2) % 2 := by omega
    rw [hDi]
    rcases Nat.mod_two_eq_zero_or_one D with hd | hd <;>
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;> simp only [hd, h2] <;> norm_num <;>
      first
        | linear_combination (2*(g:ZMod (p^s))^3*((i:ZMod (p^s))⁻¹)^4*(D:ZMod (p^s))) * hzero
        | linear_combination (2*(g:ZMod (p^s))^4*((i:ZMod (p^s))⁻¹)^2*((i:ZMod (p^s))*(i:ZMod (p^s))⁻¹+1)) * hiunit
        | linear_combination (2*(g:ZMod (p^s))^3*((i:ZMod (p^s))⁻¹)^4*((D:ZMod (p^s))-2*i)) * hzero +
            (2*(g:ZMod (p^s))^4*((i:ZMod (p^s))⁻¹)^2*((i:ZMod (p^s))*(i:ZMod (p^s))⁻¹+1)) * hiunit

theorem q166 {p s n : ℕ} (hp : p.Prime) (h7 : 5 ≤ p) (hn : p^s ∣ n) :
    (∑ z ∈ (q94 n).filter (fun z => z.a = z.b),
      (BalaSlope.q95 p s z)^4 * q115 (q108 z)) = 0 := by
  rw [q130]
  apply Finset.sum_eq_zero
  intro g hg
  have hgd := Nat.dvd_of_mem_divisors hg
  have hD : p^s ∣ g*(n/g) := by rw [Nat.mul_div_cancel' hgd]; exact hn
  rw [Finset.sum_congr rfl (fun i hi => q165 hp (Finset.mem_Ioo.mp hi).2 hD), ← Finset.mul_sum]
  have hE : (∑ i ∈ Finset.Ioo 0 (n/g), if p ∣ i then (0 : ZMod (p^s)) else
        q164 (n/g) * ((i : ZMod (p^s))⁻¹)^2) =
      q164 (n/g) * ∑ i ∈ Finset.Ioo 0 (n/g), if p ∣ i then (0 : ZMod (p^s)) else
        ((i : ZMod (p^s))⁻¹)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [hE]
  calc _ = (g : ZMod (p^s))^3 * q164 (n/g) * ((g : ZMod (p^s)) *
        ∑ i ∈ Finset.Ioo 0 (n/g), if p ∣ i then (0 : ZMod (p^s)) else ((i : ZMod (p^s))⁻¹)^2) := by ring
    _ = 0 := by rw [q162 hp h7 hD, mul_zero]

end BalaBoundary

end

/- Estimate -/
section

namespace BalaEstimate

open Bala BalaSlope BalaFilter

theorem q167 {p s N : ℕ} (hp : p.Prime) (h7 : 5 ≤ p) (hn : p^s ∣ N) :
    (∑ u ∈ q134 p N, q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s] := by
  cases s with
  | zero => simp [Int.ModEq]
  | succ k =>
    let s := k+1
    have : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
    change (∑ u ∈ q134 p N, q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s]
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [q104]
    have hT := BalaChain.q117 (R:=ZMod (p^s)) N (fun u => (BalaSlope.q95 p s u)^4)
      (BalaChain.q115 (R := ZMod (p^s)))
      (fun z => 2 * z.x * z.y * ((q100 z.x : ℤ) : ZMod (p^s)) * ((q100 z.y : ℤ) : ZMod (p^s)))
      (fun z => BalaChain.q116 z)
      (fun u hu h => congrArg (fun t : ZMod (p^s) => t^4) (q150 hp hn hu h))
    rw [BalaBoundary.q163,add_zero,
      BalaBoundary.q166 hp h7 hn] at hT
    have htot : (2 : ZMod (p^s)) * ∑ u ∈ q94 N, (BalaSlope.q95 p s u)^4*u.x*u.y*
        ((q100 u.x : ℤ) : ZMod (p^s)) * ((q100 u.y : ℤ) : ZMod (p^s)) = 0 := by
      rw [Finset.mul_sum]
      convert hT using 1
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have ht : IsUnit (2 : ZMod (p^s)) := by
      have hcop := hp.coprime_pow_of_not_dvd (m:=s) (show ¬p ∣ 2 by
        intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
      exact (ZMod.isUnit_iff_coprime 2 (p^s)).2 hcop
    have hall := ht.mul_left_cancel (show (2 : ZMod (p^s)) *
      (∑ u ∈ q94 N, (BalaSlope.q95 p s u)^4*u.x*u.y*
        ((q100 u.x : ℤ) : ZMod (p^s)) * ((q100 u.y : ℤ) : ZMod (p^s))) = 2*0 by simpa using htot)
    rw [←hall]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnot
    have hh : p ∣ u.x ∧ p ∣ u.y := by
      by_contra h; exact hnot (Finset.mem_filter.mpr ⟨hu,h⟩)
    simp [BalaSlope.q95,hh.1,hh.2]

theorem q168 {p s N : ℕ} (hp : p.Prime) (h7 : 5 ≤ p) (hn : p^s ∣ N) :
    (∑ u ∈ q137 p N, q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s] := by
  obtain ⟨t,rfl⟩ := hn
  apply q147 hp
  · intro j; exact q167 hp h7 (dvd_mul_right _ _)
  · intro j u hu; exact q148 hp (dvd_mul_right _ _) hu
  · intro j u hu; exact q149 hp (hp.odd_of_ne_two (by omega)) (mem_keepY.mp hu).2

end BalaEstimate

end

/- Cartier -/
section

namespace BalaFrob

open PowerSeries Finset

noncomputable def q169 {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    PowerSeries R := mk fun n => coeff (p*n) f

lemma q170 {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (q169 p f) = coeff (p*n) f := coeff_mk _ _

lemma q171 {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0)
    (f b : PowerSeries R) : q169 p (expand p hp f * b) = f * q169 p b := by
  classical
  ext n
  rw [q170, coeff_mul, coeff_mul]
  let big := Finset.HasAntidiagonal.antidiagonal (p*n)
  let hit := big.filter (fun t : ℕ × ℕ => p ∣ t.1)
  let F := fun t : ℕ × ℕ => coeff t.1 (expand p hp f) * coeff t.2 b
  change ∑ t ∈ big, F t = _
  calc
    _ = ∑ t ∈ hit, F t := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro t ht hnone
      have hnd : ¬p ∣ t.1 := fun h => hnone (Finset.mem_filter.mpr ⟨ht, h⟩)
      simp [F, coeff_expand_of_not_dvd _ _ _ hnd]
    _ = _ := by
      symm
      refine Finset.sum_bij' (fun t _ => (p*t.1,p*t.2)) (fun t _ => (t.1/p,t.2/p))
        (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
        (fun t ht => ?_)
      · have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [← Nat.mul_add, ha]),
          dvd_mul_right _ _⟩
      · obtain ⟨hbig, h1⟩ := Finset.mem_filter.mp ht
        have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hbig
        have h2 : p ∣ t.2 := (Nat.dvd_add_iff_right h1).mpr (ha ▸ dvd_mul_right _ _)
        apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp)
        rw [Nat.mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2, ha]
      · simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      · obtain ⟨hbig, h1⟩ := Finset.mem_filter.mp ht
        have ha := Finset.HasAntidiagonal.mem_antidiagonal.mp hbig
        have h2 : p ∣ t.2 := (Nat.dvd_add_iff_right h1).mpr (ha ▸ dvd_mul_right _ _)
        simp [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
      · simp [F, q170, coeff_expand_mul]

end BalaFrob

end

/- Convolution -/
section

namespace BalaConv

open Bala PowerSeries

noncomputable def q172 (p a x : ℕ) : ℚ :=
  if ¬p ∣ x then (a : ℚ)^2 * (BalaProduct.q0 (x) * (x : ℚ)⁻¹) else 0

noncomputable def q173 (p : ℕ) : PowerSeries ℚ :=
  mk (fun n => ∑ x ∈ n.divisors, q172 p (n/x) x)

theorem q174 (p n : ℕ) : coeff n (q173 p) =
    ∑ x ∈ n.divisors, (if ¬p ∣ x then ((n/x : ℕ) : ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹) else 0) := by
  simp [q173, q172]

theorem q175 (p n : ℕ) : coeff n (q173 p) =
    ∑ d ∈ n.divisorsAntidiagonal, q172 p d.1 d.2 := by
  rw [← Nat.map_div_left_divisors, Finset.sum_map]
  simp only [q173,coeff_mk]
  rfl

abbrev q176 := (_i : ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))

def q177 (N : ℕ) : Finset q176 :=
  (Finset.HasAntidiagonal.antidiagonal N).sigma (fun i : ℕ × ℕ =>
    i.1.divisorsAntidiagonal ×ˢ i.2.divisorsAntidiagonal)

def q178 (t : q176) : Quad := ⟨t.2.1.1,t.2.2.1,t.2.1.2,t.2.2.2⟩
def q179 (u : Quad) : q176 := ⟨(u.a*u.x,u.b*u.y),((u.a,u.x),(u.b,u.y))⟩

lemma q180 {N} {t : q176} (ht : t ∈ q177 N) : q178 t ∈ q94 N := by
  rcases t with ⟨⟨i,j⟩,⟨a,x⟩,⟨b,y⟩⟩
  obtain ⟨hij, hm⟩ := Finset.mem_sigma.mp ht
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
  obtain ⟨hax,hi⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  obtain ⟨hby,hj⟩ := Nat.mem_divisorsAntidiagonal.mp hy
  have hpos := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  have hpos' := Nat.ne_zero_of_mem_divisorsAntidiagonal hy
  simpa [q178,hax,hby, Nat.pos_of_ne_zero hpos.1, Nat.pos_of_ne_zero hpos.2,
    Nat.pos_of_ne_zero hpos'.1, Nat.pos_of_ne_zero hpos'.2] using Finset.HasAntidiagonal.mem_antidiagonal.mp hij

lemma q181 {N} {u : Quad} (hu : u ∈ q94 N) : q179 u ∈ q177 N := by
  obtain ⟨ha,hb,hx,hy,eq⟩ := mem_quadSet.mp hu
  exact Finset.mem_sigma.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr eq,
    Finset.mem_product.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos ha hx).ne'⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hb hy).ne'⟩⟩⟩

lemma q182 {N} {t : q176} (ht : t ∈ q177 N) : q179 (q178 t) = t := by
  rcases t with ⟨⟨i,j⟩,⟨a,x⟩,⟨b,y⟩⟩
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp ht).2
  have e1 : a*x=i := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have e2 : b*y=j := (Nat.mem_divisorsAntidiagonal.mp hy).1
  subst i; subst j; rfl

theorem q183 (p N : ℕ) : coeff N (q173 p ^ 2) =
    ∑ u ∈ q94 N, q172 p u.a u.x * q172 p u.b u.y := by
  rw [pow_two, coeff_mul]
  simp_rw [q175, Finset.sum_mul_sum]
  calc
    _ = ∑ t ∈ q177 N, q172 p (q178 t).a (q178 t).x *
          q172 p (q178 t).b (q178 t).y := by
        rw [q177, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.sum_product i.1.divisorsAntidiagonal i.2.divisorsAntidiagonal
          (fun axy : (ℕ × ℕ) × (ℕ × ℕ) => q172 p axy.1.1 axy.1.2 * q172 p axy.2.1 axy.2.2)).symm
    _ = _ := by
      apply Finset.sum_nbij' q178 q179
      · exact fun i hi => q180 hi
      · exact fun u hu => q181 hu
      · exact fun i hi => q182 hi
      · intro u hu; rfl
      · intro u hu; rfl

theorem q184 (p N : ℕ) : coeff N (q173 p ^ 2) =
    ∑ u ∈ (q94 N).filter (fun u => ¬p ∣ u.x ∧ ¬p ∣ u.y),
      (BalaProduct.q0 (u.x) * BalaProduct.q0 (u.y)) * ((u.a : ℚ)^2 * (u.b : ℚ)^2) / ((u.x : ℚ) * (u.y : ℚ)) := by
  rw [q183, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hx : p ∣ u.x <;> by_cases hy : p ∣ u.y <;> simp [q172, hx, hy, div_eq_mul_inv]
  all_goals try ring

end BalaConv

end

/- LocalLog -/
section

namespace BalaConv

open PowerSeries BalaFrob

lemma q185 (p n : ℕ) [hp : Fact p.Prime] : coeff n (q173 p) ∈ q79 p := by
  rw [q174]
  apply (q79 p).sum_mem
  intro x hx
  by_cases ht : p ∣ x
  · simp [ht]
  · rw [if_pos ht]
    have hCast : ((n/x : ℕ) : ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹) =
        ((((n/x : ℕ) : ℤ))^2 * BalaSlope.q100 x : ℤ) / (x : ℚ) := by
      rw [← BalaSlope.q101]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      ring
    rw [hCast]
    exact q82 _ _ ht

noncomputable def q186 (p : ℕ) [Fact p.Prime] : PowerSeries (q79 p) :=
  mk fun n => ⟨coeff n (q173 p), q185 p n⟩

theorem q187 (p : ℕ) [Fact p.Prime] :
    PowerSeries.map (q79 p).subtype (q186 p) = q173 p := by
  ext n
  rw [coeff_map]
  simp only [q186, coeff_mk, Subring.subtype_apply]

end BalaConv

end

/- RationalLift -/
section

namespace BalaConv

open BalaFrob

/-- Simultaneously clear all rational denominators and every residue denominator. -/
lemma q188 {α : Type*} [DecidableEq α] {p s : ℕ} (hp : p.Prime)
    (T : Finset α) (a : α → ℤ) (b : α → ℕ) (z : α → ZMod (p^s))
    (hu : ∀ i ∈ T, ¬p ∣ b i)
    (hz : ∀ i ∈ T, z i * (b i : ZMod (p^s)) = (a i : ZMod (p^s))) :
    ∃ (A : ℤ) (B : ℕ), ¬p ∣ B ∧
      (∑ i ∈ T, (a i : ℚ)/(b i : ℚ)) = (A : ℚ)/(B : ℚ) ∧
      (∑ i ∈ T, z i) * (B : ZMod (p^s)) = (A : ZMod (p^s)) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0,1,hp.not_dvd_one,by simp,by simp⟩
  | @insert i T hi ih =>
    have hTu : ∀ j ∈ T, ¬p ∣ b j := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hTz : ∀ j ∈ T, z j * (b j : ZMod (p^s)) = (a j : ZMod (p^s)) :=
      fun j hj => hz j (Finset.mem_insert_of_mem hj)
    obtain ⟨A,B,hB,hR,hZ⟩ := ih hTu hTz
    have hbi := hu i (Finset.mem_insert_self _ _)
    have hzi := hz i (Finset.mem_insert_self _ _)
    refine ⟨a i * B + A * (b i : ℤ), b i * B, fun h => (hp.dvd_mul.mp h).elim hbi hB, ?_, ?_⟩
    · have hbi0 : (b i : ℚ) ≠ 0 := by exact_mod_cast (fun (he : b i = 0) => hbi (he ▸ dvd_zero p))
      have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast (fun (he : B = 0) => hB (he ▸ dvd_zero p))
      rw [Finset.sum_insert hi, hR]
      push_cast
      field_simp
    · rw [Finset.sum_insert hi]
      push_cast
      calc
        _ = (z i * (b i : ZMod (p^s))) * B +
            ((∑ j ∈ T, z j) * B) * b i := by ring
        _ = _ := by rw [hzi,hZ]

lemma q189 {α : Type*} [DecidableEq α] {p s : ℕ}
    [hp : Fact p.Prime] (T : Finset α) (a : α → ℤ) (b : α → ℕ) (z : α → ZMod (p^s))
    (hu : ∀ i ∈ T, ¬p ∣ b i)
    (hz : ∀ i ∈ T, z i * (b i : ZMod (p^s)) = (a i : ZMod (p^s)))
    (h : (∑ i ∈ T, z i) = 0) :
    (∑ i ∈ T, (a i : ℚ)/(b i : ℚ)) / (p : ℚ)^s ∈ q79 p := by
  obtain ⟨A,B,hB,hR,hZ⟩ := q188 hp.out T a b z hu hz
  rw [h,zero_mul] at hZ
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hZ.symm
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [hR, hk]
  push_cast
  convert q82 k B hB using 1
  field_simp

end BalaConv

end

/- SquareLocal -/
section

namespace BalaConv

open PowerSeries Bala BalaFrob BalaSlope BalaFilter

lemma q190 (p N : ℕ) :
    coeff N (q173 p ^ 2) =
    ∑ u ∈ q137 p N, (((BalaSlope.q100 u.x * BalaSlope.q100 u.y * (u.a^2*u.b^2 : ℕ) : ℤ) : ℚ) / ((u.x*u.y : ℕ) : ℚ)) := by
  rw [q184]
  have he : (q94 N).filter (fun u => ¬p ∣ u.x ∧ ¬p ∣ u.y) = q137 p N := by
    ext; simp only [Finset.mem_filter, mem_good]
  rw [he]
  apply Finset.sum_congr rfl
  intro u _
  push_cast
  simp only [BalaSlope.q101]
  try ring

lemma q191 {p s N : ℕ} [hp : Fact p.Prime] (hN : p^s ∣ N)
    (h : (∑ u ∈ q137 p N, q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s]) :
    coeff N (q173 p ^ 2) / (p : ℚ)^s ∈ q79 p := by
  let _ : NeZero (p^s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
  rw [q190]
  apply q189 (q137 p N)
      (fun u => BalaSlope.q100 u.x * BalaSlope.q100 u.y * ((u.a^2*u.b^2 : ℕ) : ℤ)) (fun u => u.x*u.y)
      (fun u => (q103 p s u : ZMod (p^s)))
  · intro u hu hd
    obtain ⟨_,hx,hy⟩ := mem_good.mp hu
    exact (hp.out.dvd_mul.mp hd).elim hx hy
  · intro u hu
    obtain ⟨hz,hx,hy⟩ := mem_good.mp hu
    have he := (mem_quadSet.mp hz).2.2.2.2
    obtain ⟨h1,h2⟩ := q98 hp.out hN he (Or.inl hy)
    rw [q104]
    push_cast
    calc
      _ = ((q95 p s u)*u.y)^2 * ((q95 p s u)*u.x)^2 * ((q100 u.x : ℤ) : ZMod (p^s)) *
            ((q100 u.y : ℤ) : ZMod (p^s)) := by ring
      _ = _ := by rw [h1,h2]; ring
  · rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff] at h
    simpa using h

/-- The Cartier square is p times the Euler derivative of a p-integral series. -/
lemma q192 {p n : ℕ} [hp : Fact p.Prime]
    (h : ∀ s t, (∑ u ∈ q137 p (p^s*t), q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s]) :
    coeff (p*n) (q173 p ^ 2) / ((p : ℚ)*n) ∈ q79 p := by
  by_cases h0 : n = 0
  · simp [h0]
  obtain ⟨e,m,hu,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
  have hN : p*n = p^(e+1)*m := by rw [hn]; ring
  have hv := q191 (N:=p^(e+1)*m) (dvd_mul_right _ _) (h (e+1) m)
  have hd := (q79 p).mul_mem hv (q81 1 m hu)
  rw [hN, hn]
  convert hd using 1
  push_cast
  simp only [pow_succ, div_eq_mul_inv, mul_inv_rev, one_mul, mul_assoc, mul_left_comm, mul_comm]

theorem q193 {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ s t, (∑ u ∈ q137 p (p^s*t), q103 p s u) ≡ 0 [ZMOD (p:ℤ)^s]) :
    ∃ b : PowerSeries (q79 p),
      q169 p (q186 p^2) = C (p : q79 p) * q86 b := by
  let b : PowerSeries (q79 p) := mk fun n =>
    ⟨coeff (p*n) (q173 p ^ 2) / ((p : ℚ)*n), q192 h⟩
  refine ⟨b,?_⟩
  ext n
  rw [q170, coeff_C_mul, q87]
  have hm := congrArg (coeff (p*n)) (congrArg (fun f : PowerSeries ℚ => f^2) (q187 p))
  rw [← map_pow, coeff_map] at hm
  change ((coeff (p*n) (q186 p^2) : q79 p) : ℚ) =
    (p : ℚ) * ((n : ℚ) * ((coeff n b : q79 p) : ℚ))
  rw [show ((coeff (p*n) (q186 p^2) : q79 p) : ℚ) = coeff (p*n) (q173 p^2) from hm]
  simp only [b, coeff_mk]
  by_cases hn : n = 0
  · simp only [hn,mul_zero,Nat.cast_zero,zero_mul,mul_zero]
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,q174]
    simp
  · have hnp : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hpp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp

end BalaConv

end

/- LambdaEigen -/
section

namespace BalaConv
open PowerSeries BalaFrob

private lemma q194 (p n : ℕ) : coeff n (q173 p) =
    ∑ x ∈ n.divisors.filter (fun x => ¬ p ∣ x), ((n/x : ℕ):ℚ)^2 * (BalaProduct.q0 (x) * (x:ℚ)⁻¹) := by
  rw [q174, Finset.sum_filter]

private lemma q195 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p*n).divisors.filter (fun x => ¬ p ∣ x) =
    n.divisors.filter (fun x => ¬ p ∣ x) := by
  ext x
  simp only [Finset.mem_filter,Nat.mem_divisors,mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨hd,hn⟩,hu⟩
    have hc : x.Coprime p := (hp.coprime_iff_not_dvd.mpr hu).symm
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd, hn.2⟩,hu⟩
  · rintro ⟨⟨hd,hn⟩,hu⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd p, ⟨hp.ne_zero,hn⟩⟩,hu⟩

theorem q196 {p : ℕ} (hp : p.Prime) :
    q169 p (q173 p) = C ((p:ℚ)^2) * q173 p := by
  ext n
  rw [q170,coeff_C_mul,q194,q194,q195 hp,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hd : x ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx).1
  rw [Nat.mul_div_assoc _ hd, Nat.cast_mul]
  ring

theorem q197 (p : ℕ) : constantCoeff (q173 p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,q174]
  simp

end BalaConv

end

/- Eigen -/
section

namespace BalaConv

open PowerSeries BalaFrob

theorem q198 {p : ℕ} [hp : Fact p.Prime] :
    q169 p (q186 p) = C ((p : q79 p)^2) * q186 p := by
  ext n
  rw [q170,coeff_C_mul]
  simp only [q186,coeff_mk,Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  have h := congrArg (coeff n) (q196 hp.out)
  simpa only [q170, coeff_C_mul] using h

theorem q199 (p : ℕ) [Fact p.Prime] : constantCoeff (q186 p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  apply Subtype.ext
  simp only [q186,coeff_mk,Subring.coe_zero]
  rw [coeff_zero_eq_constantCoeff_apply,q197]

end BalaConv

end

/- SeriesCubic -/
section

namespace BalaFrob

open PowerSeries

variable {R : Type*} [CommRing R]

lemma q200 (p : ℕ) (hp : p ≠ 0) (g b : PowerSeries R) (n : ℕ) :
    coeff (p*n) (expand p hp g * b) = coeff n (g * q169 p b) := by
  rw [← q171 p hp, q170]

theorem q201 (p : ℕ) (hp : p ≠ 0) (g l b : PowerSeries R) (c : R)
    (hL : q169 p l = C ((p : R)^2) * l)
    (hS : q169 p (l^2) = C (p : R) * q86 b)
    (hG : ∀ n : ℕ, ∃ t : PowerSeries R, g^(p*n) = expand p hp (g^n) *
      (1 + C ((p*n : ℕ) : R)*l + C (((p*n : ℕ) : R)^2)*C c*l^2 +
        C (((p*n : ℕ) : R)^3)*t))
    (n e : ℕ) : (p : R)^(3*(e+1)) ∣
    coeff (n*p^(e+1)) (g^(n*p^(e+1))) - coeff (n*p^e) (g^(n*p^e)) := by
  let M (n : ℕ) := coeff n (g^n * l)
  let Q (n : ℕ) := coeff n (g^n * q169 p (l^2))
  have hlin (k : ℕ) : coeff (p*k) (expand p hp (g^k) * l) = (p : R)^2 * M k := by
    rw [q200, hL, mul_left_comm, coeff_C_mul]
  have hquad (k : ℕ) : coeff (p*k) (expand p hp (g^k) * l^2) = Q k :=
    q200 p hp _ _ _
  apply q93 p (fun k => coeff k (g^k)) M Q
  · intro k
    exact q91 g b _ p k hS
  · intro k
    obtain ⟨t,ht⟩ := hG k
    let a : R := ↑(p*k)
    let f := expand p hp (g^k)
    let tail := f * (C c*l^3 + C a*(t*l))
    use coeff (p*k) tail
    have he : g^(p*k) * l = f*l + C a * (f*l^2) + C (a^2)*tail := by
      rw [ht]
      dsimp [tail, f, a]
      simp only [map_pow]
      ring
    dsimp only [M] at ⊢
    rw [he, map_add, map_add, coeff_C_mul, coeff_C_mul, hlin, hquad]
  · intro k
    obtain ⟨t,ht⟩ := hG k
    let a : R := ↑(p*k)
    let f := expand p hp (g^k)
    use c, coeff (p*k) (f*t)
    have he : g^(p*k) = f + C a*(f*l) + C (a^2*c)*(f*l^2) + C (a^3)*(f*t) := by
      rw [ht]
      dsimp [f, a]
      simp only [map_mul, map_pow]
      ring
    rw [he, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      hlin, hquad, show coeff (p*k) f = coeff k (g^k) from coeff_expand_mul _ _ _ _]
    dsimp [a]
    push_cast
    ring

end BalaFrob

end

/- Taylor -/
section

namespace BalaFrob

open PowerSeries

variable {p : ℕ} [Fact p.Prime]

lemma q202 (hp7 : 5 ≤ p) (n k j : ℕ) (hj : j ≤ 3) (hjk : j ≤ k) :
    ((p*n : ℕ) : ℚ)^(k-j) / (k.factorial : ℚ) ∈ q79 p := by
  have h1 := q84 hp7 hj hjk
  have h2 : (n : ℚ)^(k-j) ∈ q79 p := (q79 p).pow_mem (natCast_mem (q79 p) n) _
  convert (q79 p).mul_mem h1 h2 using 1
  push_cast
  rw [mul_pow]
  ring

noncomputable def q203 (hp7 : 5 ≤ p) (n : ℕ) : PowerSeries (q79 p) :=
  mk fun k => ⟨((p*n : ℕ) : ℚ)^k / (k.factorial : ℚ),
    by simpa using q202 hp7 n k 0 (by omega) (by omega)⟩

noncomputable def q204 (hp7 : 5 ≤ p) (n : ℕ) : PowerSeries (q79 p) :=
  mk fun k => if hk : 3 ≤ k then ⟨_, q202 hp7 n k 3 (le_refl 3) hk⟩ else 0

noncomputable def q205 (hp7 : 5 ≤ p) : q79 p :=
  ⟨1/2, by
    have hb : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using q81 (p := p) 1 2 hb⟩

lemma q206 (hp7 : 5 ≤ p) (n : ℕ) :
    let a : q79 p := ↑(p*n)
    q203 hp7 n = 1 + C a*X + C (a^2 * q205 hp7)*X^2 + C (a^3)*q204 hp7 n := by
  dsimp only
  ext k
  simp only [q203, q204, coeff_mk, map_add, coeff_C_mul, coeff_X, coeff_X_pow,
    coeff_one]
  rcases k with _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num [q205]
    ring
  · simp
    rw [show k+1+1+1 = k+3 by omega, pow_add]
    ring

lemma q207 (hp7 : 5 ≤ p) (n : ℕ) :
    map (q79 p).subtype (q203 hp7 n) = rescale ((p*n : ℕ) : ℚ) (exp ℚ) := by
  ext k
  simp [coeff_map, coeff_rescale, q203, div_eq_mul_inv, mul_comm]

lemma q208 (hp7 : 5 ≤ p) (n : ℕ) (l : PowerSeries (q79 p))
    (hl : HasSubst l) :
    let a : q79 p := ↑(p*n)
    (q203 hp7 n).subst l =
    1 + C a*l + C (a^2)*C (q205 hp7)*l^2 + C (a^3)*(q204 hp7 n).subst l := by
  dsimp only
  rw [q206 hp7 n]
  simp only [subst_add hl, subst_mul hl, subst_pow hl, subst_X hl, subst_C, map_mul]
  rw [← coe_substAlgHom hl, map_one]
  rfl

end BalaFrob

end

/- ProductTaylor -/
section

namespace BalaFrob

open PowerSeries BalaProduct

lemma q209 {R : Type*} [CommRing R] (p : ℕ) (a : R) (f : PowerSeries R) :
    q169 p (C a * f) = C a * q169 p f := by
  ext n
  simp [q170]

lemma q210 {R : Type*} [CommRing R] (a : R) (f : PowerSeries R) :
    q86 (C a * f) = C a * q86 f := by
  ext n
  rw [q87, coeff_C_mul, coeff_C_mul, q87]
  ring

lemma q211 {p : ℕ} [hp : Fact p.Prime] (hp7 : 5 ≤ p) (c : ℚ)
    (g : PowerSeries (q79 p))
    (hg : map (q79 p).subtype g = q22 (c • q49))
    (l : PowerSeries (q79 p)) (hzero : constantCoeff l = 0)
    (hmap : map (q79 p).subtype l = c • q56 p hp.out.ne_zero)
    (n : ℕ) :
    ∃ t : PowerSeries (q79 p),
      g ^ (p*n) = expand p hp.out.ne_zero (g^n) *
      (1 + C ((p*n : ℕ) : q79 p)*l +
       C (((p*n : ℕ) : q79 p)^2)*C (q205 hp7)*l^2 +
       C (((p*n : ℕ) : q79 p)^3)*t) := by
  have hl := HasSubst.of_constantCoeff_zero hzero
  refine ⟨(q204 hp7 n).subst l, ?_⟩
  rw [← q208 hp7 n l hl]
  apply map_injective (q79 p).subtype Subtype.val_injective
  have hm : map (q79 p).subtype ((q203 hp7 n).subst l) =
      (map (q79 p).subtype (q203 hp7 n)).subst (map (q79 p).subtype l) :=
    map_subst (h := (q79 p).subtype) hl _
  simp only [map_pow, map_mul, map_expand, hm, q207, hmap, hg]
  rw [q58 hp.out.ne_zero c n,
    q61 _ _ (by simp [q57 hp.out.ne_zero])] <;>
    congr 2 <;> simp [nsmul_eq_mul, smul_eq_C_mul]


end BalaFrob

end

/- Main -/
section

namespace BalaMain
open BalaProduct BalaFrob PowerSeries

/-- The entire local congruence, assembled from the Cartier and Taylor estimates. -/
theorem q212 (m : ℤ) {p : ℕ} [hp : Fact p.Prime] (h7 : 5 ≤ p) (n e : ℕ) :
    (p : q79 p)^(3*(e+1)) ∣
    q72 m (q79 p) (n*p^(e+1)) - q72 m (q79 p) (n*p^e) := by
  have h1 : BalaConv.q173 p = q56 p hp.out.ne_zero := by
    ext j
    rw [BalaConv.q174, q60 _ (hp.out.odd_of_ne_two (by omega))]
  have hmap : PowerSeries.map (q79 p).subtype (C (m : q79 p) * BalaConv.q186 p) =
      (m : ℚ) • q56 p hp.out.ne_zero := by
    rw [map_mul, map_C, BalaConv.q187, h1, smul_eq_C_mul]
    simp
  have hzero : constantCoeff (C (m : q79 p) * BalaConv.q186 p) = 0 := by
    simp [BalaConv.q199]
  have hg : PowerSeries.map (q79 p).subtype (q69 m (q79 p)) = q22 ((m : ℚ) • q49) := by
    rw [q70, q71]
  obtain ⟨b,hb⟩ := BalaConv.q193 (p := p)
    (fun s t => BalaEstimate.q168 hp.out h7 (dvd_mul_right (p^s) t))
  have hL : q169 p (C (m : q79 p) * BalaConv.q186 p) =
      C ((p : q79 p)^2) * (C (m : q79 p) * BalaConv.q186 p) := by
    rw [q209, BalaConv.q198]
    ring
  have hS : q169 p ((C (m : q79 p) * BalaConv.q186 p)^2) =
      C (p : q79 p) * q86 (C ((m : q79 p)^2) * b) := by
    rw [mul_pow, ← map_pow, q209, hb, q210]
    ring
  exact q201 p hp.out.ne_zero (q69 m (q79 p)) _ _
    (q205 h7) hL hS
    (q211 h7 (m : ℚ) _ hg _ hzero hmap) n e

end BalaMain

theorem OMA.solution : type_of% @OMA.S_oeis_a380582.main := by
  intro p n r hp h5 _ hr
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  simp only [Nat.succ_sub_one]
  have hz : (p : BalaFrob.q79 p)^(3*(e+1)) ∣
      ((BalaProduct.q72 1 ℤ (n*p^(e+1)) - BalaProduct.q72 1 ℤ (n*p^e) : ℤ) :
        BalaFrob.q79 p) := by
    simpa only [Int.cast_sub, BalaProduct.q73] using BalaMain.q212 1 h5 n e
  rw [BalaProduct.q78, BalaProduct.q78]
  exact BalaFrob.q85 _ _ hz

end
