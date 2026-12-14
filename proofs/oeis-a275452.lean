import OMAStatements.S_oeis_a275452
open OMA.S_oeis_a275452
open scoped BigOperators

namespace A275452

open PowerSeries

abbrev S := PowerSeries ℚ

noncomputable def A : S := 1 - X
noncomputable def U : S := 3 - 3 * X + X ^ 2
noncomputable def I : S := A⁻¹
noncomputable def J : S := U⁻¹

lemma cc_nat (n : ℕ) : constantCoeff (n : S) = n := map_natCast _ _

lemma AI : A * I = 1 := by
  rw [mul_comm]
  apply PowerSeries.inv_mul_cancel
  simp [A]

lemma UJ : U * J = 1 := by
  rw [mul_comm]
  apply PowerSeries.inv_mul_cancel
  simp [U, show constantCoeff (3 : S) = 3 from cc_nat 3]

lemma dnat (n : ℕ) : derivative ℚ (n : S) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, map_add, ih]

lemma deriv_mul (f g : S) :
    derivative ℚ (f * g) = f * derivative ℚ g + g * derivative ℚ f :=
  (derivative ℚ).leibniz f g

lemma deriv_inv_pow (g v : S) (h : g * v = 1) (n : ℕ) :
    derivative ℚ (v ^ n) = -(n : S) * v ^ (n + 1) * derivative ℚ g := by
  have hh : g * derivative ℚ v + v * derivative ℚ g = 0 := by
    rw [← deriv_mul, h]
    simp
  have hv : derivative ℚ v = -v ^ 2 * derivative ℚ g := by
    linear_combination v * hh - derivative ℚ v * h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ v n, deriv_mul, ih, hv, Nat.cast_succ]
    simp only [pow_succ v (n + 1), pow_succ v n]
    ring

lemma deriv_A : derivative ℚ A = -1 := by
  simp [A, map_sub, derivative_X]

lemma deriv_U : derivative ℚ U = -3 + 2 * X := by
  have h3 : derivative ℚ (3 : S) = 0 := dnat 3
  simp only [U, map_add, map_sub, deriv_mul, pow_two, h3, derivative_X]
  ring

noncomputable def F (m k : ℕ) : S := 3 * A ^ 2 * I ^ m * J ^ (k + 1)

lemma coeff_nat_mul (n k : ℕ) (f : S) :
    coeff k ((n : S) * f) = (n : ℚ) * coeff k f := by
  rw [← map_natCast (PowerSeries.C : ℚ →+* S), coeff_C_mul]

lemma core_step (m k : ℕ) :
    ((k : ℚ) + 1) * coeff (k + 1) (F m (k + 1)) =
      (m / 3 : ℚ) * coeff k (F (m + 3) k) := by
  let G : S := I ^ m * J ^ (k + 1)
  have hU : U + X * derivative ℚ U = 3 * A ^ 2 := by
    rw [deriv_U]
    unfold U A
    ring
  have hA : A ^ 2 * I ^ 3 = I := by
    calc
      A ^ 2 * I ^ 3 = (A * I) ^ 2 * I := by ring
      _ = I := by rw [AI]; simp
  have hleft : 3 * I ^ m * J ^ (k + 1) * I = F (m + 3) k := by
    unfold F
    rw [pow_add]
    calc
      _ = 3 * (A ^ 2 * I ^ 3) * I ^ m * J ^ (k + 1) := by rw [hA]; ring
      _ = _ := by ring
  have hright : G + X * G * J * derivative ℚ U = F m (k + 1) := by
    calc
      _ = G * J * (U + X * derivative ℚ U) := by
        linear_combination -G * UJ
      _ = _ := by rw [hU]; unfold F G; rw [pow_succ J (k + 1)]; ring
  have he : 3 * (X * derivative ℚ G - ((k + 1 : ℕ) : S) * G) =
      (m : S) * (X * F (m + 3) k) -
        3 * ((k + 1 : ℕ) : S) * F m (k + 1) := by
    rw [← hleft, ← hright]
    dsimp only [G]
    rw [deriv_mul, deriv_inv_pow A I AI, deriv_inv_pow U J UJ, deriv_A]
    rw [pow_succ I m, pow_succ J (k + 1)]
    ring
  have hx (f : S) : coeff (k + 1) (X * f) = coeff k f := by
    simpa only [pow_one] using coeff_X_pow_mul f 1 k
  rw [mul_assoc (3 : S) (↑(k + 1))] at he
  have hc := congrArg (coeff (k + 1)) he
  change coeff (k + 1) _ = coeff (k + 1) _ at hc
  change coeff (k + 1) ((↑(3 : ℕ) : S) * _) =
    coeff (k + 1) ((m : S) * _ - (↑(3 : ℕ) : S) * ((↑(k + 1) : S) * _)) at hc
  rw [coeff_nat_mul 3, map_sub, map_sub, coeff_nat_mul m, coeff_nat_mul 3, hx, hx,
    coeff_nat_mul (k+1), coeff_nat_mul (k+1), coeff_derivative, Nat.cast_succ] at hc
  push_cast at hc
  norm_num at hc
  linarith only [hc]

lemma core (m k : ℕ) :
    coeff k (F m k) = (ascPochhammer ℚ k).eval ((m : ℚ) / 3) / k.factorial := by
  induction k generalizing m with
  | zero =>
    simp only [F, coeff_zero_eq_constantCoeff, map_mul, map_pow, ascPochhammer_zero,
      Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
    have hi : constantCoeff I = 1 := by
      have h := congrArg (constantCoeff : S →+* ℚ) AI
      simpa [A] using h
    have hj : constantCoeff J = 1 / 3 := by
      have h := congrArg (constantCoeff : S →+* ℚ) UJ
      simp only [map_mul, map_one] at h
      have hu : constantCoeff U = 3 := by
        simp [U, show constantCoeff (3 : S) = 3 from cc_nat 3]
      rw [hu] at h
      linarith
    have h3 : constantCoeff (3 : S) = 3 := cc_nat 3
    rw [hi, hj, h3]
    norm_num [A]
  | succ k ih =>
    have h := core_step m k
    rw [ih] at h
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    have shift (x : ℚ) (j : ℕ) :
        (ascPochhammer ℚ (j+1)).eval x =
          x * (ascPochhammer ℚ j).eval (x+1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ascPochhammer_succ_eval (j+1), ih, ascPochhammer_succ_eval j]
        push_cast
        ring
    rw [← ascPochhammer_succ_eval, shift]
    push_cast
    have hm : ((m : ℚ) + 3) / 3 = (m : ℚ) / 3 + 1 := by ring
    push_cast at h
    rw [hm] at h
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    apply (eq_div_iff (by positivity : ((k : ℚ) + 1) * (k.factorial : ℚ) ≠ 0)).2
    rw [← mul_assoc, mul_comm (coeff (k+1) (F m (k+1))), h, mul_assoc,
      div_mul_cancel₀ _ (by positivity)]

open scoped MvPowerSeries.WithPiTopology

abbrev M := MvPowerSeries (Fin 3) ℚ
abbrev E := Fin 3 →₀ ℕ
abbrev mc := MvPowerSeries.coeff (R := ℚ) (σ := Fin 3)

noncomputable def T : M := MvPowerSeries.X 0 + MvPowerSeries.X 1
noncomputable def Z : M := MvPowerSeries.X 2

lemma xpow (i : Fin 3) (k : ℕ) :
    (MvPowerSeries.X i : M)^k = MvPowerSeries.monomial (Finsupp.single i k) 1 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.monomial_pow]
  have h : k • Finsupp.single i (1 : ℕ) = Finsupp.single i k := by
    apply Finsupp.ext
    intro j
    by_cases h : j = i <;> simp [h]
  rw [h, one_pow]

lemma term_coeff (e : E) (i j b : ℕ) :
    mc e (MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j * (b : M)) =
      if e = Finsupp.single 0 i + Finsupp.single 1 j then (b : ℚ) else 0 := by
  rw [← map_natCast (MvPowerSeries.C : ℚ →+* M), MvPowerSeries.coeff_mul_C,
    xpow, xpow, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial]
  split <;> simp_all

lemma term_eq (e : E) (i j : ℕ) :
    e = Finsupp.single 0 i + Finsupp.single 1 j ↔ e 0 = i ∧ e 1 = j ∧ e 2 = 0 := by
  constructor
  · intro h
    subst e
    simp
  · rintro ⟨h0,h1,h2⟩
    ext x
    fin_cases x <;> simp [Finsupp.single_apply, h0, h1, h2]

lemma tpow_coeff (e : E) (d : ℕ) :
    mc e (T ^ d) = if e 2 = 0 ∧ e 0 + e 1 = d then (d.choose (e 0) : ℚ) else 0 := by
  classical
  rw [T, add_pow, map_sum]
  simp only [term_coeff, term_eq]
  rw [Finset.sum_eq_single (e 0)]
  · by_cases h : e 0 ≤ d
    · have he : (e 1 = d - e 0 ∧ e 2 = 0) ↔
          e 2 = 0 ∧ e 0 + e 1 = d := by omega
      simp only [true_and, he]
    · have hz := Nat.choose_eq_zero_of_lt (by omega : d < e 0)
      simp [hz]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    have hz := Nat.choose_eq_zero_of_lt (by simpa using h : d < e 0)
    simp [hz]

noncomputable def lift : S →ₐ[ℚ] M :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero (a := T) (by simp [T]))

lemma lift_X : lift X = T := PowerSeries.substAlgHom_X _

lemma lift_coeff (e : E) (f : S) :
    mc e (lift f) =
      if e 2 = 0 then (Nat.choose (e 0 + e 1) (e 0) : ℚ) * coeff (e 0 + e 1) f else 0 := by
  classical
  have hl : lift f = PowerSeries.subst T f := by
    unfold lift
    rw [PowerSeries.coe_substAlgHom]
  rw [hl]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [T]))]
  rw [finsum_eq_single _ (e 0 + e 1)]
  · rw [tpow_coeff]
    by_cases h : e 2 = 0 <;> simp [h, mul_comm]
  · intro j hj
    rw [tpow_coeff, if_neg (by exact fun h => hj h.2.symm), smul_zero]

noncomputable def D : S := A^3 * U^2
noncomputable def W : S := I^3 * J^2
noncomputable def B : S := 3 * A * J

lemma DW : D * W = 1 := by
  unfold D W
  calc
    _ = (A * I)^3 * (U * J)^2 := by ring
    _ = _ := by simp [AI, UJ]

lemma Bpow (n : ℕ) : B * W^n = F (3*n+1) (2*n) := by
  have ha : A^2 * I = A := by linear_combination A * AI
  unfold B W F
  rw [mul_pow, pow_succ I (3*n), pow_succ J (2*n), pow_mul I, pow_mul J]
  calc
    _ = 3 * (A^2 * I) * (I^3)^n * ((J^2)^n * J) := by rw [ha]; ring
    _ = _ := by ring

noncomputable def Y : M := Z * ((27 : M) * lift W)
noncomputable def geo : S := PowerSeries.mk (fun _ => 1)
noncomputable def geomap : S →ₐ[ℚ] M :=
  PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero (a := Y) (by simp [Y,Z]))
noncomputable def result : M := lift B * geomap geo

lemma geo_id : (1 - X) * geo = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, geo]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, coeff_one]
    simp [geo]

lemma ypow (n : ℕ) :
    Y^n = MvPowerSeries.monomial (Finsupp.single 2 n) 1 *
      ((↑(27^n : ℕ) : M) * lift (W^n)) := by
  unfold Y Z
  rw [mul_pow, xpow, mul_pow, map_pow]
  push_cast
  norm_num

lemma yzero (e : E) (n : ℕ) (h : e 2 < n) :
    mc e (Y^n) = 0 := by
  rw [ypow, MvPowerSeries.coeff_monomial_mul, if_neg]
  simpa [Finsupp.single_le_iff] using (not_le_of_gt h)

lemma geo_sum : HasSum (fun n : ℕ => Y^n) (geomap geo) := by
  classical
  apply MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr
  intro e
  have hg : geomap geo = PowerSeries.subst Y geo := by
    unfold geomap
    rw [PowerSeries.coe_substAlgHom]
  rw [hg]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp [Y,Z]))]
  simp only [geo, coeff_mk, one_smul]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (e 2 + 1))]
  · exact hasSum_sum_of_ne_finset_zero fun n hn => yzero e n (by simpa using hn)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    exact hn (yzero e n (by omega))

noncomputable def diag (n : ℕ) : E := Finsupp.equivFunOnFinite.symm (fun _ => n)

lemma diag_at (n : ℕ) (i : Fin 3) : diag n i = n := by simp [diag]

lemma output_term (n k : ℕ) :
    mc (diag n) (lift B * Y^k) =
      if k = n then (27 : ℚ)^n * ((2*n).choose n : ℚ) *
        coeff (2*n) (F (3*n+1) (2*n)) else 0 := by
  rw [ypow]
  have hs : lift B * (MvPowerSeries.monomial (Finsupp.single 2 k) 1 *
        ((↑(27^k : ℕ) : M) * lift (W^k))) =
      MvPowerSeries.monomial (Finsupp.single 2 k) 1 *
        ((↑(27^k : ℕ) : M) * lift (B * W^k)) := by
    rw [map_mul]
    ring
  rw [hs, MvPowerSeries.coeff_monomial_mul, Bpow]
  simp only [Finsupp.single_le_iff, diag_at]
  split_ifs with hle heq heq
  · subst k
    rw [← map_natCast (MvPowerSeries.C : ℚ →+* M), MvPowerSeries.coeff_C_mul, lift_coeff]
    simp [Finsupp.tsub_apply, diag_at, two_mul, mul_assoc]
  · have hh : (diag n - (Finsupp.single (2 : Fin 3) k) : E) (2 : Fin 3) ≠ 0 := by
      simp [Finsupp.tsub_apply, diag_at]
      omega
    rw [← map_natCast (MvPowerSeries.C : ℚ →+* M), MvPowerSeries.coeff_C_mul, lift_coeff,
        if_neg hh]
    simp
  · omega
  · rfl

lemma result_coeff (n : ℕ) :
    mc (diag n) result = (27 : ℚ)^n * ((2*n).choose n : ℚ) *
      coeff (2*n) (F (3*n+1) (2*n)) := by
  have hs := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
      (geo_sum.mul_left (lift B)) (diag n)
  have ht := hasSum_single (f := fun k : ℕ => mc (diag n) (lift B * Y^k)) n
    (by intro k hk; rw [output_term, if_neg hk])
  simpa [output_term, result] using hs.unique ht

abbrev P3 := MvPolynomial (Fin 3) ℚ

noncomputable def pT : P3 := MvPolynomial.X 0 + MvPolynomial.X 1
noncomputable def pA : P3 := 1 - pT
noncomputable def pU : P3 := 3 - 3*pT + pT^2
noncomputable def p : P3 := 3*pA^4*pU
noncomputable def q : P3 := pA^3*pU^2 - 27*MvPolynomial.X 2

lemma q_nonzero : MvPolynomial.constantCoeff q ≠ 0 := by
  have h : MvPolynomial.constantCoeff (3 : P3) = 3 :=
    map_ofNat _ _
  norm_num [q, pA, pT, pU, h]

lemma p_var (i : Fin 3) :
    MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : P3) = MvPowerSeries.X i :=
  MvPolynomial.coe_X i

lemma p_coe : (p : M) = lift (3*A^4*U) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom p = _
  simp only [p, pA, pU, pT, A, U, map_mul, map_pow, map_sub, map_add, map_one,
    map_ofNat, lift_X, p_var, T]

lemma q_coe : (q : M) = lift D - 27*Z := by
  change MvPolynomial.coeToMvPowerSeries.ringHom q = _
  simp only [q, pA, pU, pT, D, A, U, map_mul, map_pow, map_sub, map_add, map_one,
    map_ofNat, lift_X, p_var, T, Z]

lemma rational_result : (p : M) * (q : M)⁻¹ = result := by
  have hD : lift D * lift W = 1 := by rw [← map_mul, DW, map_one]
  have hQ : (q : M) = lift D * (1 - Y) := by
    rw [q_coe]
    unfold Y
    linear_combination 27 * Z * hD
  have hg : (1-Y) * geomap geo = 1 := by
    have hX : geomap X = Y := PowerSeries.substAlgHom_X _
    rw [← hX, ← map_one geomap, ← map_sub, ← map_mul, geo_id]
  have hp : (p : M) = lift D * lift B := by
    rw [p_coe, ← map_mul]
    congr 1
    unfold B D
    linear_combination -3*A^4*U*UJ
  have hr : (q : M) * result = p := by
    rw [hQ, result, hp]
    linear_combination lift D * lift B * hg
  have hcc : MvPowerSeries.constantCoeff (q : M) ≠ 0 := by
    exact q_nonzero
  calc
    (p : M) * (q : M)⁻¹ = ((q : M) * result) * (q : M)⁻¹ := by rw [hr]
    _ = ((q : M)⁻¹ * (q : M)) * result := by ring
    _ = result := by rw [MvPowerSeries.inv_mul_cancel _ hcc, one_mul]

noncomputable abbrev poch (x : ℚ) (n : ℕ) := (ascPochhammer ℚ n).eval x

lemma poch_add (x : ℚ) (n k : ℕ) :
    poch x (n+k) = poch x n * poch (x+n) k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    unfold poch at *
    rw [show n+(k+1)=(n+k)+1 by omega, ascPochhammer_succ_eval,
      ih, ascPochhammer_succ_eval]
    push_cast
    ring

lemma poch_triple (n : ℕ) :
    poch (1/3) (3*n) = 27^n * poch (1/9) n * poch (4/9) n * poch (7/9) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    unfold poch at *
    rw [show 3*(n+1)=((3*n+1)+1)+1 by omega,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    simp only [ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

lemma poch_pos (n : ℕ) : 0 < poch (1/3) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    unfold poch at *
    rw [ascPochhammer_succ_eval]
    positivity

lemma identify (n : ℕ) :
    (27 : ℚ)^n * ((2*n).choose n : ℚ) * coeff (2*n) (F (3*n+1) (2*n)) = a n := by
  rw [core, Nat.cast_choose ℚ (by omega : n ≤ 2*n), show 2*n - n = n by omega]
  have h := poch_add (1/3) n (2*n)
  rw [show n+2*n=3*n by omega, poch_triple] at h
  have hx : (↑(3*n+1 : ℕ) : ℚ)/3 = 1/3 + ↑n := by push_cast; ring
  rw [hx]
  change 27^n * (((2*n).factorial : ℚ) / ((n.factorial : ℚ) * n.factorial)) *
    (poch (1/3 + ↑n) (2*n) / ((2*n).factorial : ℚ)) =
      729^n * poch (1/9) n * poch (4/9) n * poch (7/9) n /
        (poch (1/3) n * (n.factorial : ℚ)^2)
  have he : (729 : ℚ)^n = 27^n * 27^n := by
    rw [← mul_pow]
    norm_num
  rw [he]
  have hn := poch_pos n
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have hg : ((2*n).factorial : ℚ) ≠ 0 := by positivity
  have ht : poch (1/3 + ↑n) (2*n) =
      (27^n * poch (1/9) n * poch (4/9) n * poch (7/9) n) / poch (1/3) n :=
    (eq_div_iff hn.ne').2 (by rw [mul_comm, ← h])
  rw [ht]
  field_simp

end A275452

theorem OMA.solution : type_of% @OMA.S_oeis_a275452.main := by
  refine ⟨3, A275452.p, A275452.q, A275452.q_nonzero, ?_⟩
  intro n
  rw [A275452.rational_result]
  exact (A275452.result_coeff n).trans (A275452.identify n)
