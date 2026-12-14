import OMAStatements.S_mse_3043380

-- Problem: Is there a substitution which transforms every Fermat curve into an elliptic curve?
-- Upstream: formal-conjectures statements/mse-3043380.lean:0 (declaration OMA.S_mse_3043380.main)
-- Credit: @mettavector

namespace MSE3043380_M1

open Complex Polynomial Topology Filter Set Metric

noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma zeta5_isPrim : IsPrimitiveRoot zeta5 5 := by
  simpa [zeta5, mul_div_assoc] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := zeta5_isPrim.pow_eq_one

lemma zeta5_ne_zero : zeta5 ≠ 0 := Complex.exp_ne_zero _

lemma zeta5_pow_sum (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (∑ k : Fin 5, zeta5 ^ (k.1 * m)) = 0 := by
  have hne : zeta5 ^ m ≠ 1 := by
    intro h
    have hdvd : 5 ∣ m := zeta5_isPrim.dvd_of_pow_eq_one m h
    omega
  have hgeom : (zeta5 ^ m - 1) * (∑ k : Fin 5, (zeta5 ^ m) ^ k.1) = (zeta5 ^ m) ^ 5 - 1 := by
    rw [Fin.sum_univ_five]
    change (zeta5 ^ m - 1) * ((zeta5 ^ m) ^ 0 + (zeta5 ^ m) ^ 1 + (zeta5 ^ m) ^ 2 + (zeta5 ^ m) ^ 3 + (zeta5 ^ m) ^ 4) = _
    ring
  have hpow5 : (zeta5 ^ m) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
  rw [hpow5, sub_self] at hgeom
  have h0 : (∑ k : Fin 5, (zeta5 ^ m) ^ k.1) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
  convert h0 using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_comm]

-- Evaluation of a 5-tuple of univariate polynomials on x^5 + y^5 = 1
noncomputable def eval5 (p : Fin 5 → ℂ[X]) (x y : ℂ) : ℂ :=
  ∑ j : Fin 5, (p j).eval x * y ^ j.1

-- 5-point DFT inversion for eval5
lemma dft5_inv (p : Fin 5 → ℂ[X]) (x y : ℂ) (m : Fin 5) :
    (∑ k : Fin 5, zeta5 ^ (5 * m.1 - k.1 * m.1) * eval5 p x (zeta5 ^ k.1 * y)) =
      5 * (p m).eval x * y ^ m.1 := by
  simp only [eval5, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin 5,
      (∑ k : Fin 5, zeta5 ^ (5 * m.1 - k.1 * m.1) * ((p j).eval x * (zeta5 ^ k.1 * y) ^ j.1)) =
      if j = m then 5 * (p m).eval x * y ^ m.1 else 0 := by
    intro j
    have hrew : ∀ k : Fin 5,
        zeta5 ^ (5 * m.1 - k.1 * m.1) * ((p j).eval x * (zeta5 ^ k.1 * y) ^ j.1) =
        zeta5 ^ (k.1 * ((j.1 + 5 - m.1) % 5)) * ((p j).eval x * y ^ j.1) := by
      intro k
      rw [mul_pow, ← pow_mul]
      have hexp : zeta5 ^ (5 * m.1 - k.1 * m.1) * zeta5 ^ (k.1 * j.1) =
          zeta5 ^ (k.1 * ((j.1 + 5 - m.1) % 5)) := by
        rw [← pow_add]
        have hle : k.1 * m.1 ≤ 5 * m.1 := Nat.mul_le_mul_right m.1 k.2.le
        have h1 : 5 * m.1 - k.1 * m.1 + k.1 * j.1 = (5 - k.1) * m.1 + k.1 * j.1 := by
          rw [Nat.sub_mul]
        have hmod : (5 * m.1 - k.1 * m.1 + k.1 * j.1) % 5 = (k.1 * ((j.1 + 5 - m.1) % 5)) % 5 := by
          have hk := k.2; have hm := m.2; have hj := j.2
          have h2 : 5 * m.1 - k.1 * m.1 + k.1 * j.1 + 5 * k.1 = k.1 * (j.1 + 5 - m.1) + 5 * m.1 := by
            zify [hle, show m.1 ≤ j.1 + 5 by omega]; ring
          have h3 : (5 * m.1 - k.1 * m.1 + k.1 * j.1) % 5 = (k.1 * (j.1 + 5 - m.1)) % 5 := by
            have := congrArg (· % 5) h2
            simpa [Nat.add_mul_mod_self_left] using this
          rw [h3]
          conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
          rw [← Nat.mul_mod]
        have hpow_mod : ∀ n : ℕ, zeta5 ^ n = zeta5 ^ (n % 5) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
        rw [hpow_mod, hmod, ← hpow_mod]
      calc zeta5 ^ (5 * m.1 - k.1 * m.1) * ((p j).eval x * (zeta5 ^ (k.1 * j.1) * y ^ j.1))
          = (zeta5 ^ (5 * m.1 - k.1 * m.1) * zeta5 ^ (k.1 * j.1)) * ((p j).eval x * y ^ j.1) := by ring
        _ = zeta5 ^ (k.1 * ((j.1 + 5 - m.1) % 5)) * ((p j).eval x * y ^ j.1) := by rw [hexp]
    simp_rw [hrew, ← Finset.sum_mul]
    by_cases hjm : j = m
    · subst hjm
      simp; ring
    · rw [if_neg hjm]
      have hne0 : 1 ≤ (j.1 + 5 - m.1) % 5 ∧ (j.1 + 5 - m.1) % 5 ≤ 4 := by
        have hj := j.2; have hm := m.2
        have hval : j.1 ≠ m.1 := fun h => hjm (Fin.ext h)
        omega
      rw [zeta5_pow_sum _ hne0.1 hne0.2, zero_mul]
  simp_rw [hterm]
  simp

-- Reduction of MvPolynomial (Fin 2) ℂ modulo y^5 - (1 - x^5)
noncomputable def redMonom (a b : ℕ) : Fin 5 → ℂ[X] := fun j =>
  if j.1 = b % 5 then X ^ a * (1 - X ^ 5) ^ (b / 5) else 0

noncomputable def red (P : MvPolynomial (Fin 2) ℂ) : Fin 5 → ℂ[X] := fun j =>
  ∑ d ∈ P.support, C (P.coeff d) * redMonom (d 0) (d 1) j

lemma eval5_red (P : MvPolynomial (Fin 2) ℂ) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    eval5 (red P) x y = MvPolynomial.eval ![x, y] P := by
  have hy5 : 1 - x ^ 5 = y ^ 5 := by linear_combination -hxy
  have hmon : ∀ a b : ℕ, eval5 (redMonom a b) x y = x ^ a * y ^ b := by
    intro a b
    dsimp [eval5, redMonom]
    have hlt : b % 5 < 5 := Nat.mod_lt b (by decide)
    rw [Finset.sum_eq_single ⟨b % 5, hlt⟩]
    · simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_one, hy5]
      rw [← pow_mul, mul_assoc, ← pow_add, Nat.div_add_mod]
    · intro j _ hne
      have hne' : j.1 ≠ b % 5 := fun h => hne (Fin.ext h)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp [eval5, red]
  simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ d ∈ P.support,
      (∑ j : Fin 5, P.coeff d * (redMonom (d 0) (d 1) j).eval x * y ^ j.1) =
      P.coeff d * (x ^ d 0 * y ^ d 1) := by
    intro d _
    calc (∑ j : Fin 5, P.coeff d * (redMonom (d 0) (d 1) j).eval x * y ^ j.1)
        = P.coeff d * eval5 (redMonom (d 0) (d 1)) x y := by
            dsimp [eval5]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = P.coeff d * (x ^ d 0 * y ^ d 1) := by rw [hmon]
  rw [Finset.sum_congr rfl hterm]
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_two]
  simp

-- Multiplication of 5-tuples modulo y^5 = 1 - x^5
noncomputable def mul5 (p q : Fin 5 → ℂ[X]) : Fin 5 → ℂ[X] := fun k =>
  ∑ i : Fin 5, ∑ j : Fin 5,
    if (i.1 + j.1) % 5 = k.1 then
      p i * q j * (if 5 ≤ i.1 + j.1 then 1 - X ^ 5 else 1)
    else 0

lemma eval5_mul5 (p q : Fin 5 → ℂ[X]) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    eval5 (mul5 p q) x y = eval5 p x y * eval5 q x y := by
  have hy5 : 1 - x ^ 5 = y ^ 5 := by linear_combination -hxy
  dsimp [eval5, mul5]
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext i
    rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hlt : (i.1 + j.1) % 5 < 5 := Nat.mod_lt _ (by decide)
  rw [Finset.sum_eq_single ⟨(i.1 + j.1) % 5, hlt⟩]
  · simp only [↓reduceIte, Polynomial.eval_mul]
    split_ifs with h5
    · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, hy5]
      have hsum : i.1 + j.1 = 5 + (i.1 + j.1) % 5 := by
        have hi := i.2; have hj := j.2; omega
      calc (p i).eval x * (q j).eval x * y ^ 5 * y ^ ((i.1 + j.1) % 5)
          = (p i).eval x * (q j).eval x * (y ^ 5 * y ^ ((i.1 + j.1) % 5)) := by ring
        _ = (p i).eval x * (q j).eval x * y ^ (i.1 + j.1) := by rw [← pow_add, ← hsum]
        _ = (p i).eval x * y ^ i.1 * ((q j).eval x * y ^ j.1) := by rw [pow_add]; ring
    · simp only [Polynomial.eval_one, mul_one]
      have hmod : (i.1 + j.1) % 5 = i.1 + j.1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, pow_add]; ring
  · intro k _ hne
    have hne' : (i.1 + j.1) % 5 ≠ k.1 := fun h => hne (Fin.ext h.symm)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

-- Conjugates, cofactor, and norm of a 5-tuple
noncomputable def conj5 (k : ℕ) (q : Fin 5 → ℂ[X]) : Fin 5 → ℂ[X] := fun j =>
  C (zeta5 ^ (k * j.1)) * q j

lemma eval5_conj5 (k : ℕ) (q : Fin 5 → ℂ[X]) (x y : ℂ) :
    eval5 (conj5 k q) x y = eval5 q x (zeta5 ^ k * y) := by
  dsimp [eval5, conj5]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_pow, ← pow_mul]
  ring

noncomputable def cofactor5 (q : Fin 5 → ℂ[X]) : Fin 5 → ℂ[X] :=
  mul5 (conj5 1 q) (mul5 (conj5 2 q) (mul5 (conj5 3 q) (conj5 4 q)))

noncomputable def norm5 (q : Fin 5 → ℂ[X]) : ℂ[X] :=
  mul5 q (cofactor5 q) 0

lemma eval5_mul_cofactor (q : Fin 5 → ℂ[X]) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    eval5 q x y * eval5 (cofactor5 q) x y =
      ∏ k : Fin 5, eval5 q x (zeta5 ^ k.1 * y) := by
  dsimp [cofactor5]
  rw [eval5_mul5 _ _ hxy, eval5_mul5 _ _ hxy, eval5_mul5 _ _ hxy]
  simp only [eval5_conj5, Fin.prod_univ_five, Fin.val_zero, pow_zero, one_mul]
  change eval5 q x y * (eval5 q x (zeta5 ^ 1 * y) * (eval5 q x (zeta5 ^ 2 * y) *
      (eval5 q x (zeta5 ^ 3 * y) * eval5 q x (zeta5 ^ 4 * y)))) =
    eval5 q x y * eval5 q x (zeta5 ^ 1 * y) * eval5 q x (zeta5 ^ 2 * y) *
      eval5 q x (zeta5 ^ 3 * y) * eval5 q x (zeta5 ^ 4 * y)
  ring

lemma real_fifth_root_pow {u : ℝ} (hu : 0 < u) :
    Real.exp ((1 / 5 : ℝ) * Real.log u) ^ 5 = u := by
  rw [← Real.exp_nat_mul]
  have h : ((5 : ℕ) : ℝ) * ((1 / 5 : ℝ) * Real.log u) = Real.log u := by push_cast; ring
  rw [h, Real.exp_log hu]

lemma norm5_prod_eq_zero_of_ne_zero (q : Fin 5 → ℂ[X]) (m : Fin 5) (hm : m ≠ 0) :
    mul5 q (cofactor5 q) m = 0 := by
  let prod := mul5 q (cofactor5 q)
  have hinv : ∀ (x y : ℂ), x ^ 5 + y ^ 5 = 1 → ∀ k : Fin 5,
      eval5 prod x (zeta5 ^ k.1 * y) = eval5 prod x y := by
    intro x y hxy k
    have hxyk : x ^ 5 + (zeta5 ^ k.1 * y) ^ 5 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, one_mul]; exact hxy
    rw [eval5_mul5 _ _ hxyk, eval5_mul_cofactor q hxyk, eval5_mul5 _ _ hxy, eval5_mul_cofactor q hxy]
    let e : Fin 5 ≃ Fin 5 :=
      { toFun := fun r => ⟨(r.1 + k.1) % 5, Nat.mod_lt _ (by decide)⟩
        invFun := fun r => ⟨(r.1 + 5 - k.1) % 5, Nat.mod_lt _ (by decide)⟩
        left_inv := fun r => by ext; dsimp; omega
        right_inv := fun r => by ext; dsimp; omega }
    refine Fintype.prod_equiv e _ _ fun r => ?_
    congr 1
    rw [← mul_assoc, ← pow_add]
    have hpow_mod : ∀ n : ℕ, zeta5 ^ n = zeta5 ^ (n % 5) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 5]
      rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
    rw [hpow_mod (r.1 + k.1)]
    rfl
  -- For every x in (0, 1) (real), y = exp(1/5 log(1 - x^5)) satisfies x^5 + y^5 = 1 and y ≠ 0
  have hvan : ∀ x : ℝ, 0 < x → x < 1 → (prod m).eval (x : ℂ) = 0 := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x ^ 5 := by
      have : x ^ 5 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
      linarith
    let y : ℂ := (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x ^ 5)) : ℂ)
    have hxy : (x : ℂ) ^ 5 + y ^ 5 = 1 := by
      dsimp [y]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      have : x ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - x ^ 5)) ^ 5 = 1 := by
        rw [real_fifth_root_pow h1x]; ring
      exact_mod_cast this
    have hy0 : y ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hdft := dft5_inv prod (x : ℂ) y m
    have hsum0 : (∑ k : Fin 5, zeta5 ^ (5 * m.1 - k.1 * m.1) * eval5 prod (x : ℂ) (zeta5 ^ k.1 * y)) = 0 := by
      have hrew : ∀ k : Fin 5,
          zeta5 ^ (5 * m.1 - k.1 * m.1) * eval5 prod (x : ℂ) (zeta5 ^ k.1 * y) =
          zeta5 ^ (k.1 * (5 - m.1)) * eval5 prod (x : ℂ) y := by
        intro k
        rw [hinv _ _ hxy k]
        congr 1
        have hle : k.1 * m.1 ≤ 5 * m.1 := Nat.mul_le_mul_right m.1 k.2.le
        have hmod : (5 * m.1 - k.1 * m.1) % 5 = (k.1 * (5 - m.1)) % 5 := by
          have hk := k.2; have hm2 := m.2
          have h2 : 5 * m.1 - k.1 * m.1 + 5 * k.1 = k.1 * (5 - m.1) + 5 * m.1 := by
            zify [hle, hm2.le]; ring
          have := congrArg (· % 5) h2
          simpa [Nat.add_mul_mod_self_left] using this
        have hpow_mod : ∀ n : ℕ, zeta5 ^ n = zeta5 ^ (n % 5) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
        rw [hpow_mod, hmod, ← hpow_mod]
      simp_rw [hrew, ← Finset.sum_mul]
      have hm1 : 1 ≤ 5 - m.1 := by have := m.2; omega
      have hm4 : 5 - m.1 ≤ 4 := by
        have hne0 : m.1 ≠ 0 := fun h => hm (Fin.ext h)
        omega
      rw [zeta5_pow_sum (5 - m.1) hm1 hm4, zero_mul]
    rw [hsum0] at hdft
    have hmul0 : (5 : ℂ) * (prod m).eval (x : ℂ) * y ^ m.1 = 0 := hdft.symm
    have h5y : (5 : ℂ) * y ^ m.1 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy0)
    have hmul0' : ((5 : ℂ) * y ^ m.1) * (prod m).eval (x : ℂ) = 0 := by linear_combination hmul0
    exact (mul_eq_zero.mp hmul0').resolve_left h5y
  by_contra hne
  have hfin : ((prod m).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite zero_lt_one).image (Complex.ofReal_injective.injOn)
  have hsub : Complex.ofReal '' Set.Ioo (0 : ℝ) 1 ⊆ ((prod m).roots.toFinset : Set ℂ) := by
    rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    exact hvan x hx0 hx1
  exact hinf (hfin.subset hsub)

lemma eval_norm5 (q : Fin 5 → ℂ[X]) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    eval5 q x y * eval5 (cofactor5 q) x y = (norm5 q).eval x := by
  rw [← eval5_mul5 q (cofactor5 q) hxy]
  dsimp [eval5, norm5]
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · simp
  · intro j _ hj0
    rw [norm5_prod_eq_zero_of_ne_zero q j hj0]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

lemma eval_norm5_prod (q : Fin 5 → ℂ[X]) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    (norm5 q).eval x = ∏ k : Fin 5, eval5 q x (zeta5 ^ k.1 * y) := by
  rw [← eval_norm5 q hxy, eval5_mul_cofactor q hxy]

-- Key irreducibility / zero-norm theorem via AnalyticOnNhd identity theorem on B(0, 1)
lemma norm5_eq_zero_iff (q : Fin 5 → ℂ[X]) :
    norm5 q = 0 ↔ ∀ j : Fin 5, q j = 0 := by
  constructor
  · intro h0
    let xof : ℂ → ℂ := fun z => Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - z ^ 5))
    let h : ℂ → ℂ := fun z => eval5 q (xof z) z
    have hsp : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 5 ∈ Complex.slitPlane := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hnorm : ‖z ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
      left
      have hre : (z ^ 5).re ≤ ‖z ^ 5‖ := Complex.re_le_norm _
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hxof_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, xof z ^ 5 + z ^ 5 = 1 := by
      intro z hz
      dsimp [xof]
      rw [← Complex.exp_nat_mul]
      have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - z ^ 5)) = Complex.log (1 - z ^ 5) := by
        push_cast; ring
      rw [h5, Complex.exp_log (Complex.slitPlane_ne_zero (hsp z hz))]; ring
    have hxof_diff : DifferentiableOn ℂ xof (Metric.ball 0 1) := by
      intro z hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w ^ 5) z := by fun_prop
      have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 - w ^ 5)) z :=
        (h1.hasDerivAt.clog (hsp z hz)).differentiableAt
      have hexp : DifferentiableAt ℂ xof z :=
        ((hlog.const_mul (1 / 5 : ℂ)).hasDerivAt.cexp).differentiableAt
      exact hexp.differentiableWithinAt
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
      intro z hz
      have hsum : DifferentiableAt ℂ (fun w => ∑ j : Fin 5, (q j).eval (xof w) * w ^ j.1) z := by
        refine DifferentiableAt.fun_sum fun j _ => ?_
        have hxj : DifferentiableAt ℂ xof z :=
          hxof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
        have hp : DifferentiableAt ℂ (fun w => (q j).eval (xof w)) z :=
          ((q j).differentiableAt).comp z hxj
        exact hp.mul (differentiableAt_id.pow j.1)
      exact hsum.differentiableWithinAt
    have hh_anal : AnalyticOnNhd ℂ h (Metric.ball 0 1) :=
      hh_diff.analyticOnNhd Metric.isOpen_ball
    -- For every n : ℕ, t_n = 1 / (n + 2) ∈ B(0, 1), and ∏ k, h (zeta5^k * t_n) = 0
    have hprod0 : ∀ n : ℕ, ∃ k : Fin 5, h (zeta5 ^ k.1 * ((1 / (n + 2 : ℝ) : ℝ) : ℂ)) = 0 := by
      intro n
      let z : ℂ := ((1 / (n + 2 : ℝ) : ℝ) : ℂ)
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [div_lt_one (by positivity)]; linarith
      have hxy := hxof_pow z hz_mem
      have hnp := eval_norm5_prod q hxy
      rw [h0, Polynomial.eval_zero] at hnp
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hnp.symm
      refine ⟨k, ?_⟩
      have hxof_inv : xof (zeta5 ^ k.1 * z) = xof z := by
        dsimp [xof]
        rw [mul_pow, ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, one_mul]
      dsimp [h]; rw [hxof_inv]; exact hk
    choose kn hkn using hprod0
    obtain ⟨k0, hk0_inf⟩ : ∃ k0 : Fin 5, {n : ℕ | kn n = k0}.Infinite := by
      by_contra hall
      push Not at hall
      have hfin : (Set.univ : Set ℕ).Finite := by
        have hcov : (Set.univ : Set ℕ) = ⋃ k : Fin 5, {n : ℕ | kn n = k} := by
          ext n; simp
        rw [hcov]
        exact Set.finite_iUnion hall
      exact Set.infinite_univ hfin
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), h z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin_iff] at hU
      obtain ⟨ε, hεpos, hε⟩ := hU
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hsub : ({n : ℕ | kn n = k0} \ Set.Iic N).Nonempty :=
        (hk0_inf.sdiff (Set.finite_Iic N)).nonempty
      obtain ⟨n, hnk, hnN⟩ := hsub
      have hn_gt : N < n := Nat.lt_of_not_le hnN
      let z : ℂ := zeta5 ^ k0.1 * ((1 / (n + 2 : ℝ) : ℝ) : ℂ)
      have hznorm : ‖z‖ = 1 / (n + 2 : ℝ) := by
        dsimp [z]
        rw [norm_mul, norm_pow]
        have hz5 : ‖zeta5‖ = 1 := by
          dsimp [zeta5]
          have : 2 * Real.pi * I / 5 = (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hz5, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hz_ne : z ≠ 0 := by
        rw [← norm_ne_zero_iff, hznorm]; positivity
      have hz_lt : ‖z‖ < ε := by
        rw [hznorm, div_lt_iff₀ (by positivity)]
        have h1 : 1 < ε * (N : ℝ) := by
          have := (div_lt_iff₀ hεpos).mp hN; linarith
        have h2 : (N : ℝ) < (n : ℝ) + 2 := by
          have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
          linarith
        nlinarith
      refine ⟨z, hε ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz_lt, hz_ne⟩, ?_⟩
      dsimp [z]; rw [← hnk]; exact hkn n
    have hh_zero : Set.EqOn h 0 (Metric.ball 0 1) :=
      hh_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
    -- Now use 5-point DFT for all t ∈ (0, 1)
    intro j
    have hvan_j : ∀ t : ℝ, 0 < t → t < 1 → (q j).eval (xof (t : ℂ)) = 0 := by
      intro t ht0 ht1
      have hdft := dft5_inv q (xof (t : ℂ)) (t : ℂ) j
      have hsum0 : (∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) *
          eval5 q (xof (t : ℂ)) (zeta5 ^ k.1 * (t : ℂ))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hzk : zeta5 ^ k.1 * (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow]
          have hz5 : ‖zeta5‖ = 1 := by
            dsimp [zeta5]
            have : 2 * Real.pi * I / 5 = (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hz5, one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          exact ht1
        have hxinv : xof (zeta5 ^ k.1 * (t : ℂ)) = xof (t : ℂ) := by
          dsimp [xof]
          rw [mul_pow, ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, one_mul]
        have hhz : eval5 q (xof (t : ℂ)) (zeta5 ^ k.1 * (t : ℂ)) = 0 := by
          rw [← hxinv]; exact hh_zero hzk
        rw [hhz, mul_zero]
      rw [hsum0] at hdft
      have h5t : (5 : ℂ) * ((t : ℂ) ^ j.1) ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht0.ne'))
      have hmul0 : ((5 : ℂ) * ((t : ℂ) ^ j.1)) * (q j).eval (xof (t : ℂ)) = 0 := by
        linear_combination hdft.symm
      exact (mul_eq_zero.mp hmul0).resolve_left h5t
    by_contra hne
    have hfin : ((q j).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinj : Set.InjOn (fun t : ℝ => xof (t : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
      intro t1 ht1 t2 ht2 heq
      have ht1m : (t1 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht1.1.le]; exact ht1.2
      have ht2m : (t2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht2.1.le]; exact ht2.2
      have h1 := hxof_pow (t1 : ℂ) ht1m
      have h2 := hxof_pow (t2 : ℂ) ht2m
      dsimp only at heq
      rw [heq] at h1
      have hpow : (t1 : ℂ) ^ 5 = (t2 : ℂ) ^ 5 := by linear_combination h1 - h2
      have hpowR : t1 ^ 5 = t2 ^ 5 := by exact_mod_cast hpow
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (pow_lt_pow_left₀ hlt ht1.1.le (by decide)) hpowR
      · exact ne_of_gt (pow_lt_pow_left₀ hgt ht2.1.le (by decide)) hpowR
    have hinf : ((fun t : ℝ => xof (t : ℂ)) '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image hinj
    have hsub : (fun t : ℝ => xof (t : ℂ)) '' Set.Ioo (0 : ℝ) 1 ⊆ ((q j).roots.toFinset : Set ℂ) := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hvan_j t ht0 ht1
    exact hinf (hfin.subset hsub)
  · intro hall
    dsimp [norm5, mul5]
    simp [hall]

-- Algebraic y^4 * d/dx on (p / D)
noncomputable def shiftY4 (p : Fin 5 → ℂ[X]) : Fin 5 → ℂ[X]
  | ⟨0, _⟩ => (1 - X ^ 5) * p 1
  | ⟨1, _⟩ => (1 - X ^ 5) * p 2
  | ⟨2, _⟩ => (1 - X ^ 5) * p 3
  | ⟨3, _⟩ => (1 - X ^ 5) * p 4
  | ⟨4, _⟩ => p 0

noncomputable def yDeriv5 (p : Fin 5 → ℂ[X]) : Fin 5 → ℂ[X]
  | ⟨0, _⟩ => -X ^ 4 * p 1
  | ⟨1, _⟩ => -(C 2 * X ^ 4) * p 2
  | ⟨2, _⟩ => -(C 3 * X ^ 4) * p 3
  | ⟨3, _⟩ => -(C 4 * X ^ 4) * p 4
  | ⟨4, _⟩ => 0

noncomputable def derivNum5 (p : Fin 5 → ℂ[X]) (D : ℂ[X]) : Fin 5 → ℂ[X] := fun k =>
  D * (shiftY4 (fun j => Polynomial.derivative (p j)) k + yDeriv5 p k) -
    Polynomial.derivative D * shiftY4 p k

lemma eval5_shiftY4 (p : Fin 5 → ℂ[X]) {x y : ℂ} (hxy : x ^ 5 + y ^ 5 = 1) :
    eval5 (shiftY4 p) x y = y ^ 4 * eval5 p x y := by
  have hy5 : 1 - x ^ 5 = y ^ 5 := by linear_combination -hxy
  dsimp [eval5]
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [shiftY4, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, hy5]
  change (y ^ 5 * (p 1).eval x * y ^ 0 + y ^ 5 * (p 2).eval x * y ^ 1 +
      y ^ 5 * (p 3).eval x * y ^ 2 + y ^ 5 * (p 4).eval x * y ^ 3 + (p 0).eval x * y ^ 4) =
    y ^ 4 * ((p 0).eval x * y ^ 0 + (p 1).eval x * y ^ 1 + (p 2).eval x * y ^ 2 +
      (p 3).eval x * y ^ 3 + (p 4).eval x * y ^ 4)
  ring

lemma eval5_yDeriv5 (p : Fin 5 → ℂ[X]) (x y : ℂ) :
    eval5 (yDeriv5 p) x y =
      -x ^ 4 * ((p 1).eval x + 2 * (p 2).eval x * y + 3 * (p 3).eval x * y ^ 2 +
        4 * (p 4).eval x * y ^ 3) := by
  dsimp [eval5]
  rw [Fin.sum_univ_five]
  simp only [yDeriv5, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
  change -(x ^ 4) * (p 1).eval x * y ^ 0 + -(2 * x ^ 4) * (p 2).eval x * y ^ 1 +
      -(3 * x ^ 4) * (p 3).eval x * y ^ 2 + -(4 * x ^ 4) * (p 4).eval x * y ^ 3 + 0 * y ^ 4 = _
  ring

-- Chain rule for eval5 p (x t) (y t) / D.eval (x t) along any differentiable curve on x^5 + y^5 = 1
lemma hasDerivAt_eval5_div {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    (p : Fin 5 → ℂ[X]) (D : ℂ[X])
    {x y : 𝕜 → ℂ} {x' y' : ℂ} {t : 𝕜}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hxy : x t ^ 5 + y t ^ 5 = 1)
    (hrel : y t ^ 4 * y' = -x t ^ 4 * x')
    (hD : D.eval (x t) ≠ 0) (hy0 : y t ≠ 0) :
    HasDerivAt (fun s => eval5 p (x s) (y s) / D.eval (x s))
      ((eval5 (derivNum5 p D) (x t) (y t) / (D.eval (x t)) ^ 2) * (x' / y t ^ 4)) t := by
  have hterm : ∀ j : Fin 5,
      HasDerivAt (fun s => (p j).eval (x s) * y s ^ j.1)
        ((Polynomial.derivative (p j)).eval (x t) * x' * y t ^ j.1 +
          (p j).eval (x t) * ((j.1 : ℂ) * y t ^ (j.1 - 1) * y')) t := by
    intro j
    have hp : HasDerivAt (fun s => (p j).eval (x s)) ((Polynomial.derivative (p j)).eval (x t) * x') t :=
      ((p j).hasDerivAt (x t)).comp t hx
    have hyp : HasDerivAt (fun s => y s ^ j.1) ((j.1 : ℂ) * y t ^ (j.1 - 1) * y') t :=
      hy.pow j.1
    exact hp.mul hyp
  set S : ℂ := ∑ j : Fin 5, ((Polynomial.derivative (p j)).eval (x t) * x' * y t ^ j.1 +
      (p j).eval (x t) * ((j.1 : ℂ) * y t ^ (j.1 - 1) * y'))
  have hnum : HasDerivAt (fun s => eval5 p (x s) (y s)) S t :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hden : HasDerivAt (fun s => D.eval (x s)) ((Polynomial.derivative D).eval (x t) * x') t :=
    (D.hasDerivAt (x t)).comp t hx
  have hdiv := hnum.div hden hD
  have hnum_y4 : y t ^ 4 * S =
      (eval5 (shiftY4 (fun j => Polynomial.derivative (p j))) (x t) (y t) +
       eval5 (yDeriv5 p) (x t) (y t)) * x' := by
    rw [eval5_shiftY4 _ hxy, eval5_yDeriv5]
    dsimp [S, eval5]
    rw [Fin.sum_univ_five, Fin.sum_univ_five]
    change y t ^ 4 * (((Polynomial.derivative (p 0)).eval (x t) * x' * y t ^ 0 +
          (p 0).eval (x t) * (((0 : ℕ) : ℂ) * y t ^ 0 * y')) +
        ((Polynomial.derivative (p 1)).eval (x t) * x' * y t ^ 1 +
          (p 1).eval (x t) * (((1 : ℕ) : ℂ) * y t ^ 0 * y')) +
        ((Polynomial.derivative (p 2)).eval (x t) * x' * y t ^ 2 +
          (p 2).eval (x t) * (((2 : ℕ) : ℂ) * y t ^ 1 * y')) +
        ((Polynomial.derivative (p 3)).eval (x t) * x' * y t ^ 3 +
          (p 3).eval (x t) * (((3 : ℕ) : ℂ) * y t ^ 2 * y')) +
        ((Polynomial.derivative (p 4)).eval (x t) * x' * y t ^ 4 +
          (p 4).eval (x t) * (((4 : ℕ) : ℂ) * y t ^ 3 * y'))) =
      (y t ^ 4 * ((Polynomial.derivative (p 0)).eval (x t) * y t ^ 0 +
          (Polynomial.derivative (p 1)).eval (x t) * y t ^ 1 +
          (Polynomial.derivative (p 2)).eval (x t) * y t ^ 2 +
          (Polynomial.derivative (p 3)).eval (x t) * y t ^ 3 +
          (Polynomial.derivative (p 4)).eval (x t) * y t ^ 4) +
        -x t ^ 4 * ((p 1).eval (x t) + 2 * (p 2).eval (x t) * y t +
          3 * (p 3).eval (x t) * y t ^ 2 + 4 * (p 4).eval (x t) * y t ^ 3)) * x'
    push_cast
    have h4 : (4 : ℂ) * y t ^ 3 * (y t ^ 4 * y') = (4 : ℂ) * y t ^ 3 * (-x t ^ 4 * x') := by rw [hrel]
    have h3 : (3 : ℂ) * y t ^ 2 * (y t ^ 4 * y') = (3 : ℂ) * y t ^ 2 * (-x t ^ 4 * x') := by rw [hrel]
    have h2 : (2 : ℂ) * y t * (y t ^ 4 * y') = (2 : ℂ) * y t * (-x t ^ 4 * x') := by rw [hrel]
    linear_combination
      (p 1).eval (x t) * hrel + (p 2).eval (x t) * h2 + (p 3).eval (x t) * h3 + (p 4).eval (x t) * h4
  have hderiv_eval : eval5 (derivNum5 p D) (x t) (y t) =
      D.eval (x t) * (eval5 (shiftY4 (fun j => Polynomial.derivative (p j))) (x t) (y t) +
        eval5 (yDeriv5 p) (x t) (y t)) -
      (Polynomial.derivative D).eval (x t) * eval5 (shiftY4 p) (x t) (y t) := by
    dsimp [eval5, derivNum5]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  have hval : (S * D.eval (x t) -
      eval5 p (x t) (y t) * ((Polynomial.derivative D).eval (x t) * x')) / D.eval (x t) ^ 2 =
      (eval5 (derivNum5 p D) (x t) (y t) / (D.eval (x t)) ^ 2) * (x' / y t ^ 4) := by
    have hy4 : y t ^ 4 ≠ 0 := pow_ne_zero 4 hy0
    rw [hderiv_eval, eval5_shiftY4 p hxy]
    field_simp [hD, hy4]
    linear_combination D.eval (x t) * hnum_y4
  rw [← hval]
  exact hdiv

-- Package Module 1 output from the real hypothesis of mse-3043380 at n = 5
structure RationalFormData (A B : ℝ) (Pa Qa Pb Qb : MvPolynomial (Fin 2) ℝ) where
  PaC : MvPolynomial (Fin 2) ℂ
  QaC : MvPolynomial (Fin 2) ℂ
  PbC : MvPolynomial (Fin 2) ℂ
  QbC : MvPolynomial (Fin 2) ℂ
  hPaC : PaC = MvPolynomial.map Complex.ofRealHom Pa
  hQaC : QaC = MvPolynomial.map Complex.ofRealHom Qa
  hPbC : PbC = MvPolynomial.map Complex.ofRealHom Pb
  hQbC : QbC = MvPolynomial.map Complex.ofRealHom Qb
  aNum : Fin 5 → ℂ[X]
  Da : ℂ[X]
  bNum : Fin 5 → ℂ[X]
  Db : ℂ[X]
  F : Fin 5 → ℂ[X]
  DF : ℂ[X]
  hDa_ne : Da ≠ 0
  hDb_ne : Db ≠ 0
  hDF_ne : DF ≠ 0
  hF_ne : ∃ j : Fin 5, F j ≠ 0
  ha_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 →
    MvPolynomial.eval ![x, y] QaC ≠ 0 ∧
    MvPolynomial.eval ![x, y] PaC / MvPolynomial.eval ![x, y] QaC = eval5 aNum x y / Da.eval x
  hb_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Db.eval x ≠ 0 →
    MvPolynomial.eval ![x, y] QbC ≠ 0 ∧
    MvPolynomial.eval ![x, y] PbC / MvPolynomial.eval ![x, y] QbC = eval5 bNum x y / Db.eval x
  hcurveC : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 → Db.eval x ≠ 0 →
    (eval5 bNum x y / Db.eval x) ^ 2 =
      (eval5 aNum x y / Da.eval x) ^ 3 + (A : ℂ) * (eval5 aNum x y / Da.eval x) + (B : ℂ)
  hb_ne : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → DF.eval x ≠ 0 → Db.eval x ≠ 0 →
    eval5 bNum x y / Db.eval x ≠ 0
  hF_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 → Db.eval x ≠ 0 → DF.eval x ≠ 0 →
    eval5 F x y / DF.eval x =
      (eval5 (derivNum5 aNum Da) x y / (Da.eval x) ^ 2) / (2 * (eval5 bNum x y / Db.eval x))

lemma build_rational_form_data {A B : ℝ} {Pa Qa Pb Qb : MvPolynomial (Fin 2) ℝ}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hcurve : ∀ x y : ℝ, x ^ 5 + y ^ 5 = 1 →
      MvPolynomial.eval ![x, y] Qa ≠ 0 → MvPolynomial.eval ![x, y] Qb ≠ 0 →
      (MvPolynomial.eval ![x, y] Pb / MvPolynomial.eval ![x, y] Qb) ^ 2 =
        (MvPolynomial.eval ![x, y] Pa / MvPolynomial.eval ![x, y] Qa) ^ 3 +
        A * (MvPolynomial.eval ![x, y] Pa / MvPolynomial.eval ![x, y] Qa) + B)
    (hnonconst : ∃ x₁ y₁ x₂ y₂ : ℝ,
      x₁ ^ 5 + y₁ ^ 5 = 1 ∧ x₂ ^ 5 + y₂ ^ 5 = 1 ∧
      MvPolynomial.eval ![x₁, y₁] Qa ≠ 0 ∧ MvPolynomial.eval ![x₂, y₂] Qa ≠ 0 ∧
      MvPolynomial.eval ![x₁, y₁] Qb ≠ 0 ∧
      MvPolynomial.eval ![x₁, y₁] Pa / MvPolynomial.eval ![x₁, y₁] Qa ≠
        MvPolynomial.eval ![x₂, y₂] Pa / MvPolynomial.eval ![x₂, y₂] Qa) :
    Nonempty (RationalFormData A B Pa Qa Pb Qb) := by
  let PaC := MvPolynomial.map Complex.ofRealHom Pa
  let QaC := MvPolynomial.map Complex.ofRealHom Qa
  let PbC := MvPolynomial.map Complex.ofRealHom Pb
  let QbC := MvPolynomial.map Complex.ofRealHom Qb
  have hevalC : ∀ (P : MvPolynomial (Fin 2) ℝ) (x y : ℝ),
      MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (MvPolynomial.map Complex.ofRealHom P) =
      ((MvPolynomial.eval ![x, y] P : ℝ) : ℂ) := by
    intro P x y
    rw [MvPolynomial.eval_map]
    have hcomp : (Complex.ofRealHom ∘ ![x, y]) = ![(x : ℂ), (y : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rw [← hcomp]
    exact (MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) ![x, y] P).symm
  obtain ⟨x₁, y₁, x₂, y₂, h1, h2, hQa1, hQa2, hQb1, hneq⟩ := hnonconst
  have hQa_ne : ¬ ∀ j : Fin 5, red QaC j = 0 := by
    intro hall
    have h1C : (x₁ : ℂ) ^ 5 + (y₁ : ℂ) ^ 5 = 1 := by exact_mod_cast h1
    have h0 := eval5_red QaC h1C
    simp [eval5, hall] at h0
    rw [hevalC Qa x₁ y₁] at h0
    exact hQa1 (Complex.ofReal_eq_zero.mp h0.symm)
  have hQb_ne : ¬ ∀ j : Fin 5, red QbC j = 0 := by
    intro hall
    have h1C : (x₁ : ℂ) ^ 5 + (y₁ : ℂ) ^ 5 = 1 := by exact_mod_cast h1
    have h0 := eval5_red QbC h1C
    simp [eval5, hall] at h0
    rw [hevalC Qb x₁ y₁] at h0
    exact hQb1 (Complex.ofReal_eq_zero.mp h0.symm)
  let Da := norm5 (red QaC)
  let Db := norm5 (red QbC)
  have hDa_ne : Da ≠ 0 := fun h => hQa_ne ((norm5_eq_zero_iff _).mp h)
  have hDb_ne : Db ≠ 0 := fun h => hQb_ne ((norm5_eq_zero_iff _).mp h)
  let aNum := mul5 (red PaC) (cofactor5 (red QaC))
  let bNum := mul5 (red PbC) (cofactor5 (red QbC))
  have ha_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 →
      MvPolynomial.eval ![x, y] QaC ≠ 0 ∧
      MvPolynomial.eval ![x, y] PaC / MvPolynomial.eval ![x, y] QaC = eval5 aNum x y / Da.eval x := by
    intro x y hxy hDx
    have hnorm := eval_norm5 (red QaC) hxy
    rw [eval5_red QaC hxy] at hnorm
    have hQne : MvPolynomial.eval ![x, y] QaC ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hnorm; exact hDx hnorm.symm
    refine ⟨hQne, ?_⟩
    rw [div_eq_div_iff hQne hDx, eval5_mul5 _ _ hxy, eval5_red PaC hxy, ← hnorm]
    ring
  have hb_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Db.eval x ≠ 0 →
      MvPolynomial.eval ![x, y] QbC ≠ 0 ∧
      MvPolynomial.eval ![x, y] PbC / MvPolynomial.eval ![x, y] QbC = eval5 bNum x y / Db.eval x := by
    intro x y hxy hDx
    have hnorm := eval_norm5 (red QbC) hxy
    rw [eval5_red QbC hxy] at hnorm
    have hQne : MvPolynomial.eval ![x, y] QbC ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hnorm; exact hDx hnorm.symm
    refine ⟨hQne, ?_⟩
    rw [div_eq_div_iff hQne hDx, eval5_mul5 _ _ hxy, eval5_red PbC hxy, ← hnorm]
    ring
  -- Global curve identity on x^5 + y^5 = 1 over ℂ
  let E : MvPolynomial (Fin 2) ℂ :=
    PbC ^ 2 * QaC ^ 3 - QbC ^ 2 * (PaC ^ 3 + MvPolynomial.C (A : ℂ) * PaC * QaC ^ 2 + MvPolynomial.C (B : ℂ) * QaC ^ 3)
  have hE_zero : ∀ j : Fin 5, red E j = 0 := by
    rw [← norm5_eq_zero_iff]
    by_contra hEne
    let badX : Finset ℂ := (Da.roots.toFinset ∪ Db.roots.toFinset) ∪ (norm5 (red E)).roots.toFinset
    have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image (Complex.ofReal_injective.injOn)
    obtain ⟨_, ⟨x, ⟨hx0, hx1⟩, rfl⟩, hxnot⟩ := (hinf.sdiff badX.finite_toSet).nonempty
    have hDa_x : Da.eval (x : ℂ) ≠ 0 := fun h => hxnot (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDa_ne).mpr h)))))
    have hDb_x : Db.eval (x : ℂ) ≠ 0 := fun h => hxnot (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDb_ne).mpr h)))))
    have h1x : 0 < 1 - x ^ 5 := by
      have : x ^ 5 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
      linarith
    let y : ℝ := Real.exp ((1 / 5 : ℝ) * Real.log (1 - x ^ 5))
    have hxyR : x ^ 5 + y ^ 5 = 1 := by
      dsimp [y]; rw [real_fifth_root_pow h1x]; ring
    have hxyC : (x : ℂ) ^ 5 + (y : ℂ) ^ 5 = 1 := by exact_mod_cast hxyR
    have hQa_ne_x : MvPolynomial.eval ![x, y] Qa ≠ 0 := by
      intro h0
      have := (ha_eq (x : ℂ) (y : ℂ) hxyC hDa_x).1
      rw [hevalC Qa x y, h0, Complex.ofReal_zero] at this
      exact this rfl
    have hQb_ne_x : MvPolynomial.eval ![x, y] Qb ≠ 0 := by
      intro h0
      have := (hb_eq (x : ℂ) (y : ℂ) hxyC hDb_x).1
      rw [hevalC Qb x y, h0, Complex.ofReal_zero] at this
      exact this rfl
    have hcurR := hcurve x y hxyR hQa_ne_x hQb_ne_x
    have hER : (MvPolynomial.eval ![x, y] Pb) ^ 2 * (MvPolynomial.eval ![x, y] Qa) ^ 3 -
        (MvPolynomial.eval ![x, y] Qb) ^ 2 * ((MvPolynomial.eval ![x, y] Pa) ^ 3 +
          A * (MvPolynomial.eval ![x, y] Pa) * (MvPolynomial.eval ![x, y] Qa) ^ 2 +
          B * (MvPolynomial.eval ![x, y] Qa) ^ 3) = 0 := by
      field_simp [hQa_ne_x, hQb_ne_x] at hcurR
      linear_combination hcurR
    have hEC : MvPolynomial.eval ![(x : ℂ), (y : ℂ)] E = 0 := by
      dsimp [E, PaC, QaC, PbC, QbC]
      simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C,
        hevalC Pa x y, hevalC Qa x y, hevalC Pb x y, hevalC Qb x y]
      exact_mod_cast hER
    have hnorm0 : (norm5 (red E)).eval (x : ℂ) = 0 := by
      rw [← eval_norm5 (red E) hxyC, eval5_red E hxyC, hEC, zero_mul]
    exact hxnot (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hEne).mpr hnorm0))))
  have hcurveC : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 → Db.eval x ≠ 0 →
      (eval5 bNum x y / Db.eval x) ^ 2 =
        (eval5 aNum x y / Da.eval x) ^ 3 + (A : ℂ) * (eval5 aNum x y / Da.eval x) + (B : ℂ) := by
    intro x y hxy hDx hDbx
    have ha := ha_eq x y hxy hDx
    have hb := hb_eq x y hxy hDbx
    rw [← ha.2, ← hb.2]
    have hEC : MvPolynomial.eval ![x, y] E = 0 := by
      rw [← eval5_red E hxy]; simp [eval5, hE_zero]
    dsimp [E] at hEC
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C] at hEC
    field_simp [ha.1, hb.1]
    linear_combination hEC
  -- Show derivNum5 aNum Da ≠ 0 (otherwise a is constant on a real interval, hence globally constant)
  have hda_ne : ∃ j : Fin 5, derivNum5 aNum Da j ≠ 0 := by
    by_contra hall
    push Not at hall
    let badX : Finset ℝ := (Da.roots.toFinset.image Complex.re)
    -- Pick an open interval (u1, u2) ⊂ (0, 1) avoiding all real parts of roots of Da
    obtain ⟨x0, hx0_mem, hx0_not⟩ : ∃ x0 ∈ Set.Ioo (0 : ℝ) 1, Da.eval (x0 : ℂ) ≠ 0 := by
      have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
        (Set.Ioo_infinite zero_lt_one).image (Complex.ofReal_injective.injOn)
      obtain ⟨_, ⟨x0, hx0, rfl⟩, hxnot⟩ := (hinf.sdiff Da.roots.toFinset.finite_toSet).nonempty
      exact ⟨x0, hx0, fun h => hxnot (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDa_ne).mpr h)))⟩
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ Da.eval (t : ℂ) ≠ 0} :=
      isOpen_Ioo.inter (isOpen_ne.preimage (Da.continuous.comp Complex.continuous_ofReal))
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen x0 ⟨hx0_mem, hx0_not⟩
    let yR : ℝ → ℂ := fun t => (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) : ℂ)
    let aR : ℝ → ℂ := fun t => eval5 aNum (t : ℂ) (yR t) / Da.eval (t : ℂ)
    have haR_deriv0 : ∀ t ∈ Metric.ball x0 δ, HasDerivAt aR 0 t := by
      intro t ht
      have ⟨ht01, hDt⟩ := hball ht
      have h1t : 0 < 1 - t ^ 5 := by
        have : t ^ 5 < 1 := pow_lt_one₀ ht01.1.le ht01.2 (by decide)
        linarith
      have hxy : (t : ℂ) ^ 5 + yR t ^ 5 = 1 := by
        dsimp [yR]
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
        have : t ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) ^ 5 = 1 := by
          rw [real_fifth_root_pow h1t]; ring
        exact_mod_cast this
      have hx : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
      have hyR_real : HasDerivAt (fun s : ℝ => Real.exp ((1 / 5 : ℝ) * Real.log (1 - s ^ 5)))
          (-(t ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5))) ^ 4) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 5) (-(5 * t ^ 4)) t := by
          simpa using ((hasDerivAt_pow 5 t).const_sub 1)
        have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s ^ 5)) (-(5 * t ^ 4) / (1 - t ^ 5)) t :=
          h1.log h1t.ne'
        have hexp := (hlog.const_mul (1 / 5 : ℝ)).exp
        have h5 := real_fifth_root_pow h1t
        have hepos : Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) ≠ 0 := (Real.exp_pos _).ne'
        have hval : Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) * ((1 / 5 : ℝ) * (-(5 * t ^ 4) / (1 - t ^ 5))) =
            -(t ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5))) ^ 4 := by
          set E := Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5))
          have h5' : E ^ 5 = 1 - t ^ 5 := h5
          rw [← h5']; field_simp [hepos]
        rw [← hval]; exact hexp
      have hy : HasDerivAt yR ((-(t ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5))) ^ 4 : ℝ) : ℂ) t :=
        hyR_real.ofReal_comp
      have hy0 : yR t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hrel : yR t ^ 4 * ((-(t ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5))) ^ 4 : ℝ) : ℂ) =
          -(t : ℂ) ^ 4 * 1 := by
        dsimp [yR]
        have hepos : (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) : ℂ) ≠ 0 := hy0
        push_cast; field_simp [hepos]
      have hd := hasDerivAt_eval5_div aNum Da hx hy hxy hrel hDt hy0
      have hzero : (eval5 (derivNum5 aNum Da) (t : ℂ) (yR t) / Da.eval (t : ℂ) ^ 2) * (1 / yR t ^ 4) = 0 := by
        simp [eval5, hall]
      rwa [hzero] at hd
    have hconst : ∀ t ∈ Metric.ball x0 δ, aR t = aR x0 := by
      intro t ht
      exact (convex_ball x0 δ).is_const_of_fderivWithin_eq_zero
        (fun s hs => (haR_deriv0 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hs) (haR_deriv0 s hs).differentiableAt,
            (haR_deriv0 s hs).hasFDerivAt.fderiv]; simp)
        ht (Metric.mem_ball_self hδpos)
    let c0 : ℂ := aR x0
    let H : MvPolynomial (Fin 2) ℂ := PaC - MvPolynomial.C c0 * QaC
    have hH0 : ∀ j : Fin 5, red H j = 0 := by
      rw [← norm5_eq_zero_iff]
      by_contra hHne
      have hinf : (Complex.ofReal '' Metric.ball x0 δ).Infinite := by
        have hIoo : Set.Ioo (x0 - δ) (x0 + δ) ⊆ Metric.ball x0 δ := by
          intro s hs; rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ((Set.Ioo_infinite (by linarith : x0 - δ < x0 + δ)).mono hIoo).image (Complex.ofReal_injective.injOn)
      have hsub : Complex.ofReal '' Metric.ball x0 δ ⊆ ((norm5 (red H)).roots.toFinset : Set ℂ) := by
        rintro _ ⟨t, ht, rfl⟩
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hHne, Polynomial.IsRoot]
        have ⟨ht01, hDt⟩ := hball ht
        have h1t : 0 < 1 - t ^ 5 := by
          have : t ^ 5 < 1 := pow_lt_one₀ ht01.1.le ht01.2 (by decide)
          linarith
        have hxy : (t : ℂ) ^ 5 + yR t ^ 5 = 1 := by
          dsimp [yR]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
          have : t ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) ^ 5 = 1 := by
            rw [real_fifth_root_pow h1t]; ring
          exact_mod_cast this
        have ha := ha_eq (t : ℂ) (yR t) hxy hDt
        have hc := hconst t ht
        have hHc : MvPolynomial.eval ![(t : ℂ), yR t] H = 0 := by
          dsimp [H]
          simp only [map_sub, map_mul, MvPolynomial.eval_C]
          have hdiv : MvPolynomial.eval ![(t : ℂ), yR t] PaC / MvPolynomial.eval ![(t : ℂ), yR t] QaC = c0 :=
            ha.2.trans hc
          rw [div_eq_iff ha.1] at hdiv
          linear_combination hdiv
        rw [← eval_norm5 (red H) hxy, eval5_red H hxy, hHc, zero_mul]
      exact hinf ((Finset.finite_toSet _).subset hsub)
    have hval_c0 : ∀ x y : ℝ, x ^ 5 + y ^ 5 = 1 → MvPolynomial.eval ![x, y] Qa ≠ 0 →
        ((MvPolynomial.eval ![x, y] Pa / MvPolynomial.eval ![x, y] Qa : ℝ) : ℂ) = c0 := by
      intro x y hxy hQ
      have hxyC : (x : ℂ) ^ 5 + (y : ℂ) ^ 5 = 1 := by exact_mod_cast hxy
      have hHC : MvPolynomial.eval ![(x : ℂ), (y : ℂ)] H = 0 := by
        rw [← eval5_red H hxyC]; simp [eval5, hH0]
      dsimp [H, PaC, QaC] at hHC
      simp only [map_sub, map_mul, MvPolynomial.eval_C, hevalC Pa x y, hevalC Qa x y] at hHC
      have hQC : ((MvPolynomial.eval ![x, y] Qa : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ
      push_cast
      rw [div_eq_iff hQC]; linear_combination hHC
    have h1eq := hval_c0 x₁ y₁ h1 hQa1
    have h2eq := hval_c0 x₂ y₂ h2 hQa2
    exact hneq (Complex.ofReal_injective (h1eq.trans h2eq.symm))
  -- Show bNum ≠ 0 (if bNum = 0, then a satisfies a^3 + A a + B = 0 on an open interval, forcing a' = 0)
  have hbNum_ne : ¬ ∀ j : Fin 5, bNum j = 0 := by
    intro hall
    have hΔC : (4 : ℂ) * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    -- Pick x0 in (0, 1) with Da(x0) ≠ 0, Db(x0) ≠ 0, and derivNum5 aNum Da nonzero at (x0, y0)
    have hda_norm_ne : norm5 (derivNum5 aNum Da) ≠ 0 := fun h => by
      have := (norm5_eq_zero_iff _).mp h
      obtain ⟨j, hj⟩ := hda_ne; exact hj (this j)
    let badX : Finset ℂ := (Da.roots.toFinset ∪ Db.roots.toFinset) ∪ (norm5 (derivNum5 aNum Da)).roots.toFinset
    have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image (Complex.ofReal_injective.injOn)
    obtain ⟨_, ⟨x0, hx0_mem, rfl⟩, hx0_not⟩ := (hinf.sdiff badX.finite_toSet).nonempty
    have hDa0 : Da.eval (x0 : ℂ) ≠ 0 := fun h => hx0_not (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDa_ne).mpr h)))))
    have hDb0 : Db.eval (x0 : ℂ) ≠ 0 := fun h => hx0_not (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hDb_ne).mpr h)))))
    have hdn0 : (norm5 (derivNum5 aNum Da)).eval (x0 : ℂ) ≠ 0 := fun h => hx0_not (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hda_norm_ne).mpr h))))
    have h1x0 : 0 < 1 - x0 ^ 5 := by
      have : x0 ^ 5 < 1 := pow_lt_one₀ hx0_mem.1.le hx0_mem.2 (by decide)
      linarith
    let yR : ℝ → ℂ := fun t => (Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) : ℂ)
    have hxy0 : (x0 : ℂ) ^ 5 + yR x0 ^ 5 = 1 := by
      dsimp [yR]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      have : x0 ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5)) ^ 5 = 1 := by
        rw [real_fifth_root_pow h1x0]; ring
      exact_mod_cast this
    -- Pick k so that eval5 (derivNum5 aNum Da) x0 (zeta5^k * yR x0) ≠ 0 (actually since norm5 ≠ 0, ALL k are nonzero!)
    have hdn_y0 : eval5 (derivNum5 aNum Da) (x0 : ℂ) (yR x0) ≠ 0 := by
      intro h0
      have hnp := eval_norm5 (derivNum5 aNum Da) hxy0
      rw [h0, zero_mul] at hnp
      exact hdn0 hnp.symm
    -- Near x0, aR(t)^3 + A * aR(t) + B = 0, differentiate at x0
    let aR : ℝ → ℂ := fun t => eval5 aNum (t : ℂ) (yR t) / Da.eval (t : ℂ)
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ Da.eval (t : ℂ) ≠ 0 ∧ Db.eval (t : ℂ) ≠ 0} :=
      isOpen_Ioo.inter ((isOpen_ne.preimage (Da.continuous.comp Complex.continuous_ofReal)).inter
        (isOpen_ne.preimage (Db.continuous.comp Complex.continuous_ofReal)))
    have hev_eq : (fun t : ℝ => aR t ^ 3 + (A : ℂ) * aR t + (B : ℂ)) =ᶠ[𝓝 x0] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hx0_mem, hDa0, hDb0⟩] with t ⟨ht01, hDt, hDbt⟩
      have h1t : 0 < 1 - t ^ 5 := by
        have : t ^ 5 < 1 := pow_lt_one₀ ht01.1.le ht01.2 (by decide)
        linarith
      have hxy : (t : ℂ) ^ 5 + yR t ^ 5 = 1 := by
        dsimp [yR]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
        have : t ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - t ^ 5)) ^ 5 = 1 := by
          rw [real_fifth_root_pow h1t]; ring
        exact_mod_cast this
      have hc := hcurveC (t : ℂ) (yR t) hxy hDt hDbt
      have hb0 : eval5 bNum (t : ℂ) (yR t) = 0 := by simp [eval5, hall]
      rw [hb0, zero_div, zero_pow (by decide)] at hc
      exact hc.symm
    have hx : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x0 := by
      simpa using (hasDerivAt_id (x0 : ℂ)).comp_ofReal
    have hyR_real : HasDerivAt (fun s : ℝ => Real.exp ((1 / 5 : ℝ) * Real.log (1 - s ^ 5)))
        (-(x0 ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5))) ^ 4) x0 := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 5) (-(5 * x0 ^ 4)) x0 := by
        simpa using ((hasDerivAt_pow 5 x0).const_sub 1)
      have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - s ^ 5)) (-(5 * x0 ^ 4) / (1 - x0 ^ 5)) x0 :=
        h1.log h1x0.ne'
      have hexp := (hlog.const_mul (1 / 5 : ℝ)).exp
      have h5 := real_fifth_root_pow h1x0
      have hepos : Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5)) ≠ 0 := (Real.exp_pos _).ne'
      have hval : Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5)) * ((1 / 5 : ℝ) * (-(5 * x0 ^ 4) / (1 - x0 ^ 5))) =
          -(x0 ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5))) ^ 4 := by
        set E := Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5))
        have h5' : E ^ 5 = 1 - x0 ^ 5 := h5
        rw [← h5']; field_simp [hepos]
      rw [← hval]; exact hexp
    have hy : HasDerivAt yR ((-(x0 ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5))) ^ 4 : ℝ) : ℂ) x0 :=
      hyR_real.ofReal_comp
    have hy0 : yR x0 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hrel : yR x0 ^ 4 * ((-(x0 ^ 4) / (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5))) ^ 4 : ℝ) : ℂ) =
        -(x0 : ℂ) ^ 4 * 1 := by
      dsimp [yR]; push_cast; field_simp [hy0]
    have hda := hasDerivAt_eval5_div aNum Da hx hy hxy0 hrel hDa0 hy0
    set a'0 := (eval5 (derivNum5 aNum Da) (x0 : ℂ) (yR x0) / Da.eval (x0 : ℂ) ^ 2) * (1 / yR x0 ^ 4)
    have hcubic_d : HasDerivAt (fun t => aR t ^ 3 + (A : ℂ) * aR t + (B : ℂ))
        ((3 * aR x0 ^ 2 + (A : ℂ)) * a'0) x0 := by
      have h1 := ((hda.pow 3).add (hda.const_mul (A : ℂ))).add_const (B : ℂ)
      have hval : ((3 : ℕ) : ℂ) * aR x0 ^ 2 * a'0 + (A : ℂ) * a'0 = (3 * aR x0 ^ 2 + (A : ℂ)) * a'0 := by
        push_cast; ring
      rw [← hval]
      exact h1
    have h0_d : HasDerivAt (fun t => aR t ^ 3 + (A : ℂ) * aR t + (B : ℂ)) 0 x0 :=
      (hasDerivAt_const x0 (0 : ℂ)).congr_of_eventuallyEq hev_eq
    have hprod_zero : (3 * aR x0 ^ 2 + (A : ℂ)) * a'0 = 0 := hcubic_d.unique h0_d
    have ha'0_ne : a'0 ≠ 0 := mul_ne_zero (div_ne_zero hdn_y0 (pow_ne_zero 2 hDa0))
      (div_ne_zero one_ne_zero (pow_ne_zero 4 hy0))
    have h3a : 3 * aR x0 ^ 2 + (A : ℂ) = 0 := (mul_eq_zero.mp hprod_zero).resolve_right ha'0_ne
    have hcub0 : aR x0 ^ 3 + (A : ℂ) * aR x0 + (B : ℂ) = 0 := hev_eq.eq_of_nhds
    have hΔ0 : (4 : ℂ) * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 = 0 := by
      have hAeq : (A : ℂ) = -3 * aR x0 ^ 2 := by linear_combination h3a
      have hBeq : (B : ℂ) = 2 * aR x0 ^ 3 := by linear_combination hcub0 - aR x0 * h3a
      rw [hAeq, hBeq]; ring
    exact hΔC hΔ0
  -- Now construct F and DF:
  -- f = (derivNum5 aNum Da / Da^2) / (2 * bNum / Db)
  --   = (derivNum5 aNum Da * cofactor5 bNum * Db) / (2 * Da^2 * norm5 bNum)
  let F : Fin 5 → ℂ[X] := fun j => Db * (mul5 (derivNum5 aNum Da) (cofactor5 bNum) j)
  let DF : ℂ[X] := C 2 * Da ^ 2 * norm5 bNum
  have hnb_ne : norm5 bNum ≠ 0 := fun h => hbNum_ne ((norm5_eq_zero_iff _).mp h)
  have hDF_ne : DF ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr two_ne_zero) (pow_ne_zero 2 hDa_ne)) hnb_ne
  have hF_ne : ∃ j : Fin 5, F j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmul0 : ∀ j : Fin 5, mul5 (derivNum5 aNum Da) (cofactor5 bNum) j = 0 := fun j =>
      (mul_eq_zero.mp (hall j)).resolve_left hDb_ne
    -- Pick x0 in (0, 1) where norm5 (derivNum5 aNum Da) ≠ 0 and norm5 bNum ≠ 0
    have hdn_ne : norm5 (derivNum5 aNum Da) ≠ 0 := fun h => by
      obtain ⟨j, hj⟩ := hda_ne; exact hj ((norm5_eq_zero_iff _).mp h j)
    let badX : Finset ℂ := (norm5 (derivNum5 aNum Da)).roots.toFinset ∪ (norm5 bNum).roots.toFinset
    have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) 1).Infinite :=
      (Set.Ioo_infinite zero_lt_one).image (Complex.ofReal_injective.injOn)
    obtain ⟨_, ⟨x0, hx0_mem, rfl⟩, hx0_not⟩ := (hinf.sdiff badX.finite_toSet).nonempty
    have hdn0 : (norm5 (derivNum5 aNum Da)).eval (x0 : ℂ) ≠ 0 := fun h => hx0_not (Finset.mem_coe.mpr
      (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdn_ne).mpr h))))
    have hnb0 : (norm5 bNum).eval (x0 : ℂ) ≠ 0 := fun h => hx0_not (Finset.mem_coe.mpr
      (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnb_ne).mpr h))))
    have h1x0 : 0 < 1 - x0 ^ 5 := by
      have : x0 ^ 5 < 1 := pow_lt_one₀ hx0_mem.1.le hx0_mem.2 (by decide)
      linarith
    let y0 : ℂ := (Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5)) : ℂ)
    have hxy0 : (x0 : ℂ) ^ 5 + y0 ^ 5 = 1 := by
      dsimp [y0]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
      have : x0 ^ 5 + Real.exp ((1 / 5 : ℝ) * Real.log (1 - x0 ^ 5)) ^ 5 = 1 := by
        rw [real_fifth_root_pow h1x0]; ring
      exact_mod_cast this
    have h1 : eval5 (derivNum5 aNum Da) (x0 : ℂ) y0 ≠ 0 := by
      intro h0; have := eval_norm5 (derivNum5 aNum Da) hxy0; rw [h0, zero_mul] at this; exact hdn0 this.symm
    have h2 : eval5 (cofactor5 bNum) (x0 : ℂ) y0 ≠ 0 := by
      intro h0; have := eval_norm5 bNum hxy0; rw [h0, mul_zero] at this; exact hnb0 this.symm
    have hprod0 : eval5 (derivNum5 aNum Da) (x0 : ℂ) y0 * eval5 (cofactor5 bNum) (x0 : ℂ) y0 = 0 := by
      rw [← eval5_mul5 _ _ hxy0]; simp [eval5, hmul0]
    exact mul_ne_zero h1 h2 hprod0
  refine ⟨{
    PaC := PaC, QaC := QaC, PbC := PbC, QbC := QbC
    hPaC := rfl, hQaC := rfl, hPbC := rfl, hQbC := rfl
    aNum := aNum, Da := Da, bNum := bNum, Db := Db, F := F, DF := DF
    hDa_ne := hDa_ne, hDb_ne := hDb_ne, hDF_ne := hDF_ne, hF_ne := hF_ne
    ha_eq := ha_eq, hb_eq := hb_eq, hcurveC := hcurveC
    hb_ne := by
      intro x y hxy hDFx hDbx
      have hnbx : (norm5 bNum).eval x ≠ 0 := by
        intro h0; apply hDFx; dsimp [DF]; simp [h0]
      have hb0 : eval5 bNum x y ≠ 0 := by
        intro h0; have := eval_norm5 bNum hxy; rw [h0, zero_mul] at this; exact hnbx this.symm
      exact div_ne_zero hb0 hDbx
    hF_eq := by
      intro x y hxy hDax hDbx hDFx
      have hnbx : (norm5 bNum).eval x ≠ 0 := by
        intro h0; apply hDFx; dsimp [DF]; simp [h0]
      have hbnorm := eval_norm5 bNum hxy
      have hb0 : eval5 bNum x y ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hbnorm; exact hnbx hbnorm.symm
      have hcof0 : eval5 (cofactor5 bNum) x y ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbnorm; exact hnbx hbnorm.symm
      have hFev : eval5 F x y = Db.eval x * (eval5 (derivNum5 aNum Da) x y * eval5 (cofactor5 bNum) x y) := by
        rw [← eval5_mul5 _ _ hxy]
        dsimp [eval5, F]
        simp only [Polynomial.eval_mul, mul_assoc, ← Finset.mul_sum]
      have hDFev : DF.eval x = 2 * Da.eval x ^ 2 * (norm5 bNum).eval x := by
        dsimp [DF]; simp
      rw [hFev, hDFev, ← hbnorm]
      field_simp [hDax, hDbx, hb0, hcof0]
  }⟩

end MSE3043380_M1

namespace MSE3043380_M2

open Complex Polynomial Topology Filter Set Metric

-- Minimal shared helpers (same definitions as M1, unified when assembling final file)
noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma zeta5_isPrim : IsPrimitiveRoot zeta5 5 := by
  simpa [zeta5, mul_div_assoc] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := zeta5_isPrim.pow_eq_one

lemma norm_zeta5 : ‖zeta5‖ = 1 := by
  dsimp [zeta5]
  have : 2 * Real.pi * I / 5 = (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

noncomputable def eval5 (p : Fin 5 → ℂ[X]) (x y : ℂ) : ℂ :=
  ∑ j : Fin 5, (p j).eval x * y ^ j.1

-- 1. Order-of-vanishing uniqueness for analytic functions at 0
lemma order_unique {m1 m2 : ℕ} {u1 u2 : ℂ → ℂ}
    (hu1c : ContinuousAt u1 0) (hu2c : ContinuousAt u2 0)
    (hu1 : u1 0 ≠ 0) (hu2 : u2 0 ≠ 0)
    (heq : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ^ m1 * u1 t = t ^ m2 * u2 t) :
    m1 = m2 := by
  have hlt : ∀ {a b : ℕ} {v1 v2 : ℂ → ℂ},
      ContinuousAt v1 0 → ContinuousAt v2 0 → v2 0 ≠ 0 →
      (∀ᶠ t : ℂ in 𝓝[≠] 0, t ^ a * v1 t = t ^ b * v2 t) → a ≤ b := by
    intro a b v1 v2 hv1c hv2c hv2 he
    by_contra h
    push Not at h
    have hge : 1 ≤ a - b := by omega
    have hlim : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ^ (a - b) * v1 t = v2 t := by
      filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
      have htb : t ^ b ≠ 0 := pow_ne_zero b ht0
      have hsplit : t ^ a = t ^ b * t ^ (a - b) := by rw [← pow_add]; congr 1; omega
      rw [hsplit, mul_assoc] at ht
      exact mul_left_cancel₀ htb ht
    have htend1 : Tendsto (fun t : ℂ => t ^ (a - b) * v1 t) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℂ => t ^ (a - b)) (𝓝[≠] 0) (𝓝 0) := by
        have h0 : (0 : ℂ) ^ (a - b) = 0 := zero_pow (by omega)
        simpa [h0] using ((continuous_pow (a - b)).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto v1 (𝓝[≠] 0) (𝓝 (v1 0)) := hv1c.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have htend2 : Tendsto (fun t : ℂ => t ^ (a - b) * v1 t) (𝓝[≠] 0) (𝓝 (v2 0)) :=
      (hv2c.tendsto.mono_left nhdsWithin_le_nhds).congr' (hlim.mono fun _ h => h.symm)
    exact hv2 (tendsto_nhds_unique htend2 htend1)
  exact le_antisymm (hlt hu1c hu2c hu2 heq) (hlt hu2c hu1c hu1 (heq.mono fun _ h => h.symm))

lemma analyticAt_factor_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : ¬ ∀ᶠ t in 𝓝 0, f t = 0) :
    ∃ (m : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0, f t = t ^ m * u t := by
  obtain ⟨m, u, hu, hu0, heq⟩ := (hf.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hf0
  refine ⟨m, u, hu, hu0, ?_⟩
  filter_upwards [heq] with t ht
  simpa using ht

lemma bounded_of_continuousAt {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] 0, ‖g t‖ ≤ C := by
  refine ⟨‖g 0‖ + 1, ?_⟩
  have hlt : ∀ᶠ t in 𝓝 0, ‖g t - g 0‖ < 1 := by
    have h1 : ContinuousAt (fun t : ℂ => dist (g t) (g 0)) 0 := hg.dist continuousAt_const
    have h2 : dist (g 0) (g 0) < 1 := by simp
    simpa [dist_eq_norm] using h1.tendsto.eventually (gt_mem_nhds h2)
  filter_upwards [nhdsWithin_le_nhds hlt] with t ht
  have := norm_sub_norm_le (g t) (g 0)
  linarith

lemma eventuallyEq_nhds_of_nhdsWithin {f g : ℂ → ℂ} (h : ∀ᶠ t : ℂ in 𝓝[≠] 0, f t = g t) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, f =ᶠ[𝓝 t] g := by
  have hmem : {t : ℂ | f t = g t} ∈ 𝓝[≠] (0 : ℂ) := h
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
  obtain ⟨S, hS, hsub⟩ := hmem
  obtain ⟨U0, hU0sub, hU0open, h0U0⟩ := _root_.mem_nhds_iff.mp hS
  filter_upwards [nhdsWithin_le_nhds (hU0open.mem_nhds h0U0), self_mem_nhdsWithin] with t ht ht0
  filter_upwards [(hU0open.inter isOpen_ne).mem_nhds ⟨ht, ht0⟩] with z ⟨hzU, hz0⟩
  exact hsub ⟨hU0sub hzU, hz0⟩

lemma analyticAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | insert a s ha ih =>
    have h1 : AnalyticAt ℂ (f a) z := hf a (Finset.mem_insert_self a s)
    have h2 : AnalyticAt ℂ (fun w => ∑ i ∈ s, f i w) z :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      funext w; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

lemma poly_analyticAt (P : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => P.eval w) z :=
  P.differentiable.analyticAt z

lemma analyticAt_clog {z : ℂ} (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log z := by
  have hd : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun w hw =>
    (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt
  exact (hd.analyticOnNhd Complex.isOpen_slitPlane) z hz

-- 2. Core Meromorphic Regularity Lemma
lemma meromorphic_elliptic_diff_bounded {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {p q r s : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0)
    (hr : AnalyticAt ℂ r 0) (hs : AnalyticAt ℂ s 0)
    (hq0 : ¬ ∀ᶠ t in 𝓝 0, q t = 0) (hr0 : ¬ ∀ᶠ t in 𝓝 0, r t = 0) (hs0 : ¬ ∀ᶠ t in 𝓝 0, s t = 0)
    (hcurve : ∀ᶠ t in 𝓝[≠] 0, (r t / s t) ^ 2 = (p t / q t) ^ 3 + A * (p t / q t) + B) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] 0, ‖deriv (fun z => p z / q z) t / (2 * (r t / s t))‖ ≤ C := by
  by_cases hp0 : ∀ᶠ t in 𝓝 0, p t = 0
  · refine ⟨0, ?_⟩
    have hopen : ∀ᶠ t in 𝓝 0, (fun z => p z / q z) =ᶠ[𝓝 t] 0 := by
      filter_upwards [eventually_eventually_nhds.mpr hp0] with t ht
      filter_upwards [ht] with z hz
      simp [hz]
    filter_upwards [nhdsWithin_le_nhds hopen] with t ht
    have hd : deriv (fun z => p z / q z) t = 0 := by
      rw [ht.deriv_eq]; simp
    simp [hd]
  obtain ⟨mp, up, hup, hup0, heqp⟩ := analyticAt_factor_zero hp hp0
  obtain ⟨mq, uq, huq, huq0, heqq⟩ := analyticAt_factor_zero hq hq0
  obtain ⟨mr, ur, hur, hur0, heqr⟩ := analyticAt_factor_zero hr hr0
  obtain ⟨ms, us, hus, hus0, heqs⟩ := analyticAt_factor_zero hs hs0
  let U : ℂ → ℂ := fun t => up t / uq t
  let V : ℂ → ℂ := fun t => ur t / us t
  have hU : AnalyticAt ℂ U 0 := hup.div huq huq0
  have hV : AnalyticAt ℂ V 0 := hur.div hus hus0
  have hU0 : U 0 ≠ 0 := div_ne_zero hup0 huq0
  have hV0 : V 0 ≠ 0 := div_ne_zero hur0 hus0
  have huq_ne : ∀ᶠ t in 𝓝 0, uq t ≠ 0 := huq.continuousAt.eventually_ne huq0
  have hus_ne : ∀ᶠ t in 𝓝 0, us t ≠ 0 := hus.continuousAt.eventually_ne hus0
  have hV_ne : ∀ᶠ t in 𝓝 0, V t ≠ 0 := hV.continuousAt.eventually_ne hV0
  by_cases hlt : mp < mq
  · -- Case 1: pole at 0 of order k = mq - mp >= 1
    let k := mq - mp
    have hk : 1 ≤ k := by omega
    have ha_eq : ∀ᶠ t in 𝓝[≠] 0, p t / q t = U t / t ^ k := by
      filter_upwards [nhdsWithin_le_nhds heqp, nhdsWithin_le_nhds heqq,
        nhdsWithin_le_nhds huq_ne, self_mem_nhdsWithin] with t hp' hq' huqt ht0
      rw [hp', hq']; dsimp [U]
      have hsplit : t ^ mq = t ^ mp * t ^ k := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have htmp : t ^ mp ≠ 0 := pow_ne_zero mp ht0
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
      field_simp [htmp, htk, huqt]
    have hb_eq : ∀ᶠ t in 𝓝[≠] 0, r t / s t = t ^ mr * V t / t ^ ms := by
      filter_upwards [nhdsWithin_le_nhds heqr, nhdsWithin_le_nhds heqs,
        nhdsWithin_le_nhds hus_ne, self_mem_nhdsWithin] with t hr' hs' hust ht0
      rw [hr', hs']; dsimp [V]
      have htms : t ^ ms ≠ 0 := pow_ne_zero ms ht0
      field_simp [htms, hust]
    have hord_eq : ∀ᶠ t in 𝓝[≠] 0,
        t ^ (2 * mr + 3 * k) * V t ^ 2 =
        t ^ (2 * ms) * (U t ^ 3 + A * t ^ (2 * k) * U t + B * t ^ (3 * k)) := by
      filter_upwards [hcurve, ha_eq, hb_eq, self_mem_nhdsWithin] with t hc ha hb ht0
      rw [ha, hb] at hc
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
      have htms : t ^ ms ≠ 0 := pow_ne_zero ms ht0
      have h1 : (t ^ mr * V t) ^ 2 * (t ^ k) ^ 3 =
          (t ^ ms) ^ 2 * (U t ^ 3 + A * (t ^ k) ^ 2 * U t + B * (t ^ k) ^ 3) := by
        field_simp [htk, htms] at hc
        linear_combination hc
      have hpow1 : (t ^ mr) ^ 2 * t ^ (3 * k) = t ^ (2 * mr + 3 * k) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      have hpow2 : (t ^ ms) ^ 2 = t ^ (2 * ms) := by rw [← pow_mul]; congr 1; ring
      have hpow3 : (t ^ k) ^ 2 = t ^ (2 * k) := by rw [← pow_mul]; congr 1; ring
      have hpow4 : (t ^ k) ^ 3 = t ^ (3 * k) := by rw [← pow_mul]; congr 1; ring
      rw [mul_pow, hpow2, hpow3, hpow4] at h1
      calc t ^ (2 * mr + 3 * k) * V t ^ 2 = (t ^ mr) ^ 2 * V t ^ 2 * t ^ (3 * k) := by
            rw [← hpow1]; ring
        _ = t ^ (2 * ms) * (U t ^ 3 + A * t ^ (2 * k) * U t + B * t ^ (3 * k)) := h1
    have hcontR : ContinuousAt (fun t : ℂ => U t ^ 3 + A * t ^ (2 * k) * U t + B * t ^ (3 * k)) 0 := by
      have hUc := hU.continuousAt
      fun_prop
    have hneR : (U 0 ^ 3 + A * (0 : ℂ) ^ (2 * k) * U 0 + B * (0 : ℂ) ^ (3 * k)) ≠ 0 := by
      rw [zero_pow (by omega), zero_pow (by omega)]
      simpa using pow_ne_zero 3 hU0
    have h23 : 2 * mr + 3 * k = 2 * ms :=
      order_unique (hV.continuousAt.pow 2) hcontR (pow_ne_zero 2 hV0) hneR hord_eq
    have hk_even : 2 ∣ k := by omega
    obtain ⟨m, hm_eq⟩ := hk_even
    have hm1 : 1 ≤ m := by omega
    have hms_eq : ms = mr + 3 * m := by omega
    have hU_diff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ U t := hU.eventually_analyticAt.mono fun _ h => h.differentiableAt
    let g : ℂ → ℂ := fun t => t ^ (m - 1) * ((deriv U t * t - (k : ℂ) * U t) / (2 * V t))
    have hg_cont : ContinuousAt g 0 := by
      have hU'c : ContinuousAt (deriv U) 0 := hU.deriv.continuousAt
      have hUc : ContinuousAt U 0 := hU.continuousAt
      have hVc : ContinuousAt V 0 := hV.continuousAt
      have hden0 : 2 * V 0 ≠ 0 := mul_ne_zero two_ne_zero hV0
      exact ((continuous_pow (m - 1)).continuousAt).mul
        (((hU'c.mul continuousAt_id).sub (continuousAt_const.mul hUc)).div (continuousAt_const.mul hVc) hden0)
    obtain ⟨C, hC⟩ := bounded_of_continuousAt hg_cont
    refine ⟨C, ?_⟩
    have ha_loc : ∀ᶠ t in 𝓝[≠] 0, (fun z => p z / q z) =ᶠ[𝓝 t] (fun z => U z / z ^ k) :=
      eventuallyEq_nhds_of_nhdsWithin ha_eq
    filter_upwards [hC, ha_loc, hb_eq, nhdsWithin_le_nhds hU_diff, nhdsWithin_le_nhds hV_ne,
      self_mem_nhdsWithin] with t hCt hloc hb hUd hVt ht0
    have hd_rhs : HasDerivAt (fun z : ℂ => U z / z ^ k)
        ((deriv U t * t - (k : ℂ) * U t) / t ^ (k + 1)) t := by
      have h1 := hUd.hasDerivAt.div (hasDerivAt_pow k t) (pow_ne_zero k ht0)
      have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
      have hval : (deriv U t * t ^ k - U t * ((k : ℂ) * t ^ (k - 1))) / (t ^ k) ^ 2 =
          (deriv U t * t - (k : ℂ) * U t) / t ^ (k + 1) := by
        have hsplit1 : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ]; congr 1; omega
        have hsplit2 : (t ^ k) ^ 2 = t ^ (k - 1) * t ^ (k + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have htk1 : t ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) ht0
        have htkp : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
        rw [hsplit2]
        field_simp [htk1, htkp]
        rw [hsplit1]; ring
      rwa [hval] at h1
    have hderiv_eq : deriv (fun z => p z / q z) t = (deriv U t * t - (k : ℂ) * U t) / t ^ (k + 1) := by
      rw [hloc.deriv_eq, hd_rhs.deriv]
    have hrat_eq : deriv (fun z => p z / q z) t / (2 * (r t / s t)) = g t := by
      rw [hderiv_eq, hb]
      dsimp [g]
      have htms : t ^ ms = t ^ mr * t ^ (3 * m) := by rw [← pow_add, hms_eq]
      have ht3m : t ^ (3 * m) = t ^ (k + 1) * t ^ (m - 1) := by rw [← pow_add]; congr 1; omega
      have htmr : t ^ mr ≠ 0 := pow_ne_zero mr ht0
      have htkp : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
      rw [htms, ht3m]
      field_simp [htmr, htkp, hVt]
    rw [hrat_eq]; exact hCt
  · -- Case 2: mq <= mp, so a(t) is analytic at 0
    push Not at hlt
    let a0 : ℂ → ℂ := fun t => t ^ (mp - mq) * U t
    have ha0 : AnalyticAt ℂ a0 0 := (analyticAt_id.pow (mp - mq)).mul hU
    have ha_eq : ∀ᶠ t in 𝓝[≠] 0, p t / q t = a0 t := by
      filter_upwards [nhdsWithin_le_nhds heqp, nhdsWithin_le_nhds heqq,
        nhdsWithin_le_nhds huq_ne, self_mem_nhdsWithin] with t hp' hq' huqt ht0
      rw [hp', hq']; dsimp [a0, U]
      have hsplit : t ^ mp = t ^ mq * t ^ (mp - mq) := by rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have htmq : t ^ mq ≠ 0 := pow_ne_zero mq ht0
      field_simp [htmq, huqt]
    have ha_loc : ∀ᶠ t in 𝓝[≠] 0, (fun z => p z / q z) =ᶠ[𝓝 t] a0 :=
      eventuallyEq_nhds_of_nhdsWithin ha_eq
    have hb_eq : ∀ᶠ t in 𝓝[≠] 0, r t / s t = t ^ mr * V t / t ^ ms := by
      filter_upwards [nhdsWithin_le_nhds heqr, nhdsWithin_le_nhds heqs,
        nhdsWithin_le_nhds hus_ne, self_mem_nhdsWithin] with t hr' hs' hust ht0
      rw [hr', hs']; dsimp [V]
      have htms : t ^ ms ≠ 0 := pow_ne_zero ms ht0
      field_simp [htms, hust]
    -- Show ms <= mr
    have hms_le : ms ≤ mr := by
      by_contra hgt
      push Not at hgt
      let d := ms - mr
      have hd1 : 1 ≤ d := by omega
      have hrel : ∀ᶠ t in 𝓝[≠] 0, V t ^ 2 = t ^ (2 * d) * (a0 t ^ 3 + A * a0 t + B) := by
        filter_upwards [hcurve, ha_eq, hb_eq, self_mem_nhdsWithin] with t hc ha hb ht0
        rw [ha, hb] at hc
        have hsplit : t ^ ms = t ^ mr * t ^ d := by rw [← pow_add]; congr 1; omega
        have htmr : t ^ mr ≠ 0 := pow_ne_zero mr ht0
        have htd : t ^ d ≠ 0 := pow_ne_zero d ht0
        rw [hsplit] at hc
        have h1 : (V t / t ^ d) ^ 2 = a0 t ^ 3 + A * a0 t + B := by
          have : t ^ mr * V t / (t ^ mr * t ^ d) = V t / t ^ d := by field_simp [htmr, htd]
          rwa [this] at hc
        rw [div_pow, div_eq_iff (pow_ne_zero 2 htd)] at h1
        rw [← pow_mul] at h1
        rw [mul_comm (2 : ℕ) d]
        linear_combination h1
      have ht1 : Tendsto (fun t => V t ^ 2) (𝓝[≠] 0) (𝓝 (V 0 ^ 2)) :=
        (hV.continuousAt.pow 2).tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t => t ^ (2 * d) * (a0 t ^ 3 + A * a0 t + B)) (𝓝[≠] 0) (𝓝 0) := by
        have h0 : (0 : ℂ) ^ (2 * d) = 0 := zero_pow (by omega)
        have h1 : Tendsto (fun t : ℂ => t ^ (2 * d)) (𝓝[≠] 0) (𝓝 0) := by
          simpa [h0] using ((continuous_pow (2 * d)).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℂ => a0 t ^ 3 + A * a0 t + B) (𝓝[≠] 0) (𝓝 (a0 0 ^ 3 + A * a0 0 + B)) := by
          have ha0c := ha0.continuousAt
          exact (by fun_prop : ContinuousAt (fun t : ℂ => a0 t ^ 3 + A * a0 t + B) 0).tendsto.mono_left nhdsWithin_le_nhds
        simpa using h1.mul h2
      have hv20 : V 0 ^ 2 = 0 := tendsto_nhds_unique ht1 (ht2.congr' (hrel.mono fun _ h => h.symm))
      exact pow_ne_zero 2 hV0 hv20
    let k := mr - ms
    let b0 : ℂ → ℂ := fun t => t ^ k * V t
    have hb0_eq : ∀ᶠ t in 𝓝[≠] 0, r t / s t = b0 t := by
      filter_upwards [hb_eq, self_mem_nhdsWithin] with t hb ht0
      rw [hb]; dsimp [b0]
      have hsplit : t ^ mr = t ^ ms * t ^ k := by rw [← pow_add]; congr 1; omega
      have htms : t ^ ms ≠ 0 := pow_ne_zero ms ht0
      rw [hsplit]; field_simp [htms]
    by_cases hk0 : k = 0
    · -- Subcase 2a: b0(0) = V(0) ≠ 0
      have hg_cont : ContinuousAt (fun t => deriv a0 t / (2 * V t)) 0 :=
        ha0.deriv.continuousAt.div (continuousAt_const.mul hV.continuousAt) (mul_ne_zero two_ne_zero hV0)
      obtain ⟨C, hC⟩ := bounded_of_continuousAt hg_cont
      refine ⟨C, ?_⟩
      filter_upwards [hC, ha_loc, hb0_eq] with t hCt hloc hb0
      rw [hloc.deriv_eq, hb0]
      simpa [b0, hk0] using hCt
    · -- Subcase 2b: k >= 1, so b0(0) = 0 and e = a0(0) is a root of z^3 + A z + B
      have hk1 : 1 ≤ k := by omega
      let e := a0 0
      have he_root : e ^ 3 + A * e + B = 0 := by
        have hrel : ∀ᶠ t in 𝓝[≠] 0, (t ^ k * V t) ^ 2 = a0 t ^ 3 + A * a0 t + B := by
          filter_upwards [hcurve, ha_eq, hb0_eq] with t hc ha hb
          rwa [ha, hb] at hc
        have ht1 : Tendsto (fun t : ℂ => (t ^ k * V t) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
          have h0 : (0 : ℂ) ^ k = 0 := zero_pow (by omega)
          have h1 : Tendsto (fun t : ℂ => t ^ k) (𝓝[≠] 0) (𝓝 0) := by
            simpa [h0] using ((continuous_pow k).continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto V (𝓝[≠] 0) (𝓝 (V 0)) := hV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using (h1.mul h2).pow 2
        have ht2 : Tendsto (fun t : ℂ => a0 t ^ 3 + A * a0 t + B) (𝓝[≠] 0) (𝓝 (e ^ 3 + A * e + B)) := by
          have ha0c := ha0.continuousAt
          exact (by fun_prop : ContinuousAt (fun t : ℂ => a0 t ^ 3 + A * a0 t + B) 0).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique ht2 (ht1.congr' hrel)
      have h3e_ne : 3 * e ^ 2 + A ≠ 0 := by
        intro h0
        apply hΔ
        have hAeq : A = -3 * e ^ 2 := by linear_combination h0
        have hBeq : B = 2 * e ^ 3 := by linear_combination he_root - e * h0
        rw [hAeq, hBeq]; ring
      let g0 : ℂ → ℂ := fun t => a0 t - e
      have hg0 : AnalyticAt ℂ g0 0 := ha0.sub analyticAt_const
      by_cases hg0_zero : ∀ᶠ t in 𝓝 0, g0 t = 0
      · refine ⟨0, ?_⟩
        have ha_const : ∀ᶠ t in 𝓝 0, a0 =ᶠ[𝓝 t] fun _ => e := by
          filter_upwards [eventually_eventually_nhds.mpr hg0_zero] with t ht
          filter_upwards [ht] with z hz
          exact sub_eq_zero.mp hz
        filter_upwards [ha_loc, nhdsWithin_le_nhds ha_const] with t hloc hac
        have hd : deriv (fun z => p z / q z) t = 0 := by
          rw [hloc.deriv_eq, hac.deriv_eq]; simp
        simp [hd]
      obtain ⟨d, W, hW, hW0, heqg⟩ := analyticAt_factor_zero hg0 hg0_zero
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        have hev0 : g0 0 = 0 := sub_self e
        have hW0' : g0 0 = (0 : ℂ) ^ 0 * W 0 := by
          have := Filter.Eventually.self_of_nhds heqg; rwa [hd0] at this
        simp [hev0] at hW0'
        exact hW0 hW0'.symm
      have hord_eq : ∀ᶠ t in 𝓝[≠] 0,
          t ^ (2 * k) * V t ^ 2 =
          t ^ d * (W t * (t ^ (2 * d) * W t ^ 2 + 3 * e * t ^ d * W t + (3 * e ^ 2 + A))) := by
        filter_upwards [hcurve, ha_eq, hb0_eq, nhdsWithin_le_nhds heqg] with t hc ha hb hg'
        rw [ha, hb] at hc
        have ha_sub : a0 t = e + t ^ d * W t := by
          have : a0 t - e = t ^ d * W t := hg'
          linear_combination this
        dsimp [b0] at hc
        rw [ha_sub] at hc
        have hpow2k : (t ^ k * V t) ^ 2 = t ^ (2 * k) * V t ^ 2 := by
          rw [mul_pow, ← pow_mul]; congr 2; ring
        have hpow2d : (t ^ d) ^ 2 = t ^ (2 * d) := by rw [← pow_mul]; congr 1; ring
        rw [hpow2k] at hc
        rw [hc, ← hpow2d]
        linear_combination he_root
      have hcontR : ContinuousAt
          (fun t : ℂ => W t * (t ^ (2 * d) * W t ^ 2 + 3 * e * t ^ d * W t + (3 * e ^ 2 + A))) 0 := by
        have hWc := hW.continuousAt
        fun_prop
      have hneR : W 0 * ((0 : ℂ) ^ (2 * d) * W 0 ^ 2 + 3 * e * (0 : ℂ) ^ d * W 0 + (3 * e ^ 2 + A)) ≠ 0 := by
        rw [zero_pow (by omega), zero_pow (by omega)]
        simpa using mul_ne_zero hW0 h3e_ne
      have hd_eq : 2 * k = d :=
        order_unique (hV.continuousAt.pow 2) hcontR (pow_ne_zero 2 hV0) hneR hord_eq
      have hW_diff : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ W t :=
        hW.eventually_analyticAt.mono fun _ h => h.differentiableAt
      let hfun : ℂ → ℂ := fun t => t ^ (k - 1) * (((d : ℂ) * W t + t * deriv W t) / (2 * V t))
      have hhfun_cont : ContinuousAt hfun 0 := by
        have hWc := hW.continuousAt
        have hW'c := hW.deriv.continuousAt
        have hVc := hV.continuousAt
        exact ((continuous_pow (k - 1)).continuousAt).mul
          (((continuousAt_const.mul hWc).add (continuousAt_id.mul hW'c)).div
            (continuousAt_const.mul hVc) (mul_ne_zero two_ne_zero hV0))
      obtain ⟨C, hC⟩ := bounded_of_continuousAt hhfun_cont
      refine ⟨C, ?_⟩
      have ha_loc2 : ∀ᶠ t in 𝓝 0, a0 =ᶠ[𝓝 t] fun z => e + z ^ d * W z := by
        filter_upwards [eventually_eventually_nhds.mpr heqg] with t ht
        filter_upwards [ht] with z hz
        linear_combination hz
      filter_upwards [hC, ha_loc, nhdsWithin_le_nhds ha_loc2, hb0_eq, nhdsWithin_le_nhds hW_diff,
        nhdsWithin_le_nhds hV_ne, self_mem_nhdsWithin] with t hCt hloc1 hloc2 hb0 hWd hVt ht0
      have hd_rhs : HasDerivAt (fun z : ℂ => e + z ^ d * W z)
          (t ^ (d - 1) * ((d : ℂ) * W t + t * deriv W t)) t := by
        have h1 := ((hasDerivAt_pow d t).mul hWd.hasDerivAt).const_add e
        have hsplit : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ]; congr 1; omega
        have hval : (d : ℂ) * t ^ (d - 1) * W t + t ^ d * deriv W t =
            t ^ (d - 1) * ((d : ℂ) * W t + t * deriv W t) := by rw [hsplit]; ring
        rwa [hval] at h1
      have hderiv_eq : deriv (fun z => p z / q z) t = t ^ (d - 1) * ((d : ℂ) * W t + t * deriv W t) := by
        rw [hloc1.deriv_eq, hloc2.deriv_eq, hd_rhs.deriv]
      have hrat_eq : deriv (fun z => p z / q z) t / (2 * (r t / s t)) = hfun t := by
        rw [hderiv_eq, hb0]
        dsimp [b0, hfun]
        have hsplit : t ^ (d - 1) = t ^ k * t ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        have htk : t ^ k ≠ 0 := pow_ne_zero k ht0
        rw [hsplit]
        field_simp [htk, hVt]
      rw [hrat_eq]; exact hCt

-- 3. Polynomial divisibility via rootMultiplicity on ℂ
lemma poly_dvd_of_rootMultiplicity_le {D P : ℂ[X]} (hD : D ≠ 0)
    (hle : ∀ x₀ : ℂ, D.rootMultiplicity x₀ ≤ P.rootMultiplicity x₀) : D ∣ P := by
  induction hn : D.natDegree using Nat.strong_induction_on generalizing D P with
  | h n ih =>
    by_cases h0 : n = 0
    · rw [h0] at hn
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hn
      rw [hC]
      have hc : D.coeff 0 ≠ 0 := by
        intro h; apply hD; rw [hC, h, map_zero]
      exact ⟨C (D.coeff 0)⁻¹ * P, by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]⟩
    · have hdeg_ne : D.degree ≠ 0 := by
        intro hd
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd)
        omega
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root D hdeg_ne
      have hlinD : X - C x₀ ∣ D := Polynomial.dvd_iff_isRoot.mpr hx₀
      have hmulD_pos : 1 ≤ D.rootMultiplicity x₀ := by
        have := (Polynomial.rootMultiplicity_pos hD).mpr hx₀; omega
      have hmulP_pos : 1 ≤ P.rootMultiplicity x₀ := le_trans hmulD_pos (hle x₀)
      by_cases hP0 : P = 0
      · rw [hP0]; exact dvd_zero D
      have hlinP : X - C x₀ ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr ((Polynomial.rootMultiplicity_pos hP0).mp (by omega))
      obtain ⟨D', hD'⟩ := hlinD
      obtain ⟨P', hP'⟩ := hlinP
      have hD'_ne : D' ≠ 0 := fun h => hD (by rw [hD', h, mul_zero])
      have hP'_ne : P' ≠ 0 := fun h => hP0 (by rw [hP', h, mul_zero])
      have hlin_ne : (X - C x₀ : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero x₀
      have hdegD' : D'.natDegree < n := by
        rw [← hn, hD', Polynomial.natDegree_mul hlin_ne hD'_ne, Polynomial.natDegree_X_sub_C]
        omega
      have hle' : ∀ a : ℂ, D'.rootMultiplicity a ≤ P'.rootMultiplicity a := by
        intro a
        have h1 := hle a
        rw [hD', hP', Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_ne hD'_ne),
          Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_ne hP'_ne)] at h1
        omega
      obtain ⟨Q, hQ⟩ := ih D'.natDegree hdegD' hD'_ne hle' rfl
      exact ⟨Q, by rw [hP', hD', hQ, mul_assoc]⟩

lemma poly_factor_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) (x₀ : ℂ) :
    ∃ Q : ℂ[X], P = (X - C x₀) ^ P.rootMultiplicity x₀ * Q ∧ Q.eval x₀ ≠ 0 := by
  set mP := P.rootMultiplicity x₀
  obtain ⟨Q, hQ⟩ := Polynomial.pow_rootMultiplicity_dvd P x₀
  refine ⟨Q, hQ, ?_⟩
  intro h0
  have hlin : X - C x₀ ∣ Q := Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨R, hR⟩ := hlin
  have hdvd : (X - C x₀) ^ (mP + 1) ∣ P := by
    refine ⟨R, ?_⟩
    conv_lhs => rw [hQ, hR]
    rw [pow_succ]; ring
  have hle : mP + 1 ≤ P.rootMultiplicity x₀ := (Polynomial.le_rootMultiplicity_iff hP).mpr hdvd
  omega

lemma rootMultiplicity_le_of_bounded_shift {D P : ℂ[X]} (hD : D ≠ 0) (hP : P ≠ 0) (x₀ : ℂ)
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖P.eval (x₀ + t) / D.eval (x₀ + t)‖ ≤ C) :
    D.rootMultiplicity x₀ ≤ P.rootMultiplicity x₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := hbdd
  set mP := P.rootMultiplicity x₀
  set mD := D.rootMultiplicity x₀
  obtain ⟨P1, hP1, hP1ne⟩ := poly_factor_rootMultiplicity P hP x₀
  obtain ⟨D1, hD1, hD1ne⟩ := poly_factor_rootMultiplicity D hD x₀
  let m := mD - mP
  have hm1 : 1 ≤ m := by omega
  have hD1_ne : ∀ᶠ t : ℂ in 𝓝 0, D1.eval (x₀ + t) ≠ 0 := by
    have hc : ContinuousAt (fun t : ℂ => D1.eval (x₀ + t)) 0 := by
      have : Continuous (fun t : ℂ => D1.eval (x₀ + t)) := D1.continuous.comp (continuous_const.add continuous_id)
      exact this.continuousAt
    exact hc.eventually_ne (by simpa using hD1ne)
  have hle_t : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖P1.eval (x₀ + t) / D1.eval (x₀ + t)‖ ≤ C * ‖t‖ ^ m := by
    filter_upwards [hC, nhdsWithin_le_nhds hD1_ne, self_mem_nhdsWithin] with t hCt hD1t ht0
    have hsplit : mD = mP + m := by omega
    have hPe : P.eval (x₀ + t) = t ^ mP * P1.eval (x₀ + t) := by
      conv_lhs => rw [hP1]
      simp [mP]
    have hDe : D.eval (x₀ + t) = t ^ mP * t ^ m * D1.eval (x₀ + t) := by
      conv_lhs => rw [hD1]
      change ((X - Polynomial.C x₀) ^ mD * D1).eval (x₀ + t) = _
      rw [hsplit, pow_add]; simp [mul_assoc]
    have htp : t ^ mP ≠ 0 := pow_ne_zero _ ht0
    have htm : t ^ m ≠ 0 := pow_ne_zero _ ht0
    have hdiv : P.eval (x₀ + t) / D.eval (x₀ + t) = (P1.eval (x₀ + t) / D1.eval (x₀ + t)) / t ^ m := by
      rw [hPe, hDe]; field_simp [htp, htm, hD1t]
    rw [hdiv, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr ht0) m)] at hCt
    exact hCt
  have ht1 : Tendsto (fun t : ℂ => ‖P1.eval (x₀ + t) / D1.eval (x₀ + t)‖) (𝓝[≠] 0)
      (𝓝 ‖P1.eval x₀ / D1.eval x₀‖) := by
    have hc1 : ContinuousAt (fun t : ℂ => P1.eval (x₀ + t)) 0 :=
      (P1.continuous.comp (continuous_const.add continuous_id)).continuousAt
    have hc2 : ContinuousAt (fun t : ℂ => D1.eval (x₀ + t)) 0 :=
      (D1.continuous.comp (continuous_const.add continuous_id)).continuousAt
    have hdivc : ContinuousAt (fun t : ℂ => ‖P1.eval (x₀ + t) / D1.eval (x₀ + t)‖) 0 :=
      (hc1.div hc2 (by simpa using hD1ne)).norm
    simpa using hdivc.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℂ => C * ‖t‖ ^ m) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
    have h1 : Tendsto (fun t : ℂ => ‖t‖ ^ m) (𝓝[≠] 0) (𝓝 0) := by
      simpa [h0] using (tendsto_norm_zero.pow m).mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul C
  have hle0 : ‖P1.eval x₀ / D1.eval x₀‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 ht2 hle_t
  have hpos : 0 < ‖P1.eval x₀ / D1.eval x₀‖ := norm_pos_iff.mpr (div_ne_zero hP1ne hD1ne)
  linarith

lemma rootMultiplicity_le_of_bounded_ramified {D P : ℂ[X]} (hD : D ≠ 0) (hP : P ≠ 0)
    {x₀ : ℂ} (hx₀ : x₀ ^ 5 = 1) {j : ℕ} (hj : j ≤ 4)
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
      ‖P.eval (x₀ * Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5))) /
        D.eval (x₀ * Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)))‖ * ‖t‖ ^ j ≤ C) :
    D.rootMultiplicity x₀ ≤ P.rootMultiplicity x₀ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := hbdd
  set mP := P.rootMultiplicity x₀
  set mD := D.rootMultiplicity x₀
  obtain ⟨P1, hP1, hP1ne⟩ := poly_factor_rootMultiplicity P hP x₀
  obtain ⟨D1, hD1, hD1ne⟩ := poly_factor_rootMultiplicity D hD x₀
  let m := mD - mP
  have hm1 : 1 ≤ m := by omega
  let x : ℂ → ℂ := fun t => x₀ * Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5))
  have hx_cont : ContinuousAt x 0 := by
    have hsp0 : (1 - (0 : ℂ) ^ 5) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
    have h1 : ContinuousAt (fun t : ℂ => 1 - t ^ 5) 0 := by fun_prop
    have hlog : ContinuousAt (fun t : ℂ => Complex.log (1 - t ^ 5)) 0 :=
      (Complex.hasDerivAt_log hsp0).continuousAt.comp (f := fun t : ℂ => 1 - t ^ 5) h1
    exact continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog))
  have hx0 : x 0 = x₀ := by simp [x]
  have hx_pow : ∀ᶠ t : ℂ in 𝓝 0, x t ^ 5 = 1 - t ^ 5 := by
    have hmem : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ), 1 - t ^ 5 ∈ Complex.slitPlane := by
      have hsp0 : (1 - (0 : ℂ) ^ 5) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
      exact ((continuous_const.sub (continuous_pow 5)).continuousAt).eventually
        (Complex.isOpen_slitPlane.mem_nhds hsp0)
    filter_upwards [hmem] with t ht
    dsimp [x]
    rw [mul_pow, hx₀, one_mul, ← Complex.exp_nat_mul]
    have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)) = Complex.log (1 - t ^ 5) := by
      push_cast; ring
    rw [h5, Complex.exp_log (Complex.slitPlane_ne_zero ht)]
  let S : ℂ → ℂ := fun t => x t ^ 4 + x t ^ 3 * x₀ + x t ^ 2 * x₀ ^ 2 + x t * x₀ ^ 3 + x₀ ^ 4
  have hS_cont : ContinuousAt S 0 := by fun_prop
  have hx₀_ne : x₀ ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hx₀; norm_num at hx₀
  have hS0 : S 0 ≠ 0 := by
    have : S 0 = 5 * x₀ ^ 4 := by dsimp [S]; rw [hx0]; ring
    rw [this]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hx₀_ne)
  have hS_ne : ∀ᶠ t : ℂ in 𝓝 0, S t ≠ 0 := hS_cont.eventually_ne hS0
  have hD1_ne : ∀ᶠ t : ℂ in 𝓝 0, D1.eval (x t) ≠ 0 :=
    (D1.continuous.continuousAt.comp hx_cont).eventually_ne (by simpa [hx0] using hD1ne)
  have hx_sub : ∀ᶠ t : ℂ in 𝓝 0, x t - x₀ = -(t ^ 5) / S t := by
    filter_upwards [hx_pow, hS_ne] with t hpow hSt
    rw [eq_div_iff hSt]
    have hfac : (x t - x₀) * S t = x t ^ 5 - x₀ ^ 5 := by dsimp [S]; ring
    rw [hfac, hpow, hx₀]; ring
  have hle_t : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      ‖P1.eval (x t) * S t ^ m / D1.eval (x t)‖ ≤ C * ‖t‖ ^ (5 * m - j) := by
    filter_upwards [hC, nhdsWithin_le_nhds hx_sub, nhdsWithin_le_nhds hS_ne,
      nhdsWithin_le_nhds hD1_ne, self_mem_nhdsWithin] with t hCt hsub hSt hD1t ht0
    have hsplit : mD = mP + m := by omega
    have hPe : P.eval (x t) = (x t - x₀) ^ mP * P1.eval (x t) := by
      conv_lhs => rw [hP1]
      simp [mP]
    have hDe : D.eval (x t) = (x t - x₀) ^ mP * (x t - x₀) ^ m * D1.eval (x t) := by
      conv_lhs => rw [hD1]
      change ((X - Polynomial.C x₀) ^ mD * D1).eval (x t) = _
      rw [hsplit, pow_add]; simp [mul_assoc]
    have hsub_ne : x t - x₀ ≠ 0 := by
      rw [hsub]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 5 ht0)) hSt
    have hdiv : P.eval (x t) / D.eval (x t) =
        (P1.eval (x t) * S t ^ m) / (D1.eval (x t) * (-(t ^ 5)) ^ m) := by
      have h1 : P.eval (x t) / D.eval (x t) = P1.eval (x t) / ((x t - x₀) ^ m * D1.eval (x t)) := by
        rw [hPe, hDe]
        have hxp := pow_ne_zero mP hsub_ne
        have hxm := pow_ne_zero m hsub_ne
        field_simp [hxp, hxm, hD1t]
      rw [h1, hsub, div_pow]
      have hSm := pow_ne_zero m hSt
      have ht5m := pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero 5 ht0))
      field_simp [hSm, ht5m, hD1t]
    have hnorm_t5m : ‖(-(t ^ 5)) ^ m‖ = ‖t‖ ^ (5 * m) := by
      rw [norm_pow, norm_neg, norm_pow, ← pow_mul]
    rw [hdiv, norm_div] at hCt
    have hden_norm : ‖D1.eval (x t) * (-(t ^ 5)) ^ m‖ = ‖D1.eval (x t)‖ * ‖t‖ ^ (5 * m) := by
      rw [norm_mul, hnorm_t5m]
    rw [hden_norm] at hCt
    have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hD1_pos : 0 < ‖D1.eval (x t)‖ := norm_pos_iff.mpr hD1t
    have hsplit_pow : ‖t‖ ^ (5 * m) = ‖t‖ ^ j * ‖t‖ ^ (5 * m - j) := by
      rw [← pow_add]; congr 1; omega
    have hmul_eq : ‖P1.eval (x t) * S t ^ m‖ / (‖D1.eval (x t)‖ * ‖t‖ ^ (5 * m)) * ‖t‖ ^ j =
        ‖P1.eval (x t) * S t ^ m / D1.eval (x t)‖ / ‖t‖ ^ (5 * m - j) := by
      rw [norm_div, hsplit_pow]
      have htj : ‖t‖ ^ j ≠ 0 := (pow_pos hnorm_pos j).ne'
      have htmj : ‖t‖ ^ (5 * m - j) ≠ 0 := (pow_pos hnorm_pos (5 * m - j)).ne'
      have hD1n : ‖D1.eval (x t)‖ ≠ 0 := hD1_pos.ne'
      field_simp [htj, htmj, hD1n]
    rw [hmul_eq, div_le_iff₀ (pow_pos hnorm_pos (5 * m - j))] at hCt
    exact hCt
  have ht1 : Tendsto (fun t : ℂ => ‖P1.eval (x t) * S t ^ m / D1.eval (x t)‖) (𝓝[≠] 0)
      (𝓝 ‖P1.eval x₀ * S 0 ^ m / D1.eval x₀‖) := by
    have hcP : ContinuousAt (fun t => P1.eval (x t)) 0 := P1.continuous.continuousAt.comp hx_cont
    have hcD : ContinuousAt (fun t => D1.eval (x t)) 0 := D1.continuous.continuousAt.comp hx_cont
    have hdivc : ContinuousAt (fun t => ‖P1.eval (x t) * S t ^ m / D1.eval (x t)‖) 0 :=
      ((hcP.mul (hS_cont.pow m)).div hcD (by simpa [hx0] using hD1ne)).norm
    simpa [hx0] using hdivc.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℂ => C * ‖t‖ ^ (5 * m - j)) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (5 * m - j) = 0 := zero_pow (by omega)
    have h1 : Tendsto (fun t : ℂ => ‖t‖ ^ (5 * m - j)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [h0] using (tendsto_norm_zero.pow (5 * m - j)).mono_left nhdsWithin_le_nhds
    simpa using h1.const_mul C
  have hle0 : ‖P1.eval x₀ * S 0 ^ m / D1.eval x₀‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 ht2 hle_t
  have hpos : 0 < ‖P1.eval x₀ * S 0 ^ m / D1.eval x₀‖ :=
    norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hP1ne (pow_ne_zero m hS0)) hD1ne)
  linarith

-- 4. Polynomial reversal and degree bound at infinity
noncomputable def revPoly (P : ℂ[X]) (N : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ (N - i)

lemma analyticAt_revPoly (P : ℂ[X]) (N : ℕ) : AnalyticAt ℂ (revPoly P N) 0 := by
  unfold revPoly
  refine analyticAt_finset_sum _ _ fun i _ => ?_
  exact analyticAt_const.mul (analyticAt_id.pow (N - i))

lemma revPoly_eq_mul_eval_inv (P : ℂ[X]) {N : ℕ} (hN : P.natDegree ≤ N) {t : ℂ} (ht : t ≠ 0) :
    revPoly P N t = t ^ N * P.eval (1 / t) := by
  dsimp [revPoly]
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ N := by
    have := Finset.mem_range.mp hi; omega
  have hpow : t ^ N * (1 / t) ^ i = t ^ (N - i) := by
    rw [one_div, inv_pow]
    have hsplit : t ^ N = t ^ (N - i) * t ^ i := by rw [← pow_add]; congr 1; omega
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero i ht), mul_one]
  calc P.coeff i * t ^ (N - i) = P.coeff i * (t ^ N * (1 / t) ^ i) := by rw [hpow]
    _ = t ^ N * (P.coeff i * (1 / t) ^ i) := by ring

lemma poly_deg_bound_of_inv_bound {P : ℂ[X]} {j : ℕ}
    (hbdd : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ ^ 2 * ‖P.eval (1 / t)‖ ≤ C * ‖t‖ ^ j) :
    (3 ≤ j → P = 0) ∧ (j ≤ 2 → P.natDegree ≤ 2 - j) := by
  obtain ⟨C, hC⟩ := hbdd
  have hkey : ∀ (hP : P ≠ 0), P.natDegree + j ≤ 2 := by
    intro hP
    by_contra hgt
    push Not at hgt
    let d := P.natDegree
    have hrev_cont : ContinuousAt (revPoly P d) 0 := (analyticAt_revPoly P d).continuousAt
    have hrev0 : revPoly P d 0 = P.leadingCoeff := by
      dsimp [revPoly]
      rw [Finset.sum_eq_single d]
      · simp [d]
      · intro i hi hid
        have hlt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [zero_pow (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    have hle_t : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖revPoly P d t‖ ≤ C * ‖t‖ ^ (d + j - 2) := by
      filter_upwards [hC, self_mem_nhdsWithin] with t hCt ht0
      rw [revPoly_eq_mul_eval_inv P le_rfl ht0, norm_mul, norm_pow]
      have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hmul : ‖t‖ ^ 2 * (‖t‖ ^ d * ‖P.eval (1 / t)‖) ≤ ‖t‖ ^ d * (C * ‖t‖ ^ j) := by
        have h1 := mul_le_mul_of_nonneg_left hCt (pow_nonneg htn.le d)
        linarith
      have hpow1 : ‖t‖ ^ d * (C * ‖t‖ ^ j) = ‖t‖ ^ 2 * (C * ‖t‖ ^ (d + j - 2)) := by
        have : ‖t‖ ^ d * ‖t‖ ^ j = ‖t‖ ^ 2 * ‖t‖ ^ (d + j - 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination C * this
      rw [hpow1] at hmul
      exact le_of_mul_le_mul_left hmul (pow_pos htn 2)
    have ht1 : Tendsto (fun t : ℂ => ‖revPoly P d t‖) (𝓝[≠] 0) (𝓝 ‖P.leadingCoeff‖) := by
      simpa [hrev0] using hrev_cont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t : ℂ => C * ‖t‖ ^ (d + j - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (d + j - 2) = 0 := zero_pow (by omega)
      have h1 : Tendsto (fun t : ℂ => ‖t‖ ^ (d + j - 2)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [h0] using (tendsto_norm_zero.pow (d + j - 2)).mono_left nhdsWithin_le_nhds
      simpa using h1.const_mul C
    have hle0 : ‖P.leadingCoeff‖ ≤ 0 := le_of_tendsto_of_tendsto ht1 ht2 hle_t
    have hpos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
    linarith
  constructor
  · intro hj3; by_contra hP; have := hkey hP; omega
  · intro hj2
    by_cases hP : P = 0
    · rw [hP]; simp
    · have := hkey hP; omega

lemma poly_eventually_ne_zero_shift (P : ℂ[X]) (hP : P ≠ 0) (x₀ : ℂ) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, P.eval (x₀ + t) ≠ 0 := by
  let bad : Finset ℂ := (P.roots.toFinset.image (fun r => r - x₀)).erase 0
  by_cases hne : bad.Nonempty
  · let ρ : ℝ := bad.inf' hne (fun w => ‖w‖)
    have hρ : 0 < ρ := (Finset.lt_inf'_iff _).mpr fun w hw =>
      norm_pos_iff.mpr (Finset.ne_of_mem_erase hw)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin] with t ht ht0
    intro h0
    have hmem : x₀ + t ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0)
    have htbad : t ∈ bad := Finset.mem_erase.mpr ⟨ht0, Finset.mem_image.mpr ⟨x₀ + t, hmem, by ring⟩⟩
    have hle : ρ ≤ ‖t‖ := Finset.inf'_le (fun w => ‖w‖) htbad
    rw [Metric.mem_ball, dist_zero_right] at ht
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards [self_mem_nhdsWithin] with t ht0 h0
    have hmem : x₀ + t ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0)
    have htbad : t ∈ bad := Finset.mem_erase.mpr ⟨ht0, Finset.mem_image.mpr ⟨x₀ + t, hmem, by ring⟩⟩
    rw [hne] at htbad; exact absurd htbad (Finset.notMem_empty _)

lemma poly_eventually_ne_zero_inv (P : ℂ[X]) (hP : P ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, P.eval (1 / t) ≠ 0 := by
  by_cases hne : P.roots.toFinset.Nonempty
  · let R : ℝ := P.roots.toFinset.sup' hne (fun r => ‖r‖) + 1
    have hRpos : 0 < R := by
      have ⟨r, hr⟩ := hne
      have : 0 ≤ P.roots.toFinset.sup' hne (fun r => ‖r‖) :=
        le_trans (norm_nonneg r) (Finset.le_sup' (f := fun r => ‖r‖) hr)
      dsimp [R]; linarith
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (div_pos one_pos hRpos)), self_mem_nhdsWithin] with t ht ht0
    intro h0
    have hmem : 1 / t ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0)
    have hle : ‖1 / t‖ ≤ P.roots.toFinset.sup' hne (fun r => ‖r‖) :=
      Finset.le_sup' (f := fun r => ‖r‖) hmem
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hinv_gt : R < ‖1 / t‖ := by
      rw [norm_div, norm_one, lt_div_iff₀ hnorm_pos]
      have h1 := (lt_div_iff₀ hRpos).mp ht
      linarith
    dsimp [R] at hinv_gt
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards [self_mem_nhdsWithin] with t _ h0
    have hmem : 1 / t ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0)
    rw [hne] at hmem; exact absurd hmem (Finset.notMem_empty _)

-- 5. Main theorem of Module 2: Holomorphic regularity of f = F / DF on F_5
theorem regular_holomorphic_form {A B : ℂ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (aNum bNum F aDeriv : Fin 5 → ℂ[X]) (Da Db DF : ℂ[X])
    (hDa_ne : Da ≠ 0) (hDb_ne : Db ≠ 0) (hDF_ne : DF ≠ 0)
    (hF_ne : ∃ j : Fin 5, F j ≠ 0)
    (hcurveC : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 → Db.eval x ≠ 0 →
      (eval5 bNum x y / Db.eval x) ^ 2 =
        (eval5 aNum x y / Da.eval x) ^ 3 + A * (eval5 aNum x y / Da.eval x) + B)
    (hb_ne : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → DF.eval x ≠ 0 → Db.eval x ≠ 0 →
      eval5 bNum x y / Db.eval x ≠ 0)
    (hF_eq : ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → Da.eval x ≠ 0 → Db.eval x ≠ 0 → DF.eval x ≠ 0 →
      eval5 F x y / DF.eval x =
        (eval5 aDeriv x y / (Da.eval x) ^ 2) / (2 * (eval5 bNum x y / Db.eval x)))
    (hdft : ∀ (p : Fin 5 → ℂ[X]) (x y : ℂ) (m : Fin 5),
      (∑ k : Fin 5, zeta5 ^ (5 * m.1 - k.1 * m.1) * eval5 p x (zeta5 ^ k.1 * y)) =
        5 * (p m).eval x * y ^ m.1)
    (hderivC : ∀ {x y : ℂ → ℂ} {x' y' t : ℂ},
      HasDerivAt x x' t → HasDerivAt y y' t →
      x t ^ 5 + y t ^ 5 = 1 → y t ^ 4 * y' = -x t ^ 4 * x' →
      Da.eval (x t) ≠ 0 → y t ≠ 0 →
      HasDerivAt (fun s => eval5 aNum (x s) (y s) / Da.eval (x s))
        ((eval5 aDeriv (x t) (y t) / (Da.eval (x t)) ^ 2) * (x' / y t ^ 4)) t) :
    ∃ c : Fin 6 → ℂ, (∃ m : Fin 6, c m ≠ 0) ∧
      ∀ x y : ℂ, x ^ 5 + y ^ 5 = 1 → DF.eval x ≠ 0 →
        eval5 F x y / DF.eval x =
          c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) + c 5 * y ^ 2 := by
  -- Helper: analyticity of eval5 p (x t) (y t)
  have hanal_eval5 : ∀ (p : Fin 5 → ℂ[X]) {x y : ℂ → ℂ},
      AnalyticAt ℂ x 0 → AnalyticAt ℂ y 0 → AnalyticAt ℂ (fun t => eval5 p (x t) (y t)) 0 := by
    intro p x y hx hy
    unfold eval5
    refine analyticAt_finset_sum _ _ fun j _ => ?_
    have hp : AnalyticAt ℂ (fun t => (p j).eval (x t)) 0 :=
      (poly_analyticAt (p j) (x 0)).comp hx
    exact hp.mul (hy.pow j.1)
  -- Helper: not eventually zero on 𝓝 0 from eventually nonzero on 𝓝[≠] 0
  have hnot_ev0 : ∀ {g : ℂ → ℂ}, (∀ᶠ t : ℂ in 𝓝[≠] 0, g t ≠ 0) → ¬ ∀ᶠ t : ℂ in 𝓝 0, g t = 0 := by
    intro g hne h0
    have hboth : ∀ᶠ t : ℂ in 𝓝[≠] 0, False := by
      filter_upwards [hne, nhdsWithin_le_nhds h0] with t h1 h2
      exact h1 h2
    have hmem : {t : ℂ | False} ∈ 𝓝[≠] (0 : ℂ) := hboth
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨ε, hεpos, hε⟩ := hmem
    have hpt : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε ∩ ({0}ᶜ : Set ℂ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by linarith))
    exact hε hpt
  -- Step 1: DF ∣ F j for all j : Fin 5 (via Charts A and B)
  have hdvd_all : ∀ j : Fin 5, DF ∣ F j := by
    intro j
    by_cases hFj0 : F j = 0
    · rw [hFj0]; exact dvd_zero DF
    apply poly_dvd_of_rootMultiplicity_le hDF_ne
    intro x₀
    by_cases hx₀5 : x₀ ^ 5 = 1
    · -- Chart B: x₀^5 = 1, x(t) = x₀ * exp(1/5 * log(1 - t^5)), y(t) = t
      let x : ℂ → ℂ := fun t => x₀ * Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5))
      have hx₀_ne : x₀ ≠ 0 := by intro h; rw [h, zero_pow (by decide)] at hx₀5; norm_num at hx₀5
      have hsp0 : (1 - (0 : ℂ) ^ 5) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
      have hx_anal : AnalyticAt ℂ x 0 := by
        have h1 : AnalyticAt ℂ (fun t : ℂ => 1 - t ^ 5) 0 := analyticAt_const.sub (analyticAt_id.pow 5)
        have hlog : AnalyticAt ℂ (fun t : ℂ => Complex.log (1 - t ^ 5)) 0 :=
          AnalyticAt.comp (g := Complex.log) (f := fun t : ℂ => 1 - t ^ 5) (analyticAt_clog hsp0) h1
        exact analyticAt_const.mul ((Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul hlog))
      have hsp_ev : ∀ᶠ t : ℂ in 𝓝 0, 1 - t ^ 5 ∈ Complex.slitPlane :=
        ((continuous_const.sub (continuous_pow 5)).continuousAt).eventually
          (Complex.isOpen_slitPlane.mem_nhds hsp0)
      have hx_pow : ∀ᶠ t : ℂ in 𝓝 0, x t ^ 5 + t ^ 5 = 1 := by
        filter_upwards [hsp_ev] with t ht
        dsimp [x]
        rw [mul_pow, hx₀5, one_mul, ← Complex.exp_nat_mul]
        have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)) = Complex.log (1 - t ^ 5) := by
          push_cast; ring
        rw [h5, Complex.exp_log (Complex.slitPlane_ne_zero ht)]; ring
      have hx_deriv : ∀ᶠ t : ℂ in 𝓝 0,
          HasDerivAt x (-(t ^ 4) * (x t / (1 - t ^ 5))) t := by
        filter_upwards [hsp_ev] with t ht
        have h1 : HasDerivAt (fun s : ℂ => 1 - s ^ 5) (-(5 * t ^ 4)) t := by
          simpa using (hasDerivAt_pow 5 t).const_sub 1
        have hlog : HasDerivAt (fun s : ℂ => Complex.log (1 - s ^ 5)) ((-(5 * t ^ 4)) / (1 - t ^ 5)) t :=
          h1.clog ht
        have hexp := ((hlog.const_mul (1 / 5 : ℂ)).cexp).const_mul x₀
        have hval : x₀ * (Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)) *
            ((1 / 5 : ℂ) * (-(5 * t ^ 4) / (1 - t ^ 5)))) = -(t ^ 4) * (x t / (1 - t ^ 5)) := by
          dsimp [x]; ring
        rwa [hval] at hexp
      have hx_ne_x₀ : ∀ᶠ t : ℂ in 𝓝[≠] 0, x t ≠ x₀ := by
        filter_upwards [nhdsWithin_le_nhds hx_pow, self_mem_nhdsWithin] with t hpow ht0 hEq
        rw [hEq, hx₀5] at hpow
        exact pow_ne_zero 5 ht0 (by linear_combination hpow)
      have hpoly_ev : ∀ P : ℂ[X], P ≠ 0 → ∀ᶠ t : ℂ in 𝓝[≠] 0, P.eval (x t) ≠ 0 := by
        intro P hP
        have hsh := poly_eventually_ne_zero_shift P hP x₀
        have hlim : Tendsto (fun t : ℂ => x t - x₀) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have hsub : ContinuousAt (fun t : ℂ => x t - x₀) 0 := hx_anal.continuousAt.sub continuousAt_const
            have h0 : x 0 - x₀ = 0 := by simp [x]
            simpa [h0] using hsub.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [hx_ne_x₀] with t ht; exact sub_ne_zero.mpr ht
        filter_upwards [hlim.eventually hsh] with t ht
        simpa using ht
      have hDa_ev := hpoly_ev Da hDa_ne
      have hDb_ev := hpoly_ev Db hDb_ne
      have hDF_ev := hpoly_ev DF hDF_ne
      -- Apply meromorphic_elliptic_diff_bounded to (x t, t)
      have hf_bdd : ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖eval5 F (x t) t / DF.eval (x t)‖ ≤ C := by
        let p := fun t => eval5 aNum (x t) t
        let q := fun t => Da.eval (x t)
        let r := fun t => eval5 bNum (x t) t
        let s := fun t => Db.eval (x t)
        have hp : AnalyticAt ℂ p 0 := hanal_eval5 aNum hx_anal analyticAt_id
        have hq : AnalyticAt ℂ q 0 := (poly_analyticAt Da (x 0)).comp hx_anal
        have hr : AnalyticAt ℂ r 0 := hanal_eval5 bNum hx_anal analyticAt_id
        have hs : AnalyticAt ℂ s 0 := (poly_analyticAt Db (x 0)).comp hx_anal
        have hr_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, r t ≠ 0 := by
          filter_upwards [nhdsWithin_le_nhds hx_pow, hDF_ev, hDb_ev] with t hpow hDFt hDbt
          have h := hb_ne (x t) t hpow hDFt hDbt
          intro h0; apply h; dsimp [r] at h0; rw [h0, zero_div]
        have hcur_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, (r t / s t) ^ 2 = (p t / q t) ^ 3 + A * (p t / q t) + B := by
          filter_upwards [nhdsWithin_le_nhds hx_pow, hDa_ev, hDb_ev] with t hpow hDat hDbt
          exact hcurveC (x t) t hpow hDat hDbt
        obtain ⟨C0, hC0⟩ := meromorphic_elliptic_diff_bounded hΔ hp hq hr hs
          (hnot_ev0 hDa_ev) (hnot_ev0 hr_ev) (hnot_ev0 hDb_ev) hcur_ev
        -- On 𝓝[≠] 0, deriv (p/q) t / (2 * (r t / s t)) = (eval5 F (x t) t / DF.eval (x t)) * (-x t / (1 - t^5))
        have hfac_cont : ContinuousAt (fun t : ℂ => -(x t / (1 - t ^ 5))) 0 := by
          have h1 : ContinuousAt (fun t : ℂ => 1 - t ^ 5) 0 := by fun_prop
          exact (hx_anal.continuousAt.div h1 (by simp)).neg
        have hfac0 : ‖-(x 0 / (1 - (0 : ℂ) ^ 5))‖ = 1 := by
          have : x 0 = x₀ := by simp [x]
          rw [this]; simp
          have h5 : ‖x₀‖ ^ 5 = 1 := by rw [← norm_pow, hx₀5, norm_one]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (pow_lt_one₀ (norm_nonneg x₀) hlt (by decide)) h5
          · exact ne_of_gt (one_lt_pow₀ hgt (by decide)) h5
        have hfac_ge : ∀ᶠ t : ℂ in 𝓝 0, (1 / 2 : ℝ) ≤ ‖-(x t / (1 - t ^ 5))‖ := by
          have := hfac_cont.norm.tendsto.eventually (lt_mem_nhds (by linarith : (1 / 2 : ℝ) < ‖-(x 0 / (1 - (0 : ℂ) ^ 5))‖))
          filter_upwards [this] with t ht; exact ht.le
        refine ⟨2 * max C0 0, ?_⟩
        filter_upwards [hC0, nhdsWithin_le_nhds hx_pow, nhdsWithin_le_nhds hx_deriv,
          nhdsWithin_le_nhds hsp_ev, nhdsWithin_le_nhds hfac_ge, hDa_ev, hDb_ev, hDF_ev,
          self_mem_nhdsWithin] with t hCt hpow hxd hsp hfg hDat hDbt hDFt ht0
        have h1t5 : 1 - t ^ 5 ≠ 0 := Complex.slitPlane_ne_zero hsp
        have hrel : t ^ 4 * (1 : ℂ) = -(x t ^ 4) * (-(t ^ 4) * (x t / (1 - t ^ 5))) := by
          have hx5 : x t ^ 5 = 1 - t ^ 5 := by linear_combination hpow
          have : -(x t ^ 4) * (-(t ^ 4) * (x t / (1 - t ^ 5))) = t ^ 4 * (x t ^ 5 / (1 - t ^ 5)) := by ring
          rw [this, hx5, div_self h1t5, mul_one]
        have hd := hderivC hxd (hasDerivAt_id' t) hpow hrel hDat ht0
        have hfeq := hF_eq (x t) t hpow hDat hDbt hDFt
        have hquot : deriv (fun z => p z / q z) t / (2 * (r t / s t)) =
            (eval5 F (x t) t / DF.eval (x t)) * (-(x t / (1 - t ^ 5))) := by
          rw [hd.deriv, mul_div_right_comm, ← hfeq]
          congr 1
          have ht0' : t ≠ 0 := ht0
          have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0'
          field_simp [ht0', ht4, h1t5]
        rw [hquot, norm_mul] at hCt
        have hmax : C0 ≤ max C0 0 := le_max_left _ _
        nlinarith [norm_nonneg (eval5 F (x t) t / DF.eval (x t))]
      obtain ⟨Cf, hCf⟩ := hf_bdd
      have hCf_pos : 0 ≤ max Cf 0 := le_max_right _ _
      -- Apply 5-point DFT bound using invariance of x under t ↦ zeta5^k * t
      apply rootMultiplicity_le_of_bounded_ramified hDF_ne hFj0 hx₀5 (by omega : j.1 ≤ 4)
      refine ⟨max Cf 0, ?_⟩
      have hCf_all : ∀ k : Fin 5, ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t)‖ ≤ max Cf 0 := by
        intro k
        have hzk_ne : zeta5 ^ k.1 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
        have hlim : Tendsto (fun t : ℂ => zeta5 ^ k.1 * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have hmul : ContinuousAt (fun t : ℂ => zeta5 ^ k.1 * t) 0 := continuousAt_const.mul continuousAt_id
            simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht0; exact mul_ne_zero hzk_ne ht0
        filter_upwards [hlim.eventually hCf] with t ht
        have hx_inv : x (zeta5 ^ k.1 * t) = x t := by
          dsimp [x]
          rw [mul_pow, ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, one_mul]
        rw [hx_inv] at ht
        exact ht.trans (le_max_left _ _)
      have hall_k : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k : Fin 5,
          ‖eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t)‖ ≤ max Cf 0 :=
        Filter.eventually_all.mpr hCf_all
      filter_upwards [hall_k, hDF_ev] with t htk hDFt
      have hdft_t := hdft F (x t) t j
      have hsum_eq : 5 * ((F j).eval (x t) / DF.eval (x t)) * t ^ j.1 =
          ∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * (eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t)) := by
        have h1 : (∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * (eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t))) =
            (∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * eval5 F (x t) (zeta5 ^ k.1 * t)) / DF.eval (x t) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hdft_t]; ring
      have hnorm_sum : ‖5 * ((F j).eval (x t) / DF.eval (x t)) * t ^ j.1‖ ≤ 5 * max Cf 0 := by
        rw [hsum_eq]
        calc ‖∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * (eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t))‖
            ≤ ∑ k : Fin 5, ‖zeta5 ^ (5 * j.1 - k.1 * j.1) * (eval5 F (x t) (zeta5 ^ k.1 * t) / DF.eval (x t))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin 5, max Cf 0 := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul, norm_pow, norm_zeta5, one_pow, one_mul]
              exact htk k
          _ = 5 * max Cf 0 := by simp
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow] at hnorm_sum
      linarith
    · -- Chart A: x₀^5 ≠ 1, pick y₀ with y₀^5 = 1 - x₀^5
      have h1x₀ : 1 - x₀ ^ 5 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx₀5)
      let y₀ : ℂ := Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - x₀ ^ 5))
      have hy₀5 : y₀ ^ 5 = 1 - x₀ ^ 5 := by
        dsimp [y₀]; rw [← Complex.exp_nat_mul]
        have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - x₀ ^ 5)) = Complex.log (1 - x₀ ^ 5) := by
          push_cast; ring
        rw [h5, Complex.exp_log h1x₀]
      have hy₀_ne : y₀ ≠ 0 := Complex.exp_ne_zero _
      let y : ℂ → ℂ := fun t => y₀ * Complex.exp ((1 / 5 : ℂ) * Complex.log ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5)))
      have hsp0 : ((1 - (x₀ + 0) ^ 5) / (1 - x₀ ^ 5)) ∈ Complex.slitPlane := by
        rw [add_zero, div_self h1x₀]; simp [Complex.mem_slitPlane_iff]
      have hy_anal : AnalyticAt ℂ y 0 := by
        have h1 : AnalyticAt ℂ (fun t : ℂ => (1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5)) 0 :=
          (analyticAt_const.sub ((analyticAt_const.add analyticAt_id).pow 5)).div analyticAt_const h1x₀
        have hlog : AnalyticAt ℂ (fun t : ℂ => Complex.log ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5))) 0 :=
          AnalyticAt.comp (g := Complex.log) (f := fun t : ℂ => (1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5))
            (analyticAt_clog hsp0) h1
        exact analyticAt_const.mul ((Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul hlog))
      have hy0 : y 0 = y₀ := by simp [y, div_self h1x₀]
      have hsp_ev : ∀ᶠ t : ℂ in 𝓝 0, (1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5) ∈ Complex.slitPlane := by
        have hc : ContinuousAt (fun t : ℂ => (1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5)) 0 := by fun_prop
        exact hc.eventually (Complex.isOpen_slitPlane.mem_nhds hsp0)
      have hy_pow : ∀ᶠ t : ℂ in 𝓝 0, (x₀ + t) ^ 5 + y t ^ 5 = 1 := by
        filter_upwards [hsp_ev] with t ht
        dsimp [y]
        rw [mul_pow, hy₀5, ← Complex.exp_nat_mul]
        have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5))) =
            Complex.log ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5)) := by push_cast; ring
        rw [h5, Complex.exp_log (Complex.slitPlane_ne_zero ht), mul_div_cancel₀ _ h1x₀]; ring
      have hy_deriv : ∀ᶠ t : ℂ in 𝓝 0,
          HasDerivAt y (-(x₀ + t) ^ 4 / y t ^ 4) t := by
        filter_upwards [hsp_ev, hy_pow] with t ht hpow
        have h1 : HasDerivAt (fun s : ℂ => (1 - (x₀ + s) ^ 5) / (1 - x₀ ^ 5))
            ((-(5 * (x₀ + t) ^ 4)) / (1 - x₀ ^ 5)) t := by
          have ha : HasDerivAt (fun s : ℂ => x₀ + s) 1 t := (hasDerivAt_id t).const_add x₀
          have hp0 := ha.pow 5
          have hv : ((5 : ℕ) : ℂ) * (x₀ + t) ^ 4 * 1 = 5 * (x₀ + t) ^ 4 := by push_cast; ring
          rw [hv] at hp0
          exact (hp0.const_sub 1).div_const (1 - x₀ ^ 5)
        have hlog := h1.clog ht
        have hexp := ((hlog.const_mul (1 / 5 : ℂ)).cexp).const_mul y₀
        have hyne : y t ≠ 0 := mul_ne_zero hy₀_ne (Complex.exp_ne_zero _)
        have hyt5 : y t ^ 5 = 1 - (x₀ + t) ^ 5 := by linear_combination hpow
        have hval : y₀ * (Complex.exp ((1 / 5 : ℂ) * Complex.log ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5))) *
            ((1 / 5 : ℂ) * (-(5 * (x₀ + t) ^ 4) / (1 - x₀ ^ 5) / ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5))))) =
            -(x₀ + t) ^ 4 / y t ^ 4 := by
          rw [← mul_assoc]
          change y t * ((1 / 5 : ℂ) * (-(5 * (x₀ + t) ^ 4) / (1 - x₀ ^ 5) / ((1 - (x₀ + t) ^ 5) / (1 - x₀ ^ 5)))) = _
          rw [← hyt5]
          field_simp [hyne, h1x₀]
        rwa [hval] at hexp
      have hDa_ev := poly_eventually_ne_zero_shift Da hDa_ne x₀
      have hDb_ev := poly_eventually_ne_zero_shift Db hDb_ne x₀
      have hDF_ev := poly_eventually_ne_zero_shift DF hDF_ne x₀
      -- For each k : Fin 5, apply meromorphic_elliptic_diff_bounded to (x₀ + t, zeta5^k * y t)
      have hfk_bdd : ∀ k : Fin 5, ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
          ‖eval5 F (x₀ + t) (zeta5 ^ k.1 * y t) / DF.eval (x₀ + t)‖ ≤ C := by
        intro k
        let yk : ℂ → ℂ := fun t => zeta5 ^ k.1 * y t
        have hyk_anal : AnalyticAt ℂ yk 0 := analyticAt_const.mul hy_anal
        have hx_anal : AnalyticAt ℂ (fun t : ℂ => x₀ + t) 0 := analyticAt_const.add analyticAt_id
        let p := fun t => eval5 aNum (x₀ + t) (yk t)
        let q := fun t => Da.eval (x₀ + t)
        let r := fun t => eval5 bNum (x₀ + t) (yk t)
        let s := fun t => Db.eval (x₀ + t)
        have hp : AnalyticAt ℂ p 0 := hanal_eval5 aNum hx_anal hyk_anal
        have hq : AnalyticAt ℂ q 0 := (poly_analyticAt Da (x₀ + 0)).comp hx_anal
        have hr : AnalyticAt ℂ r 0 := hanal_eval5 bNum hx_anal hyk_anal
        have hs : AnalyticAt ℂ s 0 := (poly_analyticAt Db (x₀ + 0)).comp hx_anal
        have hyk_pow : ∀ᶠ t : ℂ in 𝓝 0, (x₀ + t) ^ 5 + yk t ^ 5 = 1 := by
          filter_upwards [hy_pow] with t hpow
          dsimp [yk]
          rw [mul_pow, ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, one_mul]
          exact hpow
        have hr_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, r t ≠ 0 := by
          filter_upwards [nhdsWithin_le_nhds hyk_pow, hDF_ev, hDb_ev] with t hpow hDFt hDbt
          have h := hb_ne (x₀ + t) (yk t) hpow hDFt hDbt
          intro h0; apply h; dsimp [r] at h0; rw [h0, zero_div]
        have hcur_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, (r t / s t) ^ 2 = (p t / q t) ^ 3 + A * (p t / q t) + B := by
          filter_upwards [nhdsWithin_le_nhds hyk_pow, hDa_ev, hDb_ev] with t hpow hDat hDbt
          exact hcurveC (x₀ + t) (yk t) hpow hDat hDbt
        obtain ⟨C0, hC0⟩ := meromorphic_elliptic_diff_bounded hΔ hp hq hr hs
          (hnot_ev0 hDa_ev) (hnot_ev0 hr_ev) (hnot_ev0 hDb_ev) hcur_ev
        -- yk(t)^4 is bounded near 0
        have hyk4_bdd : ∀ᶠ t : ℂ in 𝓝 0, ‖yk t ^ 4‖ ≤ ‖y₀ ^ 4‖ + 1 := by
          have hc : ContinuousAt (fun t => ‖yk t ^ 4‖) 0 := (hyk_anal.continuousAt.pow 4).norm
          have h0 : ‖yk 0 ^ 4‖ = ‖y₀ ^ 4‖ := by
            dsimp [yk]; rw [hy0, mul_pow, norm_mul, norm_pow, norm_pow, norm_zeta5, one_pow, one_pow, one_mul]
          have hlt := hc.tendsto.eventually (gt_mem_nhds (by rw [h0]; linarith : ‖yk 0 ^ 4‖ < ‖y₀ ^ 4‖ + 1))
          filter_upwards [hlt] with t ht; exact ht.le
        refine ⟨max C0 0 * (‖y₀ ^ 4‖ + 1), ?_⟩
        filter_upwards [hC0, nhdsWithin_le_nhds hyk_pow, nhdsWithin_le_nhds hy_deriv,
          nhdsWithin_le_nhds hyk4_bdd, hDa_ev, hDb_ev, hDF_ev] with t hCt hpow hyd hyk4 hDat hDbt hDFt
        have hyne : y t ≠ 0 := mul_ne_zero hy₀_ne (Complex.exp_ne_zero _)
        have hykne : yk t ≠ 0 := mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) hyne
        have hykd : HasDerivAt yk (zeta5 ^ k.1 * (-(x₀ + t) ^ 4 / y t ^ 4)) t := hyd.const_mul _
        have hrel : yk t ^ 4 * (zeta5 ^ k.1 * (-(x₀ + t) ^ 4 / y t ^ 4)) = -(x₀ + t) ^ 4 * 1 := by
          dsimp [yk]
          have hz5 : (zeta5 ^ k.1) ^ 5 = 1 := by
            rw [← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow]
          have hy4 : y t ^ 4 ≠ 0 := pow_ne_zero 4 hyne
          rw [mul_pow]
          field_simp [hy4]
          rw [hz5, one_mul]
        have hxd : HasDerivAt (fun s : ℂ => x₀ + s) 1 t := (hasDerivAt_id t).const_add x₀
        have hd := hderivC hxd hykd hpow hrel hDat hykne
        have hfeq := hF_eq (x₀ + t) (yk t) hpow hDat hDbt hDFt
        have hquot : deriv (fun z => p z / q z) t / (2 * (r t / s t)) =
            (eval5 F (x₀ + t) (yk t) / DF.eval (x₀ + t)) / yk t ^ 4 := by
          rw [hd.deriv, mul_div_right_comm, ← hfeq]; ring
        rw [hquot, norm_div] at hCt
        have hle1 : ‖eval5 F (x₀ + t) (yk t) / DF.eval (x₀ + t)‖ ≤ C0 * ‖yk t ^ 4‖ :=
          (div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero 4 hykne))).mp hCt
        have hmax : C0 ≤ max C0 0 := le_max_left _ _
        have hmax0 : 0 ≤ max C0 0 := le_max_right _ _
        nlinarith [norm_nonneg (yk t ^ 4)]
      choose Cs hCs using hfk_bdd
      let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 5 => max (Cs k) 0)
      have hCmax0 : 0 ≤ Cmax := le_trans (le_max_right (Cs 0) 0)
        (Finset.le_sup' (f := fun k : Fin 5 => max (Cs k) 0) (Finset.mem_univ 0))
      have hall_k : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k : Fin 5,
          ‖eval5 F (x₀ + t) (zeta5 ^ k.1 * y t) / DF.eval (x₀ + t)‖ ≤ Cmax := by
        rw [Filter.eventually_all]
        intro k
        filter_upwards [hCs k] with t ht
        exact (ht.trans (le_max_left _ _)).trans
          (Finset.le_sup' (f := fun k : Fin 5 => max (Cs k) 0) (Finset.mem_univ k))
      have hy_ge : ∀ᶠ t : ℂ in 𝓝 0, (‖y₀‖ / 2) ^ j.1 ≤ ‖y t ^ j.1‖ := by
        have hc : ContinuousAt (fun t => ‖y t ^ j.1‖) 0 := (hy_anal.continuousAt.pow j.1).norm
        have h0 : ‖y 0 ^ j.1‖ = ‖y₀‖ ^ j.1 := by rw [hy0, norm_pow]
        have hlt : (‖y₀‖ / 2) ^ j.1 ≤ ‖y₀‖ ^ j.1 :=
          pow_le_pow_left₀ (by positivity) (by linarith [norm_pos_iff.mpr hy₀_ne]) j.1
        by_cases hj0 : j.1 = 0
        · filter_upwards with t; simp [hj0]
        · have hstrict : (‖y₀‖ / 2) ^ j.1 < ‖y 0 ^ j.1‖ := by
            rw [h0]
            exact pow_lt_pow_left₀ (by linarith [norm_pos_iff.mpr hy₀_ne]) (by positivity) hj0
          filter_upwards [hc.tendsto.eventually (lt_mem_nhds hstrict)] with t ht; exact ht.le
      apply rootMultiplicity_le_of_bounded_shift hDF_ne hFj0 x₀
      refine ⟨Cmax / (‖y₀‖ / 2) ^ j.1, ?_⟩
      filter_upwards [hall_k, nhdsWithin_le_nhds hy_ge, hDF_ev] with t htk hyj hDFt
      have hdft_t := hdft F (x₀ + t) (y t) j
      have hsum_eq : 5 * ((F j).eval (x₀ + t) / DF.eval (x₀ + t)) * y t ^ j.1 =
          ∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * (eval5 F (x₀ + t) (zeta5 ^ k.1 * y t) / DF.eval (x₀ + t)) := by
        have h1 : (∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) *
              (eval5 F (x₀ + t) (zeta5 ^ k.1 * y t) / DF.eval (x₀ + t))) =
            (∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * eval5 F (x₀ + t) (zeta5 ^ k.1 * y t)) / DF.eval (x₀ + t) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hdft_t]; ring
      have hnorm_sum : ‖5 * ((F j).eval (x₀ + t) / DF.eval (x₀ + t)) * y t ^ j.1‖ ≤ 5 * Cmax := by
        rw [hsum_eq]
        calc _ ≤ ∑ k : Fin 5, ‖zeta5 ^ (5 * j.1 - k.1 * j.1) *
              (eval5 F (x₀ + t) (zeta5 ^ k.1 * y t) / DF.eval (x₀ + t))‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin 5, Cmax := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_mul, norm_pow, norm_zeta5, one_pow, one_mul]; exact htk k
          _ = 5 * Cmax := by simp
      rw [norm_mul, norm_mul, Complex.norm_ofNat] at hnorm_sum
      have hpos : 0 < (‖y₀‖ / 2) ^ j.1 := pow_pos (half_pos (norm_pos_iff.mpr hy₀_ne)) j.1
      rw [le_div_iff₀ hpos]
      nlinarith [norm_nonneg ((F j).eval (x₀ + t) / DF.eval (x₀ + t))]
  -- Step 2: Factor F j = DF * G j for polynomials G : Fin 5 → ℂ[X]
  choose G hG using hdvd_all
  have hG_eval : ∀ x y : ℂ, DF.eval x ≠ 0 → eval5 F x y / DF.eval x = eval5 G x y := by
    intro x y hDFx
    dsimp [eval5]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG j, Polynomial.eval_mul, mul_assoc, mul_div_cancel_left₀ _ hDFx]
  -- Step 3: Chart C at infinity to bound natDegree (G j)
  let w : ℂ → ℂ := fun t => Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5))
  have hsp0 : (1 - (0 : ℂ) ^ 5) ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hw_anal : AnalyticAt ℂ w 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => 1 - t ^ 5) 0 := analyticAt_const.sub (analyticAt_id.pow 5)
    have hlog : AnalyticAt ℂ (fun t : ℂ => Complex.log (1 - t ^ 5)) 0 :=
      AnalyticAt.comp (g := Complex.log) (f := fun t : ℂ => 1 - t ^ 5) (analyticAt_clog hsp0) h1
    exact (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul hlog)
  have hw0 : w 0 = 1 := by simp [w]
  have hsp_ev : ∀ᶠ t : ℂ in 𝓝 0, 1 - t ^ 5 ∈ Complex.slitPlane :=
    ((continuous_const.sub (continuous_pow 5)).continuousAt).eventually
      (Complex.isOpen_slitPlane.mem_nhds hsp0)
  have hw_pow : ∀ᶠ t : ℂ in 𝓝 0, w t ^ 5 = 1 - t ^ 5 := by
    filter_upwards [hsp_ev] with t ht
    dsimp [w]; rw [← Complex.exp_nat_mul]
    have h5 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)) = Complex.log (1 - t ^ 5) := by
      push_cast; ring
    rw [h5, Complex.exp_log (Complex.slitPlane_ne_zero ht)]
  have hw_deriv : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt w (-(t ^ 4) * (w t / (1 - t ^ 5))) t := by
    filter_upwards [hsp_ev] with t ht
    have h1 : HasDerivAt (fun s : ℂ => 1 - s ^ 5) (-(5 * t ^ 4)) t := by
      simpa using (hasDerivAt_pow 5 t).const_sub 1
    have hlog := h1.clog ht
    have hexp := (hlog.const_mul (1 / 5 : ℂ)).cexp
    have hval : Complex.exp ((1 / 5 : ℂ) * Complex.log (1 - t ^ 5)) *
        ((1 / 5 : ℂ) * (-(5 * t ^ 4) / (1 - t ^ 5))) = -(t ^ 4) * (w t / (1 - t ^ 5)) := by
      dsimp [w]; ring
    rwa [hval] at hexp
  let N : ℕ := max Da.natDegree (max Db.natDegree
    (Finset.univ.sup (fun j : Fin 5 => max ((aNum j).natDegree + j.1) ((bNum j).natDegree + j.1)))) + 5
  have hN_Da : Da.natDegree ≤ N := by omega
  have hN_Db : Db.natDegree ≤ N := by omega
  have hN_ge5 : 5 ≤ N := by omega
  have hN_a : ∀ j : Fin 5, (aNum j).natDegree ≤ N - j.1 := by
    intro j
    have hle : max ((aNum j).natDegree + j.1) ((bNum j).natDegree + j.1) ≤
        Finset.univ.sup (fun i : Fin 5 => max ((aNum i).natDegree + i.1) ((bNum i).natDegree + i.1)) :=
      Finset.le_sup (f := fun i : Fin 5 => max ((aNum i).natDegree + i.1) ((bNum i).natDegree + i.1)) (Finset.mem_univ j)
    omega
  have hN_b : ∀ j : Fin 5, (bNum j).natDegree ≤ N - j.1 := by
    intro j
    have hle : max ((aNum j).natDegree + j.1) ((bNum j).natDegree + j.1) ≤
        Finset.univ.sup (fun i : Fin 5 => max ((aNum i).natDegree + i.1) ((bNum i).natDegree + i.1)) :=
      Finset.le_sup (f := fun i : Fin 5 => max ((aNum i).natDegree + i.1) ((bNum i).natDegree + i.1)) (Finset.mem_univ j)
    omega
  have hDa_inv := poly_eventually_ne_zero_inv Da hDa_ne
  have hDb_inv := poly_eventually_ne_zero_inv Db hDb_ne
  have hDF_inv := poly_eventually_ne_zero_inv DF hDF_ne
  have hGk_bdd : ∀ k : Fin 5, ∃ C : ℝ, ∀ᶠ t : ℂ in 𝓝[≠] 0,
      ‖t‖ ^ 2 * ‖eval5 G (1 / t) (-zeta5 ^ k.1 * (w t / t))‖ ≤ C := by
    intro k
    let x : ℂ → ℂ := fun t => 1 / t
    let yk : ℂ → ℂ := fun t => -zeta5 ^ k.1 * (w t / t)
    let p : ℂ → ℂ := fun t => ∑ j : Fin 5, revPoly (aNum j) (N - j.1) t * (-zeta5 ^ k.1 * w t) ^ j.1
    let q : ℂ → ℂ := revPoly Da N
    let r : ℂ → ℂ := fun t => ∑ j : Fin 5, revPoly (bNum j) (N - j.1) t * (-zeta5 ^ k.1 * w t) ^ j.1
    let s : ℂ → ℂ := revPoly Db N
    have hp : AnalyticAt ℂ p 0 := analyticAt_finset_sum _ _ fun j _ =>
      (analyticAt_revPoly _ _).mul ((analyticAt_const.mul hw_anal).pow j.1)
    have hq : AnalyticAt ℂ q 0 := analyticAt_revPoly _ _
    have hr : AnalyticAt ℂ r 0 := analyticAt_finset_sum _ _ fun j _ =>
      (analyticAt_revPoly _ _).mul ((analyticAt_const.mul hw_anal).pow j.1)
    have hs : AnalyticAt ℂ s 0 := analyticAt_revPoly _ _
    have hxy_pow : ∀ᶠ t : ℂ in 𝓝[≠] 0, x t ^ 5 + yk t ^ 5 = 1 := by
      filter_upwards [nhdsWithin_le_nhds hw_pow, self_mem_nhdsWithin] with t hwp ht0
      dsimp [x, yk]
      have hz5 : (-zeta5 ^ k.1) ^ 5 = -1 := by
        rw [neg_pow, (by norm_num : (-1 : ℂ) ^ 5 = -1), ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, mul_one]
      rw [mul_pow, hz5, div_pow, div_pow, one_pow, hwp]
      have ht0' : t ≠ 0 := ht0
      have ht5 : t ^ 5 ≠ 0 := pow_ne_zero 5 ht0'
      field_simp [ht0', ht5]; ring
    have hp_eq : ∀ᶠ t : ℂ in 𝓝[≠] 0, p t = t ^ N * eval5 aNum (x t) (yk t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      dsimp [p, eval5, x, yk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [revPoly_eq_mul_eval_inv (aNum j) (hN_a j) ht0]
      have hjN : j.1 ≤ N := by have := j.2; omega
      have hsplit : t ^ N = t ^ (N - j.1) * t ^ j.1 := by rw [← pow_add]; congr 1; omega
      have htj : t ^ j.1 ≠ 0 := pow_ne_zero _ ht0
      have hrew : -zeta5 ^ k.1 * (w t / t) = (-zeta5 ^ k.1 * w t) / t := by ring
      rw [hrew, div_pow, hsplit]
      field_simp [htj]
    have hr_eq : ∀ᶠ t : ℂ in 𝓝[≠] 0, r t = t ^ N * eval5 bNum (x t) (yk t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      dsimp [r, eval5, x, yk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [revPoly_eq_mul_eval_inv (bNum j) (hN_b j) ht0]
      have hjN : j.1 ≤ N := by have := j.2; omega
      have hsplit : t ^ N = t ^ (N - j.1) * t ^ j.1 := by rw [← pow_add]; congr 1; omega
      have htj : t ^ j.1 ≠ 0 := pow_ne_zero _ ht0
      have hrew : -zeta5 ^ k.1 * (w t / t) = (-zeta5 ^ k.1 * w t) / t := by ring
      rw [hrew, div_pow, hsplit]
      field_simp [htj]
    have hq_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, q t ≠ 0 := by
      filter_upwards [hDa_inv, self_mem_nhdsWithin] with t hDt ht0
      dsimp [q]; rw [revPoly_eq_mul_eval_inv Da hN_Da ht0]
      exact mul_ne_zero (pow_ne_zero N ht0) hDt
    have hs_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, s t ≠ 0 := by
      filter_upwards [hDb_inv, self_mem_nhdsWithin] with t hDt ht0
      dsimp [s]; rw [revPoly_eq_mul_eval_inv Db hN_Db ht0]
      exact mul_ne_zero (pow_ne_zero N ht0) hDt
    have hr_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, r t ≠ 0 := by
      filter_upwards [hr_eq, hxy_pow, hDF_inv, hDb_inv, self_mem_nhdsWithin] with t hrt hpow hDFt hDbt ht0
      rw [hrt]
      have hb := hb_ne (x t) (yk t) hpow hDFt hDbt
      have hbn : eval5 bNum (x t) (yk t) ≠ 0 := fun h0 => hb (by rw [h0, zero_div])
      exact mul_ne_zero (pow_ne_zero N ht0) hbn
    have ha_rat : ∀ᶠ t : ℂ in 𝓝[≠] 0, p t / q t = eval5 aNum (x t) (yk t) / Da.eval (x t) := by
      filter_upwards [hp_eq, self_mem_nhdsWithin] with t hpt ht0
      dsimp [q, x]; rw [hpt, revPoly_eq_mul_eval_inv Da hN_Da ht0]
      exact mul_div_mul_left _ _ (pow_ne_zero N ht0)
    have hb_rat : ∀ᶠ t : ℂ in 𝓝[≠] 0, r t / s t = eval5 bNum (x t) (yk t) / Db.eval (x t) := by
      filter_upwards [hr_eq, self_mem_nhdsWithin] with t hrt ht0
      dsimp [s, x]; rw [hrt, revPoly_eq_mul_eval_inv Db hN_Db ht0]
      exact mul_div_mul_left _ _ (pow_ne_zero N ht0)
    have hcur_ev : ∀ᶠ t : ℂ in 𝓝[≠] 0, (r t / s t) ^ 2 = (p t / q t) ^ 3 + A * (p t / q t) + B := by
      filter_upwards [ha_rat, hb_rat, hxy_pow, hDa_inv, hDb_inv] with t ha hb hpow hDat hDbt
      rw [ha, hb]; exact hcurveC (x t) (yk t) hpow hDat hDbt
    obtain ⟨C0, hC0⟩ := meromorphic_elliptic_diff_bounded hΔ hp hq hr hs
      (hnot_ev0 hq_ev) (hnot_ev0 hr_ev) (hnot_ev0 hs_ev) hcur_ev
    have ha_loc : ∀ᶠ t : ℂ in 𝓝[≠] 0, (fun z => p z / q z) =ᶠ[𝓝 t] (fun z => eval5 aNum (x z) (yk z) / Da.eval (x z)) :=
      eventuallyEq_nhds_of_nhdsWithin ha_rat
    have hw4_le : ∀ᶠ t : ℂ in 𝓝 0, ‖w t ^ 4‖ ≤ 2 := by
      have hc : ContinuousAt (fun t => ‖w t ^ 4‖) 0 := (hw_anal.continuousAt.pow 4).norm
      have h0 : ‖w 0 ^ 4‖ = 1 := by simp [hw0]
      filter_upwards [hc.tendsto.eventually (gt_mem_nhds (by rw [h0]; norm_num : ‖w 0 ^ 4‖ < 2))] with t ht
      exact ht.le
    refine ⟨2 * max C0 0, ?_⟩
    filter_upwards [hC0, ha_loc, hb_rat, hxy_pow, nhdsWithin_le_nhds hw_pow, nhdsWithin_le_nhds hw_deriv,
      nhdsWithin_le_nhds hsp_ev, nhdsWithin_le_nhds hw4_le, hDa_inv, hDb_inv, hDF_inv,
      self_mem_nhdsWithin] with t hCt hloc hb hpow hwp hwd hsp hw4 hDat hDbt hDFt ht0
    have hxd : HasDerivAt x (-(1 / t ^ 2)) t := by
      have h1 := (hasDerivAt_inv ht0)
      have heq : (fun s : ℂ => s⁻¹) = x := by funext s; simp [x]
      rw [heq] at h1
      simpa [one_div] using h1
    have hykd : HasDerivAt yk (-zeta5 ^ k.1 * ((-(t ^ 4) * (w t / (1 - t ^ 5)) * t - w t * 1) / t ^ 2)) t :=
      (hwd.div (hasDerivAt_id t) ht0).const_mul (-zeta5 ^ k.1)
    have hwt_ne : w t ≠ 0 := Complex.exp_ne_zero _
    have hykne : yk t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (Complex.exp_ne_zero _))) (div_ne_zero hwt_ne ht0)
    have h1t5 : 1 - t ^ 5 ≠ 0 := Complex.slitPlane_ne_zero hsp
    have hrel : yk t ^ 4 * (-zeta5 ^ k.1 * ((-(t ^ 4) * (w t / (1 - t ^ 5)) * t - w t * 1) / t ^ 2)) =
        -(x t ^ 4) * (-(1 / t ^ 2)) := by
      dsimp [x, yk]
      have hz5 : (-zeta5 ^ k.1) ^ 5 = -1 := by
        rw [neg_pow, (by norm_num : (-1 : ℂ) ^ 5 = -1), ← pow_mul, mul_comm k.1 5, pow_mul, zeta5_pow_five, one_pow, mul_one]
      rw [mul_pow, div_pow]
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
      have hfactor : (-zeta5 ^ k.1) ^ 4 * (w t ^ 4 / t ^ 4) *
          (-zeta5 ^ k.1 * ((-(t ^ 4) * (w t / (1 - t ^ 5)) * t - w t * 1) / t ^ 2)) =
          ((-zeta5 ^ k.1) ^ 5 * w t ^ 5 * (-(t ^ 5) - (1 - t ^ 5))) / (t ^ 6 * (1 - t ^ 5)) := by
        field_simp [ht0, ht2, ht4, h1t5]
      rw [hfactor, hz5, hwp]
      field_simp [ht0, ht2, ht4, h1t5]
      ring
    have hd := hderivC hxd hykd hpow hrel hDat hykne
    have hfeq := hF_eq (x t) (yk t) hpow hDat hDbt hDFt
    rw [hG_eval (x t) (yk t) hDFt] at hfeq
    have hquot : deriv (fun z => p z / q z) t / (2 * (r t / s t)) =
        eval5 G (x t) (yk t) * (-(1 / t ^ 2) / yk t ^ 4) := by
      rw [hloc.deriv_eq, hd.deriv, hb, mul_div_right_comm, ← hfeq]
    have hnorm_fac : ‖-(1 / t ^ 2) / yk t ^ 4‖ = ‖t‖ ^ 2 / ‖w t ^ 4‖ := by
      dsimp [yk]
      have hz4 : ‖(-zeta5 ^ k.1) ^ 4‖ = 1 := by
        rw [norm_pow, norm_neg, norm_pow, norm_zeta5, one_pow, one_pow]
      rw [mul_pow, div_pow]
      simp only [norm_div, norm_neg, norm_one, norm_mul, hz4, one_mul, norm_pow]
      have htn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
      have hwn : ‖w t‖ ≠ 0 := norm_ne_zero_iff.mpr hwt_ne
      field_simp [htn, hwn]
    rw [hquot, norm_mul, hnorm_fac] at hCt
    have hwn_pos : 0 < ‖w t ^ 4‖ := norm_pos_iff.mpr (pow_ne_zero 4 hwt_ne)
    have hle1 : ‖eval5 G (x t) (yk t)‖ * ‖t‖ ^ 2 ≤ C0 * ‖w t ^ 4‖ := by
      rw [← mul_div_assoc] at hCt
      exact (div_le_iff₀ hwn_pos).mp hCt
    have hmax : C0 ≤ max C0 0 := le_max_left _ _
    have hmax0 : 0 ≤ max C0 0 := le_max_right _ _
    nlinarith [norm_nonneg (eval5 G (x t) (yk t))]
  choose Cinf hCinf using hGk_bdd
  let CinfMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 5 => max (Cinf k) 0)
  have hCinfMax0 : 0 ≤ CinfMax := le_trans (le_max_right (Cinf 0) 0)
    (Finset.le_sup' (f := fun k : Fin 5 => max (Cinf k) 0) (Finset.mem_univ 0))
  have hall_inf : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k : Fin 5,
      ‖t‖ ^ 2 * ‖eval5 G (1 / t) (zeta5 ^ k.1 * (-w t / t))‖ ≤ CinfMax := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [hCinf k] with t ht
    have hrew : zeta5 ^ k.1 * (-w t / t) = -zeta5 ^ k.1 * (w t / t) := by ring
    rw [hrew]
    exact (ht.trans (le_max_left _ _)).trans
      (Finset.le_sup' (f := fun k : Fin 5 => max (Cinf k) 0) (Finset.mem_univ k))
  have hw_ge : ∀ᶠ t : ℂ in 𝓝 0, (1 / 2 : ℝ) ≤ ‖w t‖ := by
    have hlt := hw_anal.continuousAt.norm.tendsto.eventually
      (lt_mem_nhds (by rw [hw0, norm_one]; norm_num : (1 / 2 : ℝ) < ‖w 0‖))
    filter_upwards [hlt] with t ht; exact ht.le
  have hG_deg : ∀ j : Fin 5, (3 ≤ j.1 → G j = 0) ∧ (j.1 ≤ 2 → (G j).natDegree ≤ 2 - j.1) := by
    intro j
    apply poly_deg_bound_of_inv_bound
    refine ⟨CinfMax * 2 ^ j.1, ?_⟩
    filter_upwards [hall_inf, nhdsWithin_le_nhds hw_ge, self_mem_nhdsWithin] with t htk hwg ht0
    have hdft_t := hdft G (1 / t) (-w t / t) j
    have hnorm_sum : ‖t‖ ^ 2 * ‖5 * (G j).eval (1 / t) * (-w t / t) ^ j.1‖ ≤ 5 * CinfMax := by
      rw [← hdft_t]
      calc ‖t‖ ^ 2 * ‖∑ k : Fin 5, zeta5 ^ (5 * j.1 - k.1 * j.1) * eval5 G (1 / t) (zeta5 ^ k.1 * (-w t / t))‖
          ≤ ‖t‖ ^ 2 * ∑ k : Fin 5, ‖zeta5 ^ (5 * j.1 - k.1 * j.1) * eval5 G (1 / t) (zeta5 ^ k.1 * (-w t / t))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ k : Fin 5, ‖t‖ ^ 2 * ‖eval5 G (1 / t) (zeta5 ^ k.1 * (-w t / t))‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              rw [norm_mul, norm_pow, norm_zeta5, one_pow, one_mul]
        _ ≤ ∑ _k : Fin 5, CinfMax := Finset.sum_le_sum fun k _ => htk k
        _ = 5 * CinfMax := by simp
    have hnorm_y : (1 / 2 : ℝ) ^ j.1 / ‖t‖ ^ j.1 ≤ ‖(-w t / t) ^ j.1‖ := by
      conv_rhs => rw [norm_pow, norm_div, norm_neg, div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hwg j.1) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_ofNat] at hnorm_sum
    have htj_pos : 0 < ‖t‖ ^ j.1 := pow_pos (norm_pos_iff.mpr ht0) j.1
    have h1 : ‖t‖ ^ 2 * (‖(G j).eval (1 / t)‖ * ((1 / 2 : ℝ) ^ j.1 / ‖t‖ ^ j.1)) ≤ CinfMax := by
      have hle := mul_le_mul_of_nonneg_left hnorm_y (norm_nonneg ((G j).eval (1 / t)))
      have hle2 := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖t‖)
      linarith
    have h2 : ‖t‖ ^ 2 * ‖(G j).eval (1 / t)‖ / (2 ^ j.1 * ‖t‖ ^ j.1) ≤ CinfMax := by
      have hrew : ‖t‖ ^ 2 * (‖(G j).eval (1 / t)‖ * ((1 / 2 : ℝ) ^ j.1 / ‖t‖ ^ j.1)) =
          ‖t‖ ^ 2 * ‖(G j).eval (1 / t)‖ / (2 ^ j.1 * ‖t‖ ^ j.1) := by
        rw [div_pow, one_pow]; ring
      rwa [← hrew]
    have hden_pos : 0 < (2 : ℝ) ^ j.1 * ‖t‖ ^ j.1 := by positivity
    have h3 := (div_le_iff₀ hden_pos).mp h2
    linarith
  -- Step 4: Extract the 6 coefficients c 0..c 5 from G 0, G 1, G 2
  have hG3 : G 3 = 0 := (hG_deg 3).1 (by decide)
  have hG4 : G 4 = 0 := (hG_deg 4).1 (by decide)
  have hG0_deg : (G 0).natDegree ≤ 2 := (hG_deg 0).2 (by decide)
  have hG1_deg : (G 1).natDegree ≤ 1 := (hG_deg 1).2 (by decide)
  have hG2_deg : (G 2).natDegree ≤ 0 := (hG_deg 2).2 (by decide)
  let c : Fin 6 → ℂ := ![(G 0).coeff 0, (G 0).coeff 1, (G 1).coeff 0,
    (G 0).coeff 2, (G 1).coeff 1, (G 2).coeff 0]
  have hG0_eq : ∀ x : ℂ, (G 0).eval x = c 0 + c 1 * x + c 3 * x ^ 2 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG0_deg)]
    simp [Finset.sum_range_succ, c]
  have hG1_eq : ∀ x : ℂ, (G 1).eval x = c 2 + c 4 * x := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG1_deg)]
    simp [Finset.sum_range_succ, c]
  have hG2_eq : ∀ x : ℂ, (G 2).eval x = c 5 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hG2_deg)]
    simp [c]
  refine ⟨c, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have hG0_0 : G 0 = 0 := by
      ext n
      by_cases hn : n ≤ 2
      · interval_cases n
        · exact hall 0
        · exact hall 1
        · exact hall 3
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hG1_0 : G 1 = 0 := by
      ext n
      by_cases hn : n ≤ 1
      · interval_cases n
        · exact hall 2
        · exact hall 4
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hG2_0 : G 2 = 0 := by
      ext n
      by_cases hn : n = 0
      · rw [hn]; exact hall 5
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    obtain ⟨j, hj⟩ := hF_ne
    apply hj
    rw [hG j]
    fin_cases j
    · change DF * G 0 = 0; rw [hG0_0, mul_zero]
    · change DF * G 1 = 0; rw [hG1_0, mul_zero]
    · change DF * G 2 = 0; rw [hG2_0, mul_zero]
    · change DF * G 3 = 0; rw [hG3, mul_zero]
    · change DF * G 4 = 0; rw [hG4, mul_zero]
  · intro x y _ hDFx
    rw [hG_eval x y hDFx]
    dsimp [eval5]
    rw [Fin.sum_univ_five]
    change (G 0).eval x * y ^ 0 + (G 1).eval x * y ^ 1 + (G 2).eval x * y ^ 2 +
        (G 3).eval x * y ^ 3 + (G 4).eval x * y ^ 4 = _
    rw [hG0_eq, hG1_eq, hG2_eq, hG3, hG4, Polynomial.eval_zero]
    ring

end MSE3043380_M2

namespace MSE3043380_M3

open Complex Polynomial Topology Filter Set Metric MeasureTheory intervalIntegral

lemma cubic_splits_distinct (A B : ℂ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ e : Fin 3 → ℂ,
      (∀ z : ℂ, z ^ 3 + A * z + B = (z - e 0) * (z - e 1) * (z - e 2)) ∧
      Function.Injective e := by
  let P : ℂ[X] := X ^ 3 + C A * X + C B
  have hlt3 : (C A * X + C B : ℂ[X]).degree < (X ^ 3 : ℂ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hA : (C A : ℂ[X]).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      have hX : (X : ℂ[X]).degree = (1 : WithBot ℕ) := Polynomial.degree_X
      rw [hX]
      exact lt_of_le_of_lt (add_le_add_left hA 1) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hP_eq : P = X ^ 3 + (C A * X + C B) := by simp only [P, add_assoc]
  have hmon : P.Monic := by
    rw [hP_eq]; exact (Polynomial.monic_X_pow 3).add_of_left hlt3
  have hdeg : P.natDegree = 3 := by
    rw [hP_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hlt3, Polynomial.natDegree_X_pow]
  have hcard : P.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  obtain ⟨e0, e1, e2, hroots⟩ : ∃ e0 e1 e2 : ℂ, P.roots = {e0, e1, e2} := by
    obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
    have hlen : l.length = 3 := by
      have h1 : (l : Multiset ℂ) = P.roots := hl
      rw [← Multiset.coe_card, h1, hcard]
    match l, hlen with
    | [a, b, c], _ =>
      refine ⟨a, b, c, ?_⟩
      rw [← hl]; rfl
  have hprod : P = (X - C e0) * (X - C e1) * (X - C e2) := by
    have hs := (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
    rw [hroots] at hs
    simpa [mul_assoc] using hs
  have heval : ∀ z : ℂ, z ^ 3 + A * z + B = (z - e0) * (z - e1) * (z - e2) := by
    intro z
    have h := congrArg (Polynomial.eval z) hprod
    simpa [P] using h
  have hexp : (X - C e0) * (X - C e1) * (X - C e2) =
      X ^ 3 + C (-(e0 + e1 + e2)) * X ^ 2 + C (e0 * e1 + e1 * e2 + e2 * e0) * X +
      C (-(e0 * e1 * e2)) := by
    simp only [map_neg, map_add, map_mul]; ring
  have hcoeff : ∀ k : ℕ, P.coeff k =
      (X ^ 3 + C (-(e0 + e1 + e2)) * X ^ 2 + C (e0 * e1 + e1 * e2 + e2 * e0) * X +
      C (-(e0 * e1 * e2))).coeff k := fun k => by rw [← hexp, hprod]
  have hc2 : -(e0 + e1 + e2) = 0 := by
    have h := hcoeff 2
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    linear_combination -h
  have hc1 : e0 * e1 + e1 * e2 + e2 * e0 = A := by
    have h := hcoeff 1
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h.symm
  have hc0 : -(e0 * e1 * e2) = B := by
    have h := hcoeff 0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h.symm
  have hdisc : ((e0 - e1) * (e1 - e2) * (e2 - e0)) ^ 2 = -(4 * A ^ 3 + 27 * B ^ 2) := by
    rw [← hc1, ← hc0]
    have hsub : e2 = -(e0 + e1) := by linear_combination -hc2
    rw [hsub]; ring
  have hne : (e0 - e1) * (e1 - e2) * (e2 - e0) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hdisc
    exact hΔ (neg_eq_zero.mp hdisc.symm)
  refine ⟨![e0, e1, e2], heval, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero]

lemma exists_good_basepoint (e : Fin 3 → ℂ) (hinj : Function.Injective e) :
    ∃ z₀ : ℂ, (∀ j : Fin 3, e j - z₀ ≠ 0) ∧
      (∀ j k : Fin 3, j ≠ k → ((e k - z₀) / (e j - z₀)).im ≠ 0) := by
  let curve : ℝ → ℂ := fun t => (t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I
  have hbad_pt : ∀ j : Fin 3, {t : ℝ | e j - curve t = 0}.Finite := by
    intro j
    refine Set.Finite.subset (Set.finite_singleton (e j).re) ?_
    intro t ht
    have hre := congrArg Complex.re ht
    simp only [curve, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.zero_re] at hre
    exact Set.mem_singleton_iff.mpr (by linarith)
  have hbad_pair : ∀ j k : Fin 3, j ≠ k →
      {t : ℝ | ((e k - curve t) * star (e j - curve t)).im = 0}.Finite := by
    intro j k hjk
    have hw : e k - e j ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hinj h).symm)
    let w := e k - e j
    let a : ℝ := w.re
    let b : ℝ := -w.im
    let c : ℝ := w.im * (e j).re - w.re * (e j).im
    let Q : ℝ[X] := C a * X ^ 2 + C b * X + C c
    have hQne : Q ≠ 0 := by
      intro h0
      have h2 := congrArg (fun R : ℝ[X] => R.coeff 2) h0
      have h1 := congrArg (fun R : ℝ[X] => R.coeff 1) h0
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2 h1
      norm_num at h2 h1
      apply hw
      apply Complex.ext
      · simp [a, w] at h2; exact h2
      · simp [b, w] at h1; simp; linarith
    refine Set.Finite.subset (Q.roots.toFinset.finite_toSet) ?_
    intro t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
    change ((e k - curve t) * star (e j - curve t)).im = 0 at ht
    have him : ((e k - curve t) * star (e j - curve t)).im =
        (w * star (e j - curve t)).im := by
      have h1 : e k - curve t = w + (e j - curve t) := by simp [w]
      rw [h1, add_mul, Complex.add_im]
      have hreal : ((e j - curve t) * star (e j - curve t)).im = 0 := by
        simp [Complex.mul_im]; ring
      rw [hreal, add_zero]
    rw [him] at ht
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, a, b, c]
    simp only [curve, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at ht
    linarith
  let Bad : Set ℝ := (⋃ j : Fin 3, {t : ℝ | e j - curve t = 0}) ∪
    (⋃ j : Fin 3, ⋃ k : Fin 3, ⋃ (_ : j ≠ k), {t : ℝ | ((e k - curve t) * star (e j - curve t)).im = 0})
  have hBadFin : Bad.Finite := by
    refine Set.Finite.union (Set.finite_iUnion hbad_pt) ?_
    refine Set.finite_iUnion fun j => Set.finite_iUnion fun k => ?_
    by_cases hjk : j ≠ k
    · simpa [hjk] using hbad_pair j k hjk
    · simp [hjk]
  have hne : (Badᶜ : Set ℝ).Nonempty := (Set.Infinite.sdiff Set.infinite_univ hBadFin).nonempty.mono
    (fun x hx => hx.2)
  obtain ⟨t, ht⟩ := hne
  refine ⟨curve t, ?_, ?_⟩
  · intro j h0
    apply ht
    left; exact Set.mem_iUnion.mpr ⟨j, h0⟩
  · intro j k hjk him0
    have hne_j : e j - curve t ≠ 0 := fun h0 => ht (Or.inl (Set.mem_iUnion.mpr ⟨j, h0⟩))
    have hnorm : 0 < Complex.normSq (e j - curve t) := Complex.normSq_pos.mpr hne_j
    have hdiv : ((e k - curve t) / (e j - curve t)).im =
        ((e k - curve t) * star (e j - curve t)).im / Complex.normSq (e j - curve t) := by
      rw [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv, div_eq_zero_iff] at him0
    have h0 : ((e k - curve t) * star (e j - curve t)).im = 0 :=
      him0.resolve_right (ne_of_gt hnorm)
    apply ht
    right
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, h0⟩⟩⟩

lemma hasDerivAt_star_primitive {S : Set ℂ} {c : ℂ} (hSopen : IsOpen S)
    (hstar : ∀ z ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, c + (t : ℂ) * (z - c) ∈ S)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h S) :
    ∀ z ∈ S, HasDerivAt (fun w => ∫ t in (0 : ℝ)..1, (w - c) * h (c + (t : ℂ) * (w - c))) (h z) z := by
  intro z₀ hz₀
  have hcont_seg : Continuous (fun p : ℂ × ℝ => c + (p.2 : ℂ) * (p.1 - c)) := by fun_prop
  have hsub : ({z₀} ×ˢ Set.Icc (0 : ℝ) 1) ⊆ (fun p : ℂ × ℝ => c + (p.2 : ℂ) * (p.1 - c)) ⁻¹' S := by
    rintro ⟨w, t⟩ ⟨hw, ht⟩
    rw [Set.mem_singleton_iff] at hw
    rw [Set.mem_preimage, hw]
    exact hstar z₀ hz₀ t ht
  have hopen_pre : IsOpen ((fun p : ℂ × ℝ => c + (p.2 : ℂ) * (p.1 - c)) ⁻¹' S) :=
    hSopen.preimage hcont_seg
  obtain ⟨U, V, hUopen, _, hz₀U, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen_pre hsub
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen z₀ (hz₀U rfl)
  let δ₂ := δ / 2
  have hδ₂pos : 0 < δ₂ := half_pos hδpos
  have hcball : Metric.closedBall z₀ δ₂ ⊆ U :=
    (Metric.closedBall_subset_ball (show δ₂ < δ by dsimp [δ₂]; linarith)).trans hball
  have hmap_in : ∀ w ∈ Metric.closedBall z₀ δ₂, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + (t : ℂ) * (w - c) ∈ S := by
    intro w hw t ht
    exact hUV (Set.mk_mem_prod (hcball hw) (hIccV ht))
  have hh'_cont : ContinuousOn (deriv h) S :=
    (hh.contDiffOn hSopen).continuousOn_deriv_of_isOpen hSopen le_top
  let F : ℂ → ℝ → ℂ := fun w t => (w - c) * h (c + (t : ℂ) * (w - c))
  let F' : ℂ → ℝ → ℂ := fun w t =>
    h (c + (t : ℂ) * (w - c)) + (w - c) * ((t : ℂ) * deriv h (c + (t : ℂ) * (w - c)))
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (Metric.closedBall z₀ δ₂ ×ˢ Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun p : ℂ × ℝ => h (c + (p.2 : ℂ) * (p.1 - c)))
        (Metric.closedBall z₀ δ₂ ×ˢ Set.Icc 0 1) :=
      hh.continuousOn.comp hcont_seg.continuousOn (fun p hp => hmap_in p.1 hp.1 p.2 hp.2)
    have h2 : ContinuousOn (fun p : ℂ × ℝ => deriv h (c + (p.2 : ℂ) * (p.1 - c)))
        (Metric.closedBall z₀ δ₂ ×ˢ Set.Icc 0 1) :=
      hh'_cont.comp hcont_seg.continuousOn (fun p hp => hmap_in p.1 hp.1 p.2 hp.2)
    exact h1.add ((continuous_fst.sub continuous_const).continuousOn.mul
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul h2))
  have hK_comp : IsCompact (Metric.closedBall z₀ δ₂ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ δ₂).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont
  have hs_nhds : Metric.ball z₀ δ₂ ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hδ₂pos
  have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  have hF_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs_nhds] with w hw
    rw [huIoc]
    have hcont : ContinuousOn (F w) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => c + (t : ℂ) * (w - c)) (Set.Icc 0 1) := by fun_prop
      exact continuousOn_const.mul (hh.continuousOn.comp h1 (fun t ht => hmap_in w (Metric.ball_subset_closedBall hw) t ht))
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 := by
    have hcont : ContinuousOn (F z₀) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) (Set.Icc 0 1) := by fun_prop
      exact continuousOn_const.mul (hh.continuousOn.comp h1 (fun t ht => hstar z₀ hz₀ t ht))
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hF'_cont_Icc : ContinuousOn (F' z₀) (Set.Icc 0 1) := by
    have hseg : ContinuousOn (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) (Set.Icc 0 1) := by fun_prop
    have h1 : ContinuousOn (fun t : ℝ => h (c + (t : ℂ) * (z₀ - c))) (Set.Icc 0 1) :=
      hh.continuousOn.comp hseg (fun t ht => hstar z₀ hz₀ t ht)
    have h2 : ContinuousOn (fun t : ℝ => deriv h (c + (t : ℂ) * (z₀ - c))) (Set.Icc 0 1) :=
      hh'_cont.comp hseg (fun t ht => hstar z₀ hz₀ t ht)
    exact h1.add (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul h2))
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 1)) := by
    rw [huIoc]
    exact (hF'_cont_Icc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z₀ δ₂, ‖F' w t‖ ≤ M := by
    filter_upwards with t ht w hw
    rw [huIoc] at ht
    exact hM (w, t) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball z₀ δ₂,
      HasDerivAt (fun x => F x t) (F' w t) w := by
    filter_upwards with t ht w hw
    rw [huIoc] at ht
    have hmem : c + (t : ℂ) * (w - c) ∈ S :=
      hmap_in w (Metric.ball_subset_closedBall hw) t (Set.Ioc_subset_Icc_self ht)
    have hhd : HasDerivAt h (deriv h (c + (t : ℂ) * (w - c))) (c + (t : ℂ) * (w - c)) :=
      (hh.differentiableAt (hSopen.mem_nhds hmem)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℂ => c + (t : ℂ) * (x - c)) (t : ℂ) w := by
      have h1 : HasDerivAt (fun x : ℂ => x - c) 1 w := (hasDerivAt_id w).sub_const c
      simpa using (h1.const_mul (t : ℂ)).const_add c
    have hcomp : HasDerivAt (fun x : ℂ => h (c + (t : ℂ) * (x - c)))
        (deriv h (c + (t : ℂ) * (w - c)) * (t : ℂ)) w := hhd.comp w hlin
    have hmul := ((hasDerivAt_id w).sub_const c).mul hcomp
    have hval : 1 * h (c + (t : ℂ) * (w - c)) +
        (w - c) * (deriv h (c + (t : ℂ) * (w - c)) * (t : ℂ)) = F' w t := by
      dsimp only [F']; ring
    rw [← hval]
    exact hmul
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have heval_int : ∫ t in (0 : ℝ)..1, F' z₀ t = h z₀ := by
    let G : ℝ → ℂ := fun t => (t : ℂ) * h (c + (t : ℂ) * (z₀ - c))
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z₀ t) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : c + (t : ℂ) * (z₀ - c) ∈ S := hstar z₀ hz₀ t ht
      have hhd : HasDerivAt h (deriv h (c + (t : ℂ) * (z₀ - c))) (c + (t : ℂ) * (z₀ - c)) :=
        (hh.differentiableAt (hSopen.mem_nhds hmem)).hasDerivAt
      have hlinC : HasDerivAt (fun x : ℂ => c + x * (z₀ - c)) (z₀ - c) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z₀ - c)).const_add c
      have hcompC : HasDerivAt (fun x : ℂ => h (c + x * (z₀ - c)))
          (deriv h (c + (t : ℂ) * (z₀ - c)) * (z₀ - c)) (t : ℂ) := hhd.comp (t : ℂ) hlinC
      have hcompR : HasDerivAt (fun s : ℝ => h (c + (s : ℂ) * (z₀ - c)))
          (deriv h (c + (t : ℂ) * (z₀ - c)) * (z₀ - c)) t := hcompC.comp_ofReal
      have hidR : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
      have hmul := hidR.mul hcompR
      have hval : 1 * h (c + (t : ℂ) * (z₀ - c)) +
          (t : ℂ) * (deriv h (c + (t : ℂ) * (z₀ - c)) * (z₀ - c)) = F' z₀ t := by
        dsimp only [F']; ring
      rw [← hval]
      exact hmul
    have hF'_int : IntervalIntegrable (F' z₀) volume 0 1 :=
      hF'_cont_Icc.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hF'_int]
    simp [G]
  rwa [heval_int] at hres

lemma complex_log_neg_of_im_pos (u : ℂ) (hu : 0 < u.im) :
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-u)) * Complex.I =
      Complex.exp ((1 / 2 : ℂ) * Complex.log u) := by
  have harg : (-u).arg = u.arg - Real.pi := Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu
  have hlog : Complex.log (-u) = Complex.log u - (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, harg, norm_neg]
    push_cast; ring
  rw [hlog]
  have h1 : (1 / 2 : ℂ) * (Complex.log u - (Real.pi : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * Complex.log u + (-((Real.pi : ℂ) / 2 * Complex.I)) := by
    ring
  rw [h1, Complex.exp_add]
  have hexp : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  rw [hexp, mul_assoc]
  simp

lemma complex_log_neg_of_im_neg (u : ℂ) (hu : u.im < 0) :
    Complex.exp ((1 / 2 : ℂ) * Complex.log (-u)) * Complex.I =
      -Complex.exp ((1 / 2 : ℂ) * Complex.log u) := by
  have harg : (-u).arg = u.arg + Real.pi := Complex.arg_neg_eq_arg_add_pi_of_im_neg hu
  have hlog : Complex.log (-u) = Complex.log u + (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, harg, norm_neg]
    push_cast; ring
  rw [hlog]
  have h1 : (1 / 2 : ℂ) * (Complex.log u + (Real.pi : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * Complex.log u + (Real.pi : ℂ) / 2 * Complex.I := by
    ring
  rw [h1, Complex.exp_add, Complex.exp_pi_div_two_mul_I, mul_assoc, Complex.I_mul_I, mul_neg_one]

lemma sq_exp_half_log (w : ℂ) (hw : w ≠ 0) :
    (Complex.exp ((1 / 2 : ℂ) * Complex.log w)) ^ 2 = w := by
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℂ) * ((1 / 2 : ℂ) * Complex.log w) = Complex.log w := by ring
  simpa [h] using Complex.exp_log hw

def finShiftEquiv {K : ℕ} (hK : 0 < K) : Fin K ≃ Fin K where
  toFun i := ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩
  invFun i := ⟨(i.1 + K - 1) % K, Nat.mod_lt _ hK⟩
  left_inv i := by
    ext; dsimp
    have h1 : i.1 < K := i.2
    by_cases hi : i.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hi]
      have h2 : i.1 + 1 + K - 1 = i.1 + K := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · have hi' : i.1 + 1 = K := by omega
      rw [hi', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    ext; dsimp
    have h1 : i.1 < K := i.2
    by_cases hi : i.1 = 0
    · have hlt : K - 1 < K := by omega
      have h2 : K - 1 + 1 = K := by omega
      rw [hi, zero_add, Nat.mod_eq_of_lt hlt, h2, Nat.mod_self]
    · have h2 : i.1 + K - 1 = (i.1 - 1) + K := by omega
      have hlt : i.1 - 1 < K := by omega
      have h3 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, h3, Nat.mod_eq_of_lt h1]

lemma cyclic_telescoping {K : ℕ} (hK : 0 < K)
    (C : Fin 3 → ℂ)
    (sgn : Fin K → ℤ)
    (valL valR : Fin K → ℂ)
    (hstep : ∀ i : Fin K,
      let j : Fin K := ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩
      (sgn j = sgn i ∧ valR i = valL j) ∨
      (∃ r : Fin 3, sgn j = -sgn i ∧ valR i - valL j = (sgn i : ℂ) * C r)) :
    ∃ m n : ℤ,
      (∑ i : Fin K, (valR i - valL i)) = (m : ℂ) * (C 0 - C 2) + (n : ℂ) * (C 1 - C 2) := by
  have hshiftL : (∑ i : Fin K, valL ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩) = ∑ i : Fin K, valL i :=
    Fintype.sum_equiv (finShiftEquiv hK) _ _ (fun _ => rfl)
  have hshiftS : (∑ i : Fin K, sgn ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩) = ∑ i : Fin K, sgn i :=
    Fintype.sum_equiv (finShiftEquiv hK) _ _ (fun _ => rfl)
  have hcyc : (∑ i : Fin K, (valR i - valL i)) =
      ∑ i : Fin K, (valR i - valL ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩) := by
    simp only [Finset.sum_sub_distrib, hshiftL]
  rw [hcyc]
  have hjump : ∀ i : Fin K, ∃ a : Fin 3 → ℤ,
      valR i - valL ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩ =
        (a 0 : ℂ) * C 0 + (a 1 : ℂ) * C 1 + (a 2 : ℂ) * C 2 ∧
      2 * (a 0 + a 1 + a 2) = sgn i - sgn ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩ := by
    intro i
    rcases hstep i with ⟨hs, hv⟩ | ⟨r, hs, hv⟩
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · simp [hv]
      · simp [hs]
    · refine ⟨fun q => if q = r then sgn i else 0, ?_, ?_⟩
      · fin_cases r <;> simp [hv]
      · fin_cases r <;> simp <;> omega
  choose a ha_val ha_sum using hjump
  let m0 : ℤ := ∑ i : Fin K, a i 0
  let m1 : ℤ := ∑ i : Fin K, a i 1
  let m2 : ℤ := ∑ i : Fin K, a i 2
  have hm012 : m0 + m1 + m2 = 0 := by
    have h2 : 2 * (m0 + m1 + m2) = 0 := by
      calc 2 * (m0 + m1 + m2)
          = ∑ i : Fin K, (2 * (a i 0 + a i 1 + a i 2)) := by
              simp only [m0, m1, m2, ← Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i : Fin K, (sgn i - sgn ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩) :=
              Finset.sum_congr rfl fun i _ => ha_sum i
        _ = 0 := by rw [Finset.sum_sub_distrib, hshiftS, sub_self]
    omega
  refine ⟨m0, m1, ?_⟩
  calc ∑ i : Fin K, (valR i - valL ⟨(i.1 + 1) % K, Nat.mod_lt _ hK⟩)
      = ∑ i : Fin K, ((a i 0 : ℂ) * C 0 + (a i 1 : ℂ) * C 1 + (a i 2 : ℂ) * C 2) :=
          Finset.sum_congr rfl fun i _ => ha_val i
    _ = (m0 : ℂ) * C 0 + (m1 : ℂ) * C 1 + (m2 : ℂ) * C 2 := by
          simp only [m0, m1, m2, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]
    _ = (m0 : ℂ) * (C 0 - C 2) + (m1 : ℂ) * (C 1 - C 2) := by
          have hm2 : (m2 : ℂ) = -((m0 : ℂ) + (m1 : ℂ)) := by exact_mod_cast (by omega : m2 = -(m0 + m1))
          rw [hm2]; ring

structure SlitCharts (A B : ℂ) where
  e : Fin 3 → ℂ
  U : Set ℂ
  W : Fin 3 → Set ℂ
  g : ℂ → ℂ
  gOpp : Fin 3 → ℂ → ℂ
  F : ℂ → ℂ
  G : Fin 3 → ℂ → ℂ
  C : Fin 3 → ℂ
  he_prod : ∀ z : ℂ, z ^ 3 + A * z + B = (z - e 0) * (z - e 1) * (z - e 2)
  hU_open : IsOpen U
  hW_open : ∀ j, IsOpen (W j)
  hW_disj : ∀ j k, j ≠ k → Disjoint (W j) (W k)
  hcover : ∀ z : ℂ, (∀ j, z ≠ e j) → z ∈ U ∨ ∃ j, z ∈ W j
  hg_sq : ∀ z ∈ U, g z ^ 2 = z ^ 3 + A * z + B
  hg_ne : ∀ z ∈ U, g z ≠ 0
  hg_cont : ContinuousOn g U
  hgOpp_sq : ∀ j, ∀ z ∈ W j, gOpp j z ^ 2 = z ^ 3 + A * z + B
  hgOpp_ne : ∀ j, ∀ z ∈ W j, gOpp j z ≠ 0
  hgOpp_cont : ∀ j, ContinuousOn (gOpp j) (W j)
  hF_deriv : ∀ z ∈ U, HasDerivAt F (1 / (2 * g z)) z
  hG_deriv : ∀ j, ∀ z ∈ W j, HasDerivAt (G j) (1 / (2 * gOpp j z)) z
  hoverlap : ∀ j, ∀ z ∈ U ∩ W j,
    (g z = gOpp j z ∧ F z = G j z) ∨ (g z = -gOpp j z ∧ F z + G j z = C j)

lemma exists_slit_charts (A B : ℂ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    Nonempty (SlitCharts A B) := by
  obtain ⟨e, he_prod, he_inj⟩ := cubic_splits_distinct A B hΔ
  obtain ⟨z₀, hv_ne, hv_im⟩ := exists_good_basepoint e he_inj
  let v : Fin 3 → ℂ := fun j => e j - z₀
  let U : Set ℂ := {z : ℂ | ∀ j : Fin 3, -(z - e j) / v j ∈ Complex.slitPlane}
  have hU_open : IsOpen U := by
    have : U = ⋂ j : Fin 3, (fun z : ℂ => -(z - e j) / v j) ⁻¹' Complex.slitPlane := by
      ext z; simp [U]
    rw [this]
    exact isOpen_iInter_of_finite fun j => Complex.isOpen_slitPlane.preimage (by fun_prop)
  have hU_star : ∀ z ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ U := by
    intro z hz t ht j
    have hrew : -(z₀ + (t : ℂ) * (z - z₀) - e j) / v j =
        ((1 - t : ℝ) : ℂ) + (t : ℂ) * (-(z - e j) / v j) := by
      have hvj : v j ≠ 0 := hv_ne j
      field_simp [hvj]; simp only [v]; push_cast; ring
    rw [hrew]
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · left; simp
    · rcases hz j with hre | him
      · left
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [ht.2]
      · right
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_add]
        exact mul_ne_zero (ne_of_gt htpos) him
  let bound_jk : Fin 3 → Fin 3 → ℝ := fun j k =>
    if j = k then 1 else |((v j) / (v k)).im| / (2 * (1 + |((v j) / (v k)).re| + |((v j) / (v k)).im|))
  have hbound_pos : ∀ j k : Fin 3, 0 < bound_jk j k := by
    intro j k; unfold bound_jk; split_ifs with h
    · norm_num
    · have hnum : 0 < |((v j) / (v k)).im| := abs_pos.mpr (hv_im k j (Ne.symm h))
      have hden : 0 < 2 * (1 + |((v j) / (v k)).re| + |((v j) / (v k)).im|) := by positivity
      exact div_pos hnum hden
  let η : ℝ := (Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => bound_jk p.1 p.2)) / 2
  have hη_pos : 0 < η := half_pos ((Finset.lt_inf'_iff _).mpr fun p _ => hbound_pos p.1 p.2)
  have hη_lt : ∀ j k : Fin 3, j ≠ k →
      η < |((v j) / (v k)).im| / (2 * (1 + |((v j) / (v k)).re| + |((v j) / (v k)).im|)) := by
    intro j k hjk
    have hle := Finset.inf'_le (fun p : Fin 3 × Fin 3 => bound_jk p.1 p.2) (Finset.mem_univ (j, k))
    have hpos := hbound_pos j k
    have : η < bound_jk j k := by dsimp [η]; linarith
    simpa [bound_jk, hjk] using this
  let W : Fin 3 → Set ℂ := fun j =>
    {z : ℂ | 0 < ((z - e j) / v j).re ∧ |((z - e j) / v j).im| < η * ((z - e j) / v j).re}
  have hW_open : ∀ j, IsOpen (W j) := fun j => by
    have hre : Continuous (fun z : ℂ => ((z - e j) / v j).re) := by fun_prop
    have him : Continuous (fun z : ℂ => |((z - e j) / v j).im|) := by fun_prop
    exact (isOpen_lt continuous_const hre).inter (isOpen_lt him (continuous_const.mul hre))
  have hW_lin : ∀ j (x y : ℂ) (a b : ℝ), a + b = 1 →
      ((a • x + b • y - e j) / v j) = (a : ℂ) * ((x - e j) / v j) + (b : ℂ) * ((y - e j) / v j) := by
    intro j x y a b hab
    have hvj : v j ≠ 0 := hv_ne j
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    field_simp [hvj]
    linear_combination e j * habC
  have hW_conv : ∀ j, Convex ℝ (W j) := by
    intro j x hx y hy a b ha hb hab
    have hlin := hW_lin j x y a b hab
    refine ⟨?_, ?_⟩
    · rw [hlin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simp [hy.1]
      · nlinarith [hx.1, hy.1]
    · rw [hlin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_re, Complex.mul_re, sub_zero]
      have htri : |a * ((x - e j) / v j).im + b * ((y - e j) / v j).im| ≤
          a * |((x - e j) / v j).im| + b * |((y - e j) / v j).im| := by
        calc _ ≤ |a * ((x - e j) / v j).im| + |b * ((y - e j) / v j).im| := abs_add_le _ _
          _ = a * |((x - e j) / v j).im| + b * |((y - e j) / v j).im| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases eq_or_lt_of_le ha with rfl | hapos
      · have hb1 : b = 1 := by linarith
        rw [hb1] at htri ⊢; linarith [hy.2]
      · nlinarith [hx.2, hy.2]
  have hW_slit_other : ∀ j k : Fin 3, j ≠ k → ∀ z ∈ W j, -(z - e k) / v k ∈ Complex.slitPlane := by
    intro j k hjk z hz
    right
    set u := (z - e j) / v j
    set q := v j / v k
    have hrel : -(z - e k) / v k = 1 - (1 + u) * q := by
      have hvj : v j ≠ 0 := hv_ne j
      have hvk : v k ≠ 0 := hv_ne k
      simp only [u, q]; field_simp [hvj, hvk]; simp only [v]; ring
    rw [hrel]
    have him_eq : (1 - (1 + u) * q).im = -((1 + u.re) * q.im + u.im * q.re) := by
      simp [Complex.sub_im, Complex.mul_im]
    rw [him_eq, neg_ne_zero]
    have hlt := hη_lt j k hjk
    have hden : 0 < 2 * (1 + |q.re| + |q.im|) := by positivity
    have hη_mul : η * (2 * (1 + |q.re| + |q.im|)) < |q.im| := (lt_div_iff₀ hden).mp hlt
    have hux : 0 < u.re := hz.1
    have huy : |u.im| < η * u.re := hz.2
    have hqre : 0 ≤ |q.re| := abs_nonneg _
    have hqim : 0 < |q.im| := abs_pos.mpr (hv_im k j (Ne.symm hjk))
    have h1 : |u.im * q.re| < (1 + u.re) * |q.im| := by
      rw [abs_mul]
      have h2 : η * |q.re| < |q.im| := by nlinarith
      nlinarith
    intro h0
    have h2 : |(1 + u.re) * q.im| = |u.im * q.re| := by
      have : (1 + u.re) * q.im = -(u.im * q.re) := by linarith
      rw [this, abs_neg]
    rw [abs_mul, abs_of_pos (by linarith)] at h2
    linarith
  have hW_disj : ∀ j k : Fin 3, j ≠ k → Disjoint (W j) (W k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    set uj := (z - e j) / v j
    set uk := (z - e k) / v k
    set q := v j / v k
    have hrel : uk = -1 + (1 + uj) * q := by
      have hvj : v j ≠ 0 := hv_ne j
      have hvk : v k ≠ 0 := hv_ne k
      simp only [uj, uk, q]; field_simp [hvj, hvk]; simp only [v]; ring
    have him_eq : uk.im = (1 + uj.re) * q.im + uj.im * q.re := by
      rw [hrel]; simp [Complex.add_im, Complex.mul_im]
    have hre_eq : uk.re = -1 + (1 + uj.re) * q.re - uj.im * q.im := by
      rw [hrel]; simp [Complex.add_re, Complex.mul_re]; ring
    have hlt := hη_lt j k hjk
    have hden : 0 < 2 * (1 + |q.re| + |q.im|) := by positivity
    have hη_mul : η * (2 * (1 + |q.re| + |q.im|)) < |q.im| := (lt_div_iff₀ hden).mp hlt
    have hux : 0 < uj.re := hzj.1
    have huy : |uj.im| < η * uj.re := hzj.2
    have hqim : 0 < |q.im| := abs_pos.mpr (hv_im k j (Ne.symm hjk))
    have hη_le1 : η < 1 := by nlinarith [abs_nonneg q.re]
    have hlow : (1 + uj.re) * (|q.im| - η * |q.re|) ≤ |uk.im| := by
      rw [him_eq]
      have h1 : |(1 + uj.re) * q.im| - |uj.im * q.re| ≤ |(1 + uj.re) * q.im + uj.im * q.re| := by
        have := abs_sub_abs_le_abs_sub ((1 + uj.re) * q.im) (-(uj.im * q.re))
        simpa [sub_neg_eq_add, abs_neg] using this
      rw [abs_mul, abs_mul, abs_of_pos (by linarith)] at h1
      nlinarith [abs_nonneg q.re]
    have hhigh : uk.re ≤ (1 + uj.re) * (1 + |q.re| + η * |q.im|) := by
      rw [hre_eq]
      have h1 : (1 + uj.re) * q.re ≤ (1 + uj.re) * |q.re| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      have h2 : -(uj.im * q.im) ≤ |uj.im| * |q.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg q.im]
    have hstep1 : η * uk.re ≤ (1 + uj.re) * (η * (1 + |q.re| + η * |q.im|)) := by
      nlinarith [hhigh, hη_pos]
    have hstep2 : η * (1 + |q.re| + η * |q.im|) < |q.im| - η * |q.re| := by
      have hη2 : η * η < 2 * η := by nlinarith [hη_pos, hη_le1]
      nlinarith [hη_mul, hη2, hqim, abs_nonneg q.re]
    have hcontra : η * uk.re < |uk.im| := by nlinarith [hlow, hstep1, hstep2]
    linarith [hzk.2]
  have hcover : ∀ z : ℂ, (∀ j : Fin 3, z ≠ e j) → z ∈ U ∨ ∃ j : Fin 3, z ∈ W j := by
    intro z hne
    by_cases hU : z ∈ U
    · exact Or.inl hU
    · right
      change ¬ ∀ j : Fin 3, -(z - e j) / v j ∈ Complex.slitPlane at hU
      push Not at hU
      obtain ⟨j, hj⟩ := hU
      refine ⟨j, ?_⟩
      simp only [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hj
      have hneg : (-(z - e j) / v j) = -((z - e j) / v j) := by ring
      rw [hneg] at hj
      have hre_nonneg : 0 ≤ ((z - e j) / v j).re := by simp at hj; linarith [hj.1]
      have him_zero : ((z - e j) / v j).im = 0 := by simp at hj; exact hj.2
      have hne0 : (z - e j) / v j ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hne j)) (hv_ne j)
      have hre_pos : 0 < ((z - e j) / v j).re := by
        rcases eq_or_lt_of_le hre_nonneg with h0 | hpos
        · exfalso; apply hne0; exact Complex.ext h0.symm him_zero
        · exact hpos
      refine ⟨hre_pos, ?_⟩
      rw [him_zero, abs_zero]
      exact mul_pos hη_pos hre_pos
  let sqv : Fin 3 → ℂ := fun j => Complex.exp ((1 / 2 : ℂ) * Complex.log (v j))
  have hsqv_sq : ∀ j, sqv j ^ 2 = v j := fun j => sq_exp_half_log (v j) (hv_ne j)
  let sq : Fin 3 → ℂ → ℂ := fun j z =>
    sqv j * Complex.exp ((1 / 2 : ℂ) * Complex.log (-(z - e j) / v j)) * Complex.I
  let sqOpp : Fin 3 → ℂ → ℂ := fun j z =>
    sqv j * Complex.exp ((1 / 2 : ℂ) * Complex.log ((z - e j) / v j))
  have hsq_sq : ∀ j z, -(z - e j) / v j ≠ 0 → (sq j z) ^ 2 = z - e j := by
    intro j z hnz
    have h1 := sq_exp_half_log (-(z - e j) / v j) hnz
    have h2 := hsqv_sq j
    have hvj : v j ≠ 0 := hv_ne j
    calc (sq j z) ^ 2
        = sqv j ^ 2 * (Complex.exp ((1 / 2 : ℂ) * Complex.log (-(z - e j) / v j))) ^ 2 * Complex.I ^ 2 := by
            simp only [sq]; ring
      _ = v j * (-(z - e j) / v j) * (-1) := by rw [h2, h1, Complex.I_sq]
      _ = z - e j := by field_simp [hvj]
  have hsqOpp_sq : ∀ j z, (z - e j) / v j ≠ 0 → (sqOpp j z) ^ 2 = z - e j := by
    intro j z hnz
    have h1 := sq_exp_half_log ((z - e j) / v j) hnz
    have h2 := hsqv_sq j
    have hvj : v j ≠ 0 := hv_ne j
    calc (sqOpp j z) ^ 2
        = sqv j ^ 2 * (Complex.exp ((1 / 2 : ℂ) * Complex.log ((z - e j) / v j))) ^ 2 := by
            simp only [sqOpp]; ring
      _ = v j * ((z - e j) / v j) := by rw [h2, h1]
      _ = z - e j := by field_simp [hvj]
  let g : ℂ → ℂ := fun z => sq 0 z * sq 1 z * sq 2 z
  let gOpp : Fin 3 → ℂ → ℂ := fun j z =>
    match j with
    | ⟨0, _⟩ => sqOpp 0 z * sq 1 z * sq 2 z
    | ⟨1, _⟩ => sq 0 z * sqOpp 1 z * sq 2 z
    | ⟨2, _⟩ => sq 0 z * sq 1 z * sqOpp 2 z
  have hg_sq : ∀ z ∈ U, g z ^ 2 = z ^ 3 + A * z + B := by
    intro z hz
    have hnz : ∀ j, -(z - e j) / v j ≠ 0 := fun j => Complex.slitPlane_ne_zero (hz j)
    rw [he_prod]
    calc g z ^ 2 = sq 0 z ^ 2 * sq 1 z ^ 2 * sq 2 z ^ 2 := by simp only [g]; ring
      _ = (z - e 0) * (z - e 1) * (z - e 2) := by
          rw [hsq_sq 0 z (hnz 0), hsq_sq 1 z (hnz 1), hsq_sq 2 z (hnz 2)]
  have hg_ne : ∀ z ∈ U, g z ≠ 0 := by
    intro z _
    have hsq : ∀ j, sq j z ≠ 0 := fun j =>
      mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero (hsq 0) (hsq 1)) (hsq 2)
  have hgOpp_sq : ∀ j, ∀ z ∈ W j, gOpp j z ^ 2 = z ^ 3 + A * z + B := by
    intro j z hz
    have hnz_self : (z - e j) / v j ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [hz.1]
    have hnz_other : ∀ k, k ≠ j → -(z - e k) / v k ≠ 0 := fun k hkj =>
      Complex.slitPlane_ne_zero (hW_slit_other j k (Ne.symm hkj) z hz)
    rw [he_prod]
    fin_cases j
    · calc gOpp 0 z ^ 2 = sqOpp 0 z ^ 2 * sq 1 z ^ 2 * sq 2 z ^ 2 := by simp only [gOpp]; ring
        _ = (z - e 0) * (z - e 1) * (z - e 2) := by
            rw [hsqOpp_sq 0 z hnz_self, hsq_sq 1 z (hnz_other 1 (by decide)),
              hsq_sq 2 z (hnz_other 2 (by decide))]
    · calc gOpp 1 z ^ 2 = sq 0 z ^ 2 * sqOpp 1 z ^ 2 * sq 2 z ^ 2 := by simp only [gOpp]; ring
        _ = (z - e 0) * (z - e 1) * (z - e 2) := by
            rw [hsq_sq 0 z (hnz_other 0 (by decide)), hsqOpp_sq 1 z hnz_self,
              hsq_sq 2 z (hnz_other 2 (by decide))]
    · calc gOpp 2 z ^ 2 = sq 0 z ^ 2 * sq 1 z ^ 2 * sqOpp 2 z ^ 2 := by simp only [gOpp]; ring
        _ = (z - e 0) * (z - e 1) * (z - e 2) := by
            rw [hsq_sq 0 z (hnz_other 0 (by decide)), hsq_sq 1 z (hnz_other 1 (by decide)),
              hsqOpp_sq 2 z hnz_self]
  have hgOpp_ne : ∀ j, ∀ z ∈ W j, gOpp j z ≠ 0 := by
    intro j z _
    have hsq : ∀ k, sq k z ≠ 0 := fun k =>
      mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) Complex.I_ne_zero
    have hsqO : ∀ k, sqOpp k z ≠ 0 := fun k =>
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    fin_cases j
    · exact mul_ne_zero (mul_ne_zero (hsqO 0) (hsq 1)) (hsq 2)
    · exact mul_ne_zero (mul_ne_zero (hsq 0) (hsqO 1)) (hsq 2)
    · exact mul_ne_zero (mul_ne_zero (hsq 0) (hsq 1)) (hsqO 2)
  have hsq_diff : ∀ j z, -(z - e j) / v j ∈ Complex.slitPlane → DifferentiableAt ℂ (sq j) z := by
    intro j z hsp
    have hlin : DifferentiableAt ℂ (fun w : ℂ => -(w - e j) / v j) z := by fun_prop
    have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log (-(w - e j) / v j)) z :=
      (hlin.hasDerivAt.clog hsp).differentiableAt
    have hexp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((1 / 2 : ℂ) * Complex.log (-(w - e j) / v j))) z :=
      ((hlog.const_mul _).hasDerivAt.cexp).differentiableAt
    exact (hexp.const_mul _).mul_const _
  have hsqOpp_diff : ∀ j z, z ∈ W j → DifferentiableAt ℂ (sqOpp j) z := by
    intro j z hz
    have hsp : (z - e j) / v j ∈ Complex.slitPlane := Or.inl hz.1
    have hlin : DifferentiableAt ℂ (fun w : ℂ => (w - e j) / v j) z := by fun_prop
    have hlog : DifferentiableAt ℂ (fun w : ℂ => Complex.log ((w - e j) / v j)) z :=
      (hlin.hasDerivAt.clog hsp).differentiableAt
    have hexp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((1 / 2 : ℂ) * Complex.log ((w - e j) / v j))) z :=
      ((hlog.const_mul _).hasDerivAt.cexp).differentiableAt
    exact hexp.const_mul _
  have hg_diff_raw : DifferentiableOn ℂ g U := fun z hz =>
    (((hsq_diff 0 z (hz 0)).mul (hsq_diff 1 z (hz 1))).mul (hsq_diff 2 z (hz 2))).differentiableWithinAt
  have hgOpp_diff_raw : ∀ j, DifferentiableOn ℂ (gOpp j) (W j) := by
    intro j z hz
    have hgd : DifferentiableAt ℂ (gOpp j) z := by
      fin_cases j
      · exact ((hsqOpp_diff 0 z hz).mul (hsq_diff 1 z (hW_slit_other 0 1 (by decide) z hz))).mul
          (hsq_diff 2 z (hW_slit_other 0 2 (by decide) z hz))
      · exact ((hsq_diff 0 z (hW_slit_other 1 0 (by decide) z hz)).mul (hsqOpp_diff 1 z hz)).mul
          (hsq_diff 2 z (hW_slit_other 1 2 (by decide) z hz))
      · exact ((hsq_diff 0 z (hW_slit_other 2 0 (by decide) z hz)).mul
          (hsq_diff 1 z (hW_slit_other 2 1 (by decide) z hz))).mul (hsqOpp_diff 2 z hz)
    exact hgd.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ (fun z => 1 / (2 * g z)) U := fun z hz =>
    (differentiableWithinAt_const 1).div ((hg_diff_raw z hz).const_mul 2) (mul_ne_zero two_ne_zero (hg_ne z hz))
  have hgOpp_diff : ∀ j, DifferentiableOn ℂ (fun z => 1 / (2 * gOpp j z)) (W j) := fun j z hz =>
    (differentiableWithinAt_const 1).div ((hgOpp_diff_raw j z hz).const_mul 2) (mul_ne_zero two_ne_zero (hgOpp_ne j z hz))
  let F : ℂ → ℂ := fun w => ∫ t in (0 : ℝ)..1, (w - z₀) * (1 / (2 * g (z₀ + (t : ℂ) * (w - z₀))))
  have hF_deriv : ∀ z ∈ U, HasDerivAt F (1 / (2 * g z)) z :=
    hasDerivAt_star_primitive hU_open hU_star hg_diff
  let cW : Fin 3 → ℂ := fun j => e j + v j
  have hcW_mem : ∀ j, cW j ∈ W j := by
    intro j
    have h1 : (cW j - e j) / v j = 1 := by
      simp only [cW, add_sub_cancel_left]; exact div_self (hv_ne j)
    refine ⟨?_, ?_⟩
    · rw [h1]; simp
    · rw [h1]; simp [hη_pos]
  have hW_star : ∀ j, ∀ z ∈ W j, ∀ t ∈ Set.Icc (0 : ℝ) 1, cW j + (t : ℂ) * (z - cW j) ∈ W j := by
    intro j z hz t ht
    have hrew : cW j + (t : ℂ) * (z - cW j) = (1 - t) • cW j + t • z := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hrew]
    exact hW_conv j (hcW_mem j) hz (by linarith [ht.2]) ht.1 (by ring)
  let G0 : Fin 3 → ℂ → ℂ := fun j w =>
    ∫ t in (0 : ℝ)..1, (w - cW j) * (1 / (2 * gOpp j (cW j + (t : ℂ) * (w - cW j))))
  have hG0_deriv : ∀ j, ∀ z ∈ W j, HasDerivAt (G0 j) (1 / (2 * gOpp j z)) z := fun j =>
    hasDerivAt_star_primitive (hW_open j) (hW_star j) (hgOpp_diff j)
  let Wp : Fin 3 → Set ℂ := fun j => {z ∈ W j | 0 < ((z - e j) / v j).im}
  let Wm : Fin 3 → Set ℂ := fun j => {z ∈ W j | ((z - e j) / v j).im < 0}
  have hWp_sub_U : ∀ j, Wp j ⊆ U := by
    intro j z hz k
    by_cases hkj : k = j
    · subst hkj; right
      have hneg : -(z - e k) / v k = -((z - e k) / v k) := by ring
      rw [hneg, Complex.neg_im]; exact neg_ne_zero.mpr (ne_of_gt hz.2)
    · exact hW_slit_other j k (Ne.symm hkj) z hz.1
  have hWm_sub_U : ∀ j, Wm j ⊆ U := by
    intro j z hz k
    by_cases hkj : k = j
    · subst hkj; right
      have hneg : -(z - e k) / v k = -((z - e k) / v k) := by ring
      rw [hneg, Complex.neg_im]; exact neg_ne_zero.mpr (ne_of_lt hz.2)
    · exact hW_slit_other j k (Ne.symm hkj) z hz.1
  have hg_eq_Wp : ∀ j, ∀ z ∈ Wp j, g z = gOpp j z := by
    intro j z hz
    have hsq_eq : sq j z = sqOpp j z := by
      simp only [sq, sqOpp]
      have hneg : -(z - e j) / v j = -((z - e j) / v j) := by ring
      rw [hneg, mul_assoc, complex_log_neg_of_im_pos _ hz.2]
    fin_cases j
    · have h0 : sq 0 z = sqOpp 0 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = sqOpp 0 z * sq 1 z * sq 2 z; rw [h0]
    · have h1 : sq 1 z = sqOpp 1 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = sq 0 z * sqOpp 1 z * sq 2 z; rw [h1]
    · have h2 : sq 2 z = sqOpp 2 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = sq 0 z * sq 1 z * sqOpp 2 z; rw [h2]
  have hg_eq_Wm : ∀ j, ∀ z ∈ Wm j, g z = -gOpp j z := by
    intro j z hz
    have hsq_eq : sq j z = -sqOpp j z := by
      simp only [sq, sqOpp]
      have hneg : -(z - e j) / v j = -((z - e j) / v j) := by ring
      rw [hneg, mul_assoc, complex_log_neg_of_im_neg _ hz.2]; ring
    fin_cases j
    · have h0 : sq 0 z = -sqOpp 0 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = -(sqOpp 0 z * sq 1 z * sq 2 z); rw [h0]; ring
    · have h1 : sq 1 z = -sqOpp 1 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = -(sq 0 z * sqOpp 1 z * sq 2 z); rw [h1]; ring
    · have h2 : sq 2 z = -sqOpp 2 z := hsq_eq
      change sq 0 z * sq 1 z * sq 2 z = -(sq 0 z * sq 1 z * sqOpp 2 z); rw [h2]; ring
  have hWp_conv : ∀ j, Convex ℝ (Wp j) := by
    intro j
    refine (hW_conv j).inter ?_
    intro x hx y hy a b ha hb hab
    change 0 < ((x - e j) / v j).im at hx
    change 0 < ((y - e j) / v j).im at hy
    have hlin := hW_lin j x y a b hab
    change 0 < ((a • x + b • y - e j) / v j).im
    rw [hlin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hy]
    · nlinarith [hx, hy]
  have hWm_conv : ∀ j, Convex ℝ (Wm j) := by
    intro j
    refine (hW_conv j).inter ?_
    intro x hx y hy a b ha hb hab
    change ((x - e j) / v j).im < 0 at hx
    change ((y - e j) / v j).im < 0 at hy
    have hlin := hW_lin j x y a b hab
    change ((a • x + b • y - e j) / v j).im < 0
    rw [hlin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | hapos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simp [hy]
    · nlinarith [hx, hy]
  let zp : Fin 3 → ℂ := fun j => e j + ((1 : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I) * v j
  let zm : Fin 3 → ℂ := fun j => e j + ((1 : ℂ) - ((η / 2 : ℝ) : ℂ) * Complex.I) * v j
  have hzp_mem : ∀ j, zp j ∈ Wp j := by
    intro j
    have h1 : (zp j - e j) / v j = (1 : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [zp, add_sub_cancel_left]; exact mul_div_cancel_right₀ _ (hv_ne j)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; simp
    · rw [h1]; simp [abs_of_pos (half_pos hη_pos)]; linarith
    · rw [h1]; simp [hη_pos]
  have hzm_mem : ∀ j, zm j ∈ Wm j := by
    intro j
    have h1 : (zm j - e j) / v j = (1 : ℂ) - ((η / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [zm, add_sub_cancel_left]; exact mul_div_cancel_right₀ _ (hv_ne j)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [h1]; simp
    · rw [h1]; simp [abs_of_pos (half_pos hη_pos)]; linarith
    · rw [h1]; simp [hη_pos]
  let cp : Fin 3 → ℂ := fun j => F (zp j) - G0 j (zp j)
  let cm : Fin 3 → ℂ := fun j => F (zm j) + G0 j (zm j)
  have hWp_const : ∀ j, ∀ z ∈ Wp j, F z - G0 j z = cp j := by
    intro j z hz
    have him : Continuous (fun w : ℂ => ((w - e j) / v j).im) := by fun_prop
    have hopen : IsOpen (Wp j) := (hW_open j).inter (isOpen_lt continuous_const him)
    have hd : ∀ w ∈ Wp j, HasDerivAt (fun x => F x - G0 j x) 0 w := by
      intro w hw
      have h1 := (hF_deriv w (hWp_sub_U j hw)).sub (hG0_deriv j w hw.1)
      rw [hg_eq_Wp j w hw, sub_self] at h1
      exact h1
    exact (hWp_conv j).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hw) (hd w hw).differentiableAt,
          (hd w hw).hasFDerivAt.fderiv]; simp)
      hz (hzp_mem j)
  have hWm_const : ∀ j, ∀ z ∈ Wm j, F z + G0 j z = cm j := by
    intro j z hz
    have him : Continuous (fun w : ℂ => ((w - e j) / v j).im) := by fun_prop
    have hopen : IsOpen (Wm j) := (hW_open j).inter (isOpen_lt him continuous_const)
    have hd : ∀ w ∈ Wm j, HasDerivAt (fun x => F x + G0 j x) 0 w := by
      intro w hw
      have h1 := (hF_deriv w (hWm_sub_U j hw)).add (hG0_deriv j w hw.1)
      rw [hg_eq_Wm j w hw] at h1
      have hzero : 1 / (2 * -gOpp j w) + 1 / (2 * gOpp j w) = 0 := by
        have hne := hgOpp_ne j w hw.1
        field_simp [hne]; ring
      rwa [hzero] at h1
    exact (hWm_conv j).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hw) (hd w hw).differentiableAt,
          (hd w hw).hasFDerivAt.fderiv]; simp)
      hz (hzm_mem j)
  let G : Fin 3 → ℂ → ℂ := fun j z => G0 j z + cp j
  let C : Fin 3 → ℂ := fun j => cm j + cp j
  refine ⟨{
    e := e, U := U, W := W, g := g, gOpp := gOpp, F := F, G := G, C := C
    he_prod := he_prod, hU_open := hU_open, hW_open := hW_open, hW_disj := hW_disj, hcover := hcover
    hg_sq := hg_sq, hg_ne := hg_ne, hg_cont := hg_diff_raw.continuousOn
    hgOpp_sq := hgOpp_sq, hgOpp_ne := hgOpp_ne, hgOpp_cont := fun j => (hgOpp_diff_raw j).continuousOn
    hF_deriv := hF_deriv
    hG_deriv := fun j z hz => (hG0_deriv j z hz).add_const (cp j)
    hoverlap := by
      intro j z ⟨hzU, hzW⟩
      have him_ne : ((z - e j) / v j).im ≠ 0 := by
        have hsp := hzU j
        have hneg : -(z - e j) / v j = -((z - e j) / v j) := by ring
        rw [hneg] at hsp
        rcases hsp with hre | him
        · simp at hre; linarith [hzW.1]
        · simp at him; exact him
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · right
        have hzm : z ∈ Wm j := ⟨hzW, hneg⟩
        exact ⟨hg_eq_Wm j z hzm, by have := hWm_const j z hzm; dsimp [G, C]; linear_combination this⟩
      · left
        have hzp : z ∈ Wp j := ⟨hzW, hpos⟩
        exact ⟨hg_eq_Wp j z hzp, by have := hWp_const j z hzp; dsimp [G]; linear_combination this⟩
  }⟩

theorem elliptic_period_lattice (A B : ℂ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∃ ω₁ ω₂ : ℂ,
      ∀ (M : ℕ) (hM : 0 < M) (a b : Fin M → ℝ → ℂ),
        (∀ i, ContinuousOn (a i) (Set.Icc 0 1) ∧ ContinuousOn (b i) (Set.Icc 0 1)) →
        (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          b i t ^ 2 = a i t ^ 3 + A * a i t + B ∧ b i t ≠ 0) →
        (∀ i, ∃ a' : ℝ → ℂ, ContinuousOn a' (Set.Icc 0 1) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (a i) (a' t) t) →
        (∀ i : Fin M,
          a i 1 = a ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩ 0 ∧
          b i 1 = b ⟨(i.1 + 1) % M, Nat.mod_lt _ hM⟩ 0) →
        ∃ m n : ℤ,
          (∑ i : Fin M, ∫ t in (0 : ℝ)..1, deriv (a i) t / (2 * b i t)) =
            (m : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
  obtain ⟨ch⟩ := exists_slit_charts A B hΔ
  refine ⟨ch.C 0 - ch.C 2, ch.C 1 - ch.C 2, ?_⟩
  intro M hM a b hcont hab hdiff hcyc
  have ha_ne_e : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin 3, a i t ≠ ch.e j := by
    intro i t ht j heq
    have h1 := (hab i t ht).1
    rw [ch.he_prod, heq] at h1
    have h0 : b i t ^ 2 = 0 := by fin_cases j <;> simpa using h1
    exact (hab i t ht).2 (sq_eq_zero_iff.mp h0)
  let chartSet : Option (Fin 3) → Set ℂ
    | none => ch.U
    | some j => ch.W j
  have hchart_open : ∀ c : Option (Fin 3), IsOpen (chartSet c) := by
    intro c; cases c with
    | none => exact ch.hU_open
    | some j => exact ch.hW_open j
  have hN_ex : ∀ i : Fin M, ∃ N : ℕ, 0 < N ∧
      ∀ k : Fin N, ∃ c : Option (Fin 3),
        ∀ t ∈ Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N), a i t ∈ chartSet c := by
    intro i
    let cov : Option (Fin 3) → Set ℝ := fun c =>
      {t : ℝ | ∃ s : Set ℝ, IsOpen s ∧ t ∈ s ∧ s ∩ Set.Icc 0 1 ⊆ a i ⁻¹' chartSet c}
    have hcov_open : ∀ c, IsOpen (cov c) := by
      intro c
      rw [isOpen_iff_forall_mem_open]
      rintro t ⟨s, hsopen, hts, hsub⟩
      exact ⟨s, fun x hx => ⟨s, hsopen, hx, hsub⟩, hsopen, hts⟩
    have hcov_sub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ c : Option (Fin 3), cov c := by
      intro t ht
      have hmem : ∃ c : Option (Fin 3), a i t ∈ chartSet c := by
        rcases ch.hcover (a i t) (ha_ne_e i t ht) with hU | ⟨j, hW⟩
        · exact ⟨none, hU⟩
        · exact ⟨some j, hW⟩
      obtain ⟨c, hc⟩ := hmem
      have hnhds : a i ⁻¹' chartSet c ∈ 𝓝[Set.Icc 0 1] t :=
        (hcont i).1 t ht ((hchart_open c).mem_nhds hc)
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
      obtain ⟨s, hs, hsub⟩ := hnhds
      obtain ⟨u, hu_sub, hu_open, htu⟩ := _root_.mem_nhds_iff.mp hs
      exact Set.mem_iUnion.mpr ⟨c, u, hu_open, htu,
        (Set.inter_subset_inter_left _ hu_sub).trans hsub⟩
    obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_sub
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := by omega
      rw [hN0] at hN; simp at hN; linarith [div_pos (two_pos : (0 : ℝ) < 2) hδpos]
    refine ⟨N, hNpos, ?_⟩
    intro k
    have hmid_mem : ((k.1 : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast k.2.le
    obtain ⟨c, hc⟩ := hleb ((k.1 : ℝ) / N) hmid_mem
    refine ⟨c, ?_⟩
    intro t ht
    have hdist : dist t ((k.1 : ℝ) / N) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      have hdiff : t - (k.1 : ℝ) / N ≤ 1 / (N : ℝ) := by
        have h1 : (((k.1 + 1 : ℕ) : ℝ) / N) - (k.1 : ℝ) / N = 1 / (N : ℝ) := by push_cast; ring
        linarith [ht.2]
      have h1N : 1 / (N : ℝ) < δ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        have h2 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδpos).mp hN
        linarith
      linarith
    obtain ⟨s, _, hts, hsub⟩ := hc hdist
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨le_trans (by positivity) ht.1, le_trans ht.2 ?_⟩
      rw [div_le_one (by positivity)]; exact_mod_cast k.2
    exact hsub ⟨hts, ht01⟩
  choose Ns hNs_pos hNs_cov using hN_ex
  let N : ℕ := ∏ i : Fin M, Ns i
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => hNs_pos i
  have hN_cov : ∀ i : Fin M, ∀ k : Fin N, ∃ c : Option (Fin 3),
      ∀ t ∈ Set.Icc ((k.1 : ℝ) / N) (((k.1 + 1 : ℕ) : ℝ) / N), a i t ∈ chartSet c := by
    intro i k
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem Ns (Finset.mem_univ i)
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq; omega
    have hk' : k.1 / q < Ns i := by
      rw [Nat.div_lt_iff_lt_mul hq_pos, ← hq]; exact k.2
    obtain ⟨c, hc⟩ := hNs_cov i ⟨k.1 / q, hk'⟩
    refine ⟨c, fun t ht => hc t ?_⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
    have hNiR : (0 : ℝ) < Ns i := by exact_mod_cast hNs_pos i
    have hNR : (N : ℝ) = (Ns i : ℝ) * (q : ℝ) := by exact_mod_cast hq
    constructor
    · refine le_trans ?_ ht.1
      rw [hNR, div_le_div_iff₀ hNiR (mul_pos hNiR hqR)]
      have hR : ((k.1 / q : ℕ) : ℝ) * (q : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast Nat.div_mul_le_self k.1 q
      nlinarith
    · refine le_trans ht.2 ?_
      rw [hNR, div_le_div_iff₀ (mul_pos hNiR hqR) hNiR]
      have : k.1 + 1 ≤ (k.1 / q + 1) * q := by
        have hlt := Nat.lt_mul_div_succ k.1 hq_pos; linarith
      have hR : ((k.1 + 1 : ℕ) : ℝ) ≤ ((k.1 / q + 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast this
      nlinarith
  choose chart hchart using hN_cov
  let K : ℕ := M * N
  have hK_pos : 0 < K := Nat.mul_pos hM hN_pos
  let idxI : Fin K → Fin M := fun idx => ⟨idx.1 / N, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact idx.2)⟩
  let idxK : Fin K → Fin N := fun idx => ⟨idx.1 % N, Nat.mod_lt _ hN_pos⟩
  let tL : Fin K → ℝ := fun idx => ((idxK idx).1 : ℝ) / N
  let tR : Fin K → ℝ := fun idx => (((idxK idx).1 + 1 : ℕ) : ℝ) / N
  have htLR_sub : ∀ idx : Fin K, Set.Icc (tL idx) (tR idx) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro idx t ht
    refine ⟨le_trans (by dsimp [tL]; positivity) ht.1, le_trans ht.2 ?_⟩
    dsimp [tR]; rw [div_le_one (by positivity)]; exact_mod_cast (idxK idx).2
  let chartG : Option (Fin 3) → ℂ → ℂ
    | none => ch.g
    | some j => ch.gOpp j
  let chartPrim : Option (Fin 3) → ℂ → ℂ
    | none => ch.F
    | some j => ch.G j
  have hchartG_sq : ∀ c z, z ∈ chartSet c → chartG c z ^ 2 = z ^ 3 + A * z + B := by
    intro c z hz; cases c with
    | none => exact ch.hg_sq z hz
    | some j => exact ch.hgOpp_sq j z hz
  have hchartG_ne : ∀ c z, z ∈ chartSet c → chartG c z ≠ 0 := by
    intro c z hz; cases c with
    | none => exact ch.hg_ne z hz
    | some j => exact ch.hgOpp_ne j z hz
  have hchartG_cont : ∀ c, ContinuousOn (chartG c) (chartSet c) := by
    intro c; cases c with
    | none => exact ch.hg_cont
    | some j => exact ch.hgOpp_cont j
  have hchartPrim_deriv : ∀ c z, z ∈ chartSet c → HasDerivAt (chartPrim c) (1 / (2 * chartG c z)) z := by
    intro c z hz; cases c with
    | none => exact ch.hF_deriv z hz
    | some j => exact ch.hG_deriv j z hz
  have hsgn_ex : ∀ idx : Fin K, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Set.Icc (tL idx) (tR idx),
        b (idxI idx) t = (s : ℂ) * chartG (chart (idxI idx) (idxK idx)) (a (idxI idx) t) := by
    intro idx
    let i := idxI idx
    let k := idxK idx
    let c := chart i k
    let q : ℝ → ℂ := fun t => b i t / chartG c (a i t)
    have hq_sq : ∀ t ∈ Set.Icc (tL idx) (tR idx), q t = 1 ∨ q t = -1 := by
      intro t ht
      have h1 := (hab i t (htLR_sub idx ht)).1
      have h2 := hchartG_sq c (a i t) (hchart i k t ht)
      have hne := hchartG_ne c (a i t) (hchart i k t ht)
      have hsq : q t ^ 2 = 1 := by
        dsimp [q]; rw [div_pow, h1, h2, div_self]
        intro h0; exact hne (sq_eq_zero_iff.mp (h2.trans h0))
      exact sq_eq_one_iff.mp hsq
    have hq_cont : ContinuousOn q (Set.Icc (tL idx) (tR idx)) :=
      ((hcont i).2.mono (htLR_sub idx)).div
        ((hchartG_cont c).comp ((hcont i).1.mono (htLR_sub idx)) (fun t ht => hchart i k t ht))
        (fun t ht => hchartG_ne c (a i t) (hchart i k t ht))
    have htL_mem : tL idx ∈ Set.Icc (tL idx) (tR idx) := by
      refine ⟨le_rfl, ?_⟩
      dsimp [tL, tR]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.le_succ _
    have hconst : ∀ t ∈ Set.Icc (tL idx) (tR idx), q t = q (tL idx) := by
      have himg := (isPreconnected_Icc (a := tL idx) (b := tR idx)).image q hq_cont
      intro t ht
      by_contra hne
      have hsep : q '' Set.Icc (tL idx) (tR idx) ⊆ Metric.ball (1 : ℂ) 1 ∪ Metric.ball (-1 : ℂ) 1 := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hq_sq x hx with hx1 | hx1
        · left; rw [hx1]; exact Metric.mem_ball_self zero_lt_one
        · right; rw [hx1]; exact Metric.mem_ball_self zero_lt_one
      have hdisj : Disjoint (Metric.ball (1 : ℂ) 1) (Metric.ball (-1 : ℂ) 1) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        have hw1' : dist (1 : ℂ) w < 1 := by rw [dist_comm]; exact hw1
        have h12 : dist (1 : ℂ) (-1 : ℂ) < 1 + 1 :=
          lt_of_le_of_lt (dist_triangle 1 w (-1)) (add_lt_add hw1' hw2)
        have hnorm : dist (1 : ℂ) (-1 : ℂ) = 2 := by rw [Complex.dist_eq]; norm_num
        linarith
      have hnon1 : (q '' Set.Icc (tL idx) (tR idx) ∩ Metric.ball (1 : ℂ) 1).Nonempty := by
        rcases hq_sq t ht with h | h
        · exact ⟨q t, ⟨t, ht, rfl⟩, by rw [h]; exact Metric.mem_ball_self zero_lt_one⟩
        · rcases hq_sq (tL idx) htL_mem with h' | h'
          · exact ⟨q (tL idx), ⟨tL idx, htL_mem, rfl⟩, by rw [h']; exact Metric.mem_ball_self zero_lt_one⟩
          · exact absurd (h.trans h'.symm) hne
      have hnon2 : (q '' Set.Icc (tL idx) (tR idx) ∩ Metric.ball (-1 : ℂ) 1).Nonempty := by
        rcases hq_sq t ht with h | h
        · rcases hq_sq (tL idx) htL_mem with h' | h'
          · exact absurd (h.trans h'.symm) hne
          · exact ⟨q (tL idx), ⟨tL idx, htL_mem, rfl⟩, by rw [h']; exact Metric.mem_ball_self zero_lt_one⟩
        · exact ⟨q t, ⟨t, ht, rfl⟩, by rw [h]; exact Metric.mem_ball_self zero_lt_one⟩
      obtain ⟨w, _, hw1, hw2⟩ := himg _ _ Metric.isOpen_ball Metric.isOpen_ball hsep hnon1 hnon2
      exact Set.disjoint_left.mp hdisj hw1 hw2
    rcases hq_sq (tL idx) htL_mem with h1 | hm1
    · refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
      have hqt : b i t / chartG c (a i t) = 1 := (hconst t ht).trans h1
      rw [div_eq_iff (hchartG_ne c (a i t) (hchart i k t ht))] at hqt; simpa using hqt
    · refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
      have hqt : b i t / chartG c (a i t) = -1 := (hconst t ht).trans hm1
      rw [div_eq_iff (hchartG_ne c (a i t) (hchart i k t ht))] at hqt; simpa using hqt
  choose sgn hsgn_pm hsgn_eq using hsgn_ex
  let valL : Fin K → ℂ := fun idx =>
    (sgn idx : ℂ) * chartPrim (chart (idxI idx) (idxK idx)) (a (idxI idx) (tL idx))
  let valR : Fin K → ℂ := fun idx =>
    (sgn idx : ℂ) * chartPrim (chart (idxI idx) (idxK idx)) (a (idxI idx) (tR idx))
  have hsub_int : ∀ idx : Fin K,
      (∫ t in (tL idx)..(tR idx), deriv (a (idxI idx)) t / (2 * b (idxI idx) t)) =
        valR idx - valL idx := by
    intro idx
    let i := idxI idx
    let k := idxK idx
    let c := chart i k
    obtain ⟨a', ha'_cont, ha'_deriv⟩ := hdiff i
    have ht_le : tL idx ≤ tR idx := by
      dsimp [tL, tR]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.le_succ _
    have hderiv_comp : ∀ t ∈ Set.uIcc (tL idx) (tR idx),
        HasDerivAt (fun s => (sgn idx : ℂ) * chartPrim c (a i s))
          (deriv (a i) t / (2 * b i t)) t := by
      intro t ht
      rw [Set.uIcc_of_le ht_le] at ht
      have ht01 := htLR_sub idx ht
      have hda := ha'_deriv t ht01
      have hdp := hchartPrim_deriv c (a i t) (hchart i k t ht)
      have hcomp := (hdp.comp t hda).const_mul (sgn idx : ℂ)
      have hval : (sgn idx : ℂ) * (1 / (2 * chartG c (a i t)) * a' t) =
          deriv (a i) t / (2 * b i t) := by
        have hbt : b i t = (sgn idx : ℂ) * chartG c (a i t) := hsgn_eq idx t ht
        rw [hda.deriv, hbt]
        have hne := hchartG_ne c (a i t) (hchart i k t ht)
        rcases hsgn_pm idx with hs | hs <;> rw [hs] <;> push_cast <;> field_simp [hne]
      rw [← hval]
      exact hcomp
    have hint : IntervalIntegrable (fun t => deriv (a i) t / (2 * b i t)) volume (tL idx) (tR idx) := by
      have hcont_d : ContinuousOn (fun t => a' t / (2 * b i t)) (Set.Icc (tL idx) (tR idx)) :=
        (ha'_cont.mono (htLR_sub idx)).div
          (continuousOn_const.mul ((hcont i).2.mono (htLR_sub idx)))
          (fun t ht => mul_ne_zero two_ne_zero (hab i t (htLR_sub idx ht)).2)
      have heq_on : Set.EqOn (fun t => deriv (a i) t / (2 * b i t)) (fun t => a' t / (2 * b i t))
          (Set.Icc (tL idx) (tR idx)) := fun t ht => by
        dsimp only; rw [(ha'_deriv t (htLR_sub idx ht)).deriv]
      exact (hcont_d.congr heq_on).intervalIntegrable_of_Icc ht_le
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp hint
  have hsum_eq : (∑ i : Fin M, ∫ t in (0 : ℝ)..1, deriv (a i) t / (2 * b i t)) =
      ∑ idx : Fin K, (valR idx - valL idx) := by
    have hsplit : ∀ i : Fin M,
        (∫ t in (0 : ℝ)..1, deriv (a i) t / (2 * b i t)) =
          ∑ k : Fin N, ∫ t in ((k.1 : ℝ) / N)..(((k.1 + 1 : ℕ) : ℝ) / N),
            deriv (a i) t / (2 * b i t) := by
      intro i
      obtain ⟨a', ha'_cont, ha'_deriv⟩ := hdiff i
      have hint_all : ∀ k : ℕ, k < N →
          IntervalIntegrable (fun t => deriv (a i) t / (2 * b i t)) volume
            ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) := by
        intro k hk
        have hsub : Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) ⊆ Set.Icc 0 1 := by
          intro t ht
          refine ⟨le_trans (by positivity) ht.1, le_trans ht.2 ?_⟩
          rw [div_le_one (by positivity)]; exact_mod_cast hk
        have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
          apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.le_succ k
        have hcont_d : ContinuousOn (fun t => a' t / (2 * b i t)) (Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :=
          (ha'_cont.mono hsub).div
            (continuousOn_const.mul ((hcont i).2.mono hsub))
            (fun t ht => mul_ne_zero two_ne_zero (hab i t (hsub ht)).2)
        have heq_on : Set.EqOn (fun t => deriv (a i) t / (2 * b i t)) (fun t => a' t / (2 * b i t))
            (Set.Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) := fun t ht => by
          dsimp only; rw [(ha'_deriv t (hsub ht)).deriv]
        exact (hcont_d.congr heq_on).intervalIntegrable_of_Icc hle
      have htel := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / N)
        (n := N) (f := fun t => deriv (a i) t / (2 * b i t)) (fun k hk => hint_all k hk)
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ t in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N),
        deriv (a i) t / (2 * b i t))]
      have h0 : ((0 : ℕ) : ℝ) / N = 0 := by simp
      have h1 : ((N : ℕ) : ℝ) / N = 1 := div_self (by positivity)
      rw [h0, h1] at htel
      exact htel.symm
    simp_rw [hsplit]
    let eMN : Fin M × Fin N ≃ Fin K :=
      { toFun := fun p => ⟨p.1.1 * N + p.2.1, by
          have h1 : p.1.1 * N + p.2.1 < p.1.1 * N + N := Nat.add_lt_add_left p.2.2 _
          have h2 : (p.1.1 + 1) * N ≤ M * N := Nat.mul_le_mul_right N p.1.2
          rw [add_mul, one_mul] at h2
          omega⟩
        invFun := fun idx => (idxI idx, idxK idx)
        left_inv := fun ⟨i, k⟩ => by
          ext <;> dsimp [idxI, idxK]
          · rw [mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt k.2, add_zero]
          · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
        right_inv := fun idx => by
          ext; dsimp [idxI, idxK]; rw [mul_comm, Nat.div_add_mod] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eMN _ _ fun p => ?_
    have hI : idxI (eMN p) = p.1 := by
      ext; dsimp [idxI, eMN]; rw [mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt p.2.2, add_zero]
    have hK' : idxK (eMN p) = p.2 := by
      ext; dsimp [idxK, eMN]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
    have hsub := hsub_int (eMN p)
    dsimp [tL, tR] at hsub
    rw [hI, hK'] at hsub
    exact hsub
  rw [hsum_eq]
  apply cyclic_telescoping hK_pos ch.C sgn valL valR
  intro idx
  let j : Fin K := ⟨(idx.1 + 1) % K, Nat.mod_lt _ hK_pos⟩
  have hend_ab : a (idxI idx) (tR idx) = a (idxI j) (tL j) ∧
      b (idxI idx) (tR idx) = b (idxI j) (tL j) := by
    by_cases hk : (idxK idx).1 + 1 < N
    · have hlt : idx.1 + 1 < K := by
        have hdm := Nat.div_add_mod idx.1 N
        have hdiv_lt : idx.1 / N < M := (idxI idx).2
        have h2 : (idx.1 / N + 1) * N ≤ M * N := Nat.mul_le_mul_right N hdiv_lt
        rw [add_mul, one_mul] at h2
        have hk_lt : idx.1 % N + 1 < N := hk
        dsimp [K]
        nlinarith
      have hj1 : j.1 = idx.1 + 1 := Nat.mod_eq_of_lt hlt
      have hI : idxI j = idxI idx := by
        ext; dsimp [idxI]; rw [hj1]
        have h1 : idx.1 = N * (idx.1 / N) + idx.1 % N := (Nat.div_add_mod idx.1 N).symm
        have h2 : idx.1 + 1 = N * (idx.1 / N) + (idx.1 % N + 1) := by omega
        rw [h2, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hk, add_zero]
      have hK' : (idxK j).1 = (idxK idx).1 + 1 := by
        dsimp [idxK]; rw [hj1]
        have h1 : idx.1 = N * (idx.1 / N) + idx.1 % N := (Nat.div_add_mod idx.1 N).symm
        have h2 : idx.1 + 1 = N * (idx.1 / N) + (idx.1 % N + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      rw [hI]; dsimp [tR, tL]; rw [hK']; exact ⟨rfl, rfl⟩
    · have hk' : (idxK idx).1 + 1 = N := by have := (idxK idx).2; omega
      have htR1 : tR idx = 1 := by dsimp [tR]; rw [hk']; exact div_self (by positivity)
      have hj_div : idxI j = ⟨((idxI idx).1 + 1) % M, Nat.mod_lt _ hM⟩ ∧ (idxK j).1 = 0 := by
        have h1 : idx.1 + 1 = ((idxI idx).1 + 1) * N := by
          have hdm := Nat.div_add_mod idx.1 N
          dsimp [idxI, idxK] at *; nlinarith
        by_cases hi : (idxI idx).1 + 1 < M
        · have hlt : idx.1 + 1 < K := by
            rw [h1]; exact Nat.mul_lt_mul_of_pos_right hi hN_pos
          have hj1 : j.1 = ((idxI idx).1 + 1) * N := by rw [← h1]; exact Nat.mod_eq_of_lt hlt
          constructor
          · ext; dsimp [idxI]; rw [hj1, Nat.mul_div_cancel _ hN_pos, Nat.mod_eq_of_lt hi]
          · dsimp [idxK]; rw [hj1, Nat.mul_mod_left]
        · have hi' : (idxI idx).1 + 1 = M := by have := (idxI idx).2; omega
          have hj1 : j.1 = 0 := by dsimp [j, K]; rw [h1, hi', Nat.mod_self]
          constructor
          · ext; dsimp [idxI]; rw [hj1, Nat.zero_div, hi', Nat.mod_self]
          · dsimp [idxK]; rw [hj1, Nat.zero_mod]
      rw [htR1, hj_div.1]; dsimp [tL]; rw [hj_div.2, Nat.cast_zero, zero_div]
      exact hcyc (idxI idx)
  set z := a (idxI idx) (tR idx) with hz_def
  have htR_mem : tR idx ∈ Set.Icc (tL idx) (tR idx) := by
    refine ⟨?_, le_rfl⟩
    dsimp [tL, tR]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.le_succ _
  have htL_mem : tL j ∈ Set.Icc (tL j) (tR j) := by
    refine ⟨le_rfl, ?_⟩
    dsimp [tL, tR]; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast Nat.le_succ _
  have hz1 : z ∈ chartSet (chart (idxI idx) (idxK idx)) := hchart (idxI idx) (idxK idx) (tR idx) htR_mem
  have hz2 : z ∈ chartSet (chart (idxI j) (idxK j)) := by
    rw [hend_ab.1]; exact hchart (idxI j) (idxK j) (tL j) htL_mem
  have hb_eq : (sgn idx : ℂ) * chartG (chart (idxI idx) (idxK idx)) z =
      (sgn j : ℂ) * chartG (chart (idxI j) (idxK j)) z := by
    have h1 := hsgn_eq idx (tR idx) htR_mem
    have h2 := hsgn_eq j (tL j) htL_mem
    rw [← hend_ab.1, ← hend_ab.2] at h2
    exact h1.symm.trans h2
  have hval_eq : valR idx = (sgn idx : ℂ) * chartPrim (chart (idxI idx) (idxK idx)) z ∧
      valL j = (sgn j : ℂ) * chartPrim (chart (idxI j) (idxK j)) z := by
    refine ⟨rfl, ?_⟩
    dsimp [valL]; rw [← hend_ab.1]
  dsimp only
  rw [hval_eq.1, hval_eq.2]
  cases hc1 : chart (idxI idx) (idxK idx) with
  | none =>
    rw [hc1] at hb_eq hz1
    cases hc2 : chart (idxI j) (idxK j) with
    | none =>
      rw [hc2] at hb_eq
      have hsg : sgn j = sgn idx := by
        have hC : (sgn idx : ℂ) = (sgn j : ℂ) := mul_right_cancel₀ (ch.hg_ne z hz1) hb_eq
        exact_mod_cast hC.symm
      left; exact ⟨hsg, by simp [hsg]⟩
    | some r =>
      rw [hc2] at hb_eq hz2
      rcases ch.hoverlap r z ⟨hz1, hz2⟩ with ⟨hgg, hFG⟩ | ⟨hgg, hFG⟩
      · have hsg : sgn j = sgn idx := by
          change (sgn idx : ℂ) * ch.g z = (sgn j : ℂ) * ch.gOpp r z at hb_eq
          rw [hgg] at hb_eq
          have hC : (sgn idx : ℂ) = (sgn j : ℂ) := mul_right_cancel₀ (ch.hgOpp_ne r z hz2) hb_eq
          exact_mod_cast hC.symm
        left; refine ⟨hsg, ?_⟩
        change (sgn idx : ℂ) * ch.F z = (sgn j : ℂ) * ch.G r z
        rw [hsg, hFG]
      · have hsg : sgn j = -sgn idx := by
          change (sgn idx : ℂ) * ch.g z = (sgn j : ℂ) * ch.gOpp r z at hb_eq
          rw [hgg] at hb_eq
          have hC : -(sgn idx : ℂ) = (sgn j : ℂ) :=
            mul_right_cancel₀ (ch.hgOpp_ne r z hz2) (by linear_combination hb_eq)
          exact_mod_cast hC.symm
        right; refine ⟨r, hsg, ?_⟩
        change (sgn idx : ℂ) * ch.F z - (sgn j : ℂ) * ch.G r z = (sgn idx : ℂ) * ch.C r
        rw [hsg]; push_cast; linear_combination (sgn idx : ℂ) * hFG
  | some r =>
    rw [hc1] at hb_eq hz1
    cases hc2 : chart (idxI j) (idxK j) with
    | none =>
      rw [hc2] at hb_eq hz2
      rcases ch.hoverlap r z ⟨hz2, hz1⟩ with ⟨hgg, hFG⟩ | ⟨hgg, hFG⟩
      · have hsg : sgn j = sgn idx := by
          change (sgn idx : ℂ) * ch.gOpp r z = (sgn j : ℂ) * ch.g z at hb_eq
          rw [hgg] at hb_eq
          have hC : (sgn idx : ℂ) = (sgn j : ℂ) := mul_right_cancel₀ (ch.hgOpp_ne r z hz1) hb_eq
          exact_mod_cast hC.symm
        left; refine ⟨hsg, ?_⟩
        change (sgn idx : ℂ) * ch.G r z = (sgn j : ℂ) * ch.F z
        rw [hsg, hFG]
      · have hsg : sgn j = -sgn idx := by
          change (sgn idx : ℂ) * ch.gOpp r z = (sgn j : ℂ) * ch.g z at hb_eq
          rw [hgg] at hb_eq
          have hC : (sgn idx : ℂ) = -(sgn j : ℂ) :=
            mul_right_cancel₀ (ch.hgOpp_ne r z hz1) (by linear_combination hb_eq)
          have hZ : sgn idx = -sgn j := by exact_mod_cast hC
          omega
        right; refine ⟨r, hsg, ?_⟩
        change (sgn idx : ℂ) * ch.G r z - (sgn j : ℂ) * ch.F z = (sgn idx : ℂ) * ch.C r
        rw [hsg]; push_cast; linear_combination (sgn idx : ℂ) * hFG
    | some r' =>
      rw [hc2] at hb_eq hz2
      have hrr' : r = r' := by
        by_contra hne; exact Set.disjoint_left.mp (ch.hW_disj r r' hne) hz1 hz2
      subst hrr'
      have hsg : sgn j = sgn idx := by
        change (sgn idx : ℂ) * ch.gOpp r z = (sgn j : ℂ) * ch.gOpp r z at hb_eq
        have hC : (sgn idx : ℂ) = (sgn j : ℂ) := mul_right_cancel₀ (ch.hgOpp_ne r z hz1) hb_eq
        exact_mod_cast hC.symm
      left; exact ⟨hsg, by simp [hsg]⟩

end MSE3043380_M3

namespace MSE3043380_M4

open Complex Topology Filter Set Metric MeasureTheory intervalIntegral

noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma zeta5_isPrim : IsPrimitiveRoot zeta5 5 := by
  simpa [zeta5, mul_div_assoc] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := zeta5_isPrim.pow_eq_one

lemma zeta5_ne_zero : zeta5 ≠ 0 := Complex.exp_ne_zero _

lemma zeta5_pow_ne_one (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : zeta5 ^ k ≠ 1 := by
  intro h
  have hdvd : 5 ∣ k := zeta5_isPrim.dvd_of_pow_eq_one k h
  omega

def pIdx : Fin 6 → ℕ := ![0, 1, 0, 2, 1, 0]
def qIdx : Fin 6 → ℕ := ![0, 0, 1, 0, 1, 2]

lemma pIdx_le_two (m : Fin 6) : pIdx m ≤ 2 := by fin_cases m <;> decide
lemma qIdx_le_two (m : Fin 6) : qIdx m ≤ 2 := by fin_cases m <;> decide

noncomputable def fifthRoot (w : ℂ) : ℂ := Complex.exp ((1 / 5 : ℂ) * Complex.log w)

lemma fifthRoot_pow_five {w : ℂ} (hw : w ≠ 0) : fifthRoot w ^ 5 = w := by
  dsimp [fifthRoot]
  rw [← Complex.exp_nat_mul]
  have h : (5 : ℂ) * ((1 / 5 : ℂ) * Complex.log w) = Complex.log w := by ring
  simpa [h] using Complex.exp_log hw

lemma fifthRoot_ne_zero (w : ℂ) : fifthRoot w ≠ 0 := Complex.exp_ne_zero _

lemma hasDerivAt_fifthRoot {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hsp : u t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => fifthRoot (u s)) ((1 / 5 : ℂ) * (u' / u t) * fifthRoot (u t)) t := by
  have hlog : HasDerivAt (fun s => Complex.log (u s)) ((u t)⁻¹ * u') t :=
    (Complex.hasDerivAt_log hsp).comp t hu
  have hmul : HasDerivAt (fun s => (1 / 5 : ℂ) * Complex.log (u s)) ((1 / 5 : ℂ) * ((u t)⁻¹ * u')) t :=
    hlog.const_mul (1 / 5 : ℂ)
  have hexp : HasDerivAt (fun s => Complex.exp ((1 / 5 : ℂ) * Complex.log (u s)))
      (Complex.exp ((1 / 5 : ℂ) * Complex.log (u t)) * ((1 / 5 : ℂ) * ((u t)⁻¹ * u'))) t :=
    hmul.cexp
  have hval : Complex.exp ((1 / 5 : ℂ) * Complex.log (u t)) * ((1 / 5 : ℂ) * ((u t)⁻¹ * u')) =
      (1 / 5 : ℂ) * (u' / u t) * fifthRoot (u t) := by
    dsimp [fifthRoot]; rw [div_eq_inv_mul]; ring
  rw [← hval]
  exact hexp

lemma fifthRoot_integrand_eq (p q : ℕ) {u u' : ℂ} (hu : u ≠ 0) :
    fifthRoot u ^ p * fifthRoot (1 - u) ^ q *
      (((1 / 5 : ℂ) * (u' / u) * fifthRoot u) / fifthRoot (1 - u) ^ 4) =
    (u' / 5) * Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log u) *
      Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - u)) := by
  have h5u : Complex.exp (Complex.log u) = u := Complex.exp_log hu
  dsimp [fifthRoot]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hdiv : ∀ a : ℂ, Complex.exp a / u = Complex.exp (a - Complex.log u) := fun a => by
    rw [Complex.exp_sub, h5u]
  have he1 : Complex.exp ((p : ℂ) * ((1 / 5 : ℂ) * Complex.log u)) *
      Complex.exp ((1 / 5 : ℂ) * Complex.log u) / u =
      Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log u) := by
    rw [← Complex.exp_add, hdiv]
    congr 1; ring
  have he2 : Complex.exp ((q : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))) /
      Complex.exp ((4 : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))) =
      Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - u)) := by
    rw [← Complex.exp_sub]
    congr 1; ring
  have hnz1 : Complex.exp ((4 : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp ((p : ℂ) * ((1 / 5 : ℂ) * Complex.log u)) *
        Complex.exp ((q : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))) *
        ((1 / 5 : ℂ) * (u' / u) * Complex.exp ((1 / 5 : ℂ) * Complex.log u) /
          Complex.exp ((4 : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))))
      = (u' / 5) *
          (Complex.exp ((p : ℂ) * ((1 / 5 : ℂ) * Complex.log u)) *
            Complex.exp ((1 / 5 : ℂ) * Complex.log u) / u) *
          (Complex.exp ((q : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u))) /
            Complex.exp ((4 : ℂ) * ((1 / 5 : ℂ) * Complex.log (1 - u)))) := by
          field_simp [hu, hnz1]
    _ = (u' / 5) * Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log u) *
          Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - u)) := by
          rw [he1, he2]

lemma norm_fifthRoot_eq (w : ℂ) :
    ‖fifthRoot w‖ = Real.exp ((1 / 5 : ℝ) * Real.log ‖w‖) := by
  dsimp [fifthRoot]
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.log_re]

lemma norm_fifthRoot_ge_half {w : ℂ} (hw : 3 / 4 ≤ ‖w‖) : (1 / 2 : ℝ) ≤ ‖fifthRoot w‖ := by
  rw [norm_fifthRoot_eq w]
  have h1 : (1 / 2 : ℝ) ^ 5 ≤ ‖w‖ := by norm_num; linarith
  have hlog : Real.log ((1 / 2 : ℝ) ^ 5) ≤ Real.log ‖w‖ :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h2 : Real.log (1 / 2 : ℝ) ≤ (1 / 5 : ℝ) * Real.log ‖w‖ := by linarith
  calc (1 / 2 : ℝ) = Real.exp (Real.log (1 / 2 : ℝ)) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp ((1 / 5 : ℝ) * Real.log ‖w‖) := Real.exp_le_exp.mpr h2

lemma norm_fifthRoot_le_two {w : ℂ} (hw : ‖w‖ ≤ 2) (hw0 : w ≠ 0) : ‖fifthRoot w‖ ≤ 2 := by
  rw [norm_fifthRoot_eq w]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1 : ‖w‖ ≤ (2 : ℝ) ^ 5 := by norm_num; linarith
  have hlog : Real.log ‖w‖ ≤ Real.log ((2 : ℝ) ^ 5) := Real.log_le_log hpos h1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h2 : (1 / 5 : ℝ) * Real.log ‖w‖ ≤ Real.log 2 := by linarith
  calc Real.exp ((1 / 5 : ℝ) * Real.log ‖w‖) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h2
    _ = 2 := Real.exp_log two_pos

lemma exp_fifth_log_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) (hk : k ≤ 2) :
    1 ≤ Real.exp ((((k : ℝ) - 4) / 5) * Real.log r) := by
  apply Real.one_le_exp
  apply mul_nonneg_of_nonpos_of_nonpos
  · have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    linarith
  · exact Real.log_nonpos hr0.le hr1

-- Parametrized path pieces for r, s in (0, 1/4)
noncomputable def segL (r s t : ℝ) : ℂ :=
  ((1 / 2 : ℂ) + (s : ℂ) * I) + (t : ℂ) * ((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I))

noncomputable def segR (r s t : ℝ) : ℂ :=
  ((1 / 2 : ℂ) + (s : ℂ) * I) + (t : ℂ) * (((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I))

noncomputable def circ0_x (r t : ℝ) : ℂ :=
  Complex.exp ((1 / 5 : ℂ) * (Real.log r : ℂ) + (2 * Real.pi * (t : ℂ) / 5) * I)

noncomputable def circ0_y (r t : ℝ) : ℂ :=
  fifthRoot (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))

noncomputable def circ1_x (r t : ℝ) : ℂ := circ0_y r t

noncomputable def circ1_y (r t : ℝ) : ℂ := circ0_x r t

lemma segL_re (r s t : ℝ) : (segL r s t).re = 1 / 2 + t * (r - 1 / 2) := by
  simp [segL]

lemma segL_im (r s t : ℝ) : (segL r s t).im = (1 - t) * s := by
  simp [segL]; ring

lemma segR_re (r s t : ℝ) : (segR r s t).re = 1 / 2 + t * (1 / 2 - r) := by
  simp only [segR, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.div_ofNat_re,
    mul_zero, zero_mul, sub_zero, add_zero]
  ring

lemma segR_im (r s t : ℝ) : (segR r s t).im = (1 - t) * s := by
  simp [segR]; ring

lemma segL_slit {r s t : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segL r s t ∈ Complex.slitPlane ∧ 1 - segL r s t ∈ Complex.slitPlane := by
  constructor
  · left; rw [segL_re]; nlinarith [ht.1, ht.2]
  · left; simp only [Complex.sub_re, Complex.one_re]; rw [segL_re]; nlinarith [ht.1, ht.2]

lemma segR_slit {r s t : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    segR r s t ∈ Complex.slitPlane ∧ 1 - segR r s t ∈ Complex.slitPlane := by
  constructor
  · left; rw [segR_re]; nlinarith [ht.1, ht.2]
  · left; simp only [Complex.sub_re, Complex.one_re]; rw [segR_re]; nlinarith [ht.1, ht.2]

lemma one_sub_circ_re {r t : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    3 / 4 ≤ (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)).re := by
  have hnorm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h1 : Complex.exp (2 * Real.pi * (t : ℂ) * I) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      push_cast; ring_nf
    rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hle : ((r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)).re ≤ r :=
    (Complex.re_le_norm _).trans hnorm.le
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma one_sub_circ_slit {r t : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I) ∈ Complex.slitPlane :=
  Or.inl (by linarith [one_sub_circ_re hr0 hr4 (t := t)])

lemma one_sub_circ_norm_bounds {r t : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) :
    3 / 4 ≤ ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ ∧
    ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ ≤ 2 := by
  have hnorm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    have h1 : Complex.exp (2 * Real.pi * (t : ℂ) * I) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
      push_cast; ring_nf
    rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  constructor
  · exact (one_sub_circ_re hr0 hr4).trans (Complex.re_le_norm _)
  · calc ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖
        ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ := norm_sub_le _ _
      _ = 1 + r := by rw [norm_one, hnorm]
      _ ≤ 2 := by linarith

lemma circ0_x_pow_five {r : ℝ} (hr0 : 0 < r) (t : ℝ) :
    circ0_x r t ^ 5 = (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I) := by
  dsimp [circ0_x]
  rw [← Complex.exp_nat_mul]
  have h1 : ((5 : ℕ) : ℂ) * ((1 / 5 : ℂ) * (Real.log r : ℂ) + (2 * Real.pi * (t : ℂ) / 5) * I) =
      (Real.log r : ℂ) + 2 * Real.pi * (t : ℂ) * I := by push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]

lemma circ0_x_norm (r t : ℝ) :
    ‖circ0_x r t‖ = Real.exp ((1 / 5 : ℝ) * Real.log r) := by
  dsimp [circ0_x]
  rw [Complex.norm_exp]
  congr 1
  simp

lemma circ0_x_endpoints {r : ℝ} (hr0 : 0 < r) :
    circ0_x r 0 = fifthRoot (r : ℂ) ∧ circ0_x r 1 = zeta5 * fifthRoot (r : ℂ) := by
  have hlog : Complex.log (r : ℂ) = (Real.log r : ℂ) := (Complex.ofReal_log hr0.le).symm
  constructor
  · simp [circ0_x, fifthRoot, hlog]
  · simp only [circ0_x, zeta5, fifthRoot, hlog, Complex.ofReal_one, mul_one]
    rw [← Complex.exp_add]
    congr 1; ring

lemma circ0_y_endpoints (r : ℝ) :
    circ0_y r 0 = fifthRoot (1 - (r : ℂ)) ∧ circ0_y r 1 = fifthRoot (1 - (r : ℂ)) := by
  constructor
  · simp [circ0_y]
  · simp [circ0_y]

lemma hasDerivAt_circ0_x (r t : ℝ) :
    HasDerivAt (circ0_x r) ((2 * Real.pi * I / 5) * circ0_x r t) t := by
  have hlin : HasDerivAt (fun s : ℝ => (1 / 5 : ℂ) * (Real.log r : ℂ) + (2 * Real.pi * (s : ℂ) / 5) * I)
      (2 * Real.pi * I / 5) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (2 * Real.pi * I / 5) * (s : ℂ)) (2 * Real.pi * I / 5) t := by
      simpa using h1.const_mul (2 * Real.pi * I / 5)
    have h3 := h2.const_add ((1 / 5 : ℂ) * (Real.log r : ℂ))
    have heq : (fun s : ℝ => (1 / 5 : ℂ) * (Real.log r : ℂ) + (2 * Real.pi * I / 5) * (s : ℂ)) =
        (fun s : ℝ => (1 / 5 : ℂ) * (Real.log r : ℂ) + (2 * Real.pi * (s : ℂ) / 5) * I) := by
      funext s; ring
    rwa [heq] at h3
  have hexp := hlin.cexp
  have hval : circ0_x r t * (2 * Real.pi * I / 5) = (2 * Real.pi * I / 5) * circ0_x r t := by ring
  rw [← hval]
  exact hexp

lemma hasDerivAt_circ1_x {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (t : ℝ) :
    HasDerivAt (circ1_x r)
      (-(2 * Real.pi * I / 5) * (circ1_y r t ^ 5 / circ1_x r t ^ 4)) t := by
  have hu : HasDerivAt (fun s : ℝ => 1 - (r : ℂ) * Complex.exp (2 * Real.pi * (s : ℂ) * I))
      (-(2 * Real.pi * I * ((r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)))) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (2 * Real.pi * I) * (s : ℂ)) (2 * Real.pi * I) t := by
      simpa using h1.const_mul (2 * Real.pi * I)
    have heq1 : (fun s : ℝ => (2 * Real.pi * I) * (s : ℂ)) = fun s : ℝ => 2 * Real.pi * (s : ℂ) * I := by
      funext s; ring
    rw [heq1] at h2
    have h3 := (h2.cexp.const_mul (r : ℂ)).const_sub 1
    have hval : -((r : ℂ) * (Complex.exp (2 * Real.pi * (t : ℂ) * I) * (2 * Real.pi * I))) =
        -(2 * Real.pi * I * ((r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))) := by ring
    rwa [hval] at h3
  have hd := hasDerivAt_fifthRoot hu (one_sub_circ_slit hr0 hr4)
  have h5x : circ1_x r t ^ 5 = 1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I) :=
    fifthRoot_pow_five (Complex.slitPlane_ne_zero (one_sub_circ_slit hr0 hr4))
  have h5y : circ1_y r t ^ 5 = (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I) :=
    circ0_x_pow_five hr0 t
  have hnzx : circ1_x r t ≠ 0 := fifthRoot_ne_zero _
  have hval : (1 / 5 : ℂ) * (-(2 * Real.pi * I * ((r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))) /
      (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))) *
      fifthRoot (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)) =
      -(2 * Real.pi * I / 5) * (circ1_y r t ^ 5 / circ1_x r t ^ 4) := by
    change (1 / 5 : ℂ) * (-(2 * Real.pi * I * ((r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))) /
      (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))) * circ1_x r t = _
    rw [← h5x, ← h5y]
    field_simp [hnzx]
  rw [← hval]
  exact hd

-- Norm bounds for circle integrals
lemma norm_circ0_integral_le {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) (hq : q ≤ 2) :
    ‖∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q *
      (deriv (circ0_x r) t / circ0_y r t ^ 4)‖ ≤
    100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4)‖ ≤
      100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by
    intro t _
    rw [(hasDerivAt_circ0_x r t).deriv]
    have hny_lo : (1 / 2 : ℝ) ≤ ‖circ0_y r t‖ :=
      norm_fifthRoot_ge_half (one_sub_circ_norm_bounds hr0 hr4).1
    have hny_hi : ‖circ0_y r t‖ ≤ 2 :=
      norm_fifthRoot_le_two (one_sub_circ_norm_bounds hr0 hr4).2
        (Complex.slitPlane_ne_zero (one_sub_circ_slit hr0 hr4))
    have hnx : ‖circ0_x r t‖ = Real.exp ((1 / 5 : ℝ) * Real.log r) := circ0_x_norm r t
    have hnx_le1 : ‖circ0_x r t‖ ≤ 1 := by
      rw [hnx]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hr0.le (by linarith)))
    have hnx_p : ‖circ0_x r t‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) hnx_le1
    have hny_q : ‖circ0_y r t‖ ^ q ≤ 4 := by
      calc ‖circ0_y r t‖ ^ q ≤ 2 ^ q := pow_le_pow_left₀ (norm_nonneg _) hny_hi q
        _ ≤ 2 ^ 2 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hq
        _ = 4 := by norm_num
    have hny_inv : ‖circ0_y r t‖ ^ 4 ≥ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hny_lo 4
    have h2pi : ‖(2 * Real.pi * I / 5 : ℂ)‖ ≤ 3 / 2 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
      linarith
    have hrew : circ0_x r t ^ p * circ0_y r t ^ q * ((2 * Real.pi * I / 5) * circ0_x r t / circ0_y r t ^ 4) =
        (2 * Real.pi * I / 5) * circ0_x r t ^ p * circ0_x r t * circ0_y r t ^ q / circ0_y r t ^ 4 := by ring
    rw [hrew, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hnum : ‖(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ0_x r t‖ ^ p * ‖circ0_x r t‖ * ‖circ0_y r t‖ ^ q ≤
        (3 / 2) * 1 * ‖circ0_x r t‖ * 4 := by
      have h1 : ‖(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ0_x r t‖ ^ p ≤ (3 / 2) * 1 :=
        mul_le_mul h2pi hnx_p (pow_nonneg (norm_nonneg _) _) (by norm_num)
      have h2 : ‖(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ0_x r t‖ ^ p * ‖circ0_x r t‖ ≤
          (3 / 2) * 1 * ‖circ0_x r t‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      exact mul_le_mul h2 hny_q (pow_nonneg (norm_nonneg _) _) (by positivity)
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ 4 := by positivity
    calc ‖(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ0_x r t‖ ^ p * ‖circ0_x r t‖ * ‖circ0_y r t‖ ^ q / ‖circ0_y r t‖ ^ 4
        ≤ ((3 / 2) * 1 * ‖circ0_x r t‖ * 4) / ((1 / 2 : ℝ) ^ 4) :=
          div_le_div₀ (by positivity) hnum hden_pos hny_inv
      _ = 96 * ‖circ0_x r t‖ := by ring
      _ ≤ 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by rw [hnx]; linarith [Real.exp_pos ((1 / 5 : ℝ) * Real.log r)]
  calc ‖∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4)‖
      ≤ 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by norm_num

lemma norm_circ1_integral_le {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) (hp : p ≤ 2) :
    ‖∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q *
      (deriv (circ1_x r) t / circ1_y r t ^ 4)‖ ≤
    100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4)‖ ≤
      100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by
    intro t _
    rw [(hasDerivAt_circ1_x hr0 hr4 t).deriv]
    have hnx_lo : (1 / 2 : ℝ) ≤ ‖circ1_x r t‖ :=
      norm_fifthRoot_ge_half (one_sub_circ_norm_bounds hr0 hr4).1
    have hnx_hi : ‖circ1_x r t‖ ≤ 2 :=
      norm_fifthRoot_le_two (one_sub_circ_norm_bounds hr0 hr4).2
        (Complex.slitPlane_ne_zero (one_sub_circ_slit hr0 hr4))
    have hny : ‖circ1_y r t‖ = Real.exp ((1 / 5 : ℝ) * Real.log r) := circ0_x_norm r t
    have hny_le1 : ‖circ1_y r t‖ ≤ 1 := by
      rw [hny]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hr0.le (by linarith)))
    have hny_q : ‖circ1_y r t‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) hny_le1
    have hnx_p : ‖circ1_x r t‖ ^ p ≤ 4 := by
      calc ‖circ1_x r t‖ ^ p ≤ 2 ^ p := pow_le_pow_left₀ (norm_nonneg _) hnx_hi p
        _ ≤ 2 ^ 2 := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hp
        _ = 4 := by norm_num
    have hnx_inv : ‖circ1_x r t‖ ^ 4 ≥ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hnx_lo 4
    have h2pi : ‖-(2 * Real.pi * I / 5 : ℂ)‖ ≤ 3 / 2 := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
      linarith
    have hny0 : circ1_y r t ≠ 0 := Complex.exp_ne_zero _
    have hnx0 : circ1_x r t ≠ 0 := fifthRoot_ne_zero _
    have hrew : circ1_x r t ^ p * circ1_y r t ^ q *
        ((-(2 * Real.pi * I / 5) * (circ1_y r t ^ 5 / circ1_x r t ^ 4)) / circ1_y r t ^ 4) =
        (-(2 * Real.pi * I / 5)) * circ1_x r t ^ p * circ1_y r t ^ q * circ1_y r t / circ1_x r t ^ 4 := by
      field_simp [hny0, hnx0]
    rw [hrew, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hnum : ‖-(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ1_x r t‖ ^ p * ‖circ1_y r t‖ ^ q * ‖circ1_y r t‖ ≤
        (3 / 2) * 4 * 1 * ‖circ1_y r t‖ := by
      have h1 : ‖-(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ1_x r t‖ ^ p ≤ (3 / 2) * 4 :=
        mul_le_mul h2pi hnx_p (pow_nonneg (norm_nonneg _) _) (by norm_num)
      have h2 : ‖-(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ1_x r t‖ ^ p * ‖circ1_y r t‖ ^ q ≤
          (3 / 2) * 4 * 1 :=
        mul_le_mul h1 hny_q (pow_nonneg (norm_nonneg _) _) (by norm_num)
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hden_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ 4 := by positivity
    calc ‖-(2 * Real.pi * I / 5 : ℂ)‖ * ‖circ1_x r t‖ ^ p * ‖circ1_y r t‖ ^ q * ‖circ1_y r t‖ / ‖circ1_x r t‖ ^ 4
        ≤ ((3 / 2) * 4 * 1 * ‖circ1_y r t‖) / ((1 / 2 : ℝ) ^ 4) :=
          div_le_div₀ (by positivity) hnum hden_pos hnx_inv
      _ = 96 * ‖circ1_y r t‖ := by ring
      _ ≤ 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by rw [hny]; linarith [Real.exp_pos ((1 / 5 : ℝ) * Real.log r)]
  calc ‖∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4)‖
      ≤ 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 100 * Real.exp ((1 / 5 : ℝ) * Real.log r) := by norm_num

-- Straight segment integrals and continuity at s = 0
noncomputable def segL_int (r s : ℝ) (p q : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    fifthRoot (segL r s t) ^ p * fifthRoot (1 - segL r s t) ^ q *
      (deriv (fun u => fifthRoot (segL r s u)) t / fifthRoot (1 - segL r s t) ^ 4)

noncomputable def segR_int (r s : ℝ) (p q : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    fifthRoot (segR r s t) ^ p * fifthRoot (1 - segR r s t) ^ q *
      (deriv (fun u => fifthRoot (segR r s u)) t / fifthRoot (1 - segR r s t) ^ 4)

lemma hasDerivAt_segL (r s t : ℝ) :
    HasDerivAt (segL r s) ((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
  have h2 := (h1.mul_const ((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I))).const_add ((1 / 2 : ℂ) + (s : ℂ) * I)
  rw [one_mul] at h2
  exact h2

lemma hasDerivAt_segR (r s t : ℝ) :
    HasDerivAt (segR r s) (((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
  have h2 := (h1.mul_const (((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I))).const_add ((1 / 2 : ℂ) + (s : ℂ) * I)
  rw [one_mul] at h2
  exact h2

lemma segL_int_eq {r s : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) :
    segL_int r s p q =
    ∫ t in (0 : ℝ)..1,
      (((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / 5) *
        Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segL r s t)) *
        Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segL r s t)) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hsp := segL_slit (s := s) hr0 hr4 ht
  have hd := hasDerivAt_fifthRoot (hasDerivAt_segL r s t) hsp.1
  rw [hd.deriv]
  exact fifthRoot_integrand_eq p q (Complex.slitPlane_ne_zero hsp.1)

lemma segR_int_eq {r s : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) :
    segR_int r s p q =
    ∫ t in (0 : ℝ)..1,
      ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / 5) *
        Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segR r s t)) *
        Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segR r s t)) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hsp := segR_slit (s := s) hr0 hr4 ht
  have hd := hasDerivAt_fifthRoot (hasDerivAt_segR r s t) hsp.1
  rw [hd.deriv]
  exact fifthRoot_integrand_eq p q (Complex.slitPlane_ne_zero hsp.1)

lemma segLR_zero_re_ge {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) :
    (1 / 10 : ℝ) ≤ (-segL_int r 0 p q + segR_int r 0 p q).re := by
  rw [segL_int_eq hr0 hr4 p q, segR_int_eq hr0 hr4 p q]
  have hL : (-∫ t in (0 : ℝ)..1,
      (((r : ℂ) - ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I)) / 5) *
        Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segL r 0 t)) *
        Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segL r 0 t))).re ≥ 1 / 20 := by
    let fR : ℝ → ℝ := fun t =>
      ((1 / 2 - r) / 5) *
        Real.exp ((((p : ℝ) - 4) / 5) * Real.log (1 / 2 + t * (r - 1 / 2))) *
        Real.exp ((((q : ℝ) - 4) / 5) * Real.log (1 - (1 / 2 + t * (r - 1 / 2))))
    have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        -((((r : ℂ) - ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I)) / 5) *
          Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segL r 0 t)) *
          Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segL r 0 t))) = (fR t : ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hu : segL r 0 t = ((1 / 2 + t * (r - 1 / 2) : ℝ) : ℂ) := by
        dsimp [segL]; push_cast; ring
      have hv : 1 - segL r 0 t = ((1 - (1 / 2 + t * (r - 1 / 2)) : ℝ) : ℂ) := by
        rw [hu]; push_cast; ring
      have hu_pos : 0 < 1 / 2 + t * (r - 1 / 2) := by nlinarith [ht.1, ht.2]
      have hv_pos : 0 < 1 - (1 / 2 + t * (r - 1 / 2)) := by nlinarith [ht.1, ht.2]
      rw [hv, hu, ← Complex.ofReal_log hu_pos.le, ← Complex.ofReal_log hv_pos.le]
      dsimp [fR]
      push_cast; ring
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr heq,
      intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hcont : ContinuousOn fR (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => 1 / 2 + t * (r - 1 / 2)) (Set.Icc 0 1) := by fun_prop
      have h2 : ContinuousOn (fun t : ℝ => 1 - (1 / 2 + t * (r - 1 / 2))) (Set.Icc 0 1) := by fun_prop
      have hl1 : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t * (r - 1 / 2))) (Set.Icc 0 1) :=
        h1.log fun t ht => ne_of_gt (by nlinarith [ht.1, ht.2])
      have hl2 : ContinuousOn (fun t : ℝ => Real.log (1 - (1 / 2 + t * (r - 1 / 2)))) (Set.Icc 0 1) :=
        h2.log fun t ht => ne_of_gt (by nlinarith [ht.1, ht.2])
      exact (continuousOn_const.mul (ContinuousOn.rexp (continuousOn_const.mul hl1))).mul
        (ContinuousOn.rexp (continuousOn_const.mul hl2))
    have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 20 : ℝ) ≤ fR t := by
      intro t ht
      have hu0 : 0 < 1 / 2 + t * (r - 1 / 2) := by nlinarith [ht.1, ht.2]
      have hu1 : 1 / 2 + t * (r - 1 / 2) ≤ 1 := by nlinarith [ht.1, ht.2]
      have hv0 : 0 < 1 - (1 / 2 + t * (r - 1 / 2)) := by nlinarith [ht.1, ht.2]
      have hv1 : 1 - (1 / 2 + t * (r - 1 / 2)) ≤ 1 := by nlinarith [ht.1, ht.2]
      have he1 := exp_fifth_log_pos hu0 hu1 p hp
      have he2 := exp_fifth_log_pos hv0 hv1 q hq
      have hprod : 1 ≤ Real.exp ((((p : ℝ) - 4) / 5) * Real.log (1 / 2 + t * (r - 1 / 2))) *
          Real.exp ((((q : ℝ) - 4) / 5) * Real.log (1 - (1 / 2 + t * (r - 1 / 2)))) :=
        one_le_mul_of_one_le_of_one_le he1 he2
      have hpref : (1 / 20 : ℝ) ≤ (1 / 2 - r) / 5 := by linarith
      dsimp [fR]
      rw [mul_assoc]
      nlinarith
    have hint := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable_of_Icc zero_le_one) hge
    simpa using hint
  have hR : (∫ t in (0 : ℝ)..1,
      ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I)) / 5) *
        Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segR r 0 t)) *
        Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segR r 0 t))).re ≥ 1 / 20 := by
    let gR : ℝ → ℝ := fun t =>
      ((1 / 2 - r) / 5) *
        Real.exp ((((p : ℝ) - 4) / 5) * Real.log (1 / 2 + t * (1 / 2 - r))) *
        Real.exp ((((q : ℝ) - 4) / 5) * Real.log (1 - (1 / 2 + t * (1 / 2 - r))))
    have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I)) / 5) *
          Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segR r 0 t)) *
          Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segR r 0 t)) = (gR t : ℂ) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hu : segR r 0 t = ((1 / 2 + t * (1 / 2 - r) : ℝ) : ℂ) := by
        dsimp [segR]; push_cast; ring
      have hv : 1 - segR r 0 t = ((1 - (1 / 2 + t * (1 / 2 - r)) : ℝ) : ℂ) := by
        rw [hu]; push_cast; ring
      have hu_pos : 0 < 1 / 2 + t * (1 / 2 - r) := by nlinarith [ht.1, ht.2]
      have hv_pos : 0 < 1 - (1 / 2 + t * (1 / 2 - r)) := by nlinarith [ht.1, ht.2]
      rw [hv, hu, ← Complex.ofReal_log hu_pos.le, ← Complex.ofReal_log hv_pos.le]
      dsimp [gR]
      push_cast; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    have hcont : ContinuousOn gR (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ => 1 / 2 + t * (1 / 2 - r)) (Set.Icc 0 1) := by fun_prop
      have h2 : ContinuousOn (fun t : ℝ => 1 - (1 / 2 + t * (1 / 2 - r))) (Set.Icc 0 1) := by fun_prop
      have hl1 : ContinuousOn (fun t : ℝ => Real.log (1 / 2 + t * (1 / 2 - r))) (Set.Icc 0 1) :=
        h1.log fun t ht => ne_of_gt (by nlinarith [ht.1, ht.2])
      have hl2 : ContinuousOn (fun t : ℝ => Real.log (1 - (1 / 2 + t * (1 / 2 - r)))) (Set.Icc 0 1) :=
        h2.log fun t ht => ne_of_gt (by nlinarith [ht.1, ht.2])
      exact (continuousOn_const.mul (ContinuousOn.rexp (continuousOn_const.mul hl1))).mul
        (ContinuousOn.rexp (continuousOn_const.mul hl2))
    have hge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 20 : ℝ) ≤ gR t := by
      intro t ht
      have hu0 : 0 < 1 / 2 + t * (1 / 2 - r) := by nlinarith [ht.1, ht.2]
      have hu1 : 1 / 2 + t * (1 / 2 - r) ≤ 1 := by nlinarith [ht.1, ht.2]
      have hv0 : 0 < 1 - (1 / 2 + t * (1 / 2 - r)) := by nlinarith [ht.1, ht.2]
      have hv1 : 1 - (1 / 2 + t * (1 / 2 - r)) ≤ 1 := by nlinarith [ht.1, ht.2]
      have he1 := exp_fifth_log_pos hu0 hu1 p hp
      have he2 := exp_fifth_log_pos hv0 hv1 q hq
      have hprod : 1 ≤ Real.exp ((((p : ℝ) - 4) / 5) * Real.log (1 / 2 + t * (1 / 2 - r))) *
          Real.exp ((((q : ℝ) - 4) / 5) * Real.log (1 - (1 / 2 + t * (1 / 2 - r)))) :=
        one_le_mul_of_one_le_of_one_le he1 he2
      have hpref : (1 / 20 : ℝ) ≤ (1 / 2 - r) / 5 := by linarith
      dsimp [gR]
      rw [mul_assoc]
      nlinarith
    have hint := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable_of_Icc zero_le_one) hge
    simpa using hint
  rw [Complex.add_re]
  linarith

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [clamp01]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  dsimp [clamp01]
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_clamp01 : Continuous clamp01 := by
  unfold clamp01; fun_prop

lemma continuous_segL_int {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) :
    Continuous (fun s : ℝ => segL_int r s p q) := by
  have heq : (fun s : ℝ => segL_int r s p q) = fun s : ℝ =>
      ∫ t in (0 : ℝ)..1,
        (((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / 5) *
          Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segL r s (clamp01 t))) *
          Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segL r s (clamp01 t))) := by
    funext s
    rw [segL_int_eq hr0 hr4 p q]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [clamp01_eq_of_mem ht]
  rw [heq]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hcont_seg : Continuous (fun st : ℝ × ℝ => segL r st.1 (clamp01 st.2)) := by
    have hc : Continuous (fun st : ℝ × ℝ => clamp01 st.2) := continuous_clamp01.comp continuous_snd
    dsimp [segL]; fun_prop
  have hlog1 : Continuous (fun st : ℝ × ℝ => Complex.log (segL r st.1 (clamp01 st.2))) := by
    rw [continuous_iff_continuousAt]
    intro st
    exact ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × ℝ => segL r p.1 (clamp01 p.2))
      (Complex.hasDerivAt_log (segL_slit hr0 hr4 (clamp01_mem st.2)).1).continuousAt hcont_seg.continuousAt
  have hlog2 : Continuous (fun st : ℝ × ℝ => Complex.log (1 - segL r st.1 (clamp01 st.2))) := by
    rw [continuous_iff_continuousAt]
    intro st
    have hcont2 : Continuous (fun st : ℝ × ℝ => 1 - segL r st.1 (clamp01 st.2)) :=
      continuous_const.sub hcont_seg
    exact ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × ℝ => 1 - segL r p.1 (clamp01 p.2))
      (Complex.hasDerivAt_log (segL_slit hr0 hr4 (clamp01_mem st.2)).2).continuousAt hcont2.continuousAt
  have hpref : Continuous (fun st : ℝ × ℝ => ((r : ℂ) - ((1 / 2 : ℂ) + (st.1 : ℂ) * I)) / 5) := by fun_prop
  exact (hpref.mul (Complex.continuous_exp.comp (continuous_const.mul hlog1))).mul
    (Complex.continuous_exp.comp (continuous_const.mul hlog2))

lemma continuous_segR_int {r : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) :
    Continuous (fun s : ℝ => segR_int r s p q) := by
  have heq : (fun s : ℝ => segR_int r s p q) = fun s : ℝ =>
      ∫ t in (0 : ℝ)..1,
        ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / 5) *
          Complex.exp ((((p : ℂ) - 4) / 5) * Complex.log (segR r s (clamp01 t))) *
          Complex.exp ((((q : ℂ) - 4) / 5) * Complex.log (1 - segR r s (clamp01 t))) := by
    funext s
    rw [segR_int_eq hr0 hr4 p q]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [clamp01_eq_of_mem ht]
  rw [heq]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hcont_seg : Continuous (fun st : ℝ × ℝ => segR r st.1 (clamp01 st.2)) := by
    have hc : Continuous (fun st : ℝ × ℝ => clamp01 st.2) := continuous_clamp01.comp continuous_snd
    dsimp [segR]; fun_prop
  have hlog1 : Continuous (fun st : ℝ × ℝ => Complex.log (segR r st.1 (clamp01 st.2))) := by
    rw [continuous_iff_continuousAt]
    intro st
    exact ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × ℝ => segR r p.1 (clamp01 p.2))
      (Complex.hasDerivAt_log (segR_slit hr0 hr4 (clamp01_mem st.2)).1).continuousAt hcont_seg.continuousAt
  have hlog2 : Continuous (fun st : ℝ × ℝ => Complex.log (1 - segR r st.1 (clamp01 st.2))) := by
    rw [continuous_iff_continuousAt]
    intro st
    have hcont2 : Continuous (fun st : ℝ × ℝ => 1 - segR r st.1 (clamp01 st.2)) :=
      continuous_const.sub hcont_seg
    exact ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × ℝ => 1 - segR r p.1 (clamp01 p.2))
      (Complex.hasDerivAt_log (segR_slit hr0 hr4 (clamp01_mem st.2)).2).continuousAt hcont2.continuousAt
  have hpref : Continuous (fun st : ℝ × ℝ => (((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (st.1 : ℂ) * I)) / 5) := by fun_prop
  exact (hpref.mul (Complex.continuous_exp.comp (continuous_const.mul hlog1))).mul
    (Complex.continuous_exp.comp (continuous_const.mul hlog2))

-- Define the 12-segment Pochhammer loop
noncomputable def pochX (r s : ℝ) : Fin 12 → ℝ → ℂ
  | ⟨0, _⟩ => fun t => fifthRoot (segL r s t)
  | ⟨1, _⟩ => fun t => circ0_x r t
  | ⟨2, _⟩ => fun t => zeta5 * fifthRoot (segL r s (1 - t))
  | ⟨3, _⟩ => fun t => zeta5 * fifthRoot (segR r s t)
  | ⟨4, _⟩ => fun t => zeta5 * circ1_x r t
  | ⟨5, _⟩ => fun t => zeta5 * fifthRoot (segR r s (1 - t))
  | ⟨6, _⟩ => fun t => zeta5 * fifthRoot (segL r s t)
  | ⟨7, _⟩ => fun t => circ0_x r (1 - t)
  | ⟨8, _⟩ => fun t => fifthRoot (segL r s (1 - t))
  | ⟨9, _⟩ => fun t => fifthRoot (segR r s t)
  | ⟨10, _⟩ => fun t => circ1_x r (1 - t)
  | ⟨11, _⟩ => fun t => fifthRoot (segR r s (1 - t))

noncomputable def pochY (r s : ℝ) : Fin 12 → ℝ → ℂ
  | ⟨0, _⟩ => fun t => fifthRoot (1 - segL r s t)
  | ⟨1, _⟩ => fun t => circ0_y r t
  | ⟨2, _⟩ => fun t => fifthRoot (1 - segL r s (1 - t))
  | ⟨3, _⟩ => fun t => fifthRoot (1 - segR r s t)
  | ⟨4, _⟩ => fun t => circ1_y r t
  | ⟨5, _⟩ => fun t => zeta5 * fifthRoot (1 - segR r s (1 - t))
  | ⟨6, _⟩ => fun t => zeta5 * fifthRoot (1 - segL r s t)
  | ⟨7, _⟩ => fun t => zeta5 * circ0_y r (1 - t)
  | ⟨8, _⟩ => fun t => zeta5 * fifthRoot (1 - segL r s (1 - t))
  | ⟨9, _⟩ => fun t => zeta5 * fifthRoot (1 - segR r s t)
  | ⟨10, _⟩ => fun t => circ1_y r (1 - t)
  | ⟨11, _⟩ => fun t => fifthRoot (1 - segR r s (1 - t))

lemma poch_curve {r s : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (i : Fin 12)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pochX r s i t ^ 5 + pochY r s i t ^ 5 = 1 ∧ pochX r s i t ≠ 0 ∧ pochY r s i t ≠ 0 := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have hsegL : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      fifthRoot (segL r s u) ^ 5 = segL r s u ∧ fifthRoot (1 - segL r s u) ^ 5 = 1 - segL r s u := fun u hu =>
    ⟨fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 hu).1),
     fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 hu).2)⟩
  have hsegR : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      fifthRoot (segR r s u) ^ 5 = segR r s u ∧ fifthRoot (1 - segR r s u) ^ 5 = 1 - segR r s u := fun u hu =>
    ⟨fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 hu).1),
     fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 hu).2)⟩
  have hc0 : ∀ u : ℝ, circ0_x r u ^ 5 + circ0_y r u ^ 5 = 1 := fun u => by
    rw [circ0_x_pow_five hr0 u, circ0_y,
      fifthRoot_pow_five (Complex.slitPlane_ne_zero (one_sub_circ_slit hr0 hr4))]; ring
  have hc1 : ∀ u : ℝ, circ1_x r u ^ 5 + circ1_y r u ^ 5 = 1 := fun u => by
    change circ0_y r u ^ 5 + circ0_x r u ^ 5 = 1
    linear_combination hc0 u
  fin_cases i <;>
    simp only [pochX, pochY, mul_pow, h5, one_mul]
  · exact ⟨by rw [(hsegL t ht).1, (hsegL t ht).2]; ring, fifthRoot_ne_zero _, fifthRoot_ne_zero _⟩
  · exact ⟨hc0 t, Complex.exp_ne_zero _, fifthRoot_ne_zero _⟩
  · exact ⟨by rw [(hsegL (1 - t) ht').1, (hsegL (1 - t) ht').2]; ring,
      mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _), fifthRoot_ne_zero _⟩
  · exact ⟨by rw [(hsegR t ht).1, (hsegR t ht).2]; ring,
      mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _), fifthRoot_ne_zero _⟩
  · exact ⟨hc1 t, mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _), Complex.exp_ne_zero _⟩
  · exact ⟨by rw [(hsegR (1 - t) ht').1, (hsegR (1 - t) ht').2]; ring,
      mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _), mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _)⟩
  · exact ⟨by rw [(hsegL t ht).1, (hsegL t ht).2]; ring,
      mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _), mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _)⟩
  · exact ⟨hc0 (1 - t), Complex.exp_ne_zero _, mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _)⟩
  · exact ⟨by rw [(hsegL (1 - t) ht').1, (hsegL (1 - t) ht').2]; ring,
      fifthRoot_ne_zero _, mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _)⟩
  · exact ⟨by rw [(hsegR t ht).1, (hsegR t ht).2]; ring,
      fifthRoot_ne_zero _, mul_ne_zero zeta5_ne_zero (fifthRoot_ne_zero _)⟩
  · exact ⟨hc1 (1 - t), fifthRoot_ne_zero _, Complex.exp_ne_zero _⟩
  · exact ⟨by rw [(hsegR (1 - t) ht').1, (hsegR (1 - t) ht').2]; ring,
      fifthRoot_ne_zero _, fifthRoot_ne_zero _⟩

lemma poch_cyclic {r s : ℝ} (hr0 : 0 < r) (i : Fin 12) :
    pochX r s i 1 = pochX r s ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0 ∧
    pochY r s i 1 = pochY r s ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0 := by
  have hsegL0 : segL r s 0 = (1 / 2 : ℂ) + (s : ℂ) * I := by simp [segL]
  have hsegL1 : segL r s 1 = (r : ℂ) := by simp [segL]
  have hsegR0 : segR r s 0 = (1 / 2 : ℂ) + (s : ℂ) * I := by simp [segR]
  have hsegR1 : segR r s 1 = ((1 - r : ℝ) : ℂ) := by simp [segR]
  have h1r : ((1 - r : ℝ) : ℂ) = 1 - (r : ℂ) := by push_cast; rfl
  have hc0x := circ0_x_endpoints hr0
  have hc0y := circ0_y_endpoints r
  fin_cases i <;>
    simp [pochX, pochY, circ1_x, circ1_y, hsegL0, hsegL1, hsegR0, hsegR1, h1r,
      hc0x.1, hc0x.2, hc0y.1, hc0y.2]

-- Helper for reversing a path inside an integral
lemma integral_rev_form {X Y X' : ℝ → ℂ}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt X (X' t) t)
    (p q : ℕ) :
    (∫ t in (0 : ℝ)..1, X (1 - t) ^ p * Y (1 - t) ^ q *
      (deriv (fun u => X (1 - u)) t / Y (1 - t) ^ 4)) =
    -(∫ t in (0 : ℝ)..1, X t ^ p * Y t ^ q * (deriv X t / Y t ^ 4)) := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      X (1 - t) ^ p * Y (1 - t) ^ q * (deriv (fun u => X (1 - u)) t / Y (1 - t) ^ 4) =
      -(X (1 - t) ^ p * Y (1 - t) ^ q * (deriv X (1 - t) / Y (1 - t) ^ 4)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hcomp : HasDerivAt (fun u : ℝ => X (1 - u)) (-X' (1 - t)) t := by
      have h2 := (hX (1 - t) ht').scomp t h1
      rw [neg_one_smul] at h2
      exact h2
    rw [hcomp.deriv, (hX (1 - t) ht').deriv]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t => X t ^ p * Y t ^ q * (deriv X t / Y t ^ 4)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simpa using hsub

lemma integral_scale_form {X Y X' : ℝ → ℂ} (a b : ℕ)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt X (X' t) t) (p q : ℕ) :
    (∫ t in (0 : ℝ)..1, (zeta5 ^ a * X t) ^ p * (zeta5 ^ b * Y t) ^ q *
      (deriv (fun u => zeta5 ^ a * X u) t / (zeta5 ^ b * Y t) ^ 4)) =
    zeta5 ^ (a * (p + 1) + b * (q + 1)) *
      (∫ t in (0 : ℝ)..1, X t ^ p * Y t ^ q * (deriv X t / Y t ^ 4)) := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      (zeta5 ^ a * X t) ^ p * (zeta5 ^ b * Y t) ^ q *
        (deriv (fun u => zeta5 ^ a * X u) t / (zeta5 ^ b * Y t) ^ 4) =
      zeta5 ^ (a * (p + 1) + b * (q + 1)) * (X t ^ p * Y t ^ q * (deriv X t / Y t ^ 4)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd : HasDerivAt (fun u => zeta5 ^ a * X u) (zeta5 ^ a * X' t) t :=
      (hX t ht).const_mul (zeta5 ^ a)
    rw [hd.deriv, (hX t ht).deriv]
    have hzb : (zeta5 ^ b) ^ 4 * zeta5 ^ b = 1 := by
      rw [← pow_mul, ← pow_add]
      have h5 : b * 4 + b = 5 * b := by ring
      rw [h5, pow_mul, zeta5_pow_five, one_pow]
    have hzb4 : (zeta5 ^ b) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ zeta5_ne_zero)
    have hpow : zeta5 ^ (a * (p + 1) + b * (q + 1)) =
        (zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q * zeta5 ^ b := by
      have ha : a * (p + 1) = a * p + a := by ring
      have hb : b * (q + 1) = b * q + b := by ring
      rw [ha, hb, pow_add, pow_add, pow_add, pow_mul, pow_mul]; ring
    rw [hpow, mul_pow, mul_pow, mul_pow]
    calc (zeta5 ^ a) ^ p * X t ^ p * ((zeta5 ^ b) ^ q * Y t ^ q) *
          (zeta5 ^ a * X' t / ((zeta5 ^ b) ^ 4 * Y t ^ 4))
        = ((zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q / (zeta5 ^ b) ^ 4) *
          (X t ^ p * Y t ^ q * (X' t / Y t ^ 4)) := by ring
      _ = ((zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q * zeta5 ^ b) *
          (X t ^ p * Y t ^ q * (X' t / Y t ^ 4)) := by
          congr 1
          rw [div_eq_iff hzb4]
          calc (zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q
              = (zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q * ((zeta5 ^ b) ^ 4 * zeta5 ^ b) := by
                  rw [hzb, mul_one]
            _ = (zeta5 ^ a) ^ p * zeta5 ^ a * (zeta5 ^ b) ^ q * zeta5 ^ b * (zeta5 ^ b) ^ 4 := by ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]

lemma poch_diff {r s : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (i : Fin 12) :
    (∃ x' : ℝ → ℂ, ContinuousOn x' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (pochX r s i) (x' t) t) ∧
    (∃ y' : ℝ → ℂ, ContinuousOn y' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (pochY r s i) (y' t) t) := by
  have hL : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => fifthRoot (segL r s u)) (d t) t := by
    refine ⟨fun t => (1 / 5 : ℂ) * (((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / segL r s t) *
        fifthRoot (segL r s t), ?_, fun t ht => hasDerivAt_fifthRoot (hasDerivAt_segL r s t) (segL_slit hr0 hr4 ht).1⟩
    have hs : ContinuousOn (segL r s) (Set.Icc 0 1) := by unfold segL; fun_prop
    have hfr : ContinuousOn (fun t => fifthRoot (segL r s t)) (Set.Icc 0 1) := fun t ht =>
      (hasDerivAt_fifthRoot (hasDerivAt_segL r s t) (segL_slit hr0 hr4 ht).1).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (continuousOn_const.div hs fun t ht =>
      Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht).1)).mul hfr
  have hLy : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => fifthRoot (1 - segL r s u)) (d t) t := by
    refine ⟨fun t => (1 / 5 : ℂ) * (-((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / (1 - segL r s t)) *
        fifthRoot (1 - segL r s t), ?_, fun t ht =>
      hasDerivAt_fifthRoot ((hasDerivAt_segL r s t).const_sub 1) (segL_slit hr0 hr4 ht).2⟩
    have hs : ContinuousOn (fun t => 1 - segL r s t) (Set.Icc 0 1) := by unfold segL; fun_prop
    have hfr : ContinuousOn (fun t => fifthRoot (1 - segL r s t)) (Set.Icc 0 1) := fun t ht =>
      (hasDerivAt_fifthRoot ((hasDerivAt_segL r s t).const_sub 1) (segL_slit hr0 hr4 ht).2).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (continuousOn_const.div hs fun t ht =>
      Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht).2)).mul hfr
  have hR : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => fifthRoot (segR r s u)) (d t) t := by
    refine ⟨fun t => (1 / 5 : ℂ) * ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / segR r s t) *
        fifthRoot (segR r s t), ?_, fun t ht => hasDerivAt_fifthRoot (hasDerivAt_segR r s t) (segR_slit hr0 hr4 ht).1⟩
    have hs : ContinuousOn (segR r s) (Set.Icc 0 1) := by unfold segR; fun_prop
    have hfr : ContinuousOn (fun t => fifthRoot (segR r s t)) (Set.Icc 0 1) := fun t ht =>
      (hasDerivAt_fifthRoot (hasDerivAt_segR r s t) (segR_slit hr0 hr4 ht).1).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (continuousOn_const.div hs fun t ht =>
      Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht).1)).mul hfr
  have hRy : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => fifthRoot (1 - segR r s u)) (d t) t := by
    refine ⟨fun t => (1 / 5 : ℂ) * (-((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I))) / (1 - segR r s t)) *
        fifthRoot (1 - segR r s t), ?_, fun t ht =>
      hasDerivAt_fifthRoot ((hasDerivAt_segR r s t).const_sub 1) (segR_slit hr0 hr4 ht).2⟩
    have hs : ContinuousOn (fun t => 1 - segR r s t) (Set.Icc 0 1) := by unfold segR; fun_prop
    have hfr : ContinuousOn (fun t => fifthRoot (1 - segR r s t)) (Set.Icc 0 1) := fun t ht =>
      (hasDerivAt_fifthRoot ((hasDerivAt_segR r s t).const_sub 1) (segR_slit hr0 hr4 ht).2).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (continuousOn_const.div hs fun t ht =>
      Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht).2)).mul hfr
  have hc0x : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (circ0_x r) (d t) t :=
    ⟨fun t => (2 * Real.pi * I / 5) * circ0_x r t,
     by unfold circ0_x; fun_prop, fun t _ => hasDerivAt_circ0_x r t⟩
  have hc1x : ∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (circ1_x r) (d t) t := by
    refine ⟨fun t => -(2 * Real.pi * I / 5) * (circ1_y r t ^ 5 / circ1_x r t ^ 4), ?_,
      fun t _ => hasDerivAt_circ1_x hr0 hr4 t⟩
    have hcx : ContinuousOn (circ1_x r) (Set.Icc 0 1) := fun t _ =>
      (hasDerivAt_circ1_x hr0 hr4 t).continuousAt.continuousWithinAt
    have hcy : ContinuousOn (circ1_y r) (Set.Icc 0 1) := fun t _ =>
      (hasDerivAt_circ0_x r t).continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((hcy.pow 5).div (hcx.pow 4) fun t _ => pow_ne_zero 4 (fifthRoot_ne_zero _))
  have hrev : ∀ {f : ℝ → ℂ},
      (∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (d t) t) →
      (∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => f (1 - u)) (d t) t) := by
    rintro f ⟨d, hdc, hdd⟩
    refine ⟨fun t => -d (1 - t), ?_, fun t ht => ?_⟩
    · have hsub : ContinuousOn (fun u : ℝ => 1 - u) (Set.Icc 0 1) := by fun_prop
      exact (hdc.comp hsub (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)).neg
    · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h2 := (hdd (1 - t) ht').scomp t ((hasDerivAt_id' t).const_sub 1)
      rw [neg_one_smul] at h2
      exact h2
  have hmul : ∀ {f : ℝ → ℂ} (c : ℂ),
      (∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (d t) t) →
      (∃ d : ℝ → ℂ, ContinuousOn d (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => c * f u) (d t) t) := by
    rintro f c ⟨d, hdc, hdd⟩
    exact ⟨fun t => c * d t, continuousOn_const.mul hdc, fun t ht => (hdd t ht).const_mul c⟩
  fin_cases i <;> dsimp [pochX, pochY]
  · exact ⟨hL, hLy⟩
  · exact ⟨hc0x, hc1x⟩
  · exact ⟨hmul zeta5 (hrev hL), hrev hLy⟩
  · exact ⟨hmul zeta5 hR, hRy⟩
  · exact ⟨hmul zeta5 hc1x, hc0x⟩
  · exact ⟨hmul zeta5 (hrev hR), hmul zeta5 (hrev hRy)⟩
  · exact ⟨hmul zeta5 hL, hmul zeta5 hLy⟩
  · exact ⟨hrev hc0x, hmul zeta5 (hrev hc1x)⟩
  · exact ⟨hrev hL, hmul zeta5 (hrev hLy)⟩
  · exact ⟨hR, hmul zeta5 hRy⟩
  · exact ⟨hrev hc1x, hrev hc0x⟩
  · exact ⟨hrev hR, hrev hRy⟩

-- Helper for scaled+reversed integral
lemma integral_scale_rev_form {X Y X' : ℝ → ℂ} (a b : ℕ)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt X (X' t) t) (p q : ℕ) :
    (∫ t in (0 : ℝ)..1, (zeta5 ^ a * X (1 - t)) ^ p * (zeta5 ^ b * Y (1 - t)) ^ q *
      (deriv (fun u => zeta5 ^ a * X (1 - u)) t / (zeta5 ^ b * Y (1 - t)) ^ 4)) =
    -(zeta5 ^ (a * (p + 1) + b * (q + 1)) *
      (∫ t in (0 : ℝ)..1, X t ^ p * Y t ^ q * (deriv X t / Y t ^ 4))) := by
  have hXrev : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => X (1 - u)) (-X' (1 - t)) t := by
    intro t ht
    have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2 := (hX (1 - t) ht').scomp t ((hasDerivAt_id' t).const_sub 1)
    rw [neg_one_smul] at h2
    exact h2
  rw [integral_scale_form (X := fun u => X (1 - u)) (Y := fun u => Y (1 - u)) a b hXrev p q,
      integral_rev_form (Y := Y) hX p q, mul_neg]

-- Compute the 12-segment period integral for (p, q)
lemma poch_period_formula {r s : ℝ} (hr0 : 0 < r) (hr4 : r < 1 / 4) (p q : ℕ) :
    (∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
      pochX r s i t ^ p * pochY r s i t ^ q * (deriv (pochX r s i) t / pochY r s i t ^ 4)) =
    -(1 - zeta5 ^ (p + 1)) * (1 - zeta5 ^ (q + 1)) * (-segL_int r s p q + segR_int r s p q) +
      (1 - zeta5 ^ (q + 1)) *
        (∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4)) +
      (zeta5 ^ (p + 1) - 1) *
        (∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4)) := by
  have hdL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => fifthRoot (segL r s u))
        ((1 / 5 : ℂ) * (((r : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / segL r s t) * fifthRoot (segL r s t)) t :=
    fun t ht => hasDerivAt_fifthRoot (hasDerivAt_segL r s t) (segL_slit hr0 hr4 ht).1
  have hdR : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => fifthRoot (segR r s u))
        ((1 / 5 : ℂ) * ((((1 - r : ℝ) : ℂ) - ((1 / 2 : ℂ) + (s : ℂ) * I)) / segR r s t) * fifthRoot (segR r s t)) t :=
    fun t ht => hasDerivAt_fifthRoot (hasDerivAt_segR r s t) (segR_slit hr0 hr4 ht).1
  have hdc0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (circ0_x r) ((2 * Real.pi * I / 5) * circ0_x r t) t :=
    fun t _ => hasDerivAt_circ0_x r t
  have hdc1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (circ1_x r) (-(2 * Real.pi * I / 5) * (circ1_y r t ^ 5 / circ1_x r t ^ 4)) t :=
    fun t _ => hasDerivAt_circ1_x hr0 hr4 t
  set IL := segL_int r s p q
  set IR := segR_int r s p q
  set IC0 := ∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4)
  set IC1 := ∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4)
  let Ii : Fin 12 → ℂ := fun i =>
    ∫ t in (0 : ℝ)..1, pochX r s i t ^ p * pochY r s i t ^ q * (deriv (pochX r s i) t / pochY r s i t ^ 4)
  have h0 : Ii 0 = IL := rfl
  have h1 : Ii 1 = IC0 := rfl
  have h2 : Ii 2 = -(zeta5 ^ (p + 1) * IL) := by
    have h := integral_scale_rev_form (Y := fun u => fifthRoot (1 - segL r s u)) 1 0 hdL p q
    simpa [Ii, pochX, pochY, IL, segL_int] using h
  have h3 : Ii 3 = zeta5 ^ (p + 1) * IR := by
    have h := integral_scale_form (Y := fun u => fifthRoot (1 - segR r s u)) 1 0 hdR p q
    simpa [Ii, pochX, pochY, IR, segR_int] using h
  have h4 : Ii 4 = zeta5 ^ (p + 1) * IC1 := by
    have h := integral_scale_form (Y := circ1_y r) 1 0 hdc1 p q
    simpa [Ii, pochX, pochY, IC1] using h
  have h5 : Ii 5 = -(zeta5 ^ (p + 1) * zeta5 ^ (q + 1) * IR) := by
    have h := integral_scale_rev_form (Y := fun u => fifthRoot (1 - segR r s u)) 1 1 hdR p q
    simpa [Ii, pochX, pochY, IR, segR_int, pow_add, mul_assoc] using h
  have h6 : Ii 6 = zeta5 ^ (p + 1) * zeta5 ^ (q + 1) * IL := by
    have h := integral_scale_form (Y := fun u => fifthRoot (1 - segL r s u)) 1 1 hdL p q
    simpa [Ii, pochX, pochY, IL, segL_int, pow_add, mul_assoc] using h
  have h7 : Ii 7 = -(zeta5 ^ (q + 1) * IC0) := by
    have h := integral_scale_rev_form (Y := circ0_y r) 0 1 hdc0 p q
    simpa [Ii, pochX, pochY, IC0] using h
  have h8 : Ii 8 = -(zeta5 ^ (q + 1) * IL) := by
    have h := integral_scale_rev_form (Y := fun u => fifthRoot (1 - segL r s u)) 0 1 hdL p q
    simpa [Ii, pochX, pochY, IL, segL_int] using h
  have h9 : Ii 9 = zeta5 ^ (q + 1) * IR := by
    have h := integral_scale_form (Y := fun u => fifthRoot (1 - segR r s u)) 0 1 hdR p q
    simpa [Ii, pochX, pochY, IR, segR_int] using h
  have h10 : Ii 10 = -IC1 := integral_rev_form (Y := circ1_y r) hdc1 p q
  have h11 : Ii 11 = -IR := integral_rev_form (Y := fun u => fifthRoot (1 - segR r s u)) hdR p q
  have hsum : (∑ i : Fin 12, Ii i) =
      Ii 0 + Ii 1 + Ii 2 + Ii 3 + Ii 4 + Ii 5 + Ii 6 + Ii 7 + Ii 8 + Ii 9 + Ii 10 + Ii 11 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change Ii 0 + (Ii 1 + (Ii 2 + (Ii 3 + (Ii 4 + (Ii 5 + (Ii 6 + (Ii 7 + (Ii 8 + (Ii 9 + (Ii 10 + Ii 11)))))))))) = _
    ring
  change (∑ i : Fin 12, Ii i) = _
  rw [hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  ring

-- Avoiding a finite Bad set of u = x^5 values
lemma exists_good_r_s (Bad : Finset ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < min (1 / 4) ε ∧
      (∀ w ∈ Bad, ‖w‖ ≠ r ∧ ‖1 - w‖ ≠ r) ∧
      ∀ δ : ℝ, 0 < δ → ∃ s : ℝ, 0 < s ∧ s < min (1 / 4) δ ∧
        ∀ i : Fin 12, ∀ t ∈ Set.Icc (0 : ℝ) 1, pochX r s i t ^ 5 ∉ Bad := by
  let badR : Finset ℝ := Bad.image (fun w => ‖w‖) ∪ Bad.image (fun w => ‖1 - w‖)
  have hneR : ((Set.Ioo (0 : ℝ) (min (1 / 4) ε)) \ (badR : Set ℝ)).Nonempty := by
    have hinf : (Set.Ioo (0 : ℝ) (min (1 / 4) ε)).Infinite :=
      Set.Ioo_infinite (lt_min (by norm_num) hε)
    exact (hinf.sdiff badR.finite_toSet).nonempty
  obtain ⟨r, ⟨hr0, hrlt⟩, hr_not⟩ := hneR
  have hr4 : r < 1 / 4 := lt_of_lt_of_le hrlt (min_le_left _ _)
  have hbadR : ∀ w ∈ Bad, ‖w‖ ≠ r ∧ ‖1 - w‖ ≠ r := by
    intro w hw
    constructor
    · intro h; apply hr_not; exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, h⟩))
    · intro h; apply hr_not; exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, h⟩))
  refine ⟨r, hr0, hrlt, hbadR, ?_⟩
  intro δ hδ
  let badS : Finset ℝ :=
    Bad.image (fun w => w.im / ((1 / 2 - w.re) / (1 / 2 - r) + 0)) ∪
    Bad.image (fun w => w.im / (1 - (w.re - 1 / 2) / (1 / 2 - r)))
  -- Wait: for segL, t = (1/2 - w.re)/(1/2 - r), 1 - t = (w.re - r)/(1/2 - r)
  -- For segR, t = (w.re - 1/2)/(1/2 - r), 1 - t = (1 - r - w.re)/(1/2 - r)
  let badS' : Finset ℝ :=
    Bad.image (fun w => w.im / ((w.re - r) / (1 / 2 - r))) ∪
    Bad.image (fun w => w.im / ((1 - r - w.re) / (1 / 2 - r)))
  have hneS : ((Set.Ioo (0 : ℝ) (min (1 / 4) δ)) \ (badS' : Set ℝ)).Nonempty := by
    have hinf : (Set.Ioo (0 : ℝ) (min (1 / 4) δ)).Infinite :=
      Set.Ioo_infinite (lt_min (by norm_num) hδ)
    exact (hinf.sdiff badS'.finite_toSet).nonempty
  obtain ⟨s, ⟨hs0, hslt⟩, hs_not⟩ := hneS
  refine ⟨s, hs0, hslt, ?_⟩
  have hsegL_good : ∀ t ∈ Set.Icc (0 : ℝ) 1, segL r s t ∉ Bad := by
    intro t ht hw
    have hre : (segL r s t).re = 1 / 2 + t * (r - 1 / 2) := segL_re r s t
    have him : (segL r s t).im = (1 - t) * s := segL_im r s t
    by_cases ht1 : t = 1
    · rw [ht1] at hre him
      have hseg1 : segL r s 1 = (r : ℂ) := by simp [segL]
      rw [ht1, hseg1] at hw
      have hnorm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (hbadR (r : ℂ) hw).1 hnorm
    · have h1t : 1 - t = ((segL r s t).re - r) / (1 / 2 - r) := by
        rw [hre, eq_div_iff (by linarith : (1 / 2 - r : ℝ) ≠ 0)]; ring
      have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have hs_eq : (segL r s t).im / (((segL r s t).re - r) / (1 / 2 - r)) = s := by
        rw [← h1t, him, mul_div_cancel_left₀ _ h1t_ne]
      apply hs_not
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨segL r s t, hw, hs_eq⟩))
  have hsegR_good : ∀ t ∈ Set.Icc (0 : ℝ) 1, segR r s t ∉ Bad := by
    intro t ht hw
    have hre : (segR r s t).re = 1 / 2 + t * (1 / 2 - r) := segR_re r s t
    have him : (segR r s t).im = (1 - t) * s := segR_im r s t
    by_cases ht1 : t = 1
    · have hseg1 : segR r s 1 = ((1 - r : ℝ) : ℂ) := by simp [segR]
      rw [ht1, hseg1] at hw
      have hnorm : ‖1 - ((1 - r : ℝ) : ℂ)‖ = r := by
        have : 1 - ((1 - r : ℝ) : ℂ) = (r : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (hbadR ((1 - r : ℝ) : ℂ) hw).2 hnorm
    · have h1t : 1 - t = (1 - r - (segR r s t).re) / (1 / 2 - r) := by
        rw [hre, eq_div_iff (by linarith : (1 / 2 - r : ℝ) ≠ 0)]; ring
      have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have hs_eq : (segR r s t).im / ((1 - r - (segR r s t).re) / (1 / 2 - r)) = s := by
        rw [← h1t, him, mul_div_cancel_left₀ _ h1t_ne]
      apply hs_not
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨segR r s t, hw, hs_eq⟩))
  have hc0_good : ∀ t : ℝ, circ0_x r t ^ 5 ∉ Bad := by
    intro t hw
    rw [circ0_x_pow_five hr0 t] at hw
    have hnorm : ‖(r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have h1 : Complex.exp (2 * Real.pi * (t : ℂ) * I) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
        push_cast; ring_nf
      rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hbadR _ hw).1 hnorm
  have hc1_good : ∀ t : ℝ, circ1_x r t ^ 5 ∉ Bad := by
    intro t hw
    rw [circ1_x, circ0_y, fifthRoot_pow_five (Complex.slitPlane_ne_zero (one_sub_circ_slit hr0 hr4))] at hw
    have hnorm : ‖1 - (1 - (r : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * I))‖ = r := by
      rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have h1 : Complex.exp (2 * Real.pi * (t : ℂ) * I) = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
        push_cast; ring_nf
      rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (hbadR _ hw).2 hnorm
  intro i t ht
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  fin_cases i <;>
    simp only [pochX, mul_pow, h5, one_mul]
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht).1)]; exact hsegL_good t ht
  · exact hc0_good t
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht').1)]; exact hsegL_good (1 - t) ht'
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht).1)]; exact hsegR_good t ht
  · exact hc1_good t
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht').1)]; exact hsegR_good (1 - t) ht'
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht).1)]; exact hsegL_good t ht
  · exact hc0_good (1 - t)
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segL_slit hr0 hr4 ht').1)]; exact hsegL_good (1 - t) ht'
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht).1)]; exact hsegR_good t ht
  · exact hc1_good (1 - t)
  · rw [fifthRoot_pow_five (Complex.slitPlane_ne_zero (segR_slit hr0 hr4 ht').1)]; exact hsegR_good (1 - t) ht'

-- Main theorem of Module 4
theorem exists_pochhammer_loop (Bad : Finset ℂ) :
    ∃ (x y : Fin 12 → ℝ → ℂ) (P : Fin 6 → ℂ),
      (∀ i, ContinuousOn (x i) (Set.Icc 0 1) ∧ ContinuousOn (y i) (Set.Icc 0 1)) ∧
      (∀ i, ∃ x' : ℝ → ℂ, ContinuousOn x' (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (x i) (x' t) t) ∧
      (∀ i, ∃ y' : ℝ → ℂ, ContinuousOn y' (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (y i) (y' t) t) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x i t ^ 5 + y i t ^ 5 = 1 ∧ x i t ^ 5 ∉ Bad ∧ x i t ≠ 0 ∧ y i t ≠ 0) ∧
      (∀ i : Fin 12,
        x i 1 = x ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0 ∧
        y i 1 = y ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0) ∧
      (∀ m : Fin 6, P m ≠ 0) ∧
      (∀ (j k : Fin 5) (c : Fin 6 → ℂ),
        let xjk : Fin 12 → ℝ → ℂ := fun i t => zeta5 ^ j.1 * x i t
        let yjk : Fin 12 → ℝ → ℂ := fun i t => zeta5 ^ k.1 * y i t
        (∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
          (c 0 + c 1 * xjk i t + c 2 * yjk i t +
           c 3 * xjk i t ^ 2 + c 4 * (xjk i t * yjk i t) + c 5 * yjk i t ^ 2) *
          (deriv (xjk i) t / (yjk i t) ^ 4)) =
          (c 0 * P 0) * zeta5 ^ (1 * j.1 + 1 * k.1) +
          (c 1 * P 1) * zeta5 ^ (2 * j.1 + 1 * k.1) +
          (c 2 * P 2) * zeta5 ^ (1 * j.1 + 2 * k.1) +
          (c 3 * P 3) * zeta5 ^ (3 * j.1 + 1 * k.1) +
          (c 4 * P 4) * zeta5 ^ (2 * j.1 + 2 * k.1) +
          (c 5 * P 5) * zeta5 ^ (1 * j.1 + 3 * k.1)) := by
  let coeffNorm : Fin 6 → ℝ := fun m =>
    ‖1 - zeta5 ^ (pIdx m + 1)‖ * ‖1 - zeta5 ^ (qIdx m + 1)‖
  have hcoeff_pos : ∀ m : Fin 6, 0 < coeffNorm m := by
    intro m
    have hp := pIdx_le_two m
    have hq := qIdx_le_two m
    exact mul_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (zeta5_pow_ne_one _ (by omega) (by omega)))))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (zeta5_pow_ne_one _ (by omega) (by omega)))))
  let c0 : ℝ := Finset.univ.inf' Finset.univ_nonempty coeffNorm
  have hc0_pos : 0 < c0 := (Finset.lt_inf'_iff _).mpr fun m _ => hcoeff_pos m
  have hc0_le : ∀ m : Fin 6, c0 ≤ coeffNorm m := fun m =>
    Finset.inf'_le coeffNorm (Finset.mem_univ m)
  let ε : ℝ := Real.exp (5 * Real.log (c0 / 8000))
  have hε_pos : 0 < ε := Real.exp_pos _
  obtain ⟨r, hr0, hrlt, _, hs_ex⟩ := exists_good_r_s Bad ε hε_pos
  have hr4 : r < 1 / 4 := lt_of_lt_of_le hrlt (min_le_left _ _)
  have hrε : r < ε := lt_of_lt_of_le hrlt (min_le_right _ _)
  have hr_fifth : Real.exp ((1 / 5 : ℝ) * Real.log r) < c0 / 8000 := by
    have hlog : Real.log r < Real.log ε := Real.log_lt_log hr0 hrε
    rw [show Real.log ε = 5 * Real.log (c0 / 8000) from Real.log_exp _] at hlog
    have h1 : (1 / 5 : ℝ) * Real.log r < Real.log (c0 / 8000) := by linarith
    calc Real.exp ((1 / 5 : ℝ) * Real.log r) < Real.exp (Real.log (c0 / 8000)) := Real.exp_lt_exp.mpr h1
      _ = c0 / 8000 := Real.exp_log (by positivity)
  -- Pick δ > 0 so that for all s in (0, δ) and all m : Fin 6,
  -- ‖(-segL_int r s + segR_int r s) - (-segL_int r 0 + segR_int r 0)‖ < c0 / 160
  have hδ_each : ∀ m : Fin 6, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, |s| < δ →
        ‖(-segL_int r s (pIdx m) (qIdx m) + segR_int r s (pIdx m) (qIdx m)) -
         (-segL_int r 0 (pIdx m) (qIdx m) + segR_int r 0 (pIdx m) (qIdx m))‖ < c0 / 160 := by
    intro m
    have hcont : Continuous (fun s : ℝ =>
        -segL_int r s (pIdx m) (qIdx m) + segR_int r s (pIdx m) (qIdx m)) :=
      (continuous_segL_int hr0 hr4 (pIdx m) (qIdx m)).neg.add
        (continuous_segR_int hr0 hr4 (pIdx m) (qIdx m))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (c0 / 160) (by positivity)
    refine ⟨δ, hδpos, fun s hs => ?_⟩
    have hdist : dist s 0 < δ := by simpa [Real.dist_eq] using hs
    simpa [dist_eq_norm] using hδ hdist
  choose δs hδs_pos hδs_lt using hδ_each
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δs
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun m _ => hδs_pos m
  obtain ⟨s, hs0, hslt, hnotBad⟩ := hs_ex δ hδ_pos
  have hsδ : ∀ m : Fin 6, |s| < δs m := fun m => by
    rw [abs_of_pos hs0]
    exact lt_of_lt_of_le (lt_of_lt_of_le hslt (min_le_right _ _)) (Finset.inf'_le δs (Finset.mem_univ m))
  let P : Fin 6 → ℂ := fun m =>
    ∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
      pochX r s i t ^ pIdx m * pochY r s i t ^ qIdx m *
        (deriv (pochX r s i) t / pochY r s i t ^ 4)
  have hdiff_all := fun i => poch_diff (s := s) hr0 hr4 i
  refine ⟨pochX r s, pochY r s, P, ?_, fun i => (hdiff_all i).1, fun i => (hdiff_all i).2,
    ?_, fun i => poch_cyclic hr0 i, ?_, ?_⟩
  · intro i
    obtain ⟨x', _, hx'⟩ := (hdiff_all i).1
    obtain ⟨y', _, hy'⟩ := (hdiff_all i).2
    exact ⟨fun t ht => (hx' t ht).continuousAt.continuousWithinAt,
           fun t ht => (hy' t ht).continuousAt.continuousWithinAt⟩
  · intro i t ht
    have hc := poch_curve (s := s) hr0 hr4 i ht
    exact ⟨hc.1, hnotBad i t ht, hc.2.1, hc.2.2⟩
  · intro m
    set p := pIdx m
    set q := qIdx m
    have hPeq := poch_period_formula (s := s) hr0 hr4 p q
    have hnorm_z : ∀ k : ℕ, ‖1 - zeta5 ^ k‖ ≤ 2 := fun k => by
      calc ‖1 - zeta5 ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖zeta5 ^ k‖ := norm_sub_le _ _
        _ = 1 + ‖zeta5‖ ^ k := by rw [norm_one, norm_pow]
        _ = 2 := by
            have h1 : ‖zeta5‖ = 1 := by
              dsimp [zeta5]
              have : 2 * Real.pi * I / 5 = (((2 * Real.pi / 5 : ℝ) : ℂ) * I) := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [h1, one_pow]; norm_num
    have hnorm_z' : ∀ k : ℕ, ‖zeta5 ^ k - 1‖ ≤ 2 := fun k => by
      rw [norm_sub_rev]; exact hnorm_z k
    have hmain_ge : c0 / 10 ≤ ‖-(1 - zeta5 ^ (p + 1)) * (1 - zeta5 ^ (q + 1)) *
        (-segL_int r 0 p q + segR_int r 0 p q)‖ := by
      rw [norm_mul, norm_mul, norm_neg]
      have hre := segLR_zero_re_ge hr0 hr4 p q (pIdx_le_two m) (qIdx_le_two m)
      have hnorm_LR : (1 / 10 : ℝ) ≤ ‖-segL_int r 0 p q + segR_int r 0 p q‖ :=
        hre.trans (Complex.re_le_norm _)
      have hc : c0 ≤ ‖1 - zeta5 ^ (p + 1)‖ * ‖1 - zeta5 ^ (q + 1)‖ := hc0_le m
      nlinarith
    have hdiff_lt : ‖-(1 - zeta5 ^ (p + 1)) * (1 - zeta5 ^ (q + 1)) *
        ((-segL_int r s p q + segR_int r s p q) - (-segL_int r 0 p q + segR_int r 0 p q))‖ < c0 / 40 := by
      rw [norm_mul, norm_mul, norm_neg]
      have h1 : ‖1 - zeta5 ^ (p + 1)‖ * ‖1 - zeta5 ^ (q + 1)‖ ≤ 4 := by
        have hp := hnorm_z (p + 1)
        have hq := hnorm_z (q + 1)
        nlinarith [norm_nonneg (1 - zeta5 ^ (p + 1)), norm_nonneg (1 - zeta5 ^ (q + 1))]
      have h2 := hδs_lt m s (hsδ m)
      nlinarith [norm_nonneg ((-segL_int r s p q + segR_int r s p q) - (-segL_int r 0 p q + segR_int r 0 p q))]
    have hc0_lt : ‖(1 - zeta5 ^ (q + 1)) *
        (∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4))‖ < c0 / 40 := by
      rw [norm_mul]
      have h1 := hnorm_z (q + 1)
      have h2 := norm_circ0_integral_le hr0 hr4 p q (qIdx_le_two m)
      nlinarith [norm_nonneg (1 - zeta5 ^ (q + 1)), norm_nonneg (∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4))]
    have hc1_lt : ‖(zeta5 ^ (p + 1) - 1) *
        (∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4))‖ < c0 / 40 := by
      rw [norm_mul]
      have h1 := hnorm_z' (p + 1)
      have h2 := norm_circ1_integral_le hr0 hr4 p q (pIdx_le_two m)
      nlinarith [norm_nonneg (zeta5 ^ (p + 1) - 1), norm_nonneg (∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4))]
    set M0 := -(1 - zeta5 ^ (p + 1)) * (1 - zeta5 ^ (q + 1)) * (-segL_int r 0 p q + segR_int r 0 p q)
    set E1 := -(1 - zeta5 ^ (p + 1)) * (1 - zeta5 ^ (q + 1)) *
        ((-segL_int r s p q + segR_int r s p q) - (-segL_int r 0 p q + segR_int r 0 p q))
    set E2 := (1 - zeta5 ^ (q + 1)) *
        (∫ t in (0 : ℝ)..1, circ0_x r t ^ p * circ0_y r t ^ q * (deriv (circ0_x r) t / circ0_y r t ^ 4))
    set E3 := (zeta5 ^ (p + 1) - 1) *
        (∫ t in (0 : ℝ)..1, circ1_x r t ^ p * circ1_y r t ^ q * (deriv (circ1_x r) t / circ1_y r t ^ 4))
    have hsplit : P m = M0 + (E1 + E2 + E3) := by
      change ∑ i : Fin 12, _ = _
      rw [hPeq]; dsimp [M0, E1, E2, E3]; ring
    intro hPm0
    rw [hPm0] at hsplit
    have hM0_eq : M0 = -(E1 + E2 + E3) := by linear_combination -hsplit
    have hM0_le : ‖M0‖ ≤ ‖E1‖ + ‖E2‖ + ‖E3‖ := by
      rw [hM0_eq, norm_neg]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  · intro j k c xjk yjk
    have hterm : ∀ m : Fin 6,
        (∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
          c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m * (deriv (xjk i) t / yjk i t ^ 4))) =
        (c m * P m) * zeta5 ^ ((pIdx m + 1) * j.1 + (qIdx m + 1) * k.1) := by
      intro m
      have h1 : ∀ i : Fin 12,
          (∫ t in (0 : ℝ)..1,
            c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m * (deriv (xjk i) t / yjk i t ^ 4))) =
          c m * zeta5 ^ ((pIdx m + 1) * j.1 + (qIdx m + 1) * k.1) *
            (∫ t in (0 : ℝ)..1, pochX r s i t ^ pIdx m * pochY r s i t ^ qIdx m *
              (deriv (pochX r s i) t / pochY r s i t ^ 4)) := by
        intro i
        obtain ⟨x', _, hx'⟩ := (hdiff_all i).1
        rw [intervalIntegral.integral_const_mul]
        have hs := integral_scale_form (Y := pochY r s i) j.1 k.1 hx' (pIdx m) (qIdx m)
        have hexp : j.1 * (pIdx m + 1) + k.1 * (qIdx m + 1) = (pIdx m + 1) * j.1 + (qIdx m + 1) * k.1 := by ring
        rw [hexp] at hs
        change c m * (∫ t in (0 : ℝ)..1, (zeta5 ^ j.1 * pochX r s i t) ^ pIdx m *
            (zeta5 ^ k.1 * pochY r s i t) ^ qIdx m *
            (deriv (fun u => zeta5 ^ j.1 * pochX r s i u) t / (zeta5 ^ k.1 * pochY r s i t) ^ 4)) = _
        rw [hs]; ring
      simp_rw [h1, ← Finset.mul_sum]
      dsimp [P]; ring
    have hint_m : ∀ (i : Fin 12) (m : Fin 6),
        IntervalIntegrable (fun t => c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m *
          (deriv (xjk i) t / yjk i t ^ 4))) volume 0 1 := by
      intro i m
      obtain ⟨x', hx'_cont, hx'⟩ := (hdiff_all i).1
      obtain ⟨y', _, hy'⟩ := (hdiff_all i).2
      have hxc : ContinuousOn (xjk i) (Set.Icc 0 1) :=
        continuousOn_const.mul fun t ht => (hx' t ht).continuousAt.continuousWithinAt
      have hyc : ContinuousOn (yjk i) (Set.Icc 0 1) :=
        continuousOn_const.mul fun t ht => (hy' t ht).continuousAt.continuousWithinAt
      have hyne : ∀ t ∈ Set.Icc (0 : ℝ) 1, yjk i t ^ 4 ≠ 0 := fun t ht =>
        pow_ne_zero 4 (mul_ne_zero (pow_ne_zero _ zeta5_ne_zero) (poch_curve hr0 hr4 i ht).2.2)
      have hcont_f : ContinuousOn (fun t => c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m *
          ((zeta5 ^ j.1 * x' t) / yjk i t ^ 4))) (Set.Icc 0 1) :=
        continuousOn_const.mul (((hxc.pow _).mul (hyc.pow _)).mul ((continuousOn_const.mul hx'_cont).div (hyc.pow 4) hyne))
      have heq_on : Set.EqOn
          (fun t => c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m * (deriv (xjk i) t / yjk i t ^ 4)))
          (fun t => c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m * ((zeta5 ^ j.1 * x' t) / yjk i t ^ 4)))
          (Set.Icc 0 1) := fun t ht => by
        dsimp only; rw [((hx' t ht).const_mul (zeta5 ^ j.1)).deriv]
      exact (hcont_f.congr heq_on).intervalIntegrable_of_Icc zero_le_one
    have hsplit_i : ∀ i : Fin 12,
        (∫ t in (0 : ℝ)..1,
          (c 0 + c 1 * xjk i t + c 2 * yjk i t +
           c 3 * xjk i t ^ 2 + c 4 * (xjk i t * yjk i t) + c 5 * yjk i t ^ 2) *
          (deriv (xjk i) t / (yjk i t) ^ 4)) =
        ∑ m : Fin 6, ∫ t in (0 : ℝ)..1,
          c m * (xjk i t ^ pIdx m * yjk i t ^ qIdx m * (deriv (xjk i) t / yjk i t ^ 4)) := by
      intro i
      rw [← intervalIntegral.integral_finsetSum fun m _ => hint_m i m]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Fin.sum_univ_six]
      simp only [pIdx, qIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hsplit_i]
    rw [Finset.sum_comm]
    simp_rw [hterm]
    rw [Fin.sum_univ_six]
    simp only [pIdx, qIdx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end MSE3043380_M4

namespace MSE3043380_M5

open Polynomial Complex

noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

lemma zeta5_isPrim : IsPrimitiveRoot zeta5 5 := by
  simpa [zeta5, mul_div_assoc] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

lemma zeta5_pow_five : zeta5 ^ 5 = 1 := zeta5_isPrim.pow_eq_one

lemma zeta5_ne_one : zeta5 ≠ 1 := zeta5_isPrim.ne_one (by norm_num)

lemma zeta5_sum : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have h1 : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = zeta5 ^ 5 - 1 := by ring
  rw [zeta5_pow_five, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

lemma zeta5_pow_four : zeta5 ^ 4 = -1 - zeta5 - zeta5 ^ 2 - zeta5 ^ 3 := by
  linear_combination zeta5_sum

lemma phi5_irred : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by norm_num)

lemma minpoly_zeta5 : minpoly ℚ zeta5 = Polynomial.cyclotomic 5 ℚ :=
  (zeta5_isPrim.minpoly_eq_cyclotomic_of_irreducible phi5_irred).symm

lemma aeval_zeta5_eq_zero_iff (P : ℚ[X]) :
    aeval zeta5 P = 0 ↔ Polynomial.cyclotomic 5 ℚ ∣ P := by
  rw [← minpoly_zeta5]
  exact minpoly.dvd_iff.symm

lemma aeval_zeta5_ne_zero_of_deg_lt_four (P : ℚ[X]) (hP : P ≠ 0) (hdeg : P.natDegree < 4) :
    aeval zeta5 P ≠ 0 := by
  intro h0
  have hdvd : Polynomial.cyclotomic 5 ℚ ∣ P := (aeval_zeta5_eq_zero_iff P).mp h0
  have hle : (Polynomial.cyclotomic 5 ℚ).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hP
  have h4 : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  omega

lemma aeval_zeta5_pow_ne_zero (u : ℕ) (hu : u = 2 ∨ u = 3) (P : ℚ[X]) (hP : P ≠ 0)
    (hdeg : P.natDegree < 4) : aeval (zeta5 ^ u) P ≠ 0 := by
  have hprim : IsPrimitiveRoot (zeta5 ^ u) 5 := by
    refine zeta5_isPrim.pow_of_coprime u ?_
    rcases hu with rfl | rfl <;> decide
  have hmin : minpoly ℚ (zeta5 ^ u) = Polynomial.cyclotomic 5 ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible phi5_irred).symm
  intro h0
  have hdvd : Polynomial.cyclotomic 5 ℚ ∣ P := by
    rw [← hmin]; exact minpoly.dvd ℚ (zeta5 ^ u) h0
  have hle : (Polynomial.cyclotomic 5 ℚ).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hP
  have h4 : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
    rw [Polynomial.natDegree_cyclotomic]; decide
  omega

lemma aeval_zeta5_pow_phi5 (u : ℕ) (hu : u = 2 ∨ u = 3) :
    aeval (zeta5 ^ u) (Polynomial.cyclotomic 5 ℚ) = 0 := by
  have hprim : IsPrimitiveRoot (zeta5 ^ u) 5 := by
    refine zeta5_isPrim.pow_of_coprime u ?_
    rcases hu with rfl | rfl <;> decide
  have hmin : minpoly ℚ (zeta5 ^ u) = Polynomial.cyclotomic 5 ℚ :=
    (hprim.minpoly_eq_cyclotomic_of_irreducible phi5_irred).symm
  rw [← hmin]
  exact minpoly.aeval ℚ (zeta5 ^ u)

lemma algebraMap_rat_complex (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := rfl

lemma zeta5_linIndep (q0 q1 q2 q3 : ℚ)
    (h : (q0 : ℂ) + (q1 : ℂ) * zeta5 + (q2 : ℂ) * zeta5 ^ 2 + (q3 : ℂ) * zeta5 ^ 3 = 0) :
    q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
  let P : ℚ[X] := C q0 + C q1 * X + C q2 * X ^ 2 + C q3 * X ^ 3
  have haev : aeval zeta5 P = 0 := by
    simp only [P, map_add, map_mul, map_pow, aeval_C, aeval_X, algebraMap_rat_complex]
    exact h
  have hdeg : P.natDegree < 4 := by
    have h0 : (C q0 : ℚ[X]).natDegree ≤ 3 := by simp
    have h1 : (C q1 * X : ℚ[X]).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have h2 : (C q2 * X ^ 2 : ℚ[X]).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have h3 : (C q3 * X ^ 3 : ℚ[X]).natDegree ≤ 3 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hle : P.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h3)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ h2)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h0 h1)
    omega
  have hP0 : P = 0 := by
    by_contra hne
    exact aeval_zeta5_ne_zero_of_deg_lt_four P hne hdeg haev
  have hc : ∀ k : ℕ, P.coeff k = 0 := fun k => by rw [hP0]; simp
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp [P, Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

lemma exists_two_indep_ker (a b : Fin 4 → ℚ) :
    ∃ c d : Fin 4 → ℚ,
      (∑ m : Fin 4, c m * a m = 0) ∧ (∑ m : Fin 4, c m * b m = 0) ∧
      (∑ m : Fin 4, d m * a m = 0) ∧ (∑ m : Fin 4, d m * b m = 0) ∧
      c ≠ 0 ∧ (∀ r : ℚ, d ≠ r • c) := by
  let L : (Fin 4 → ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun c => (∑ m : Fin 4, c m * a m, ∑ m : Fin 4, c m * b m)
      map_add' := fun x y => by
        ext <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext <;> simp [mul_assoc, Finset.mul_sum] }
  have hker : 2 ≤ Module.finrank ℚ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℚ (Fin 4 → ℚ) = 4 := by simp
    have h3 : Module.finrank ℚ (LinearMap.range L) ≤ Module.finrank ℚ (ℚ × ℚ) :=
      Submodule.finrank_le _
    have h4 : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
    omega
  let B := Module.finBasis ℚ (LinearMap.ker L)
  have hlt0 : 0 < Module.finrank ℚ (LinearMap.ker L) := by omega
  have hlt1 : 1 < Module.finrank ℚ (LinearMap.ker L) := by omega
  let i0 : Fin (Module.finrank ℚ (LinearMap.ker L)) := ⟨0, hlt0⟩
  let i1 : Fin (Module.finrank ℚ (LinearMap.ker L)) := ⟨1, hlt1⟩
  let v0 : LinearMap.ker L := B i0
  let v1 : LinearMap.ker L := B i1
  refine ⟨v0.1, v1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst v0.2
  · exact congrArg Prod.snd v0.2
  · exact congrArg Prod.fst v1.2
  · exact congrArg Prod.snd v1.2
  · intro hc0
    have hv0 : v0 = 0 := Subtype.ext hc0
    exact B.ne_zero i0 hv0
  · intro r hrd
    have hv : v1 = r • v0 := Subtype.ext hrd
    have hli := B.linearIndependent
    have h01 : i0 ≠ i1 := by simp [i0, i1]
    have hsum0 : ∑ x : Fin (Module.finrank ℚ (LinearMap.ker L)),
        (if x = i1 then (1 : ℚ) else if x = i0 then -r else 0) • B x = 0 := by
      rw [Finset.sum_eq_add i1 i0 (Ne.symm h01)]
      · simp only [↓reduceIte, h01, one_smul]
        rw [show B i1 = v1 from rfl, show B i0 = v0 from rfl, hv, ← add_smul, add_neg_cancel, zero_smul]
      · intro x _ hx
        simp [hx.1, hx.2]
      · simp
      · simp
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hsum0 i1
    simp at hcoeff

lemma poly_of_fin4_deg (c : Fin 4 → ℚ) :
    (∑ m : Fin 4, C (c m) * X ^ m.1).natDegree < 4 := by
  have hle : (∑ m : Fin 4, C (c m) * X ^ m.1).natDegree ≤ 3 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro m _
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp; omega
  omega

lemma poly_of_fin4_coeff (c : Fin 4 → ℚ) (k : Fin 4) :
    (∑ m : Fin 4, C (c m) * X ^ m.1).coeff k.1 = c k := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_C_mul]
  · intro b _ hb
    have hne : k.1 ≠ b.1 := fun h => hb (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma poly_of_fin4_ne_zero (c : Fin 4 → ℚ) (hc : c ≠ 0) :
    ∑ m : Fin 4, C (c m) * X ^ m.1 ≠ 0 := by
  intro h0
  apply hc
  funext k
  have hk := congrArg (fun P : ℚ[X] => P.coeff k.1) h0
  rw [poly_of_fin4_coeff] at hk
  simpa using hk

lemma orbit_zero (u : ℕ) (hu : u = 2 ∨ u = 3) (ω₁ ω₂ z₁ z₂ : ℂ)
    (hspan : ∀ m : Fin 4, ∃ a b : ℚ,
      z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1) = (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    z₁ = 0 ∧ z₂ = 0 := by
  choose a b hab using hspan
  obtain ⟨c, d, hca, hcb, hda, hdb, hc0, hcd⟩ := exists_two_indep_ker a b
  let P : ℚ[X] := ∑ m : Fin 4, C (c m) * X ^ m.1
  let Q : ℚ[X] := ∑ m : Fin 4, C (d m) * X ^ m.1
  have hPne : P ≠ 0 := poly_of_fin4_ne_zero c hc0
  have hPdeg : P.natDegree < 4 := poly_of_fin4_deg c
  have hQdeg : Q.natDegree < 4 := poly_of_fin4_deg d
  have hP_rel : z₁ * aeval zeta5 P + z₂ * aeval (zeta5 ^ u) P = 0 := by
    have h1 : ∑ m : Fin 4, (c m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1)) = 0 := by
      calc ∑ m : Fin 4, (c m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1))
          = ∑ m : Fin 4, (c m : ℂ) * ((a m : ℂ) * ω₁ + (b m : ℂ) * ω₂) := by
              refine Finset.sum_congr rfl fun m _ => by rw [hab m]
        _ = (∑ m : Fin 4, ((c m * a m : ℚ) : ℂ)) * ω₁ +
            (∑ m : Fin 4, ((c m * b m : ℚ) : ℂ)) * ω₂ := by
              simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        _ = ((∑ m : Fin 4, c m * a m : ℚ) : ℂ) * ω₁ +
            ((∑ m : Fin 4, c m * b m : ℚ) : ℂ) * ω₂ := by
              simp [Rat.cast_sum]
        _ = 0 := by rw [hca, hcb]; simp
    have h2 : aeval zeta5 P = ∑ m : Fin 4, (c m : ℂ) * zeta5 ^ m.1 := by
      simp [P, map_sum, algebraMap_rat_complex]
    have h3 : aeval (zeta5 ^ u) P = ∑ m : Fin 4, (c m : ℂ) * zeta5 ^ (u * m.1) := by
      simp [P, map_sum, ← pow_mul, algebraMap_rat_complex]
    rw [h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h4 : ∑ x : Fin 4, (z₁ * ((c x : ℂ) * zeta5 ^ x.1) + z₂ * ((c x : ℂ) * zeta5 ^ (u * x.1))) =
        ∑ m : Fin 4, (c m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1)) := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
    exact h1
  have hQ_rel : z₁ * aeval zeta5 Q + z₂ * aeval (zeta5 ^ u) Q = 0 := by
    have h1 : ∑ m : Fin 4, (d m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1)) = 0 := by
      calc ∑ m : Fin 4, (d m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1))
          = ∑ m : Fin 4, (d m : ℂ) * ((a m : ℂ) * ω₁ + (b m : ℂ) * ω₂) := by
              refine Finset.sum_congr rfl fun m _ => by rw [hab m]
        _ = (∑ m : Fin 4, ((d m * a m : ℚ) : ℂ)) * ω₁ +
            (∑ m : Fin 4, ((d m * b m : ℚ) : ℂ)) * ω₂ := by
              simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        _ = ((∑ m : Fin 4, d m * a m : ℚ) : ℂ) * ω₁ +
            ((∑ m : Fin 4, d m * b m : ℚ) : ℂ) * ω₂ := by
              simp [Rat.cast_sum]
        _ = 0 := by rw [hda, hdb]; simp
    have h2 : aeval zeta5 Q = ∑ m : Fin 4, (d m : ℂ) * zeta5 ^ m.1 := by
      simp [Q, map_sum, algebraMap_rat_complex]
    have h3 : aeval (zeta5 ^ u) Q = ∑ m : Fin 4, (d m : ℂ) * zeta5 ^ (u * m.1) := by
      simp [Q, map_sum, ← pow_mul, algebraMap_rat_complex]
    rw [h2, h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h4 : ∑ x : Fin 4, (z₁ * ((d x : ℂ) * zeta5 ^ x.1) + z₂ * ((d x : ℂ) * zeta5 ^ (u * x.1))) =
        ∑ m : Fin 4, (d m : ℂ) * (z₁ * zeta5 ^ m.1 + z₂ * zeta5 ^ (u * m.1)) := by
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h4]
    exact h1
  have hdet : aeval zeta5 P * aeval (zeta5 ^ u) Q - aeval zeta5 Q * aeval (zeta5 ^ u) P ≠ 0 := by
    intro hdet0
    have hPz : aeval zeta5 P ≠ 0 := aeval_zeta5_ne_zero_of_deg_lt_four P hPne hPdeg
    have hPzu : aeval (zeta5 ^ u) P ≠ 0 := aeval_zeta5_pow_ne_zero u hu P hPne hPdeg
    have hnotdvd : ¬ Polynomial.cyclotomic 5 ℚ ∣ P := fun hd =>
      hPz ((aeval_zeta5_eq_zero_iff P).mpr hd)
    have hcop : IsCoprime (Polynomial.cyclotomic 5 ℚ) P :=
      phi5_irred.coprime_iff_not_dvd.mpr hnotdvd
    obtain ⟨S, R, hSR⟩ := hcop
    let T : ℚ[X] := (Q * R) % (Polynomial.cyclotomic 5 ℚ)
    have hphi_ne : Polynomial.cyclotomic 5 ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero 5 ℚ
    have hTdeg : T.natDegree < 4 := by
      have hlt : T.degree < (Polynomial.cyclotomic 5 ℚ).degree :=
        Polynomial.degree_mod_lt (Q * R) hphi_ne
      have h4 : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
        rw [Polynomial.natDegree_cyclotomic]; decide
      by_cases hT0 : T = 0
      · simp [hT0]
      · rw [Polynomial.degree_eq_natDegree hT0, Polynomial.degree_eq_natDegree hphi_ne, h4] at hlt
        exact_mod_cast hlt
    have hmod : Q * R = Polynomial.cyclotomic 5 ℚ * ((Q * R) / Polynomial.cyclotomic 5 ℚ) + T :=
      (EuclideanDomain.div_add_mod (Q * R) (Polynomial.cyclotomic 5 ℚ)).symm
    have hQ_eq_z : aeval zeta5 Q = aeval zeta5 P * aeval zeta5 T := by
      have h1 : aeval zeta5 (S * Polynomial.cyclotomic 5 ℚ + R * P) = 1 := by
        rw [hSR]; simp
      have hphi0 : aeval zeta5 (Polynomial.cyclotomic 5 ℚ) = 0 :=
        (aeval_zeta5_eq_zero_iff _).mpr dvd_rfl
      have hRP : aeval zeta5 R * aeval zeta5 P = 1 := by
        simpa [hphi0] using h1
      have hQR : aeval zeta5 Q * aeval zeta5 R = aeval zeta5 T := by
        have := congrArg (aeval zeta5) hmod
        simpa [hphi0] using this
      calc aeval zeta5 Q
          = aeval zeta5 Q * (aeval zeta5 R * aeval zeta5 P) := by rw [hRP, mul_one]
        _ = (aeval zeta5 Q * aeval zeta5 R) * aeval zeta5 P := by ring
        _ = aeval zeta5 P * aeval zeta5 T := by rw [hQR, mul_comm]
    have hQ_eq_zu : aeval (zeta5 ^ u) Q = aeval (zeta5 ^ u) P * aeval (zeta5 ^ u) T := by
      have h1 : aeval (zeta5 ^ u) (S * Polynomial.cyclotomic 5 ℚ + R * P) = 1 := by
        rw [hSR]; simp
      have hphi0 : aeval (zeta5 ^ u) (Polynomial.cyclotomic 5 ℚ) = 0 :=
        aeval_zeta5_pow_phi5 u hu
      have hRP : aeval (zeta5 ^ u) R * aeval (zeta5 ^ u) P = 1 := by
        simpa [hphi0] using h1
      have hQR : aeval (zeta5 ^ u) Q * aeval (zeta5 ^ u) R = aeval (zeta5 ^ u) T := by
        have := congrArg (aeval (zeta5 ^ u)) hmod
        simpa [hphi0] using this
      calc aeval (zeta5 ^ u) Q
          = aeval (zeta5 ^ u) Q * (aeval (zeta5 ^ u) R * aeval (zeta5 ^ u) P) := by
              rw [hRP, mul_one]
        _ = (aeval (zeta5 ^ u) Q * aeval (zeta5 ^ u) R) * aeval (zeta5 ^ u) P := by ring
        _ = aeval (zeta5 ^ u) P * aeval (zeta5 ^ u) T := by rw [hQR, mul_comm]
    have hTeq : aeval zeta5 T = aeval (zeta5 ^ u) T := by
      have hmul : aeval zeta5 P * aeval (zeta5 ^ u) P * (aeval (zeta5 ^ u) T - aeval zeta5 T) = 0 := by
        rw [hQ_eq_z, hQ_eq_zu] at hdet0
        linear_combination hdet0
      have hnz : aeval zeta5 P * aeval (zeta5 ^ u) P ≠ 0 := mul_ne_zero hPz hPzu
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hnz)).symm
    have hTexp : T = C (T.coeff 0) + C (T.coeff 1) * X + C (T.coeff 2) * X ^ 2 +
        C (T.coeff 3) * X ^ 3 := by
      ext k
      by_cases hk : k < 4
      · interval_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_C]
      · have hgt : T.natDegree < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have hk0 : k ≠ 0 := by omega
        have hk1 : 1 ≠ k := by omega
        have hk2 : k ≠ 2 := by omega
        have hk3 : k ≠ 3 := by omega
        simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, hk0, hk1, hk2, hk3]
    set t0 := T.coeff 0
    set t1 := T.coeff 1
    set t2 := T.coeff 2
    set t3 := T.coeff 3
    have hTz : aeval zeta5 T = (t0 : ℂ) + (t1 : ℂ) * zeta5 + (t2 : ℂ) * zeta5 ^ 2 +
        (t3 : ℂ) * zeta5 ^ 3 := by
      conv_lhs => rw [hTexp]
      simp [algebraMap_rat_complex]
    have hTzu : aeval (zeta5 ^ u) T = (t0 : ℂ) + (t1 : ℂ) * (zeta5 ^ u) +
        (t2 : ℂ) * (zeta5 ^ u) ^ 2 + (t3 : ℂ) * (zeta5 ^ u) ^ 3 := by
      conv_lhs => rw [hTexp]
      simp [algebraMap_rat_complex]
    rw [hTz, hTzu] at hTeq
    have ht123 : t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
      rcases hu with rfl | rfl
      · have h6 : zeta5 ^ 6 = zeta5 := by
          calc zeta5 ^ 6 = zeta5 ^ 5 * zeta5 := by ring
            _ = zeta5 := by rw [zeta5_pow_five, one_mul]
        have hlin : ((t2 : ℚ) : ℂ) + ((t1 + t2 - t3 : ℚ) : ℂ) * zeta5 +
            ((2 * t2 - t1 : ℚ) : ℂ) * zeta5 ^ 2 + ((t3 + t2 : ℚ) : ℂ) * zeta5 ^ 3 = 0 := by
          push_cast
          have hpow4 := zeta5_pow_four
          linear_combination hTeq + (t2 : ℂ) * hpow4 + (t3 : ℂ) * h6
        have ⟨h0, h1, h2, h3⟩ := zeta5_linIndep _ _ _ _ hlin
        exact ⟨by linarith, h0, by linarith⟩
      · have h6 : zeta5 ^ 6 = zeta5 := by
          calc zeta5 ^ 6 = zeta5 ^ 5 * zeta5 := by ring
            _ = zeta5 := by rw [zeta5_pow_five, one_mul]
        have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by
          calc zeta5 ^ 9 = zeta5 ^ 5 * zeta5 ^ 4 := by ring
            _ = zeta5 ^ 4 := by rw [zeta5_pow_five, one_mul]
        have hlin : ((t3 : ℚ) : ℂ) + ((t1 - t2 + t3 : ℚ) : ℂ) * zeta5 +
            ((t2 + t3 : ℚ) : ℂ) * zeta5 ^ 2 + ((2 * t3 - t1 : ℚ) : ℂ) * zeta5 ^ 3 = 0 := by
          push_cast
          have hpow4 := zeta5_pow_four
          linear_combination hTeq + (t3 : ℂ) * hpow4 + (t2 : ℂ) * h6 + (t3 : ℂ) * h9
        have ⟨h0, h1, h2, h3⟩ := zeta5_linIndep _ _ _ _ hlin
        exact ⟨by linarith, by linarith, h0⟩
    have hTconst : T = C t0 := by
      rw [hTexp, ht123.1, ht123.2.1, ht123.2.2]; simp
    have hQP0 : aeval zeta5 (Q - C t0 * P) = 0 := by
      simp only [map_sub, map_mul, aeval_C, hQ_eq_z, hTconst]
      ring
    have hQPdeg : (Q - C t0 * P).natDegree < 4 := by
      have h1 : (C t0 * P).natDegree ≤ 3 :=
        (Polynomial.natDegree_mul_le).trans (by simp; omega)
      have h2 : Q.natDegree ≤ 3 := by omega
      have h3 : (Q - C t0 * P).natDegree ≤ 3 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le h2 h1)
      omega
    have hQP : Q = C t0 * P := by
      by_contra hne
      exact aeval_zeta5_ne_zero_of_deg_lt_four (Q - C t0 * P) (sub_ne_zero.mpr hne) hQPdeg hQP0
    apply hcd t0
    funext k
    have hk := congrArg (fun R : ℚ[X] => R.coeff k.1) hQP
    rw [poly_of_fin4_coeff, Polynomial.coeff_C_mul, poly_of_fin4_coeff] at hk
    exact hk
  have hz1 : z₁ = 0 := by
    have h := mul_eq_zero.mp (show z₁ * (aeval zeta5 P * aeval (zeta5 ^ u) Q -
        aeval zeta5 Q * aeval (zeta5 ^ u) P) = 0 by
      linear_combination aeval (zeta5 ^ u) Q * hP_rel - aeval (zeta5 ^ u) P * hQ_rel)
    exact h.resolve_right hdet
  have hz2 : z₂ = 0 := by
    have h := mul_eq_zero.mp (show z₂ * (aeval zeta5 P * aeval (zeta5 ^ u) Q -
        aeval zeta5 Q * aeval (zeta5 ^ u) P) = 0 by
      linear_combination aeval zeta5 P * hQ_rel - aeval zeta5 Q * hP_rel)
    exact h.resolve_right hdet
  exact ⟨hz1, hz2⟩

lemma zeta5_pow_mod (n : ℕ) : zeta5 ^ n = zeta5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

lemma sum_fin5_zeta5_pow (a : ℕ) :
    (∑ j : Fin 5, zeta5 ^ (a * j.1)) = if a % 5 = 0 then 5 else 0 := by
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, pow_zero]
  have hmod : ∀ k : ℕ, zeta5 ^ (a * k) = zeta5 ^ ((a % 5) * k) := by
    intro k
    rw [zeta5_pow_mod (a * k), zeta5_pow_mod ((a % 5) * k)]
    congr 1
    rw [Nat.mul_mod, Nat.mul_mod (a % 5), Nat.mod_mod]
    simp [Nat.mod_mod]
  have hr : a % 5 < 5 := Nat.mod_lt a (by norm_num)
  set r := a % 5 with hr_def
  change 1 + zeta5 ^ a + zeta5 ^ (a * 2) + zeta5 ^ (a * 3) + zeta5 ^ (a * 4) =
    if r = 0 then 5 else 0
  rw [zeta5_pow_mod a, ← hr_def, hmod 2, hmod 3, hmod 4]
  interval_cases r
  · norm_num
  · simp [zeta5_sum]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have h6 : zeta5 ^ 6 = zeta5 := by rw [zeta5_pow_mod]; simp
    have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [zeta5_pow_mod]
    linear_combination zeta5_sum + h6 + h8
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have h6 : zeta5 ^ 6 = zeta5 := by rw [zeta5_pow_mod]; simp
    have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by rw [zeta5_pow_mod]
    have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by rw [zeta5_pow_mod]
    linear_combination zeta5_sum + h6 + h9 + h12
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [zeta5_pow_mod]
    have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by rw [zeta5_pow_mod]
    have h16 : zeta5 ^ 16 = zeta5 := by rw [zeta5_pow_mod]; simp
    linear_combination zeta5_sum + h8 + h12 + h16

def tr5 (n : ℕ) : ℚ := if n % 5 = 0 then 4 else -1

lemma tr5_eq_sum (n : ℕ) : (tr5 n : ℂ) =
    zeta5 ^ n + zeta5 ^ (2 * n) + zeta5 ^ (3 * n) + zeta5 ^ (4 * n) := by
  have h := sum_fin5_zeta5_pow n
  rw [Fin.sum_univ_five] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, pow_zero] at h
  change 1 + zeta5 ^ n + zeta5 ^ (n * 2) + zeta5 ^ (n * 3) + zeta5 ^ (n * 4) =
    if n % 5 = 0 then 5 else 0 at h
  rw [mul_comm n 2, mul_comm n 3, mul_comm n 4] at h
  unfold tr5
  split_ifs with h0
  · rw [if_pos h0] at h
    push_cast; linear_combination -h
  · rw [if_neg h0] at h
    push_cast; linear_combination -h

lemma dft_extract (z00 z10 z01 z20 z11 z02 : ℂ) (a0 b0 m : ℕ) :
    (∑ j : Fin 5, ∑ k : Fin 5,
      (tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) : ℂ) *
        (z00 * zeta5 ^ (1 * j.1 + 1 * k.1) +
         z10 * zeta5 ^ (2 * j.1 + 1 * k.1) +
         z01 * zeta5 ^ (1 * j.1 + 2 * k.1) +
         z20 * zeta5 ^ (3 * j.1 + 1 * k.1) +
         z11 * zeta5 ^ (2 * j.1 + 2 * k.1) +
         z02 * zeta5 ^ (1 * j.1 + 3 * k.1))) =
    25 * (∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
        ((if (1 + 4 * u * a0) % 5 = 0 ∧ (1 + 4 * u * b0) % 5 = 0 then z00 * zeta5 ^ (u * m) else 0) +
         (if (2 + 4 * u * a0) % 5 = 0 ∧ (1 + 4 * u * b0) % 5 = 0 then z10 * zeta5 ^ (u * m) else 0) +
         (if (1 + 4 * u * a0) % 5 = 0 ∧ (2 + 4 * u * b0) % 5 = 0 then z01 * zeta5 ^ (u * m) else 0) +
         (if (3 + 4 * u * a0) % 5 = 0 ∧ (1 + 4 * u * b0) % 5 = 0 then z20 * zeta5 ^ (u * m) else 0) +
         (if (2 + 4 * u * a0) % 5 = 0 ∧ (2 + 4 * u * b0) % 5 = 0 then z11 * zeta5 ^ (u * m) else 0) +
         (if (1 + 4 * u * a0) % 5 = 0 ∧ (3 + 4 * u * b0) % 5 = 0 then z02 * zeta5 ^ (u * m) else 0))) := by
  have hsingle : ∀ (p q : ℕ) (z : ℂ),
      (∑ j : Fin 5, ∑ k : Fin 5,
        (tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) : ℂ) * (z * zeta5 ^ (p * j.1 + q * k.1))) =
      25 * ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
        if (p + 4 * u * a0) % 5 = 0 ∧ (q + 4 * u * b0) % 5 = 0 then z * zeta5 ^ (u * m) else 0 := by
    intro p q z
    have htr : ∀ j k : Fin 5, (tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) : ℂ) =
        ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ), zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) := by
      intro j k
      rw [tr5_eq_sum]
      simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
    simp_rw [htr, Finset.sum_mul]
    have hswap : ∀ j : Fin 5,
        (∑ k : Fin 5, ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
          zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1))) =
        ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ k : Fin 5,
          zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1)) :=
      fun _ => Finset.sum_comm
    calc ∑ j : Fin 5, ∑ k : Fin 5, ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
            zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1))
        = ∑ j : Fin 5, ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ k : Fin 5,
            zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1)) := by
            refine Finset.sum_congr rfl fun j _ => hswap j
      _ = ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ j : Fin 5, ∑ k : Fin 5,
            zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1)) :=
            Finset.sum_comm
      _ = 25 * ∑ u ∈ ({1, 2, 3, 4} : Finset ℕ),
            if (p + 4 * u * a0) % 5 = 0 ∧ (q + 4 * u * b0) % 5 = 0 then z * zeta5 ^ (u * m) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hfac : ∀ j k : Fin 5,
              zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1)) =
              (z * zeta5 ^ (u * m)) * zeta5 ^ ((p + 4 * u * a0) * j.1) * zeta5 ^ ((q + 4 * u * b0) * k.1) := by
            intro j k
            have he : u * (m + 4 * a0 * j.1 + 4 * b0 * k.1) + (p * j.1 + q * k.1) =
                u * m + (p + 4 * u * a0) * j.1 + (q + 4 * u * b0) * k.1 := by ring
            calc zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * (z * zeta5 ^ (p * j.1 + q * k.1))
                = z * (zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1)) * zeta5 ^ (p * j.1 + q * k.1)) := by ring
              _ = z * zeta5 ^ (u * (m + 4 * a0 * j.1 + 4 * b0 * k.1) + (p * j.1 + q * k.1)) := by rw [← pow_add]
              _ = z * zeta5 ^ (u * m + (p + 4 * u * a0) * j.1 + (q + 4 * u * b0) * k.1) := by rw [he]
              _ = (z * zeta5 ^ (u * m)) * zeta5 ^ ((p + 4 * u * a0) * j.1) * zeta5 ^ ((q + 4 * u * b0) * k.1) := by
                  rw [pow_add, pow_add]; ring
          simp_rw [hfac, ← Finset.mul_sum, sum_fin5_zeta5_pow]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, sum_fin5_zeta5_pow]
          by_cases h1 : (p + 4 * u * a0) % 5 = 0 <;> by_cases h2 : (q + 4 * u * b0) % 5 = 0
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hsingle 1 1 z00, hsingle 2 1 z10, hsingle 1 2 z01, hsingle 3 1 z20, hsingle 2 2 z11, hsingle 1 3 z02]

theorem dft_rank2_all_zero (ω₁ ω₂ z00 z10 z01 z20 z11 z02 : ℂ)
    (hlat : ∀ j k : Fin 5, ∃ a b : ℤ,
      z00 * zeta5 ^ (1 * j.1 + 1 * k.1) +
      z10 * zeta5 ^ (2 * j.1 + 1 * k.1) +
      z01 * zeta5 ^ (1 * j.1 + 2 * k.1) +
      z20 * zeta5 ^ (3 * j.1 + 1 * k.1) +
      z11 * zeta5 ^ (2 * j.1 + 2 * k.1) +
      z02 * zeta5 ^ (1 * j.1 + 3 * k.1) = (a : ℂ) * ω₁ + (b : ℂ) * ω₂) :
    z00 = 0 ∧ z10 = 0 ∧ z01 = 0 ∧ z20 = 0 ∧ z11 = 0 ∧ z02 = 0 := by
  choose a b hab using hlat
  have hcomb : ∀ (a0 b0 m : ℕ), ∃ p q : ℚ,
      (∑ j : Fin 5, ∑ k : Fin 5,
        (tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) : ℂ) *
          (z00 * zeta5 ^ (1 * j.1 + 1 * k.1) +
           z10 * zeta5 ^ (2 * j.1 + 1 * k.1) +
           z01 * zeta5 ^ (1 * j.1 + 2 * k.1) +
           z20 * zeta5 ^ (3 * j.1 + 1 * k.1) +
           z11 * zeta5 ^ (2 * j.1 + 2 * k.1) +
           z02 * zeta5 ^ (1 * j.1 + 3 * k.1))) = (p : ℂ) * ω₁ + (q : ℂ) * ω₂ := by
    intro a0 b0 m
    refine ⟨∑ j : Fin 5, ∑ k : Fin 5, tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) * (a j k : ℚ),
            ∑ j : Fin 5, ∑ k : Fin 5, tr5 (m + 4 * a0 * j.1 + 4 * b0 * k.1) * (b j k : ℚ), ?_⟩
    simp_rw [hab]
    push_cast
    simp [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have horb1 : z00 = 0 ∧ z11 = 0 := by
    apply orbit_zero 2 (Or.inl rfl) ω₁ ω₂ z00 z11
    intro m
    obtain ⟨p, q, hpq⟩ := hcomb 1 1 m.1
    rw [dft_extract] at hpq
    simp [Finset.sum_insert, Finset.sum_singleton] at hpq
    refine ⟨p / 25, q / 25, ?_⟩
    push_cast
    have h25 : (25 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h25
    linear_combination hpq
  have horb2 : z10 = 0 ∧ z02 = 0 := by
    apply orbit_zero 3 (Or.inr rfl) ω₁ ω₂ z10 z02
    intro m
    obtain ⟨p, q, hpq⟩ := hcomb 2 1 m.1
    rw [dft_extract] at hpq
    simp [Finset.sum_insert, Finset.sum_singleton] at hpq
    refine ⟨p / 25, q / 25, ?_⟩
    push_cast
    have h25 : (25 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h25
    linear_combination hpq
  have horb3 : z01 = 0 ∧ z20 = 0 := by
    apply orbit_zero 3 (Or.inr rfl) ω₁ ω₂ z01 z20
    intro m
    obtain ⟨p, q, hpq⟩ := hcomb 1 2 m.1
    rw [dft_extract] at hpq
    simp [Finset.sum_insert, Finset.sum_singleton] at hpq
    refine ⟨p / 25, q / 25, ?_⟩
    push_cast
    have h25 : (25 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h25
    linear_combination hpq
  exact ⟨horb1.1, horb2.1, horb3.1, horb3.2, horb1.2, horb2.2⟩

end MSE3043380_M5

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3043380.main) := by
  intro hmain
  obtain ⟨A, B, Pa, Qa, Pb, Qb, hΔ, hcurve, hnonconst⟩ := hmain 5 (by decide)
  have hΔC : (4 : ℂ) * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
  obtain ⟨d⟩ := MSE3043380_M1.build_rational_form_data hΔ hcurve hnonconst
  obtain ⟨c, hc_ne, hc_eq⟩ := MSE3043380_M2.regular_holomorphic_form hΔC
    d.aNum d.bNum d.F (MSE3043380_M1.derivNum5 d.aNum d.Da) d.Da d.Db d.DF
    d.hDa_ne d.hDb_ne d.hDF_ne d.hF_ne d.hcurveC d.hb_ne d.hF_eq
    MSE3043380_M1.dft5_inv
    (fun hx hy hxy hrel hD hy0 => MSE3043380_M1.hasDerivAt_eval5_div d.aNum d.Da hx hy hxy hrel hD hy0)
  obtain ⟨ω₁, ω₂, hlat⟩ := MSE3043380_M3.elliptic_period_lattice (A : ℂ) (B : ℂ) hΔC
  let badX : Finset ℂ := (d.Da.roots.toFinset ∪ d.Db.roots.toFinset) ∪ d.DF.roots.toFinset
  let Bad : Finset ℂ := badX.image (fun z => z ^ 5)
  have hnotBad_eval : ∀ z : ℂ, z ^ 5 ∉ Bad →
      d.Da.eval z ≠ 0 ∧ d.Db.eval z ≠ 0 ∧ d.DF.eval z ≠ 0 := by
    intro z hz
    have hnot : z ∉ badX := fun hm => hz (Finset.mem_image.mpr ⟨z, hm, rfl⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro h0; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots d.hDa_ne).mpr h0)))
    · intro h0; apply hnot
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots d.hDb_ne).mpr h0)))
    · intro h0; apply hnot
      exact Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots d.hDF_ne).mpr h0))
  obtain ⟨x, y, P, hxy_cont, hx_diff, hy_diff, hxy_curve, hxy_cyc, hP_ne, hP_rot⟩ :=
    MSE3043380_M4.exists_pochhammer_loop Bad
  have hlat_all : ∀ j k : Fin 5, ∃ m n : ℤ,
      (c 0 * P 0) * MSE3043380_M5.zeta5 ^ (1 * j.1 + 1 * k.1) +
      (c 1 * P 1) * MSE3043380_M5.zeta5 ^ (2 * j.1 + 1 * k.1) +
      (c 2 * P 2) * MSE3043380_M5.zeta5 ^ (1 * j.1 + 2 * k.1) +
      (c 3 * P 3) * MSE3043380_M5.zeta5 ^ (3 * j.1 + 1 * k.1) +
      (c 4 * P 4) * MSE3043380_M5.zeta5 ^ (2 * j.1 + 2 * k.1) +
      (c 5 * P 5) * MSE3043380_M5.zeta5 ^ (1 * j.1 + 3 * k.1) =
        (m : ℂ) * ω₁ + (n : ℂ) * ω₂ := by
    intro j k
    let xjk : Fin 12 → ℝ → ℂ := fun i t => MSE3043380_M4.zeta5 ^ j.1 * x i t
    let yjk : Fin 12 → ℝ → ℂ := fun i t => MSE3043380_M4.zeta5 ^ k.1 * y i t
    let a : Fin 12 → ℝ → ℂ := fun i t =>
      MSE3043380_M1.eval5 d.aNum (xjk i t) (yjk i t) / d.Da.eval (xjk i t)
    let b : Fin 12 → ℝ → ℂ := fun i t =>
      MSE3043380_M1.eval5 d.bNum (xjk i t) (yjk i t) / d.Db.eval (xjk i t)
    have hpow5_j : (MSE3043380_M4.zeta5 ^ j.1) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm j.1 5, pow_mul, MSE3043380_M4.zeta5_pow_five, one_pow]
    have hpow5_k : (MSE3043380_M4.zeta5 ^ k.1) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm k.1 5, pow_mul, MSE3043380_M4.zeta5_pow_five, one_pow]
    have hjk_curve : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        xjk i t ^ 5 + yjk i t ^ 5 = 1 ∧ xjk i t ^ 5 ∉ Bad ∧ xjk i t ≠ 0 ∧ yjk i t ≠ 0 := by
      intro i t ht
      obtain ⟨hc, hnb, hx0, hy0⟩ := hxy_curve i t ht
      have hx5 : xjk i t ^ 5 = x i t ^ 5 := by dsimp [xjk]; rw [mul_pow, hpow5_j, one_mul]
      have hy5 : yjk i t ^ 5 = y i t ^ 5 := by dsimp [yjk]; rw [mul_pow, hpow5_k, one_mul]
      refine ⟨by rw [hx5, hy5]; exact hc, by rw [hx5]; exact hnb,
        mul_ne_zero (pow_ne_zero _ MSE3043380_M4.zeta5_ne_zero) hx0,
        mul_ne_zero (pow_ne_zero _ MSE3043380_M4.zeta5_ne_zero) hy0⟩
    have hjk_eval_ne : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        d.Da.eval (xjk i t) ≠ 0 ∧ d.Db.eval (xjk i t) ≠ 0 ∧ d.DF.eval (xjk i t) ≠ 0 :=
      fun i t ht => hnotBad_eval (xjk i t) (hjk_curve i t ht).2.1
    have hjk_cont : ∀ i, ContinuousOn (xjk i) (Set.Icc 0 1) ∧ ContinuousOn (yjk i) (Set.Icc 0 1) :=
      fun i => ⟨continuousOn_const.mul (hxy_cont i).1, continuousOn_const.mul (hxy_cont i).2⟩
    have heval5_cont : ∀ (p : Fin 5 → Polynomial ℂ) (i : Fin 12),
        ContinuousOn (fun t => MSE3043380_M1.eval5 p (xjk i t) (yjk i t)) (Set.Icc 0 1) := by
      intro p i
      unfold MSE3043380_M1.eval5
      refine continuousOn_finsetSum _ fun m _ => ?_
      exact ((p m).continuous.comp_continuousOn (hjk_cont i).1).mul ((hjk_cont i).2.pow m.1)
    have hab_cont : ∀ i, ContinuousOn (a i) (Set.Icc 0 1) ∧ ContinuousOn (b i) (Set.Icc 0 1) := by
      intro i
      refine ⟨(heval5_cont d.aNum i).div (d.Da.continuous.comp_continuousOn (hjk_cont i).1)
                (fun t ht => (hjk_eval_ne i t ht).1),
              (heval5_cont d.bNum i).div (d.Db.continuous.comp_continuousOn (hjk_cont i).1)
                (fun t ht => (hjk_eval_ne i t ht).2.1)⟩
    have hab_cur : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        b i t ^ 2 = a i t ^ 3 + (A : ℂ) * a i t + (B : ℂ) ∧ b i t ≠ 0 := by
      intro i t ht
      have hcur := hjk_curve i t ht
      have hev := hjk_eval_ne i t ht
      exact ⟨d.hcurveC (xjk i t) (yjk i t) hcur.1 hev.1 hev.2.1,
             d.hb_ne (xjk i t) (yjk i t) hcur.1 hev.2.2 hev.2.1⟩
    have ha_diff_and_eq : ∀ i, ∃ a' : ℝ → ℂ, ContinuousOn a' (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (a i) (a' t) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          deriv (a i) t / (2 * b i t) =
            (c 0 + c 1 * xjk i t + c 2 * yjk i t +
             c 3 * xjk i t ^ 2 + c 4 * (xjk i t * yjk i t) + c 5 * yjk i t ^ 2) *
            (deriv (xjk i) t / yjk i t ^ 4)) := by
      intro i
      obtain ⟨x', hx'_cont, hx'_d⟩ := hx_diff i
      obtain ⟨y', hy'_cont, hy'_d⟩ := hy_diff i
      let xjk' : ℝ → ℂ := fun t => MSE3043380_M4.zeta5 ^ j.1 * x' t
      let yjk' : ℝ → ℂ := fun t => MSE3043380_M4.zeta5 ^ k.1 * y' t
      let a' : ℝ → ℂ := fun t =>
        (MSE3043380_M1.eval5 (MSE3043380_M1.derivNum5 d.aNum d.Da) (xjk i t) (yjk i t) /
          d.Da.eval (xjk i t) ^ 2) * (xjk' t / yjk i t ^ 4)
      have ha'_cont : ContinuousOn a' (Set.Icc 0 1) :=
        ((heval5_cont _ i).div ((d.Da.continuous.comp_continuousOn (hjk_cont i).1).pow 2)
          (fun t ht => pow_ne_zero 2 (hjk_eval_ne i t ht).1)).mul
        ((continuousOn_const.mul hx'_cont).div ((hjk_cont i).2.pow 4)
          (fun t ht => pow_ne_zero 4 (hjk_curve i t ht).2.2.2))
      have ha'_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (a i) (a' t) t := by
        intro t ht
        have hxd : HasDerivAt (xjk i) (xjk' t) t := (hx'_d t ht).const_mul _
        have hyd : HasDerivAt (yjk i) (yjk' t) t := (hy'_d t ht).const_mul _
        have hsum_d : HasDerivAt (fun s => xjk i s ^ 5 + yjk i s ^ 5)
            (((5 : ℕ) : ℂ) * xjk i t ^ 4 * xjk' t + ((5 : ℕ) : ℂ) * yjk i t ^ 4 * yjk' t) t :=
          (hxd.pow 5).add (hyd.pow 5)
        have hconst_d : HasDerivWithinAt (fun s => xjk i s ^ 5 + yjk i s ^ 5) 0 (Set.Icc 0 1) t :=
          (hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℂ)).congr
            (fun s hs => (hjk_curve i s hs).1) (hjk_curve i t ht).1
        have hsum0 : ((5 : ℕ) : ℂ) * xjk i t ^ 4 * xjk' t + ((5 : ℕ) : ℂ) * yjk i t ^ 4 * yjk' t = 0 :=
          (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc 0 1) hsum_d.hasDerivWithinAt hconst_d
        have hrel : yjk i t ^ 4 * yjk' t = -(xjk i t ^ 4) * xjk' t := by
          push_cast at hsum0
          have h5 : (5 : ℂ) ≠ 0 := by norm_num
          apply mul_left_cancel₀ h5
          linear_combination hsum0
        exact MSE3043380_M1.hasDerivAt_eval5_div d.aNum d.Da hxd hyd
          (hjk_curve i t ht).1 hrel (hjk_eval_ne i t ht).1 (hjk_curve i t ht).2.2.2
      refine ⟨a', ha'_cont, ha'_d, ?_⟩
      intro t ht
      have hxd : HasDerivAt (xjk i) (xjk' t) t := (hx'_d t ht).const_mul _
      rw [(ha'_d t ht).deriv, hxd.deriv]
      dsimp [a', b]
      have hcur := hjk_curve i t ht
      have hev := hjk_eval_ne i t ht
      have hfeq := d.hF_eq (xjk i t) (yjk i t) hcur.1 hev.1 hev.2.1 hev.2.2
      have hceq := hc_eq (xjk i t) (yjk i t) hcur.1 hev.2.2
      have heval5_eq : MSE3043380_M2.eval5 = MSE3043380_M1.eval5 := rfl
      rw [heval5_eq] at hceq
      rw [mul_div_right_comm, ← hfeq, hceq]
    have hab_cyc : ∀ i : Fin 12,
        a i 1 = a ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0 ∧
        b i 1 = b ⟨(i.1 + 1) % 12, Nat.mod_lt _ (by decide)⟩ 0 := by
      intro i
      have hc := hxy_cyc i
      dsimp [a, b, xjk, yjk]
      rw [hc.1, hc.2]
      exact ⟨rfl, rfl⟩
    obtain ⟨m, n, hmn⟩ := hlat 12 (by decide) a b hab_cont hab_cur
      (fun i => let ⟨a', hc, hd, _⟩ := ha_diff_and_eq i; ⟨a', hc, hd⟩) hab_cyc
    refine ⟨m, n, ?_⟩
    have hrot := hP_rot j k c
    change (∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
      (c 0 + c 1 * xjk i t + c 2 * yjk i t +
       c 3 * xjk i t ^ 2 + c 4 * (xjk i t * yjk i t) + c 5 * yjk i t ^ 2) *
      (deriv (xjk i) t / yjk i t ^ 4)) = _ at hrot
    have hsum_eq : (∑ i : Fin 12, ∫ t in (0 : ℝ)..1, deriv (a i) t / (2 * b i t)) =
        ∑ i : Fin 12, ∫ t in (0 : ℝ)..1,
          (c 0 + c 1 * xjk i t + c 2 * yjk i t +
           c 3 * xjk i t ^ 2 + c 4 * (xjk i t * yjk i t) + c 5 * yjk i t ^ 2) *
          (deriv (xjk i) t / yjk i t ^ 4) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨_, _, _, heq⟩ := ha_diff_and_eq i
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact heq t ht
    have hzeta : MSE3043380_M4.zeta5 = MSE3043380_M5.zeta5 := rfl
    rw [hzeta] at hrot
    rw [← hrot, ← hsum_eq]
    exact hmn
  have hall0 := MSE3043380_M5.dft_rank2_all_zero ω₁ ω₂
    (c 0 * P 0) (c 1 * P 1) (c 2 * P 2) (c 3 * P 3) (c 4 * P 4) (c 5 * P 5) hlat_all
  obtain ⟨m, hm⟩ := hc_ne
  fin_cases m
  · exact mul_ne_zero hm (hP_ne 0) hall0.1
  · exact mul_ne_zero hm (hP_ne 1) hall0.2.1
  · exact mul_ne_zero hm (hP_ne 2) hall0.2.2.1
  · exact mul_ne_zero hm (hP_ne 3) hall0.2.2.2.1
  · exact mul_ne_zero hm (hP_ne 4) hall0.2.2.2.2.1
  · exact mul_ne_zero hm (hP_ne 5) hall0.2.2.2.2.2
