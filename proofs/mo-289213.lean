import OMAStatements.S_mo_289213

namespace OMA.P_mo_289213

open OMA.S_mo_289213

/-! ### Section 1: Elementary Field Helpers -/

private theorem two_mul_two_eq_four {K : Type*} [Ring K] : (2 : K) * 2 = 4 := by
  calc (2 : K) * 2 = (2 : K) + 2 := mul_two 2
    _ = ((2 + 2 : ℕ) : K) := (Nat.cast_add 2 2).symm
    _ = 4 := rfl


private theorem neg_sq' {K : Type*} [Ring K] (a : K) : (-a) ^ 2 = a ^ 2 := by
  rw [sq, sq, neg_mul_neg]

private theorem add3_sq {K : Type*} [CommRing K] (x y z : K) :
    (x + y + z) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y + 2 * y * z + 2 * x * z := by
  rw [sq, sq, sq, sq]
  simp only [add_mul, mul_add, two_mul]
  rw [mul_comm y x, mul_comm z x, mul_comm z y]
  simp only [add_left_comm, add_comm, add_assoc]

private theorem int_sq_nonneg (n : ℤ) : (0 : ℤ) ≤ n ^ 2 := by
  rw [sq]
  cases n with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k => exact Int.natCast_nonneg ((k + 1) * (k + 1))

private theorem rat_num_eq (s : ℚ) : (s.num : ℚ) = s * (s.den : ℚ) := by
  have hden : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_nz
  have h := Rat.num_div_den s
  calc (s.num : ℚ) = (s.num : ℚ) / (s.den : ℚ) * (s.den : ℚ) := (div_mul_cancel₀ _ hden).symm
    _ = s * (s.den : ℚ) := by rw [h]

private theorem four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [← two_mul_two_eq_four]
  exact mul_ne_zero h2 h2

private theorem sq_eq_sq_iff {K : Type*} [Field K] (a b : K) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hprod : (a - b) * (a + b) = 0 := by
      calc (a - b) * (a + b)
          = a * a + a * b - (b * a + b * b) := by rw [sub_mul, mul_add, mul_add]
        _ = a ^ 2 - b ^ 2 := by
            rw [sq, sq, mul_comm b a]
            simp only [sub_eq_add_neg, neg_add]
            calc a * a + a * b + (-(a * b) + -(b * b))
                = a * a + (a * b + -(a * b)) + -(b * b) := by ac_rfl
              _ = a * a + -(b * b) := by rw [add_neg_cancel, add_zero]
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · rfl
    · exact neg_sq' b

private theorem quadExt_ext {K : Type*} {d : K} {z w : QuadExt K d}
    (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp only [QuadExt.mk.injEq]; exact ⟨hr, hi⟩

/-! ### Section 2: Part 1 — Galois-Quotient Embedding & Exact Image Characterization -/

private theorem part1a_invariance_and_sep {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d : K} (hd : ∀ s : K, s ^ 2 ≠ d) :
    (∀ z : QuadExt K d, phiAff (qConj z) = phiAff z) ∧
    (∀ z₁ z₂ : QuadExt K d, phiAff z₁ = phiAff z₂ ↔ z₂ = z₁ ∨ z₂ = qConj z₁) := by
  have hd0 : d ≠ 0 := fun h => hd 0 (by rw [h, sq, mul_zero])
  constructor
  · intro z
    dsimp only [phiAff, qConj, qNorm, qTrace]
    rw [neg_sq']
  · intro z₁ z₂
    constructor
    · intro heq
      have hnorm : z₁.re ^ 2 - d * z₁.im ^ 2 = z₂.re ^ 2 - d * z₂.im ^ 2 :=
        congrArg Prod.fst heq
      have htr : 2 * z₁.re = 2 * z₂.re := congrArg (fun p => p.2.1) heq
      have hre : z₂.re = z₁.re := (mul_left_cancel₀ h2 htr).symm
      rw [hre] at hnorm
      have him_mul : d * z₁.im ^ 2 = d * z₂.im ^ 2 := by
        have h1 : -(d * z₁.im ^ 2) = -(d * z₂.im ^ 2) := by
          simp only [sub_eq_add_neg] at hnorm
          exact add_left_cancel hnorm
        exact neg_inj.mp h1
      have him_sq : z₂.im ^ 2 = z₁.im ^ 2 := (mul_left_cancel₀ hd0 him_mul).symm
      rcases (sq_eq_sq_iff z₂.im z₁.im).mp him_sq with him | him
      · exact Or.inl (quadExt_ext hre him)
      · exact Or.inr (quadExt_ext hre him)
    · rintro (rfl | rfl)
      · rfl
      · dsimp only [phiAff, qConj, qNorm, qTrace]
        rw [neg_sq']

private theorem discForm_phiAff {K : Type*} [CommRing K] {d : K} (z : QuadExt K d) :
    discForm (phiAff z) = 4 * d * z.im ^ 2 := by
  dsimp only [discForm, phiAff, qNorm, qTrace]
  rw [mul_pow, sq (2 : K), two_mul_two_eq_four, mul_one, mul_sub]
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  rw [← add_assoc, add_neg_cancel, zero_add, mul_assoc]

private theorem part1b_horizon {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d : K} (hd : ∀ s : K, s ^ 2 ≠ d) (z : QuadExt K d) :
    discForm (phiAff z) = 4 * d * z.im ^ 2 ∧
    (discForm (phiAff z) = 0 ↔ z.im = 0) := by
  have hd0 : d ≠ 0 := fun h => hd 0 (by rw [h, sq, mul_zero])
  have h4d : (4 : K) * d ≠ 0 := mul_ne_zero (four_ne_zero h2) hd0
  refine ⟨discForm_phiAff z, ?_⟩
  rw [discForm_phiAff z]
  constructor
  · intro h
    have hsq : z.im ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left h4d
    rw [sq] at hsq
    exact (mul_eq_zero.mp hsq).elim id id
  · intro h; rw [h, sq, mul_zero, mul_zero]

private theorem discForm_scale {K : Type*} [CommRing K] (c : K) (P : K × K × K) :
    discForm (c * P.1, c * P.2.1, c * P.2.2) = c ^ 2 * discForm P := by
  dsimp only [discForm]
  rw [mul_pow, mul_sub]
  congr 1
  rw [sq]
  ac_rfl

private theorem part1c_image {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d : K} (P : K × K × K) (hZ : P.2.2 ≠ 0) :
    (∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z)) ↔
    (∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2) := by
  constructor
  · rintro ⟨z, him, c, hc, hP⟩
    have hdisc : discForm (phiAff z) = c ^ 2 * discForm P := by
      rw [hP, discForm_scale]
    rw [discForm_phiAff z] at hdisc
    refine ⟨2 * z.im / c, div_ne_zero (mul_ne_zero h2 him) hc, ?_⟩
    have hc2 : c ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hc hc
    have hcalc : c ^ 2 * (d * (2 * z.im / c) ^ 2) = c ^ 2 * discForm P := by
      rw [← hdisc, div_pow, mul_pow, sq (2 : K), two_mul_two_eq_four]
      calc c ^ 2 * (d * (4 * z.im ^ 2 / c ^ 2))
          = (c ^ 2 / c ^ 2) * (4 * d * z.im ^ 2) := by
            rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div]
            congr 1; ac_rfl
        _ = 4 * d * z.im ^ 2 := by rw [div_self hc2, one_mul]
    exact mul_left_cancel₀ hc2 hcalc.symm
  · rintro ⟨y, hy, hdisc⟩
    have h2Z : 2 * P.2.2 ≠ 0 := mul_ne_zero h2 hZ
    have h4Z2 : 4 * P.2.2 ^ 2 ≠ 0 := mul_ne_zero (four_ne_zero h2) (by rw [sq]; exact mul_ne_zero hZ hZ)
    let z : QuadExt K d := ⟨P.2.1 / (2 * P.2.2), y / (2 * P.2.2)⟩
    refine ⟨z, div_ne_zero hy h2Z, P.2.2⁻¹, inv_ne_zero hZ, ?_⟩
    dsimp only [phiAff, qNorm, qTrace, z]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have hnum : P.2.1 ^ 2 - d * y ^ 2 = 4 * P.1 * P.2.2 := by
        dsimp only [discForm] at hdisc
        rw [← hdisc]
        simp only [sub_eq_add_neg, neg_add, neg_neg]
        rw [← add_assoc, add_neg_cancel, zero_add]
      calc (P.2.1 / (2 * P.2.2)) ^ 2 - d * (y / (2 * P.2.2)) ^ 2
          = (P.2.1 ^ 2 - d * y ^ 2) / (4 * P.2.2 ^ 2) := by
            rw [div_pow, div_pow, mul_pow, sq (2 : K), two_mul_two_eq_four,
                mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
        _ = (4 * P.1 * P.2.2) / (4 * P.2.2 ^ 2) := by rw [hnum]
        _ = P.2.2⁻¹ * P.1 := by
            rw [sq]
            have h1 : 4 * P.1 * P.2.2 = (4 * P.2.2) * P.1 := by ac_rfl
            have h2' : 4 * (P.2.2 * P.2.2) = (4 * P.2.2) * P.2.2 := by ac_rfl
            rw [h1, h2', mul_div_mul_left _ _ (mul_ne_zero (four_ne_zero h2) hZ),
                div_eq_mul_inv, mul_comm]
    · calc 2 * (P.2.1 / (2 * P.2.2))
          = (2 * P.2.1) / (2 * P.2.2) := mul_div_assoc' 2 P.2.1 (2 * P.2.2)
        _ = P.2.1 / P.2.2 := mul_div_mul_left P.2.1 P.2.2 h2
        _ = P.2.2⁻¹ * P.2.1 := by rw [div_eq_mul_inv, mul_comm]
    · exact (inv_mul_cancel₀ hZ).symm

/-! ### Section 3: Part 2 — Shuffled Galois Equation & Unique Projective Secant Line -/

private theorem part2a_shuffled_eq_secant {K : Type*} [Field K] {d : K}
    (p q : K) (z : QuadExt K d) :
    (shuffledExpr p q z).re = secantLine p q (phiAff z) ∧
    (shuffledExpr p q z).im = 0 := by
  dsimp only [shuffledExpr, secantLine, phiAff, qAdd, qSub, qMul, qConj, qOfBase, qNorm, qTrace]
  constructor
  · simp only [mul_one, add_zero, neg_zero,
        mul_neg, neg_mul, sq, sub_eq_add_neg, neg_add, neg_neg, two_mul, add_mul, mul_add]
    rw [mul_comm p z.re, mul_comm q z.re, mul_assoc d z.im z.im]
    simp only [add_left_comm, add_comm, add_assoc]
  · rw [sub_zero, sub_zero, mul_neg, neg_mul, mul_comm (z.re - p) z.im]
    simp only [add_assoc]
    calc -(z.im * (z.re - p)) + (z.im * (z.re - q) + (z.im * (z.re - p) + -(z.im * (z.re - q))))
        = (-(z.im * (z.re - p)) + z.im * (z.re - p)) +
          (z.im * (z.re - q) + -(z.im * (z.re - q))) := by ac_rfl
      _ = 0 := by rw [neg_add_cancel, add_neg_cancel, add_zero]

private theorem part2b_unique_secant {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d : K}
    (p q : K) (hpq : p ≠ q) :
    secantLine p q (phiAff (qOfBase (d := d) p)) = 0 ∧
    secantLine p q (phiAff (qOfBase (d := d) q)) = 0 ∧
    ∀ α β γ : K,
      α * (phiAff (qOfBase (d := d) p)).1 + β * (phiAff (qOfBase (d := d) p)).2.1 + γ = 0 →
      α * (phiAff (qOfBase (d := d) q)).1 + β * (phiAff (qOfBase (d := d) q)).2.1 + γ = 0 →
      ∃ lam : K, α = 2 * lam ∧ β = -(p + q) * lam ∧ γ = 2 * p * q * lam := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (part2a_shuffled_eq_secant (d := d) p q (qOfBase p)).1
    rw [← h]
    dsimp only [shuffledExpr, qAdd, qMul, qSub, qConj, qOfBase]
    simp
  · have h := (part2a_shuffled_eq_secant (d := d) p q (qOfBase q)).1
    rw [← h]
    dsimp only [shuffledExpr, qAdd, qMul, qSub, qConj, qOfBase]
    simp
  · intro α β γ hp hq
    dsimp only [phiAff, qOfBase, qNorm, qTrace] at hp hq
    simp only [sq, mul_zero, sub_zero] at hp hq
    have hdiff : (p - q) * (α * (p + q) + 2 * β) = 0 := by
      calc (p - q) * (α * (p + q) + 2 * β)
          = (α * (p * p) + β * (2 * p) + γ) - (α * (q * q) + β * (2 * q) + γ) := by
            rw [sub_mul, mul_add, mul_add, mul_add, mul_add, mul_add]
            simp only [sub_eq_add_neg, neg_add]
            rw [show q * (α * p) = p * (α * q) from by ac_rfl,
                show p * (α * p) = α * (p * p) from by ac_rfl,
                show q * (α * q) = α * (q * q) from by ac_rfl,
                show p * (2 * β) = β * (2 * p) from by ac_rfl,
                show q * (2 * β) = β * (2 * q) from by ac_rfl]
            calc α * (p * p) + p * (α * q) + β * (2 * p) +
                  (-(p * (α * q)) + -(α * (q * q)) + -(β * (2 * q)))
                = (p * (α * q) + -(p * (α * q))) +
                  (α * (p * p) + β * (2 * p) + -(α * (q * q)) + -(β * (2 * q))) := by ac_rfl
              _ = (γ + -γ) + (α * (p * p) + β * (2 * p) + -(α * (q * q)) + -(β * (2 * q))) := by
                  rw [add_neg_cancel, add_neg_cancel]
              _ = α * (p * p) + β * (2 * p) + γ + (-(α * (q * q)) + -(β * (2 * q)) + -γ) := by
                  ac_rfl
        _ = 0 := by rw [hp, hq, sub_self]
    have hlin : α * (p + q) + 2 * β = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hpq)
    let lam : K := α / 2
    have hα : α = 2 * lam := (mul_div_cancel₀ α h2).symm
    have hβ : β = -(p + q) * lam := by
      have h2β : 2 * β = 2 * (-(p + q) * lam) := by
        have h1 : 2 * β = -(α * (p + q)) := eq_neg_of_add_eq_zero_right hlin
        rw [h1, hα, neg_mul, mul_neg]
        congr 1; ac_rfl
      exact mul_left_cancel₀ h2 h2β
    have hγ : γ = 2 * p * q * lam := by
      rw [hα, hβ] at hp
      have hsum : γ + -(2 * p * q * lam) = 0 := by
        calc γ + -(2 * p * q * lam)
            = 2 * lam * (p * p) + -(p + q) * lam * (2 * p) + γ := by
              rw [neg_mul, neg_mul, add_mul, add_mul]
              simp only [neg_add]
              calc γ + -(2 * p * q * lam)
                  = (2 * lam * (p * p) + -(2 * lam * (p * p))) + γ + -(2 * p * q * lam) := by
                    rw [add_neg_cancel, zero_add]
                _ = 2 * lam * (p * p) + (-(p * lam * (2 * p)) + -(q * lam * (2 * p))) + γ := by
                    rw [show p * lam * (2 * p) = 2 * lam * (p * p) from by ac_rfl,
                        show q * lam * (2 * p) = 2 * p * q * lam from by ac_rfl]
                    ac_rfl
          _ = 0 := hp
      exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hsum)
    exact ⟨lam, hα, hβ, hγ⟩

private theorem part2c_vertical_lines {K : Type*} [Field K] {d : K} (α β γ : K) :
    (α * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).1 +
     β * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).2.1 +
     γ * (phiHom (qOfBase (d := d) 1) (qOfBase (d := d) 0)).2.2 = 0 ↔ α = 0) ∧
    (α = 0 → ∀ z : QuadExt K d,
      α * (phiAff z).1 + β * (phiAff z).2.1 + γ * (phiAff z).2.2 = β * qTrace z + γ) := by
  constructor
  · dsimp only [phiHom, qOfBase, qNorm, qAdd, qMul, qConj]
    simp
  · intro hα z
    dsimp only [phiAff]
    rw [hα, zero_mul, zero_add, mul_one]

/-! ### Section 4: Part 3 — $\operatorname{GL}_2(K) \to \operatorname{GO}(Q) \subset \operatorname{GL}_3(K)$ Equivariance -/

private theorem part3a_equivariance {K : Type*} [Field K] {d : K}
    (a b c e : K) (u v : QuadExt K d) :
    phiHom (mobiusAct a b c e u v).1 (mobiusAct a b c e u v).2 =
    pgl3Act a b c e (phiHom u v) := by
  dsimp only [phiHom, mobiusAct, pgl3Act, qAdd, qSmul, qMul, qConj, qNorm]
  have htr : u.re * v.re + d * u.im * -v.im + (u.re * v.re + d * -u.im * v.im) =
      2 * (u.re * v.re - d * u.im * v.im) := by
    rw [mul_neg, mul_neg, neg_mul, two_mul]
    simp only [sub_eq_add_neg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [htr]
    simp only [sq, add_mul, mul_add, sub_eq_add_neg, neg_add, mul_neg, two_mul]
    rw [show a * u.re * (b * v.re) = a * b * (u.re * v.re) from by ac_rfl,
        show b * v.re * (a * u.re) = a * b * (u.re * v.re) from by ac_rfl,
        show a * u.re * (a * u.re) = a * a * (u.re * u.re) from by ac_rfl,
        show b * v.re * (b * v.re) = b * b * (v.re * v.re) from by ac_rfl,
        show d * (a * u.im * (a * u.im)) = a * a * (d * (u.im * u.im)) from by ac_rfl,
        show d * (a * u.im * (b * v.im)) = a * b * (d * u.im * v.im) from by ac_rfl,
        show d * (b * v.im * (a * u.im)) = a * b * (d * u.im * v.im) from by ac_rfl,
        show d * (b * v.im * (b * v.im)) = b * b * (d * (v.im * v.im)) from by ac_rfl]
    simp only [add_left_comm, add_assoc]
  · dsimp only
    rw [htr]
    have hL : (a * u.re + b * v.re) * (c * u.re + e * v.re) +
          d * (a * u.im + b * v.im) * -(c * u.im + e * v.im) +
        ((a * u.re + b * v.re) * (c * u.re + e * v.re) +
          d * -(a * u.im + b * v.im) * (c * u.im + e * v.im)) =
        2 * ((a * u.re + b * v.re) * (c * u.re + e * v.re) -
          d * (a * u.im + b * v.im) * (c * u.im + e * v.im)) := by
      rw [mul_neg, mul_neg, neg_mul, two_mul]
      simp only [sub_eq_add_neg]
    have hR : 2 * a * c * (u.re ^ 2 - d * u.im ^ 2) +
        (a * e + b * c) * (2 * (u.re * v.re - d * u.im * v.im)) +
        2 * b * e * (v.re ^ 2 - d * v.im ^ 2) =
        2 * (a * c * (u.re ^ 2 - d * u.im ^ 2) +
          (a * e + b * c) * (u.re * v.re - d * u.im * v.im) +
          b * e * (v.re ^ 2 - d * v.im ^ 2)) := by
      rw [mul_add, mul_add]
      congr 1
      · congr 1
        · ac_rfl
        · ac_rfl
      · ac_rfl
    rw [hL, hR]
    congr 1
    simp only [sq, add_mul, mul_add, sub_eq_add_neg, neg_add, mul_neg]
    rw [show a * u.re * (c * u.re) = a * c * (u.re * u.re) from by ac_rfl,
        show a * u.re * (e * v.re) = a * e * (u.re * v.re) from by ac_rfl,
        show b * v.re * (c * u.re) = b * c * (u.re * v.re) from by ac_rfl,
        show b * v.re * (e * v.re) = b * e * (v.re * v.re) from by ac_rfl,
        show d * (a * u.im) * (c * u.im) = a * c * (d * (u.im * u.im)) from by ac_rfl,
        show d * (a * u.im) * (e * v.im) = a * e * (d * u.im * v.im) from by ac_rfl,
        show d * (b * v.im) * (c * u.im) = b * c * (d * u.im * v.im) from by ac_rfl,
        show d * (b * v.im) * (e * v.im) = b * e * (d * (v.im * v.im)) from by ac_rfl]
    simp only [add_left_comm, add_assoc]
  · dsimp only
    rw [htr]
    simp only [sq, add_mul, mul_add, sub_eq_add_neg, neg_add, mul_neg, two_mul]
    rw [show c * u.re * (e * v.re) = c * e * (u.re * v.re) from by ac_rfl,
        show e * v.re * (c * u.re) = c * e * (u.re * v.re) from by ac_rfl,
        show c * u.re * (c * u.re) = c * c * (u.re * u.re) from by ac_rfl,
        show e * v.re * (e * v.re) = e * e * (v.re * v.re) from by ac_rfl,
        show d * (c * u.im * (c * u.im)) = c * c * (d * (u.im * u.im)) from by ac_rfl,
        show d * (c * u.im * (e * v.im)) = c * e * (d * u.im * v.im) from by ac_rfl,
        show d * (e * v.im * (c * u.im)) = c * e * (d * u.im * v.im) from by ac_rfl,
        show d * (e * v.im * (e * v.im)) = e * e * (d * (v.im * v.im)) from by ac_rfl]
    simp only [add_left_comm, add_assoc]

private theorem part3b_disc_invariance {K : Type*} [Field K]
    (a b c e : K) (P : K × K × K) :
    discForm (pgl3Act a b c e P) = (a * e - b * c) ^ 2 * discForm P := by
  dsimp only [discForm, pgl3Act]
  let X := P.1; let Y := P.2.1; let Z := P.2.2
  have h4 : (4 : K) = 2 * 2 := two_mul_two_eq_four.symm
  -- Expand LHS = (U + V + W)^2 - 4 * R * S in terms of X, Y, Z
  let U : K := 2 * a * c * X
  let V : K := (a * e + b * c) * Y
  let W : K := 2 * b * e * Z
  let R : K := a ^ 2 * X + a * b * Y + b ^ 2 * Z
  let S : K := c ^ 2 * X + c * e * Y + e ^ 2 * Z
  have hlhs1 : (U + V + W) ^ 2 =
      U ^ 2 + V ^ 2 + W ^ 2 + 2 * U * V + 2 * V * W + 2 * U * W := add3_sq U V W
  have hlhs2 : 4 * R * S =
      (4 * a ^ 2 * c ^ 2 * X ^ 2) + (4 * a * b * c * e * Y ^ 2) + (4 * b ^ 2 * e ^ 2 * Z ^ 2) +
      (4 * a ^ 2 * c * e + 4 * a * b * c ^ 2) * X * Y +
      (4 * a * b * e ^ 2 + 4 * b ^ 2 * c * e) * Y * Z +
      (4 * a ^ 2 * e ^ 2 + 4 * b ^ 2 * c ^ 2) * X * Z := by
    dsimp only [R, S]
    simp only [mul_add, add_mul]
    rw [sq X, sq Y, sq Z]
    rw [show 4 * (a ^ 2 * X) * (c ^ 2 * X) = 4 * a ^ 2 * c ^ 2 * (X * X) from by ac_rfl,
        show 4 * (a * b * Y) * (c * e * Y) = 4 * a * b * c * e * (Y * Y) from by ac_rfl,
        show 4 * (b ^ 2 * Z) * (e ^ 2 * Z) = 4 * b ^ 2 * e ^ 2 * (Z * Z) from by ac_rfl,
        show 4 * (a ^ 2 * X) * (c * e * Y) = 4 * a ^ 2 * c * e * X * Y from by ac_rfl,
        show 4 * (a * b * Y) * (c ^ 2 * X) = 4 * a * b * c ^ 2 * X * Y from by ac_rfl,
        show 4 * (a * b * Y) * (e ^ 2 * Z) = 4 * a * b * e ^ 2 * Y * Z from by ac_rfl,
        show 4 * (b ^ 2 * Z) * (c * e * Y) = 4 * b ^ 2 * c * e * Y * Z from by ac_rfl,
        show 4 * (a ^ 2 * X) * (e ^ 2 * Z) = 4 * a ^ 2 * e ^ 2 * X * Z from by ac_rfl,
        show 4 * (b ^ 2 * Z) * (c ^ 2 * X) = 4 * b ^ 2 * c ^ 2 * X * Z from by ac_rfl]
    ac_rfl
  have hU2 : U ^ 2 = 4 * a ^ 2 * c ^ 2 * X ^ 2 := by
    dsimp only [U]; rw [sq, sq a, sq c, sq X, h4]; ac_rfl
  have hW2 : W ^ 2 = 4 * b ^ 2 * e ^ 2 * Z ^ 2 := by
    dsimp only [W]; rw [sq, sq b, sq e, sq Z, h4]; ac_rfl
  have hUV : 2 * U * V = (4 * a ^ 2 * c * e + 4 * a * b * c ^ 2) * X * Y := by
    dsimp only [U, V]; simp only [add_mul, mul_add]; rw [sq a, sq c, h4]
    rw [show 2 * (2 * a * c * X) * (a * e * Y) = 2 * 2 * (a * a) * c * e * X * Y from by ac_rfl,
        show 2 * (2 * a * c * X) * (b * c * Y) = 2 * 2 * a * b * (c * c) * X * Y from by ac_rfl]
  have hVW : 2 * V * W = (4 * a * b * e ^ 2 + 4 * b ^ 2 * c * e) * Y * Z := by
    dsimp only [V, W]; rw [add_mul, mul_add, add_mul, add_mul, add_mul, sq b, sq e, h4]
    rw [show 2 * (a * e * Y) * (2 * b * e * Z) = 2 * 2 * a * b * (e * e) * Y * Z from by ac_rfl,
        show 2 * (b * c * Y) * (2 * b * e * Z) = 2 * 2 * (b * b) * c * e * Y * Z from by ac_rfl]
  have hV2 : V ^ 2 - 4 * a * b * c * e * Y ^ 2 = (a * e - b * c) ^ 2 * Y ^ 2 := by
    dsimp only [V]
    rw [mul_pow, ← sub_mul]
    congr 1
    rw [sq, sq, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, h4]
    simp only [sub_eq_add_neg, neg_add, neg_neg, two_mul, add_mul]
    rw [show a * e * (b * c) = a * b * c * e from by ac_rfl,
        show b * c * (a * e) = a * b * c * e from by ac_rfl]
    calc a * e * (a * e) + a * b * c * e + (a * b * c * e + b * c * (b * c)) +
          (-(a * b * c * e) + -(a * b * c * e) + (-(a * b * c * e) + -(a * b * c * e)))
        = a * e * (a * e) + -(a * b * c * e) + (-(a * b * c * e) + b * c * (b * c)) +
          ((a * b * c * e + -(a * b * c * e)) + (a * b * c * e + -(a * b * c * e))) := by ac_rfl
      _ = a * e * (a * e) + -(a * b * c * e) + (-(a * b * c * e) + b * c * (b * c)) := by
          rw [add_neg_cancel, add_zero, add_zero]
  have hUW : 2 * U * W - (4 * a ^ 2 * e ^ 2 + 4 * b ^ 2 * c ^ 2) * X * Z =
      -((a * e - b * c) ^ 2 * (4 * X * Z)) := by
    dsimp only [U, W]
    have h1 : 2 * (2 * a * c * X) * (2 * b * e * Z) = (2 * (a * e) * (b * c)) * (4 * X * Z) := by
      rw [h4]; ac_rfl
    have h2 : (4 * a ^ 2 * e ^ 2 + 4 * b ^ 2 * c ^ 2) * X * Z =
        ((a * e) ^ 2 + (b * c) ^ 2) * (4 * X * Z) := by
      rw [add_mul, add_mul, add_mul, mul_pow, mul_pow]
      rw [show 4 * a ^ 2 * e ^ 2 * X * Z = a ^ 2 * e ^ 2 * (4 * X * Z) from by ac_rfl,
          show 4 * b ^ 2 * c ^ 2 * X * Z = b ^ 2 * c ^ 2 * (4 * X * Z) from by ac_rfl]
    rw [h1, h2, ← sub_mul, ← neg_mul]
    congr 1
    rw [sq (a * e - b * c), sq (a * e), sq (b * c), sub_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg, two_mul, add_mul]
    rw [show b * c * (a * e) = a * e * (b * c) from by ac_rfl]
    ac_rfl
  change (U + V + W) ^ 2 - 4 * R * S = (a * e - b * c) ^ 2 * (Y ^ 2 - 4 * X * Z)
  rw [hlhs1, hlhs2, hU2, hW2, hUV, hVW, mul_sub]
  have hcombine : ∀ (p₁ p₂ p₃ p₄ p₅ p₆ q₂ q₆ : K),
      (p₁ + p₂ + p₃ + p₄ + p₅ + p₆) - (p₁ + q₂ + p₃ + p₄ + p₅ + q₆) =
      (p₂ - q₂) + (p₆ - q₆) := by
    intro p₁ p₂ p₃ p₄ p₅ p₆ q₂ q₆
    simp only [sub_eq_add_neg, neg_add]
    calc p₁ + p₂ + p₃ + p₄ + p₅ + p₆ + (-p₁ + -q₂ + -p₃ + -p₄ + -p₅ + -q₆)
        = (p₁ + -p₁) + (p₃ + -p₃) + (p₄ + -p₄) + (p₅ + -p₅) + (p₂ + -q₂) + (p₆ + -q₆) := by ac_rfl
      _ = p₂ + -q₂ + (p₆ + -q₆) := by
          simp only [add_neg_cancel, zero_add]
  rw [hcombine, hV2, hUW, ← sub_eq_add_neg]

/-! ### Section 5: Part 4 — General Quadratic Extensions & Arithmetic Splitting Over $\mathbb{Q}$ -/

private theorem part4a_disjoint_planes {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {d₁ d₂ : K} (hsep : ∀ s : K, s ^ 2 * d₁ ≠ d₂) (P : K × K × K) :
    ¬ ((∃ z₁ : QuadExt K d₁, z₁.im ≠ 0 ∧ ProjEq P (phiAff z₁)) ∧
       (∃ z₂ : QuadExt K d₂, z₂.im ≠ 0 ∧ ProjEq P (phiAff z₂))) := by
  rintro ⟨⟨z₁, him₁, c₁, hc₁, hP₁⟩, ⟨z₂, him₂, c₂, hc₂, hP₂⟩⟩
  have hZ : P.2.2 ≠ 0 := by
    intro h0
    have h1 : (1 : K) = c₁ * P.2.2 := congrArg (fun p => p.2.2) hP₁
    rw [h0, mul_zero] at h1
    exact one_ne_zero h1
  rcases (part1c_image h2 P hZ).mp ⟨z₁, him₁, c₁, hc₁, hP₁⟩ with ⟨y₁, hy₁, hdisc₁⟩
  rcases (part1c_image h2 P hZ).mp ⟨z₂, him₂, c₂, hc₂, hP₂⟩ with ⟨y₂, hy₂, hdisc₂⟩
  have heq : d₁ * y₁ ^ 2 = d₂ * y₂ ^ 2 := hdisc₁.symm.trans hdisc₂
  have hy2sq : y₂ ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hy₂ hy₂
  refine hsep (y₁ / y₂) ?_
  rw [div_pow, div_mul_eq_mul_div, mul_comm (y₁ ^ 2) d₁, heq, mul_div_cancel_right₀ d₂ hy2sq]

private theorem rat_sq_ne_neg_one (s : ℚ) : s ^ 2 ≠ -1 := by
  intro h
  have hnum : (s.num : ℚ) = s * (s.den : ℚ) := rat_num_eq s
  have hsq : ((s.num : ℤ) ^ 2 : ℚ) = -((s.den : ℤ) ^ 2 : ℚ) := by
    calc ((s.num : ℤ) ^ 2 : ℚ) = (s.num : ℚ) ^ 2 := by rfl
      _ = (s * (s.den : ℚ)) ^ 2 := by rw [hnum]
      _ = s ^ 2 * (s.den : ℚ) ^ 2 := mul_pow _ _ _
      _ = -1 * (s.den : ℚ) ^ 2 := by rw [h]
      _ = -((s.den : ℤ) ^ 2 : ℚ) := by rw [neg_one_mul]; rfl
  have hZ : (s.num : ℤ) ^ 2 = -((s.den : ℤ) ^ 2) := by exact_mod_cast hsq
  have h1 : (0 : ℤ) ≤ s.num ^ 2 := int_sq_nonneg s.num
  have h2 : (1 : ℤ) ≤ (s.den : ℤ) ^ 2 := by
    have hd : 1 ≤ s.den := Nat.pos_of_ne_zero s.den_nz
    have hnat : 1 ≤ s.den * s.den := Nat.mul_le_mul hd hd
    rw [sq]
    have hcast : ((1 : ℕ) : ℤ) ≤ ((s.den * s.den : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Int.natCast_mul] at hcast
    exact hcast
  omega

private theorem rat_sq_ne_neg_two (s : ℚ) : s ^ 2 ≠ -2 := by
  intro h
  have hnum : (s.num : ℚ) = s * (s.den : ℚ) := rat_num_eq s
  have hsq : ((s.num : ℤ) ^ 2 : ℚ) = -(2 * ((s.den : ℤ) ^ 2 : ℚ)) := by
    calc ((s.num : ℤ) ^ 2 : ℚ) = (s.num : ℚ) ^ 2 := by rfl
      _ = (s * (s.den : ℚ)) ^ 2 := by rw [hnum]
      _ = s ^ 2 * (s.den : ℚ) ^ 2 := mul_pow _ _ _
      _ = -2 * (s.den : ℚ) ^ 2 := by rw [h]
      _ = -(2 * ((s.den : ℤ) ^ 2 : ℚ)) := by rw [neg_mul]; rfl
  have hZ : (s.num : ℤ) ^ 2 = -(2 * (s.den : ℤ) ^ 2) := by exact_mod_cast hsq
  have h1 : (0 : ℤ) ≤ s.num ^ 2 := int_sq_nonneg s.num
  have h2 : (1 : ℤ) ≤ (s.den : ℤ) ^ 2 := by
    have hd : 1 ≤ s.den := Nat.pos_of_ne_zero s.den_nz
    have hnat : 1 ≤ s.den * s.den := Nat.mul_le_mul hd hd
    rw [sq]
    have hcast : ((1 : ℕ) : ℤ) ≤ ((s.den * s.den : ℕ) : ℤ) := by exact_mod_cast hnat
    rw [Int.natCast_mul] at hcast
    exact hcast
  omega

private theorem rat_sq_ne_eight (s : ℚ) : s ^ 2 ≠ 8 := by
  intro h
  have hnum : (s.num : ℚ) = s * (s.den : ℚ) := rat_num_eq s
  have hsq : ((s.num : ℤ) ^ 2 : ℚ) = 8 * ((s.den : ℤ) ^ 2 : ℚ) := by
    calc ((s.num : ℤ) ^ 2 : ℚ) = (s.num : ℚ) ^ 2 := by rfl
      _ = (s * (s.den : ℚ)) ^ 2 := by rw [hnum]
      _ = s ^ 2 * (s.den : ℚ) ^ 2 := mul_pow _ _ _
      _ = 8 * (s.den : ℚ) ^ 2 := by rw [h]
      _ = 8 * ((s.den : ℤ) ^ 2 : ℚ) := by push_cast; rfl
  have hZ : (s.num : ℤ) ^ 2 = 8 * (s.den : ℤ) ^ 2 := by exact_mod_cast hsq
  let a : ℕ := s.num.natAbs
  let b : ℕ := s.den
  have hab_sq : a * a = 8 * (b * b) := by
    have hnat : ((a * a : ℕ) : ℤ) = ((8 * (b * b) : ℕ) : ℤ) := by
      have ha : (s.num : ℤ) ^ 2 = ((a * a : ℕ) : ℤ) := by
        rw [sq, ← Int.natAbs_mul_self]
      rw [← ha, hZ, sq]
      push_cast; rfl
    exact_mod_cast hnat
  have ha_even : a % 2 = 0 := by
    by_contra hodd
    have h1 : a % 2 = 1 := by omega
    have h2 : (a * a) % 2 = 1 := by
      rw [Nat.mul_mod, h1]
    have h3 : (8 * (b * b)) % 2 = 0 := by omega
    omega
  let k : ℕ := a / 2
  have hak : a = 2 * k := by omega
  have hkb : k * k = 2 * (b * b) := by
    have h4 : 4 * (k * k) = 8 * (b * b) := by
      calc 4 * (k * k) = (2 * k) * (2 * k) := by ac_rfl
        _ = a * a := by rw [← hak]
        _ = 8 * (b * b) := hab_sq
    omega
  have hk_even : k % 2 = 0 := by
    by_contra hodd
    have h1 : k % 2 = 1 := by omega
    have h2 : (k * k) % 2 = 1 := by
      rw [Nat.mul_mod, h1]
    have h3 : (2 * (b * b)) % 2 = 0 := by omega
    omega
  let m : ℕ := k / 2
  have hkm : k = 2 * m := by omega
  have hmb : b * b = 2 * (m * m) := by
    have h4 : 4 * (m * m) = 2 * (b * b) := by
      calc 4 * (m * m) = (2 * m) * (2 * m) := by ac_rfl
        _ = k * k := by rw [← hkm]
        _ = 2 * (b * b) := hkb
    omega
  have hb_even : b % 2 = 0 := by
    by_contra hodd
    have h1 : b % 2 = 1 := by omega
    have h2 : (b * b) % 2 = 1 := by
      rw [Nat.mul_mod, h1]
    have h3 : (2 * (m * m)) % 2 = 0 := by omega
    omega
  have hdvd : 2 ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha_even) (Nat.dvd_of_mod_eq_zero hb_even)
  have hcop : Nat.gcd a b = 1 := s.reduced
  rw [hcop] at hdvd
  omega

private theorem part4b_rat_witness :
    (∀ s : ℚ, s ^ 2 ≠ -1) ∧
    (∀ s : ℚ, s ^ 2 ≠ -2) ∧
    discForm ((1 : ℚ), (0 : ℚ), (2 : ℚ)) = -8 ∧
    (∃ z : QuadExt ℚ (-2), z.im ≠ 0 ∧ ProjEq ((1 : ℚ), (0 : ℚ), (2 : ℚ)) (phiAff z)) ∧
    ¬ (∃ z : QuadExt ℚ (-1), z.im ≠ 0 ∧ ProjEq ((1 : ℚ), (0 : ℚ), (2 : ℚ)) (phiAff z)) := by
  have h2 : (2 : ℚ) ≠ 0 := by decide
  have hdisc8 : discForm ((1 : ℚ), (0 : ℚ), (2 : ℚ)) = -8 := by
    dsimp only [discForm]
    rw [sq, zero_mul, zero_sub, mul_one]
    have h42 : (4 : ℚ) * 2 = 8 := by
      calc (4 : ℚ) * 2 = (4 : ℚ) + 4 := mul_two 4
        _ = ((4 + 4 : ℕ) : ℚ) := (Nat.cast_add 4 4).symm
        _ = 8 := rfl
    rw [h42]
  have hhalf_ne : (1 : ℚ) / 2 ≠ 0 := div_ne_zero one_ne_zero h2
  refine ⟨rat_sq_ne_neg_one, rat_sq_ne_neg_two, hdisc8, ?_, ?_⟩
  · refine ⟨⟨0, 1 / 2⟩, hhalf_ne, 1 / 2, hhalf_ne, ?_⟩
    dsimp only [phiAff, qNorm, qTrace]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [sq, zero_mul, zero_sub, neg_mul, neg_neg, sq, mul_one, ← mul_assoc,
          mul_div_cancel₀ 1 h2, one_mul]
    · rw [mul_zero, mul_zero]
    · exact (div_mul_cancel₀ (1 : ℚ) h2).symm
  · intro hex
    have hZ : ((1 : ℚ), (0 : ℚ), (2 : ℚ)).2.2 ≠ 0 := h2
    rcases (part1c_image h2 ((1 : ℚ), (0 : ℚ), (2 : ℚ)) hZ).mp hex with ⟨y, _, hdisc⟩
    rw [hdisc8, neg_one_mul] at hdisc
    have hy8 : y ^ 2 = 8 := neg_inj.mp hdisc.symm
    exact rat_sq_ne_eight y hy8

end OMA.P_mo_289213

open OMA.S_mo_289213 in
theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    exact ⟨(OMA.P_mo_289213.part1a_invariance_and_sep h2 hd).1,
           (OMA.P_mo_289213.part1a_invariance_and_sep h2 hd).2,
           fun z => OMA.P_mo_289213.part1b_horizon h2 hd z,
           fun P hZ => OMA.P_mo_289213.part1c_image h2 P hZ⟩
  · intro K _ h2 d
    exact ⟨fun p q z => OMA.P_mo_289213.part2a_shuffled_eq_secant p q z,
           fun p q hpq => OMA.P_mo_289213.part2b_unique_secant h2 p q hpq,
           fun α β γ => OMA.P_mo_289213.part2c_vertical_lines α β γ⟩
  · intro K _ d a b c e
    exact ⟨fun u v => OMA.P_mo_289213.part3a_equivariance a b c e u v,
           fun P => OMA.P_mo_289213.part3b_disc_invariance a b c e P⟩
  · exact ⟨fun h2 _ _ _ _ hsep P => OMA.P_mo_289213.part4a_disjoint_planes h2 hsep P,
           OMA.P_mo_289213.part4b_rat_witness⟩
