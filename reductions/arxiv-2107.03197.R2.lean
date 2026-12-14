import OMAStatements.S_arxiv_2107_03197

/-!
# Reduction by the median triangle

A primitive triangle with three rational medians has exactly one even side.
The doubled medians of a perfect triangle give another perfect triangle.
The transform reverses the side order and preserves each side's parity after
primitive normalization, so an even longest side gives an even shortest side.

Credit: @pRizz
-/

namespace OMA.R_arxiv_2107_03197_R2

private lemma nat_root {z : ℤ} (h : IsSquare (z : ℚ)) : ∃ n : ℕ, (n : ℤ) ^ 2 = z := by
  obtain ⟨r, hr⟩ := (Rat.isSquare_intCast_iff.mp h).exists_sq
  exact ⟨r.natAbs, by rw [hr]; simp⟩

set_option maxHeartbeats 1000000 in
private lemma parity_mod_four :
    ∀ a b c u v w : ZMod 4, u ^ 2 = (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) →
      v ^ 2 = (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) → w ^ 2 = (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) →
      (u.val % 2 = a.val % 2 ∧ v.val % 2 = b.val % 2 ∧ w.val % 2 = c.val % 2) ∧
      ((a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0) ∨
       (a.val % 2 = 0 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1) ∨
       (a.val % 2 = 1 ∧ b.val % 2 = 0 ∧ c.val % 2 = 1) ∨
       (a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ c.val % 2 = 0)) := by
  decide +kernel

private lemma primitive_parities {a b c u v w : ℕ} (primitive : Nat.gcd a (Nat.gcd b c) = 1)
    (hu : (u : ℤ) ^ 2 = (2 * (b : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (a : ℤ) ^ 2))
    (hv : (v : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (b : ℤ) ^ 2))
    (hw : (w : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - (c : ℤ) ^ 2)) :
    (u % 2 = a % 2 ∧ v % 2 = b % 2 ∧ w % 2 = c % 2) ∧
      ((a % 2 = 0 ∧ b % 2 = 1 ∧ c % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 1) ∨
       (a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0)) := by
  have reduce (x y z r : ℕ) (hr : (r : ℤ) ^ 2 = (2 * (y : ℤ) ^ 2 + 2 * (z : ℤ) ^ 2 - (x : ℤ) ^ 2)) :
      (r : ZMod 4) ^ 2 = (2 * (y : ZMod 4) ^ 2 + 2 * (z : ZMod 4) ^ 2 - (x : ZMod 4) ^ 2) := by
    simpa using congrArg (Int.castRingHom (ZMod 4)) hr
  have checks := parity_mod_four (a : ZMod 4) (b : ZMod 4) (c : ZMod 4)
    (u : ZMod 4) (v : ZMod 4) (w : ZMod 4) (reduce _ _ _ _ hu) (reduce _ _ _ _ hv) (reduce _ _ _ _ hw)
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at checks
  refine ⟨checks.1, checks.2.resolve_left ?_⟩
  rintro ⟨ha, hb, hc⟩
  have hd : 2 ∣ Nat.gcd a (Nat.gcd b c) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hb) (Nat.dvd_of_mod_eq_zero hc))
  rw [primitive] at hd
  norm_num at hd

private lemma square_le_to_le {x y : ℕ} (h : (x : ℤ) ^ 2 ≤ (y : ℤ) ^ 2) : x ≤ y := by
  by_contra! hlt
  have hdiff : (0 : ℤ) < (x : ℤ) - y := by exact sub_pos.mpr (by exact_mod_cast hlt)
  have hsum : (0 : ℤ) < (x : ℤ) + y := by
    have hx : (0 : ℤ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hlt)
    positivity
  nlinarith [mul_pos hdiff hsum]

private lemma dual_geometry {a b c u v w : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ht : c < a + b)
    (hh : IsSquare (((((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) : ℤ) : ℚ))
    (hu : (u : ℤ) ^ 2 = (2 * (b : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (a : ℤ) ^ 2))
    (hv : (v : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (b : ℤ) ^ 2))
    (hw : (w : ℤ) ^ 2 = (2 * (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - (c : ℤ) ^ 2)) :
    0 < w ∧ w ≤ v ∧ v ≤ u ∧ u < w + v ∧
    IsSquare (((((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) : ℤ) : ℚ) ∧
    IsSquare (((2 * (v : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2) : ℤ) : ℚ) ∧
    IsSquare (((2 * (w : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) : ℤ) : ℚ) ∧
    IsSquare (((2 * (w : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2 - (u : ℤ) ^ 2) : ℤ) : ℚ) := by
  have az : (0 : ℤ) < a := by exact_mod_cast ha
  have abz : (a : ℤ) ≤ b := by exact_mod_cast hab
  have bcz : (b : ℤ) ≤ c := by exact_mod_cast hbc
  have tz : (c : ℤ) < a + b := by exact_mod_cast ht
  have hsq_ab : (a : ℤ)^2 ≤ (b : ℤ)^2 := by
    gcongr
  have hsq_bc : (b : ℤ)^2 ≤ (c : ℤ)^2 := by
    gcongr
  have hWV : w ≤ v := square_le_to_le (by linarith only [hv, hw, hsq_bc])
  have hVU : v ≤ u := square_le_to_le (by linarith only [hu, hv, hsq_ab])
  have wpos : 0 < w := by
    have hl : (0 : ℤ) < (a : ℤ) + b - c := by omega
    have hr : (0 : ℤ) < (a : ℤ) + b + c := by omega
    by_contra! hn
    have hz : w = 0 := by omega
    rw [hz] at hw
    push_cast at hw
    nlinarith [mul_pos hl hr, sq_nonneg ((a : ℤ) - b)]
  have herr : (((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) = 9 * (((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) := by
    calc
      _ = (2 * (((w : ℤ)^2) * ((v : ℤ)^2) + ((w : ℤ)^2) * ((u : ℤ)^2) + ((v : ℤ)^2) * ((u : ℤ)^2)) - ((w : ℤ)^2) ^ 2 - ((v : ℤ)^2) ^ 2 - ((u : ℤ)^2) ^ 2) := by ring
      _ = _ := by rw [hw, hv, hu]; ring
  have hpos : 0 < (((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) := by
    have h1 : (0 : ℤ) < (a : ℤ) + b + c := by omega
    have h2 : (0 : ℤ) < -(a : ℤ) + b + c := by omega
    have h3 : (0 : ℤ) < (a : ℤ) - b + c := by omega
    have h4 : (0 : ℤ) < (a : ℤ) + b - c := by omega
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  have ut : u < w + v := by
    have hwz : (0 : ℤ) < w := by exact_mod_cast wpos
    have hWZ : (w : ℤ) ≤ v := by exact_mod_cast hWV
    have hVZ : (v : ℤ) ≤ u := by exact_mod_cast hVU
    have h1 : (0 : ℤ) < (w : ℤ) + v + u := by omega
    have h2 : (0 : ℤ) < -(w : ℤ) + v + u := by omega
    have h3 : (0 : ℤ) < (w : ℤ) - v + u := by omega
    have hp : 0 < (((w : ℤ) + (v : ℤ) + (u : ℤ)) * (-(w : ℤ) + (v : ℤ) + (u : ℤ)) * ((w : ℤ) - (v : ℤ) + (u : ℤ)) * ((w : ℤ) + (v : ℤ) - (u : ℤ))) := by rw [herr]; positivity
    have hlast := pos_of_mul_pos_right hp (mul_nonneg (mul_nonneg h1.le h2.le) h3.le)
    omega
  refine ⟨wpos, hWV, hVU, ut, ?_, ?_, ?_, ?_⟩
  · rw [herr, Int.cast_mul]
    exact IsSquare.mul ⟨3, by norm_num⟩ hh
  · have eq : (2 * (v : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (w : ℤ) ^ 2) = (3 * (c : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩
  · have eq : (2 * (w : ℤ) ^ 2 + 2 * (u : ℤ) ^ 2 - (v : ℤ) ^ 2) = (3 * (b : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩
  · have eq : (2 * (w : ℤ) ^ 2 + 2 * (v : ℤ) ^ 2 - (u : ℤ) ^ 2) = (3 * (a : ℤ)) ^ 2 := by
      rw [hu, hv, hw]; ring
    rw [eq, Int.cast_pow]
    exact ⟨_, by ring⟩

private lemma square_of_scaled_square {x g : ℚ} (hg : g ≠ 0)
    (h : IsSquare (g ^ 2 * x)) : IsSquare x := by
  obtain ⟨r, hr⟩ := h.exists_sq
  apply (isSquare_iff_exists_sq x).2
  refine ⟨r / g, ?_⟩
  calc
    x = (g ^ 2 * x) / (g ^ 2) := by field_simp
    _ = (r / g) ^ 2 := by rw [hr, div_pow]

private lemma primitive_ordered {a b c : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ht : c < a + b) (hc : c % 2 = 1)
    (hh : IsSquare (((((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) : ℤ) : ℚ))
    (h1 : IsSquare (((2 * (b : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (a : ℤ) ^ 2) : ℤ) : ℚ))
    (h2 : IsSquare (((2 * (a : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℚ))
    (h3 : IsSquare (((2 * (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - (c : ℤ) ^ 2) : ℤ) : ℚ)) :
    ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
      Nat.gcd A (Nat.gcd B C) = 1 ∧ A % 2 = a % 2 ∧ B % 2 = b % 2 ∧ C % 2 = c % 2 ∧
      IsSquare (((((A : ℤ) + (B : ℤ) + (C : ℤ)) * (-(A : ℤ) + (B : ℤ) + (C : ℤ)) * ((A : ℤ) - (B : ℤ) + (C : ℤ)) * ((A : ℤ) + (B : ℤ) - (C : ℤ))) : ℤ) : ℚ) ∧
      IsSquare (((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2) : ℤ) : ℚ) ∧
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2) : ℤ) : ℚ) ∧
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2) : ℤ) : ℚ) := by
  let g := Nat.gcd a (Nat.gcd b c)
  let A := a / g
  let B := b / g
  let C := c / g
  have haD : g ∣ a := Nat.gcd_dvd_left _ _
  have hbD : g ∣ b := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hcD : g ∣ c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have gne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr gpos.ne'
  have fa : g * A = a := Nat.mul_div_cancel' haD
  have fb : g * B = b := Nat.mul_div_cancel' hbD
  have fc : g * C = c := Nat.mul_div_cancel' hcD
  have hOdd : g % 2 = 1 := by
    by_contra! h
    have hg : g % 2 = 0 := by omega
    have modEq := congrArg (fun n : ℕ => n % 2) fc
    simp [Nat.mul_mod, hg, hc] at modEq
  have parity {x X : ℕ} (eqn : g * X = x) : X % 2 = x % 2 := by
    simpa [Nat.mul_mod, hOdd] using congrArg (fun n : ℕ => n % 2) eqn
  have primitive : Nat.gcd A (Nat.gcd B C) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left gpos
    rw [mul_one, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left, fa, fb, fc]
  have hlt : C < A + B := by
    rw [← fa, ← fb, ← fc, ← mul_add] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  have qa : (a : ℚ) = (g : ℚ) * A := by exact_mod_cast fa.symm
  have qb : (b : ℚ) = (g : ℚ) * B := by exact_mod_cast fb.symm
  have qc : (c : ℚ) = (g : ℚ) * C := by exact_mod_cast fc.symm
  refine ⟨A, B, C, Nat.div_pos (Nat.le_of_dvd ha haD) gpos,
    Nat.div_le_div_right hab, Nat.div_le_div_right hbc, hlt, primitive,
    parity fa, parity fb, parity fc, ?_, ?_, ?_, ?_⟩
  · apply square_of_scaled_square (pow_ne_zero 2 gne)
    convert hh using 1
    push_cast
    rw [qa, qb, qc]
    ring
  · apply square_of_scaled_square gne
    convert h1 using 1
    push_cast
    rw [qa, qb, qc]
    ring
  · apply square_of_scaled_square gne
    convert h2 using 1
    push_cast
    rw [qa, qb, qc]
    ring
  · apply square_of_scaled_square gne
    convert h3 using 1
    push_cast
    rw [qa, qb, qc]
    ring

private lemma even_shortest_of_even_longest {a b c : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (ht : c < a + b)
    (primitive : Nat.gcd a (Nat.gcd b c) = 1) (heven : Even c)
    (hh : IsSquare (((((a : ℤ) + (b : ℤ) + (c : ℤ)) * (-(a : ℤ) + (b : ℤ) + (c : ℤ)) * ((a : ℤ) - (b : ℤ) + (c : ℤ)) * ((a : ℤ) + (b : ℤ) - (c : ℤ))) : ℤ) : ℚ))
    (h1 : IsSquare (((2 * (b : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (a : ℤ) ^ 2) : ℤ) : ℚ))
    (h2 : IsSquare (((2 * (a : ℤ) ^ 2 + 2 * (c : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℚ))
    (h3 : IsSquare (((2 * (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - (c : ℤ) ^ 2) : ℤ) : ℚ)) :
    ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
      Nat.gcd A (Nat.gcd B C) = 1 ∧ Even A ∧ Odd B ∧ Odd C ∧
      IsSquare (((((A : ℤ) + (B : ℤ) + (C : ℤ)) * (-(A : ℤ) + (B : ℤ) + (C : ℤ)) * ((A : ℤ) - (B : ℤ) + (C : ℤ)) * ((A : ℤ) + (B : ℤ) - (C : ℤ))) : ℤ) : ℚ) ∧
      IsSquare (((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2) : ℤ) : ℚ) ∧
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2) : ℤ) : ℚ) ∧
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2) : ℤ) : ℚ) := by
  obtain ⟨u, hu⟩ := nat_root h1
  obtain ⟨v, hv⟩ := nat_root h2
  obtain ⟨w, hw⟩ := nat_root h3
  obtain ⟨⟨hU, hV, hW⟩, hpar⟩ := primitive_parities primitive hu hv hw
  have hc : c % 2 = 0 := Nat.even_iff.mp heven
  have huOdd : u % 2 = 1 := by
    rcases hpar with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hvOdd : v % 2 = 1 := by
    rcases hpar with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  obtain ⟨hwpos, hwv, hvu, hut, hher, hm₁, hm₂, hm₃⟩ := dual_geometry ha hab hbc ht hh hu hv hw
  obtain ⟨A, B, C, hA, hAB, hBC, htABC, hgcd, hpa, hpb, hpc, hs₀, hs₁, hs₂, hs₃⟩ :=
    primitive_ordered hwpos hwv hvu hut huOdd hher hm₁ hm₂ hm₃
  exact ⟨A, B, C, hA, hAB, hBC, htABC, hgcd, Nat.even_iff.mpr (hpa.trans (hW.trans hc)),
    Nat.odd_iff.mpr (hpb.trans hvOdd), Nat.odd_iff.mpr (hpc.trans huOdd), hs₀, hs₁, hs₂, hs₃⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113981
-- DevinWatson's ordering and primitive integer normalization, with a single closing lemma.
private lemma ordered_triple {a b c : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b + c) (hbc : b < a + c) (hca : c < a + b)
    (hs0 : IsSquare ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)))
    (hs1 : IsSquare (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2))
    (hs2 : IsSquare (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2))
    (hs3 : IsSquare (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2)) :
    ∃ x y z : ℚ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ z < x + y ∧
      IsSquare ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) ∧
      IsSquare (2 * y ^ 2 + 2 * z ^ 2 - x ^ 2) ∧
      IsSquare (2 * x ^ 2 + 2 * z ^ 2 - y ^ 2) ∧
      IsSquare (2 * x ^ 2 + 2 * y ^ 2 - z ^ 2) := by
  have swap12 : ∀ u v w : ℚ, 0 < u → 0 < v → 0 < w → u < v + w → v < u + w → w < u + v →
      IsSquare ((u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w)) →
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) →
      IsSquare ((v + u + w) * (-v + u + w) * (v - u + w) * (v + u - w)) ∧
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) ∧
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) ∧
      IsSquare (2 * v ^ 2 + 2 * u ^ 2 - w ^ 2) := by
    intro u v w _ _ _ _ _ _ h0 h1 h2 h3
    refine ⟨?_, h2, h1, ?_⟩
    · convert h0 using 1; ring
    · convert h3 using 1; ring
  have swap23 : ∀ u v w : ℚ, 0 < u → 0 < v → 0 < w → u < v + w → v < u + w → w < u + v →
      IsSquare ((u + v + w) * (-u + v + w) * (u - v + w) * (u + v - w)) →
      IsSquare (2 * v ^ 2 + 2 * w ^ 2 - u ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) →
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) →
      IsSquare ((u + w + v) * (-u + w + v) * (u - w + v) * (u + w - v)) ∧
      IsSquare (2 * w ^ 2 + 2 * v ^ 2 - u ^ 2) ∧
      IsSquare (2 * u ^ 2 + 2 * v ^ 2 - w ^ 2) ∧
      IsSquare (2 * u ^ 2 + 2 * w ^ 2 - v ^ 2) := by
    intro u v w _ _ _ _ _ _ h0 h1 h2 h3
    refine ⟨?_, ?_, h3, h2⟩
    · convert h0 using 1; ring
    · convert h1 using 1; ring
  by_cases h12 : a ≤ b
  · by_cases h23 : b ≤ c
    · exact ⟨a, b, c, ha, h12, h23, hca, hs0, hs1, hs2, hs3⟩
    · obtain ⟨s0', s1', s2', s3'⟩ := swap23 a b c ha hb hc hab hbc hca hs0 hs1 hs2 hs3
      by_cases h13 : a ≤ c
      · exact ⟨a, c, b, ha, h13, le_of_not_ge h23, by linarith, s0', s1', s2', s3'⟩
      · obtain ⟨t0, t1, t2, t3⟩ := swap12 a c b ha hc hb (by linarith) (by linarith) (by linarith)
          s0' s1' s2' s3'
        exact ⟨c, a, b, hc, le_of_not_ge h13, h12, by linarith, t0, t1, t2, t3⟩
  · obtain ⟨s0', s1', s2', s3'⟩ := swap12 a b c ha hb hc hab hbc hca hs0 hs1 hs2 hs3
    by_cases h13 : a ≤ c
    · exact ⟨b, a, c, hb, le_of_not_ge h12, h13, by linarith, s0', s1', s2', s3'⟩
    · obtain ⟨t0, t1, t2, t3⟩ := swap23 b a c hb ha hc (by linarith) (by linarith) (by linarith)
        s0' s1' s2' s3'
      by_cases h23 : b ≤ c
      · exact ⟨b, c, a, hb, h23, le_of_not_ge h13, by linarith, t0, t1, t2, t3⟩
      · obtain ⟨u0, u1, u2, u3⟩ := swap12 b c a hb hc ha (by linarith) (by linarith) (by linarith)
          t0 t1 t2 t3
        exact ⟨c, b, a, hc, le_of_not_ge h23, le_of_not_ge h12, by linarith, u0, u1, u2, u3⟩

private lemma reduce_to_primitive
    (close : ∀ A B C : ℕ, 0 < A → A ≤ B → B ≤ C → C < A + B →
      Nat.gcd A (Nat.gcd B C) = 1 →
      IsSquare (((((A : ℤ) + (B : ℤ) + (C : ℤ)) * (-(A : ℤ) + (B : ℤ) + (C : ℤ)) * ((A : ℤ) - (B : ℤ) + (C : ℤ)) * ((A : ℤ) + (B : ℤ) - (C : ℤ))) : ℤ) : ℚ) →
      IsSquare (((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2) : ℤ) : ℚ) →
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2) : ℤ) : ℚ) →
      IsSquare (((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2) : ℤ) : ℚ) → False) :
    type_of% @OMA.S_arxiv_2107_03197.main := by
  intro ⟨a, b, c, ha, hb, hc, hab, hbc, hca, hs0, hs1, hs2, hs3⟩
  obtain ⟨x, y, z, hx, hxy, hyz, hzxy, hx0, hx1, hx2, hx3⟩ :=
    ordered_triple ha hb hc hab hbc hca hs0 hs1 hs2 hs3
  let D : ℕ := x.den * y.den * z.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos x.pos y.pos) z.pos
  have hD_q : (0 : ℚ) < D := by exact_mod_cast hD_pos
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  have hz_pos : 0 < z := lt_of_lt_of_le hy_pos hyz
  let A0 : ℕ := x.num.toNat * y.den * z.den
  let B0 : ℕ := y.num.toNat * x.den * z.den
  let C0 : ℕ := z.num.toNat * x.den * y.den
  have hxD : x * D = (A0 : ℚ) := by
    have hp : (x.num.toNat : ℚ) = x.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx.le)
    rw [← Rat.num_div_den x]
    dsimp [A0, D]
    push_cast
    rw [hp]
    field_simp
  have hyD : y * D = (B0 : ℚ) := by
    have hp : (y.num.toNat : ℚ) = y.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hy_pos.le)
    rw [← Rat.num_div_den y]
    dsimp [B0, D]
    push_cast
    rw [hp]
    field_simp
  have hzD : z * D = (C0 : ℚ) := by
    have hp : (z.num.toNat : ℚ) = z.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz_pos.le)
    rw [← Rat.num_div_den z]
    dsimp [C0, D]
    push_cast
    rw [hp]
    field_simp
  have hA0_pos : 0 < A0 := by
    have : (0 : ℚ) < A0 := by rw [← hxD]; positivity
    exact_mod_cast this
  let g : ℕ := Nat.gcd A0 (Nat.gcd B0 C0)
  have hg_dvd_A : g ∣ A0 := Nat.gcd_dvd_left _ _
  have hg_dvd_B : g ∣ B0 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg_dvd_C : g ∣ C0 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hA0_pos
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  let A : ℕ := A0 / g
  let B : ℕ := B0 / g
  let C : ℕ := C0 / g
  have hA0_eq : A0 = g * A := (Nat.mul_div_cancel' hg_dvd_A).symm
  have hB0_eq : B0 = g * B := (Nat.mul_div_cancel' hg_dvd_B).symm
  have hC0_eq : C0 = g * C := (Nat.mul_div_cancel' hg_dvd_C).symm
  have hgcd : Nat.gcd A (Nat.gcd B C) = 1 := by
    have hmul : g * Nat.gcd A (Nat.gcd B C) = g * 1 := by
      calc
        g * Nat.gcd A (Nat.gcd B C) = Nat.gcd (g * A) (g * Nat.gcd B C) :=
          (Nat.gcd_mul_left g A (Nat.gcd B C)).symm
        _ = Nat.gcd (g * A) (Nat.gcd (g * B) (g * C)) := by
          rw [Nat.gcd_mul_left g B C]
        _ = g := by rw [← hA0_eq, ← hB0_eq, ← hC0_eq]
        _ = g * 1 := (mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  let k : ℚ := (D : ℚ) / (g : ℚ)
  have hkx : (A : ℚ) = k * x := by
    have hmul : (A : ℚ) * (g : ℚ) = x * D := by
      rw [hxD]
      exact_mod_cast (mul_comm A g ▸ hA0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) x, ← hmul]
    field_simp
  have hky : (B : ℚ) = k * y := by
    have hmul : (B : ℚ) * (g : ℚ) = y * D := by
      rw [hyD]
      exact_mod_cast (mul_comm B g ▸ hB0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) y, ← hmul]
    field_simp
  have hkz : (C : ℚ) = k * z := by
    have hmul : (C : ℚ) * (g : ℚ) = z * D := by
      rw [hzD]
      exact_mod_cast (mul_comm C g ▸ hC0_eq.symm)
    dsimp [k]
    rw [div_mul_eq_mul_div, mul_comm (D : ℚ) z, ← hmul]
    field_simp
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd hA0_pos hg_dvd_A) hg_pos
  have hAB_le : A ≤ B := Nat.div_le_div_right (by
    have : (A0 : ℚ) ≤ B0 := by rw [← hxD, ← hyD]; exact mul_le_mul_of_nonneg_right hxy (by positivity)
    exact_mod_cast this)
  have hBC_le : B ≤ C := Nat.div_le_div_right (by
    have : (B0 : ℚ) ≤ C0 := by rw [← hyD, ← hzD]; exact mul_le_mul_of_nonneg_right hyz (by positivity)
    exact_mod_cast this)
  have hC_lt : C < A + B := by
    have : (C0 : ℚ) < A0 + B0 := by
      rw [← hxD, ← hyD, ← hzD]
      nlinarith
    have hnat : C0 < A0 + B0 := by exact_mod_cast this
    rw [hA0_eq, hB0_eq, hC0_eq, ← mul_add] at hnat
    exact Nat.lt_of_mul_lt_mul_left hnat
  have hsq0 : IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) := by
    have h4 : (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) =
        (k ^ 2) ^ 2 * ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k ^ 2, by ring⟩ hx0
  have hsq1 : IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * y ^ 2 + 2 * z ^ 2 - x ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx1
  have hsq2 : IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * x ^ 2 + 2 * z ^ 2 - y ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx2
  have hsq3 : IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ) := by
    have h4 : ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ) =
        k ^ 2 * (2 * x ^ 2 + 2 * y ^ 2 - z ^ 2) := by
      push_cast; rw [hkx, hky, hkz]; ring
    rw [h4]
    exact IsSquare.mul ⟨k, by ring⟩ hx3
  exact close A B C hA_pos hAB_le hBC_le hC_lt hgcd hsq0 hsq1 hsq2 hsq3

/-- Nonexistence when the shortest side is the unique even side. -/
def H1 : Prop :=
  ¬ ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
    Nat.gcd A (Nat.gcd B C) = 1 ∧ Even A ∧ Odd B ∧ Odd C ∧
    IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) ∧
    IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ)

/-- Nonexistence when the middle side is the unique even side. -/
def H2 : Prop :=
  ¬ ∃ A B C : ℕ, 0 < A ∧ A ≤ B ∧ B ≤ C ∧ C < A + B ∧
    Nat.gcd A (Nat.gcd B C) = 1 ∧ Odd A ∧ Even B ∧ Odd C ∧
    IsSquare (((A + B + C : ℤ) * (-A + B + C) * (A - B + C) * (A + B - C) : ℤ) : ℚ) ∧
    IsSquare ((2 * (B : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (A : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (C : ℤ) ^ 2 - (B : ℤ) ^ 2 : ℤ) : ℚ) ∧
    IsSquare ((2 * (A : ℤ) ^ 2 + 2 * (B : ℤ) ^ 2 - (C : ℤ) ^ 2 : ℤ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2107_03197.main := by
  intro noShortest noMiddle
  apply reduce_to_primitive
  intro a b c ha hab hbc htri hprim hs0 hs1 hs2 hs3
  obtain ⟨u, hu⟩ := nat_root hs1
  obtain ⟨v, hv⟩ := nat_root hs2
  obtain ⟨w, hw⟩ := nat_root hs3
  rcases (primitive_parities hprim hu hv hw).2 with ⟨ea, ob, oc⟩ | ⟨oa, eb, oc⟩ | ⟨_, _, ec⟩
  · exact noShortest ⟨a, b, c, ha, hab, hbc, htri, hprim, Nat.even_iff.mpr ea,
      Nat.odd_iff.mpr ob, Nat.odd_iff.mpr oc, hs0, hs1, hs2, hs3⟩
  · exact noMiddle ⟨a, b, c, ha, hab, hbc, htri, hprim, Nat.odd_iff.mpr oa,
      Nat.even_iff.mpr eb, Nat.odd_iff.mpr oc, hs0, hs1, hs2, hs3⟩
  · exact noShortest (even_shortest_of_even_longest ha hab hbc htri hprim
      (Nat.even_iff.mpr ec) hs0 hs1 hs2 hs3)

end OMA.R_arxiv_2107_03197_R2
