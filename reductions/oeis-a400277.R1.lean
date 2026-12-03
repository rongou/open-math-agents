import OMAStatements.S_oeis_a400277

/-!
Source: https://oeis.org/A400277

For distinct primes, the totient congruence reduces to a quadratic
Diophantine equation with a coprime pair of variables. Vieta descent
excludes the quotients above four. Quotient four would require a
square equal to eight, and quotient three forces the product six.
The square of a prime is handled directly modulo the next integer.
The two progression claims are kept as separate steps.
-/

namespace OMA.R_oeis_a400277_R1

open OMA.S_oeis_a400277
open Polynomial Filter Set
open scoped Polynomial.Bivariate

private theorem no_coprime_quadratic (c : ℕ) (hc : 3 ≤ c) :
    ∀ x y : ℕ, x ≤ y → x.Coprime y →
      x ^ 2 + y ^ 2 ≠ c * x * y + c + 6 := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy hcop he
    by_cases hx0 : x = 0
    · subst x
      simp at hcop
      subst y
      simp at he
    by_cases hx1 : x = 1
    · subst x
      have e : y * y = c * y + c + 5 := by nlinarith
      have hcy : c < y := by
        by_contra! hy
        have h := Nat.mul_le_mul_right y hy
        nlinarith
      have hy2 : c + 2 ≤ y := by
        by_contra! hy
        have hy' : y = c + 1 := by omega
        rw [hy'] at e
        nlinarith
      have h := Nat.mul_le_mul_right y hy2
      nlinarith
    have hx2 : 2 ≤ x := by omega
    have hcx : y ≤ c * x := by
      by_contra! hy
      have hy' : c * x + 1 ≤ y := by omega
      have hmul := Nat.mul_le_mul_right y hy'
      have hx_sq : 4 ≤ x ^ 2 := by nlinarith
      have hcx2 := Nat.mul_le_mul_left c hx2
      nlinarith
    let r := c * x - y
    have hyr : y + r = c * x := Nat.add_sub_of_le hcx
    have hp : y * y + y * r = c * x * y := by
      linear_combination congrArg (y * ·) hyr
    have hrx : r < x := by
      by_contra! hr
      have en : 0 ≤ ((y:ℤ) - x) * ((r:ℤ) - x) := by
        apply mul_nonneg <;> omega
      have cm : 0 ≤ ((c:ℤ) - 2) * (x:ℤ)^2 := by
        exact mul_nonneg (by omega) (sq_nonneg _)
      zify at he hp hyr
      nlinarith
    have hrc : r.Coprime x := by
      apply Nat.coprime_of_dvd'
      intro d _hprime hdr hdx
      have hdy : d ∣ y := by
        have hd : d ∣ y + r := by
          rw [hyr, mul_comm]
          exact dvd_mul_of_dvd_left hdx _
        simpa using Nat.dvd_sub hd hdr
      have h := Nat.dvd_gcd hdx hdy
      change x.gcd y = 1 at hcop
      rwa [hcop] at h
    apply ih r hrx x hrx.le hrc
    have hm : r * y + r * r = c * r * x := by
      linear_combination congrArg (r * ·) hyr
    zify at he hp hm ⊢
    linear_combination he - hp + hm

private theorem semiprimes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p*q).totient ^ 2 % (p*q+1) = 4 ↔ p*q=4 ∨ p*q=6 := by
  wlog hpq : p ≤ q generalizing p q
  · rw [Nat.mul_comm p q]
    exact this q p hq hp (by omega)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  constructor
  · intro h
    have h4 : 4 < p*q+1 := by
      nlinarith [Nat.mul_le_mul hp2 hq2]
    have hn : (p*q).totient ^ 2 ≡ 4 [MOD p*q+1] :=
      h.trans (Nat.mod_eq_of_lt h4).symm
    by_cases heq : p = q
    · subst q
      have hphi : (p*p).totient = p*(p-1) := by
        simpa [pow_succ] using Nat.totient_prime_pow_succ hp 1
      have hmod : ((p*p).totient : ℤ) ≡ -(p : ℤ) - 1 [ZMOD (p:ℤ)*p+1] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-1, ?_⟩
        rw [hphi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hm : (p:ℤ)^2+2*p+1 ≡ 4 [ZMOD (p:ℤ)*p+1] := by
        have hh : ((p*p).totient : ℤ)^2 ≡ 4 [ZMOD (p:ℤ)*p+1] := by
          exact_mod_cast hn
        convert (hmod.pow 2).symm.trans hh using 1 <;> ring
      have hd : (p:ℤ)*p+1 ∣ 2*(p:ℤ)-4 := by
        have hh := Int.modEq_iff_dvd.mp hm.symm
        convert Int.dvd_sub hh (dvd_refl ((p:ℤ)*p+1)) using 1 <;> ring
      have hz : 2*(p:ℤ)-4 = 0 := by
        have hn : 0 ≤ 2*(p:ℤ)-4 := by omega
        have hl : 2*(p:ℤ)-4 < (p:ℤ)*p+1 := by nlinarith [sq_nonneg ((p:ℤ)-1)]
        obtain ⟨k,hk⟩ := hd
        by_contra! hne
        have hk₁ : 1 ≤ k := by
          by_contra! hk₀
          have hp₀ : 0 ≤ (p:ℤ)*p+1 := by positivity
          have := mul_nonpos_of_nonneg_of_nonpos hp₀ (show k ≤ 0 by omega)
          omega
        have := mul_le_mul_of_nonneg_left hk₁ (show 0 ≤ (p:ℤ)*p+1 by positivity)
        nlinarith
      left
      have : p=2 := by omega
      simp [this]
    · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr heq
      have hphi : (p*q).totient = (p-1)*(q-1) := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
      have hm : ((p*q).totient : ℤ) ≡ -((p:ℤ)+q) [ZMOD (p:ℤ)*q+1] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-1, ?_⟩
        rw [hphi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hh : ((p*q).totient : ℤ)^2 ≡ 4 [ZMOD (p:ℤ)*q+1] := by
        exact_mod_cast hn
      have hf : (4:ℤ) ≡ ((p:ℤ)+q)^2 [ZMOD (p:ℤ)*q+1] := by
        convert hh.symm.trans (hm.pow 2) using 1 <;> ring
      have hf' : 4 ≡ (p+q)^2 [MOD p*q+1] := by
        exact Int.natCast_modEq_iff.mp (by exact_mod_cast hf)
      let t := (p+q)^2 / (p*q+1)
      have ht : (p+q)^2 = t*(p*q+1) + 4 := by
        have hh' := Nat.mod_add_div ((p+q)^2) (p*q+1)
        rw [← hf', Nat.mod_eq_of_lt h4] at hh'
        simpa [t, Nat.mul_comm, Nat.add_comm] using hh'.symm
      have ht3 : 3 ≤ t := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_right (p*q+1) (show t ≤ 2 by omega)
        nlinarith [sq_nonneg ((p:ℤ)-(q:ℤ))]
      by_cases ht₃ : t=3
      · right
        have hq3 : 3 ≤ q := by omega
        have hpq6 := Nat.mul_le_mul hp2 hq3
        have hgap : 1 ≤ (q:ℤ)-(p:ℤ) := by omega
        have hgap2 : 1 ≤ ((q:ℤ)-(p:ℤ))^2 := by nlinarith
        rw [ht₃] at ht
        nlinarith
      by_cases ht₄ : t=4
      · have hg : ((q:ℤ)-p)^2 = 8 := by
          rw [ht₄] at ht
          nlinarith
        have hn : (0:ℤ) ≤ (q:ℤ)-p := by omega
        by_cases h : (q:ℤ)-p ≤ 2
        · nlinarith [mul_nonneg hn (show (0:ℤ) ≤ 2-((q:ℤ)-p) by omega)]
        · have : 3 ≤ (q:ℤ)-p := by omega
          nlinarith
      let c := t-2
      have hc : 3 ≤ c := by dsimp [c]; omega
      have hct : t=c+2 := by dsimp [c]; omega
      rw [hct] at ht
      exfalso
      apply no_coprime_quadratic c hc p q hpq hcop
      nlinarith
  · rintro (h | h) <;> rw [h] <;> decide


/-- The progression claim for continuous algebraic branches. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, Branches.Curve f → ∀ T : ℝ, ContinuousOn f (Ici T) →
    (∀ᶠ j : ℕ in atTop, ∃ z : ℤ, f j=(z:ℝ)) →
    (∀ b M : ℕ, ∃ j≥M, (b:ℝ)<f (j:ℕ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      f ((a+d*k:ℕ):ℝ)=(n:ℝ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4

/-- The progression claim for integer-valued rational polynomials. -/
def H2 : Prop :=
  ∀ P : ℚ[X], 0 < P.natDegree → 0 < P.leadingCoeff →
    (∀ j : ℕ, ∃ z : ℤ, P.eval (j:ℚ)=(z:ℚ)) →
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, ∃ n : ℕ,
      P.eval ((a+d*k:ℕ):ℚ)=(n:ℚ) ∧ 1<n ∧ ¬n.Prime ∧ remainder n≠4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400277.main := by
  intro branches polynomials
  exact ⟨branches, polynomials, semiprimes⟩

end OMA.R_oeis_a400277_R1
