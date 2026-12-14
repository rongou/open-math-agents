import OMAStatements.S_oeis_a301587
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Reduction of oeis-a301587. Credit: @perturbedmuffin

namespace OMA.R_oeis_a301587_R1

open OMA.S_oeis_a301587
open Finset

open scoped Classical

private theorem two_power_not_dvd (m p : ℕ) (hm : 0 < m) (hp : p % 4 = 3) :
    ¬ 2 ^ (m + 2) ∣ m * (p - 1) := by
  have hp' : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [hp', pow_succ, ← mul_assoc, mul_comm m 2, mul_assoc, mul_comm (2 ^ (m + 1)) 2]
  intro h
  have h' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have hc : (2 ^ (m + 1)).Coprime (2 * (p / 4) + 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hd := hc.dvd_of_dvd_mul_right h'
  have hle := Nat.le_of_dvd hm hd
  have hlt : m < 2 ^ (m + 1) := by
    exact (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact hlt.not_ge hle

private theorem large_factor (m p x Y : ℕ) (hm : 0 < m) (hp : p % 4 = 3)
    (hY : 2 ≤ Y) (hpY : Y ^ (m + 3) < p) (hx : x ≠ 0)
    (heq : x.totient = m * (p - 1)) :
    ∃ q ∈ x.primeFactors, Y < q ^ (x.factorization q - 1) * (q - 1) := by
  let s := x.primeFactors
  let f := fun q => q ^ (x.factorization q - 1) * (q - 1)
  have hprod : x.totient = ∏ q ∈ s, f q := by
    exact Nat.totient_eq_prod_factorization hx
  have htwo : ∀ q ∈ s.erase 2, 2 ∣ f q := by
    intro q hq
    have hmem := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hmem.2
    have hodd := hprime.odd_of_ne_two hmem.1
    have hd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    exact dvd_mul_of_dvd_right hd _
  have hpow : 2 ^ (s.erase 2).card ∣ x.totient := by
    rw [hprod, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ htwo).trans ?_
    by_cases hs : 2 ∈ s
    · rw [← Finset.mul_prod_erase s f hs]
      exact dvd_mul_left _ _
    · rw [Finset.erase_eq_of_notMem hs]
  have hcard : s.card ≤ m + 2 := by
    have herase : (s.erase 2).card < m + 2 := by
      by_contra! h
      exact two_power_not_dvd m p hm hp (heq ▸ (pow_dvd_pow 2 h).trans hpow)
    by_cases hs : 2 ∈ s
    · have hc := Finset.card_erase_add_one hs
      omega
    · simpa [Finset.erase_eq_of_notMem hs] using herase.le
  by_contra! h
  have hupper : x.totient ≤ Y ^ (m + 2) := by
    rw [hprod]
    calc
      ∏ q ∈ s, f q ≤ ∏ _q ∈ s, Y := Finset.prod_le_prod' h
      _ = Y ^ s.card := by simp
      _ ≤ Y ^ (m + 2) := Nat.pow_le_pow_right (by omega) hcard
  have hlow : Y ^ (m + 3) ≤ x.totient := by
    rw [heq]
    calc
      Y ^ (m + 3) ≤ p - 1 := by omega
      _ = 1 * (p - 1) := by simp
      _ ≤ m * (p - 1) := Nat.mul_le_mul_right _ hm
  have hlt : Y ^ (m + 2) < Y ^ (m + 3) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  exact hlt.not_ge (hlow.trans hupper)

private theorem covered (m Y : ℕ) (hm : 0 < m) (hY : 2 ≤ Y) (hm' : ¬ IsTotient m)
    (hmul : ∀ n : ℕ, 1 < n → IsTotient n → IsTotient (m * n)) :
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    let C := (Finset.Icc 1 (2 * m * X / Y)).filter
      (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
    S ⊆ (S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
          Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))) ∪
      C.biUnion (fun d => S.filter
        (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))) := by
  dsimp only
  let X := Y ^ (m + 3)
  intro p hmem
  have hp := Finset.mem_filter.mp hmem
  obtain ⟨hpX, hp2X⟩ := Finset.mem_Ioc.mp hp.1
  have hthree : 1 < p - 1 := by omega
  have hpTot : IsTotient (p - 1) := ⟨p, hp.2.1.pos, Nat.totient_prime hp.2.1⟩
  obtain ⟨x, hx, heq⟩ := hmul (p - 1) hthree hpTot
  obtain ⟨q, hqmem, hqbig⟩ := large_factor m p x Y hm hp.2.2 hY hpX hx.ne' heq
  have hq := Nat.prime_of_mem_primeFactors hqmem
  rcases Nat.eq_zero_or_pos (x.factorization q - 1) with he | he
  · rw [he, pow_zero, one_mul] at hqbig
    have hfac : x.factorization q = 1 := by
      have hn : x.factorization q ≠ 0 := by
        exact Finsupp.mem_support_iff.mp (by simpa using hqmem)
      omega
    obtain ⟨z, rfl⟩ := Nat.dvd_of_mem_primeFactors hqmem
    have hz : 0 < z := by
      by_contra! h
      simp [show z = 0 by omega] at hx
    have hqz : ¬ q ∣ z := by
      intro hd
      have hfact := Nat.factorization_mul hq.ne_zero hz.ne'
      rw [hfact, Finsupp.add_apply, Nat.Prime.factorization_self hq] at hfac
      have hpos := Nat.Prime.factorization_pos_of_dvd hq hz.ne' hd
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqz, mul_comm] at heq
    let d := z.totient
    change d * (q - 1) = _ at heq
    have hdpos : 0 < d := Nat.totient_pos.mpr hz
    have hdTot : IsTotient d := ⟨z, hz, rfl⟩
    have hne : d ≠ m := fun h => hm' (h ▸ hdTot)
    have hdsmall : d ≤ 2 * m * X / Y := by
      apply Nat.le_div_iff_mul_le (by omega : 0 < Y) |>.2
      calc
        d * Y ≤ d * (q - 1) := Nat.mul_le_mul_left _ hqbig.le
        _ = m * (p - 1) := heq
        _ ≤ m * (2 * X) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * m * X := by ring
    have hdnot : ¬ 2 ^ (m + 2) ∣ d := by
      intro h
      exact two_power_not_dvd m p hm hp.2.2 (heq ▸ dvd_mul_of_dvd_left h _)
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨d,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdsmall⟩, hne, hdTot, hdnot⟩,
      Finset.mem_filter.mpr ⟨hmem, q, hq, heq.symm⟩⟩
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨hmem, q, x.factorization q - 1, hq, he, hqbig, ?_⟩
    rw [← heq, Nat.totient_eq_prod_factorization hx.ne']
    exact Finset.dvd_prod_of_mem (fun a => a ^ (x.factorization a - 1) * (a - 1)) hqmem

/-- A lower bound for primes congruent to 3 modulo 4 in a dyadic interval.
See Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.6 (arXiv:1802.00085). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * X / Real.log X ≤
      (((Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)).card : ℝ)

/-- The summed prime-pair bound for low-valuation totient cofactors.
For each cofactor, use the uniform two-linear-form sieve of Luca, Ouaknine and
Worrell, Theorem 5 (doi:10.4230/LIPIcs.MFCS.2022.73). The reciprocal sum of totients
with bounded two-adic valuation is bounded by a fixed power of `1 + log log X`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    let C := (Finset.Icc 1 (2 * m * X / Y)).filter
      (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
    ((∑ d ∈ C, (S.filter
      (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))).card : ℕ) : ℝ)
      ≤ ε * X / Real.log X

/-- Large, higher prime-power totient factors occur on a sparse set.
This follows by counting multiples and summing the convergent series
`∑ q prime, ∑ a ≥ 2, φ(q^a)^(-3/4)`. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    ((S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
      Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))).card : ℝ)
      ≤ ε * X / Real.log X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301587.main := by
  intro hprime hpairs hpowers m
  constructor
  · exact fun ⟨hm, h⟩ => ⟨hm, fun n _ hn => h n hn⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    have hmTot : IsTotient m := by
      by_contra hno
      obtain ⟨c, hc, X₀, hP⟩ := hprime
      obtain ⟨Y₁, hQ⟩ := hpairs m hm (c / 3) (by positivity)
      obtain ⟨Y₂, hR⟩ := hpowers m hm (c / 3) (by positivity)
      let Y := X₀ + Y₁ + Y₂ + 2
      let X := Y ^ (m + 3)
      let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
      let C := (Finset.Icc 1 (2 * m * X / Y)).filter
        (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
      let P := fun d : ℕ =>
        S.filter (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))
      let R := S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
        Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))
      have hY : 2 ≤ Y := by dsimp [Y]; omega
      have hYX : Y ≤ X := by
        simpa [X] using Nat.pow_le_pow_right (n := Y) (by omega) (show 1 ≤ m + 3 by omega)
      have hX₀ : X₀ ≤ X := (show X₀ ≤ Y by dsimp [Y]; omega).trans hYX
      have hlg : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hX : (0 : ℝ) < X := by positivity
      have hsubset := covered m Y hm hY hno h
      change S ⊆ R ∪ C.biUnion P at hsubset
      have hcount : S.card ≤ R.card + ∑ d ∈ C, (P d).card := by
        calc
          _ ≤ _ := Finset.card_le_card hsubset
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ _ := Nat.add_le_add_left (Finset.card_biUnion_le) _
      have hcount' :
          (S.card : ℝ) ≤ (R.card : ℝ) + ((∑ d ∈ C, (P d).card : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have hlow := hP X hX₀
      have hpair := hQ Y (show Y₁ ≤ Y by dsimp [Y]; omega)
      have hpower := hR Y (show Y₂ ≤ Y by dsimp [Y]; omega)
      have hle : c * X / Real.log X ≤
          (c / 3) * X / Real.log X + (c / 3) * X / Real.log X :=
        hlow.trans (hcount'.trans (add_le_add hpower hpair))
      rw [← add_div, div_le_div_iff_of_pos_right hlg] at hle
      nlinarith [mul_pos hc hX]
    intro n hn
    obtain ⟨k, hk, hkTot⟩ := hn
    have hnpos := Nat.totient_pos.mpr hk
    rw [hkTot] at hnpos
    by_cases hn1 : n = 1
    · simpa [hn1] using hmTot
    · exact h n (by omega) ⟨k, hk, hkTot⟩

end OMA.R_oeis_a301587_R1



-- PNT and thetaAP from merged proofs/Erdos713.erdos_713.parts.i.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.lean.
-- Newman PNT development by Guillaume Baud (@hoodbroskillson) and the Left to Solve contributors.
-- SPDX-License-Identifier: Apache-2.0

section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`: the classical Chebyshev limits.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-! ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-! ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-! ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-! ## Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-! ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-! ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-! ## The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

end pnt

end OMAPNT

end kitPNT

/-! The Chebyshev theta function in a reduced residue class.

This is the ZMod and Icc formulation of OMA980.tendsto_thAP from the merged
proof of Erdos980.erdos_980.variants.erdos_two. Both use the global prime-power error. -/

namespace E713PrimeAP

open Filter
open scoped Topology

/-- The sum of the logarithms of primes up to x in the class b modulo m. -/
noncomputable def thetaAP {m : ℕ} (b : ZMod m) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0

/-- Prime powers omitted in one residue class contribute at most their total
contribution across all residue classes. -/
theorem prime_power_error {m : ℕ} (b : ZMod m) (x : ℝ) :
    0 ≤ OMAPNT.psiAP b x - thetaAP b x ∧
      OMAPNT.psiAP b x - thetaAP b x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  classical
  open ArithmeticFunction in
  have point (n : ℕ) :
      0 ≤ vonMangoldt.residueClass b n -
        (if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0) ∧
      vonMangoldt.residueClass b n -
        (if n.Prime ∧ (n : ZMod m) = b then Real.log n else 0) ≤
        vonMangoldt n - (if n.Prime then Real.log n else 0) := by
    by_cases hp : n.Prime <;> by_cases hr : (n : ZMod m) = b <;>
      simp [vonMangoldt.residueClass, hp, hr,
        vonMangoldt_apply_prime, vonMangoldt_nonneg]
  simp only [OMAPNT.psiAP, thetaAP, OMAPNT.Icc_one_eq_Ioc_zero, Chebyshev.psi,
    Chebyshev.theta, Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg (fun n _ => (point n).1), Finset.sum_le_sum (fun n _ => (point n).2)⟩

/-- The prime-only form of the prime number theorem in arithmetic progressions. -/
theorem tendsto_thetaAP {m : ℕ} [NeZero m] (b : ZMod m) (hb : IsUnit b) :
    Tendsto (fun x : ℝ => thetaAP b x / x) atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  have global : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    simpa only [sub_div, sub_self] using OMAPNT.tendsto_psi_div.sub OMAPNT.tendsto_theta_div
  have error : Tendsto (fun x : ℝ => (OMAPNT.psiAP b x - thetaAP b x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ global
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (prime_power_error b x).1 hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_right (prime_power_error b x).2 hx.le
  simpa only [sub_div, sub_sub_cancel, sub_zero] using (OMAPNT.tendsto_psiAP b hb).sub error

end E713PrimeAP

open Filter Finset E713PrimeAP
open scoped Topology

private lemma weighted_interval (x : ℕ) :
    thetaAP (3 : ZMod 4) (2*x : ℕ) - thetaAP (3 : ZMod 4) x ≤
      (((Ioc x (2*x)).filter (fun p => p.Prime ∧ p % 4 = 3)).card : ℝ) *
        Real.log (2*x : ℕ) := by
  have split : Icc 1 (2*x) = Icc 1 x ∪ Ioc x (2*x) := by
    ext k
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  have disj : Disjoint (Icc 1 x) (Ioc x (2*x)) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_Ioc.mp hk').1.not_ge (mem_Icc.mp hk).2
  simp only [thetaAP, Nat.floor_natCast, split, sum_union disj, add_sub_cancel_left]
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro k hk
  have modEq : ((k : ZMod 4) = 3) ↔ k % 4 = 3 := by
    change ((k : ZMod 4) = ((3 : ℕ) : ZMod 4)) ↔ _
    exact ZMod.natCast_eq_natCast_iff' k 3 4
  simp only [modEq]
  split_ifs with h
  · exact Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast (mem_Ioc.mp hk).2)
  · rfl

theorem oeis_a301587_case1Proof : OMA.R_oeis_a301587_R1.H1 := by
  have unit : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
  have h := tendsto_thetaAP (3 : ZMod 4) unit
  have lim : Tendsto (fun x : ℕ => thetaAP (3 : ZMod 4) x / x) atTop (𝓝 (1/2 : ℝ)) := by
    have hh : (↑(Nat.totient 4) : ℝ)⁻¹ = 1/2 := by norm_num [show Nat.totient 4 = 2 by decide]
    rw [← hh]
    exact h.comp tendsto_natCast_atTop_atTop
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have lim2 := lim.comp twice
  refine ⟨1/8, by norm_num, eventually_atTop.mp ?_⟩
  filter_upwards [lim.eventually_lt_const (by norm_num : (1/2:ℝ) < 7/12),
    lim2.eventually_const_lt (by norm_num : (5/12:ℝ) < 1/2), eventually_ge_atTop (2:ℕ)]
    with x h1 h2 hx
  have xp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  change thetaAP _ x / x < _ at h1
  change _ < thetaAP _ (2*x : ℕ) / (2*x : ℕ) at h2
  have hi := (div_lt_iff₀ xp).mp h1
  have lo := (lt_div_iff₀ (by positivity : (0:ℝ) < (2*x : ℕ))).mp h2
  have bound := weighted_interval x
  push_cast at lo bound
  have logpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have logle : Real.log (2 * (x:ℝ)) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) xp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hx : (2:ℝ) ≤ x)]
  apply (div_le_iff₀ logpos).mpr
  have hb := bound.trans (mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg _))
  nlinarith



-- Sieve and prime reciprocal estimates adapted from merged proofs/Erdos946.erdos_946.variants.upper_bound.lean.
-- The odd-prime product estimate is from merged proofs/Erdos387.erdos_387.R1.H1.lean.
-- General Selberg sieve development copyright 2023 Arend Mellendijk.
-- SPDX-License-Identifier: Apache-2.0
-- The bound on the number of odd prime factors adapts the argument in reductions/oeis-a301587.R1.lean.

/-!
Writing g = gcd(d,m), every pair has the form p = (d/g)t+1 and q = (m/g)t+1.
The two roots coincide only at primes dividing the difference of the slopes.
A Selberg sieve bounds each fiber. The bounded two-adic valuation lets us sum
the inverse cofactors using at most m+2 prime-power totient factors.
-/

section
open Finset ArithmeticFunction Filter Asymptotics
open scoped Topology
namespace OMA.TotientPrimePairs
theorem sum_inv_sq_Icc_le {Y X : ℕ} (hY : 2 ≤ Y) :
    (∑ p ∈ Icc Y X, (1 : ℝ) / (p*p)) ≤ 1 / ((Y : ℝ)-1) := by
  by_cases hYX : Y ≤ X
  · calc
      _ ≤ ∑ p ∈ Icc Y X, ((1 : ℝ) / ((p : ℝ)-1) - (1 : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hY.trans (Finset.mem_Icc.mp hp).1
        have hp0 : 0 < (p : ℝ) := by linarith
        have hp1 : 0 < (p : ℝ)-1 := by linarith
        field_simp [hp0.ne',hp1.ne']
        nlinarith
      _ = (1 : ℝ) / ((Y : ℝ)-1) - (1 : ℝ) / X := by
        have hYX' : X = Y + (X-Y) := by omega
        rw [hYX']
        clear hYX hYX'
        induction (X-Y) with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega), ih]
          push_cast
          have h : (Y : ℝ) + k + 1 - 1 = Y + k := by ring
          rw [h]
          ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hYX), Finset.sum_empty]
    have h : (2 : ℝ) ≤ Y := by exact_mod_cast hY
    exact div_nonneg zero_le_one (by linarith)

end OMA.TotientPrimePairs
open Finset Real Filter
open scoped Topology

namespace OMA.TotientPrimePairs

theorem factorial_factorization_ge_div (N p : ℕ) (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p N + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 2) := by simp
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1)

theorem factorial_factorization_log (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  nth_rw 1 [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero N)]
  rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      rw [Nat.mem_primesLE]
      refine ⟨le_of_not_gt (fun h => ?_), hprime⟩
      have hn : p ∈ N.factorial.factorization.support := by
        rwa [Nat.support_factorization]
      rw [Finsupp.mem_support_iff] at hn
      exact hn (Nat.factorization_factorial_eq_zero_of_lt h)
    · intro p hp h
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
      simp [h]
  · intro p hp
    simp only [Nat.cast_pow, ne_eq]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem sum_log_prime_div_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤ 2 * Real.log N := by
  by_cases hN : 0 < N
  · have hnr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hlogfac : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
    rw [factorial_factorization_log] at hlogfac
    have hsum : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / p) ≤
        2 * ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpN, hprime⟩ := Nat.mem_primesLE.mp hp
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      have hq : 1 ≤ N / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hqN : N < p * (N / p + 1) := by
        simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hprime.pos).mp
          (Nat.lt_succ_self (N / p))
      have hqR : (1 : ℝ) ≤ (N / p : ℕ) := by exact_mod_cast hq
      have hqNR : (N : ℝ) < (p : ℝ) * ((N / p : ℕ) + 1) := by exact_mod_cast hqN
      have hfrac : (N : ℝ) / p ≤ 2 * (N / p : ℕ) := by
        apply (div_le_iff₀ hpR).mpr
        nlinarith
      have hf : ((N / p : ℕ) : ℝ) ≤ N.factorial.factorization p := by
        exact_mod_cast factorial_factorization_ge_div N p hprime
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
      calc
        _ = ((N : ℝ) / p) * Real.log p := by ring
        _ ≤ (2 * (N / p : ℕ)) * Real.log p :=
          mul_le_mul_of_nonneg_right hfrac hlogp
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hf hlogp]
    apply (mul_le_mul_iff_right₀ hnr).mp
    nlinarith only [hsum,hlogfac]
  · have : N = 0 := by omega
    subst N
    simp

end OMA.TotientPrimePairs
section

open Finset Real Filter Set
open scoped Topology

namespace OMA.TotientPrimePairs

noncomputable def natRpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]

theorem tsum_nat_rpow_le {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ s) := Real.summable_nat_rpow.2 hs
  rw [hsum.tsum_eq_zero_add]
  have hsplit := (hsum.comp_injective Nat.succ_injective).tsum_eq_zero_add
  change (∑' b : ℕ, ((b+1 : ℕ) : ℝ) ^ s) = _ at hsplit
  rw [hsplit]
  have ha : AntitoneOn (fun x : ℝ => x ^ s) (Set.Ici (1 : ℝ)) := by
    intro a ha b hb hab
    apply Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab
    linarith
  have hInt := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ s) 1
    (by exact_mod_cast ha) (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun x hx => Real.rpow_nonneg (by
      have hx' : (1 : ℝ) < x := by exact_mod_cast hx
      linarith) s)
  norm_num only [Nat.cast_one] at hInt
  rw [integral_Ioi_rpow_of_lt hs zero_lt_one] at hInt
  simp only [Real.one_rpow, Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0),
    zero_add] at *
  have hh : -1 / (s + 1) = 1 / (-s - 1) := by
    rw [show -s - 1 = -(s + 1) by ring, div_neg, neg_div]
  rw [hh] at hInt
  have h1 : ((fun n : ℕ => (n : ℝ) ^ s) ∘ Nat.succ) 0 = 1 := by simp
  rw [h1]
  exact add_le_add le_rfl hInt

theorem prod_inv_one_sub_rpow_le {s : ℝ} (hs : s < -1) (V : ℕ) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ) ^ s)⁻¹) ≤ 1 + 1 / (-s - 1) := by
  have hsum : Summable (natRpowHom s) := Real.summable_nat_rpow.2 hs
  have he := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers hsum (Nat.primesLE V)
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at he
  unfold natRpowHom at he
  calc
    _ = ∑' n : Nat.factoredNumbers (Nat.primesLE V), (n.1 : ℝ) ^ s := by
      simpa [one_div] using he
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ s := by
      exact Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ s)
        (Nat.factoredNumbers (Nat.primesLE V))
        (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) s) hsum
    _ ≤ _ := tsum_nat_rpow_le hs

end OMA.TotientPrimePairs
end

namespace OMA.TotientPrimePairs

theorem inv_euler_at_one_le_shift {t p : ℝ} (ht : 0 ≤ t) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ (1 - p ^ (-(1+t)))⁻¹ * Real.exp (2 * t * (Real.log p / p)) := by
  have hp0 : 0 < p := by linarith
  have hl := Real.log_nonneg (show 1 ≤ p by linarith)
  have hq0 : 0 ≤ p⁻¹ := by positivity
  have hq : p⁻¹ ≤ 1/2 := by
    rw [inv_eq_one_div]; gcongr
  let a := t * Real.log p
  have ha : 0 ≤ a := mul_nonneg ht hl
  have hdef : p ^ (-(1+t)) = p⁻¹ * Real.exp (-a) := by
    rw [show -(1+t) = -1 + -t by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      Real.rpow_def_of_pos hp0]
    congr 2
    dsimp [a]
    ring
  have hleft : 0 < 1 - p⁻¹ := by linarith
  have hright : 0 < 1 - p ^ (-(1+t)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
  rw [inv_eq_one_div (1-p⁻¹), inv_eq_one_div (1-p ^ (-(1+t))), div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ hleft hright).mpr
  rw [hdef, one_mul]
  have h1 := Real.add_one_le_exp (-a)
  have h2 : p⁻¹ * (1 - Real.exp (-a)) ≤ p⁻¹ * a :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have h3 : p⁻¹ * a ≤ (1-p⁻¹) * (2 * a * p⁻¹) := by
    have ha' : 0 ≤ a * p⁻¹ := mul_nonneg ha hq0
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*p⁻¹ by linarith) ha']
  have h4 : 2 * a * p⁻¹ = 2 * t * (Real.log p / p) := by
    dsimp [a]
    ring
  rw [← h4]
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a*p⁻¹)) hleft.le
  nlinarith only [h2,h3,h5]

theorem primeEulerProduct_le {V : ℕ} (hV : 2 ≤ V) :
    (∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹) ≤ Real.exp 4 * (1 + Real.log V) := by
  let t := (Real.log V)⁻¹
  have hV' : (1 : ℝ) < V := by exact_mod_cast hV
  have hlog := Real.log_pos hV'
  have ht : 0 < t := by positivity
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE V) :
      (1 - (p : ℝ)⁻¹)⁻¹ ≤
        (1 - (p : ℝ) ^ (-(1+t)))⁻¹ * Real.exp (2*t*(Real.log p / p)) :=
    inv_euler_at_one_le_shift ht.le (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le)
  have hnon (p : ℕ) (hp : p ∈ Nat.primesLE V) : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)))
  have hc := Finset.prod_le_prod hnon hterm
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at hc
  have hsum : 2*t*(∑ p ∈ Nat.primesLE V, Real.log p / p) ≤ 4 := by
    calc
      _ ≤ 2*t*(2*Real.log V) := mul_le_mul_of_nonneg_left
        (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp; norm_num
  have heuler := prod_inv_one_sub_rpow_le (s := -(1+t)) (by linarith) V
  have ht' : - -(1+t) - 1 = t := by ring
  rw [ht'] at heuler
  have hlogt : 1 / t = Real.log V := by simp [t]
  rw [hlogt] at heuler
  exact hc.trans (by
    rw [mul_comm (Real.exp 4)]
    exact mul_le_mul heuler (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le (by positivity))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real

theorem primeEulerProduct_ge (V : ℕ) :
    Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hgeom {p : ℕ} (hp : p.Prime) : ‖natRpowHom (-1) p‖ < 1 := by
    change ‖(p : ℝ) ^ (-1 : ℝ)‖ < 1
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hgeom (Nat.primesLE V)).2
  simp only [Finset.filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)] at hsum
  have hT (n : ℕ) (hn : n ∈ Icc 1 V) : n ∈ Nat.factoredNumbers (Nat.primesLE V) := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hb,
      Nat.prime_of_mem_primeFactors hp⟩
  let I : (↥(Icc 1 V) : Type) → Nat.factoredNumbers (Nat.primesLE V) :=
    fun i => ⟨i.1,hT i.1 i.2⟩
  have hi : Function.Injective I := fun x y h => Subtype.ext (congrArg (fun a : Nat.factoredNumbers (Nat.primesLE V) => a.1) h)
  have hpart : (∑ n ∈ Icc 1 V, (n : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hbound := hsum.summable.sum_le_tsum
      (Finset.univ.map ⟨I,hi⟩) (fun n _ => by change 0 ≤ (n.1 : ℝ)^(-1:ℝ); positivity)
    rw [hsum.tsum_eq, Finset.sum_map] at hbound
    change (∑ i : (Icc 1 V), ((i.1 : ℕ) : ℝ)^(-1:ℝ)) ≤
      ∏ p ∈ Nat.primesLE V, (1 - (p : ℝ)^(-1:ℝ))⁻¹ at hbound
    simp only [Real.rpow_neg_one] at hbound
    rw [← Finset.sum_attach (s := Icc 1 V) (fun n => (n : ℝ)⁻¹)]
    exact hbound
  apply le_trans _ hpart
  have hlog := log_add_one_le_harmonic V
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  by_cases hV : V = 0
  · simp [hV]
  · refine (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hV) (by norm_cast; omega)).trans hlog

end OMA.TotientPrimePairs

/- We use the upper Selberg sieve for two nonproportional linear polynomials.

The general upper sieve proof below is adapted from Arend Mellendijk's Apache-2.0
formalization in PrimeNumberTheoremAnd, commit 55270df80721, as ported to this
Mathlib version in open-math-agents PR 2155. The use of the sieve for the
two-polynomial count is specific to this proof.
-/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

abbrev selbergTerms := BoundingSieve.selbergTerms (s := s)

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  simpa only [selbergTerms, one_div] using BoundingSieve.selbergTerms_apply (s := s) d
section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  exact BoundingSieve.selbergTerms_pos hl
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  exact BoundingSieve.selbergTerms_isMultiplicative
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by simpa only [selbergTerms, one_div] using BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w
end LambdaSquared

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/
section
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]

  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), BoundingSieve.upperMoebius_lambdaSquared (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end
end

namespace OMA.TotientPrimePairs

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega

noncomputable def residueDensity (K : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (K p : ℝ) / p)

theorem residueDensity_prime {K : ℕ → ℕ} {p : ℕ} (hp : p.Prime) :
    residueDensity K p = (K p : ℝ) / p := by
  rw [residueDensity, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero,
    Nat.Prime.primeFactors hp, Finset.prod_singleton]

/-- An interval sieve with weights indexed by the part of the polynomial value
    supported on the sieving primes. -/
noncomputable def intervalSieve (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z)
    (hK : ∀ p : ℕ, p.Prime → p ∣ P → 0 < K p ∧ K p < p) : SelbergSieve where
  support := P.divisors
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights d := ((range N).filter (fun n => (F n).gcd P = d)).card
  weights_nonneg _ := by positivity
  totalMass := N
  nu := residueDensity K
  nu_mult := IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    exact div_pos (by exact_mod_cast (hK p hp hd).1) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp hd := by
    rw [residueDensity_prime hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).2
    exact_mod_cast (hK p hp hd).2
  level := z
  one_le_level := hz

theorem gcd_in_divisors {P : ℕ} (hP : Squarefree P) (n : ℕ) :
    n.gcd P ∈ P.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hP.ne_zero⟩

theorem intervalSieve_multSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) :
    (intervalSieve F K N P z hP hz hK).multSum d =
      ((range N).filter (fun n => d ∣ F n)).card := by
  classical
  unfold BoundingSieve.multSum
  change (∑ k ∈ P.divisors, if d ∣ k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilter (k : ℕ) (hk : k ∈ P.divisors.filter (fun k => d ∣ k)) :
      ((range N).filter (fun n => (F n).gcd P = k)) =
        (((range N).filter (fun n => d ∣ F n)).filter (fun n => (F n).gcd P = k)) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hn,he⟩
      exact ⟨⟨hn,((Finset.mem_filter.mp hk).2.trans (he ▸ Nat.gcd_dvd_left (F n) P))⟩,he⟩
    · rintro ⟨⟨hn,_⟩,he⟩
      exact ⟨hn,he⟩
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => d ∣ F n)) :
      (F n).gcd P ∈ P.divisors.filter (fun k => d ∣ k) :=
    Finset.mem_filter.mpr ⟨gcd_in_divisors hP _, Nat.dvd_gcd (Finset.mem_filter.mp hn).2 hd⟩
  apply Eq.trans (Finset.sum_congr rfl (fun k hk => by rw [hfilter k hk]))
  norm_cast
  exact (Finset.card_eq_sum_card_fiberwise hmap).symm

theorem intervalSieve_siftedSum (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK) :
    (intervalSieve F K N P z hP hz hK).siftedSum =
      ((range N).filter (fun n => P.Coprime (F n))).card := by
  classical
  unfold BoundingSieve.siftedSum
  change (∑ k ∈ P.divisors, if P.Coprime k then
    (((range N).filter (fun n => (F n).gcd P = k)).card : ℝ) else 0) = _
  have hfilter : P.divisors.filter (fun k => P.Coprime k) = {1} := by
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · intro ⟨⟨hk,_⟩,hc⟩
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_right hk] at hc
      exact hc
    · rintro rfl
      exact ⟨⟨one_dvd _,hP.ne_zero⟩,Nat.coprime_one_right _⟩
  rw [← Finset.sum_filter, hfilter, Finset.sum_singleton]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext n
  simp only [Finset.mem_filter, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm P]

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

theorem nat_quotient_roundoff (N d : ℕ) (hd : 0 < d) :
    ((N/d : ℕ) : ℝ) ≤ N / d ∧
      (N : ℝ) / d < ((N/d : ℕ) : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  · apply (div_lt_iff₀ hdR).mpr
    have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N/d))
    exact_mod_cast h

theorem modEq_card_roundoff (N d a : ℕ) (hd : 0 < d) :
    |((Finset.range N).filter (fun n => n ≡ a [MOD d])).card - ((N : ℝ) / d)| ≤ 1 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a]
  have h := nat_quotient_roundoff N d hd
  push_cast
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h.1,h.2]

/-- A union of residue classes in a finite interval has rounding error at most
    the number of classes. -/
theorem residues_roundoff (R : Finset ℕ) {N d : ℕ} (hd : 0 < d)
    (hR : R ⊆ Finset.range d) :
    |(((Finset.range N).filter (fun n => n % d ∈ R)).card : ℝ) -
       (R.card : ℝ) * ((N : ℝ) / d)| ≤ R.card := by
  have hmap (n : ℕ) (hn : n ∈ (range N).filter (fun n => n%d ∈ R)) : n%d ∈ R :=
    (Finset.mem_filter.mp hn).2
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  have hterm (a : ℕ) (ha : a ∈ R) :
      ((range N).filter (fun n => n%d ∈ R) |>.filter (fun n => n%d = a)) =
        (range N).filter (fun n => n ≡ a [MOD d]) := by
    ext n
    have hd' : a < d := Finset.mem_range.mp (hR ha)
    simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hd']
    exact ⟨fun ⟨⟨hn,_⟩,he⟩ => ⟨hn,he⟩, fun ⟨hn,he⟩ => ⟨⟨hn,he.symm ▸ ha⟩,he⟩⟩
  rw [hcard]
  push_cast
  have hconst : (R.card : ℝ) * ((N : ℝ) / d) = ∑ _ ∈ R, (N : ℝ) / d := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := R)
    (g := fun _ => (1 : ℝ)) (f := fun a => |(((range N).filter (fun n => n%d ∈ R) |>.filter
      (fun n => n%d = a)).card : ℝ) - (N : ℝ) / d|) (fun a ha => by
        rw [hterm a ha]
        exact modEq_card_roundoff N d a hd)
  simpa using h

theorem intervalSieve_abs_rem_le (F K : ℕ → ℕ) (N P : ℕ) (z : ℝ)
    (hP : Squarefree P) (hz : 1 ≤ z) (hK)
    {d : ℕ} (hd : d ∣ P) (R : Finset ℕ) (hR : R ⊆ Finset.range d)
    (hclasses : ∀ n : ℕ, d ∣ F n ↔ n % d ∈ R)
    (hRcard : R.card = ∏ p ∈ d.primeFactors, K p) :
    |(intervalSieve F K N P z hP hz hK).rem d| ≤ R.card := by
  have hdsq := hP.squarefree_of_dvd hd
  rw [BoundingSieve.rem, intervalSieve_multSum _ _ _ _ _ _ _ _ hd]
  change |(((range N).filter (fun n => d ∣ F n)).card : ℝ) - residueDensity K d * N| ≤ _
  simp_rw [hclasses, residueDensity, ArithmeticFunction.prodPrimeFactors_apply hdsq.ne_zero]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← hRcard,
    Nat.prod_primeFactors_of_squarefree hdsq]
  have he : ((R.card : ℝ) / d) * N = (R.card : ℝ) * ((N : ℝ) / d) := by ring
  rw [he]
  exact residues_roundoff R (Nat.pos_of_ne_zero hdsq.ne_zero) hR

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset
open scoped Function

def residues (F : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  (range d).filter (fun n => d ∣ F n)

theorem prime_modEq_imp_modEq {a b d : ℕ} (hd : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, a ≡ b [MOD p]) :
    a ≡ b [MOD d] := by
  have hcop : d.primeFactorsList.Pairwise Nat.Coprime :=
    hd.nodup_primeFactorsList.pairwise_of_forall_ne (fun x hx y hy hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactorsList hx)
        (Nat.prime_of_mem_primeFactorsList hy)).mpr hne)
  rw [← Nat.prod_primeFactorsList hd.ne_zero]
  exact (Nat.modEq_list_prod_iff hcop).mpr
    (fun i => h _ (List.mem_toFinset.mpr (List.get_mem ..)))

theorem dvd_iff_prime_dvd {n d : ℕ} (hd : Squarefree d) :
    d ∣ n ↔ ∀ p ∈ d.primeFactors, p ∣ n := by
  simp only [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h p hp => h.of_dvd (Nat.dvd_of_mem_primeFactors hp),
    fun h => prime_modEq_imp_modEq hd h⟩

/-- Chinese remaindering identifies the allowed residue classes for a squarefree
    modulus with the independent choices for its prime factors. -/
theorem residues_card_crt (F : ℕ → ℕ)
    (hper : ∀ p a b : ℕ, a ≡ b [MOD p] → (p ∣ F a ↔ p ∣ F b))
    {d : ℕ} (hd : Squarefree d) :
    (residues F d).card = ∏ p ∈ d.primeFactors, (residues F p).card := by
  classical
  let P := d.primeFactors
  let R := Fintype.piFinset (fun p : P => residues F p.1)
  have hpos (p : ℕ) (hp : p ∈ P) : p ≠ 0 :=
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let small (n : ℕ) (p : P) := n % p.val
  suffices hh : (residues F d).card = R.card by
    rw [hh]
    rw [Fintype.card_piFinset, ← Finset.prod_attach P (fun p => (residues F p).card)]
    rfl
  refine Finset.card_bij (fun n _ => small n) ?_ ?_ ?_
  · intro n hn
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := ((dvd_iff_prime_dvd hd).mp (Finset.mem_filter.mp hn).2) p.1 p.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero (hpos p.1 p.2))),
      (hper p.1 n (n % p.1) (by simp [Nat.ModEq])).mp h⟩
  · intro a ha b hb he
    have hab := prime_modEq_imp_modEq hd (fun p hp => congrFun he ⟨p,hp⟩)
    exact hab.eq_of_lt_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  · intro f hf
    let A := fun p => if h : p ∈ P then f ⟨p,h⟩ else 0
    let c := Nat.chineseRemainderOfFinset A id P hpos hcop
    have hc : c.val < d := by
      simpa [P, Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.chineseRemainderOfFinset_lt_prod A id hpos hcop)
    have hmod (p : P) : c.val ≡ f p [MOD p.val] := by
      simpa [A] using c.property p.1 p.2
    have hf' := Fintype.mem_piFinset.mp hf
    refine ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, ?_⟩, ?_⟩
    · apply (dvd_iff_prime_dvd hd).mpr
      intro p hp
      exact (hper p c.val (f ⟨p,hp⟩) (hmod ⟨p,hp⟩)).mpr
        (Finset.mem_filter.mp (hf' ⟨p,hp⟩)).2
    · funext p
      exact Eq.trans (hmod p : c.val % p.val = f p % p.val) (Nat.mod_eq_of_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp (hf' p)).1))

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset

def linearPair (a b c e t : ℕ) : ℕ := (a*t+c)*(b*t+e)

theorem linearPair_periodic (a b c e p r s : ℕ) (h : r ≡ s [MOD p]) :
    p ∣ linearPair a b c e r ↔ p ∣ linearPair a b c e s := by
  have hh : linearPair a b c e r ≡ linearPair a b c e s [MOD p] :=
    ((h.mul_left a).add_right c).mul ((h.mul_left b).add_right e)
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h0 => hh.symm.trans h0, fun h0 => hh.trans h0⟩

/-- The unique root of a nonconstant linear polynomial modulo a prime. -/
theorem linear_root_nat {p a c : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ r : ℕ, r < p ∧ ∀ t : ℕ, t < p → (p ∣ a*t+c ↔ t = r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := -(c : ZMod p) / a
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  refine ⟨y.val, ZMod.val_lt y, ?_⟩
  intro t ht
  have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add]
  constructor
  · intro h
    have h' : (t : ZMod p) = y := by
      apply (eq_div_iff ha').mpr
      linear_combination h
    exact (ZMod.val_natCast_of_lt ht).symm.trans (congrArg ZMod.val h')
  · intro h
    rw [h,hy,show (a : ZMod p) * y = -(c : ZMod p) by dsimp [y]; field_simp]
    abel


end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real

/-- Divisors of a squarefree positive integer enumerate its subsets of primes. -/
theorem sum_divisors_prime_product {P : ℕ} (hP : Squarefree P)
    (g : ℕ → ℝ) :
    (∑ d ∈ P.divisors, ∏ p ∈ d.primeFactors, g p) =
      ∏ p ∈ P.primeFactors, (1 + g p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (by simp)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP.ne_zero)
  · intro d hd e he hex
    rw [← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)),
      ← Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)), hex]
  · intro T hT
    have ht := Finset.mem_powerset.mp hT
    refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_,hP.ne_zero⟩, ?_⟩
    · rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ ht
    · exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (ht hp))

/-- The upper sieve can use the full local Euler product whenever the
    omitted divisor weights are collectively at most half that product. -/
theorem selberg_product_lower_of_tail (s : SelbergSieve) (g : ℕ → ℝ)
    (hg : ∀ d ∈ s.prodPrimes.divisors, SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, g p)
    (htail : (∑ d ∈ s.prodPrimes.divisors,
      if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 + g p)) / 2 ≤ s.selbergBoundingSum := by
  unfold SelbergSieve.selbergBoundingSum
  have hsum := sum_divisors_prime_product s.prodPrimes_squarefree g
  have hsplit :
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then SelbergSieve.selbergTerms s.toBoundingSieve d else 0) +
      (∑ d ∈ s.prodPrimes.divisors,
        if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) =
      ∑ d ∈ s.prodPrimes.divisors, ∏ p ∈ d.primeFactors, g p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hg d hd]
    split_ifs <;> simp
  linarith

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real Nat

theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    Real.exp x - 1 ≤ 2 * x := by
  apply sub_le_iff_le_add.mpr
  refine (Real.exp_le_two_add_div_two_sub hx0 (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 2-x)).mpr
  nlinarith [mul_nonneg hx0 (show 0 ≤ 1-x by linarith)]

theorem selberg_terms_prime_product (s : SelbergSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    SelbergSieve.selbergTerms s.toBoundingSieve d =
      ∏ p ∈ d.primeFactors, s.nu p / (1 - s.nu p) := by
  rw [SelbergSieve.selbergTerms_apply, ← s.toBoundingSieve.prod_primeFactors_nu hd,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp => by ring

/-- The sieve denominator retains a positive fraction of the local Euler product
    when the sieve level is a fixed sufficiently large power of the prime cutoff. -/
theorem selberg_product_lower (s : SelbergSieve) {V : ℕ} (hV : 2 ≤ V)
    (hlevel : s.level = (V : ℝ)^128)
    (hP : s.prodPrimes.primeFactors ⊆ Nat.primesLE V)
    (hnu : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p ≤ 2/(p : ℝ)) :
    (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)⁻¹) / 2 ≤
      s.selbergBoundingSum := by
  classical
  let P := s.prodPrimes
  let g := fun p => s.nu p / (1 - s.nu p)
  let t := (2 * Real.log (V : ℝ))⁻¹
  have hlog : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast hV)
  have ht : 0 < t := by positivity
  have hpos (p : ℕ) (hp : p ∈ P.primeFactors) : 0 < s.nu p :=
    s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hlt (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p < 1 :=
    s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hg (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ g p :=
    div_nonneg (hpos p hp).le (sub_nonneg.mpr (hlt p hp).le)
  have hiden (p : ℕ) (hp : p ∈ P.primeFactors) : 1+g p = (1-s.nu p)⁻¹ := by
    dsimp [g]
    field_simp [(sub_pos.mpr (hlt p hp)).ne']
    ring
  rw [show (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) = ∏ p ∈ P.primeFactors, (1+g p) from
    Finset.prod_congr rfl fun p hp => (hiden p hp).symm]
  apply selberg_product_lower_of_tail s g
  · intro d hd
    exact selberg_terms_prime_product s (Nat.dvd_of_mem_divisors hd)
  let u := fun p : ℕ => t * Real.log (p : ℝ)
  have hu (p : ℕ) (hp : p ∈ P.primeFactors) : 0 ≤ u p ∧ u p ≤ 1/2 := by
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have hpV : (p : ℝ) ≤ V := by exact_mod_cast (Nat.mem_primesLE.mp (hP hp)).1
    refine ⟨mul_nonneg ht.le (Real.log_nonneg hpR), ?_⟩
    calc
      _ ≤ t * Real.log V := mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) hpV) ht.le
      _ = _ := by dsimp [t]; field_simp
  have hloc (p : ℕ) (hp : p ∈ P.primeFactors) :
      1+g p * Real.exp (u p) ≤ (1+g p) * Real.exp (2 * s.nu p * u p) := by
    have hgap : 0 < 1-s.nu p := sub_pos.mpr (hlt p hp)
    have hid : 1 + g p * Real.exp (u p) =
        (1+g p) * (1+s.nu p * (Real.exp (u p)-1)) := by
      dsimp [g]
      field_simp [hgap.ne']
      ring
    rw [hid]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hg p hp])
    refine (show 1+s.nu p*(Real.exp (u p)-1) ≤ 2*s.nu p*u p+1 by
      nlinarith only [mul_le_mul_of_nonneg_left
        (exp_sub_one_le_two_mul (hu p hp).1 (hu p hp).2) (hpos p hp).le]).trans
      (Real.add_one_le_exp _)
  have htot : ∑ p ∈ P.primeFactors, 2*s.nu p*u p ≤ 4 := by
    calc
      _ ≤ ∑ p ∈ P.primeFactors, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hi := mul_le_mul_of_nonneg_left (hnu p hp) (show 0 ≤ 2*u p by linarith [(hu p hp).1])
        dsimp [u] at hi
        convert hi using 1 <;> ring
      _ ≤ ∑ p ∈ Nat.primesLE V, (4*t) * (Real.log (p : ℝ) / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hP
        intro p hp _
        have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
        exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg hpR) (by positivity))
      _ ≤ (4*t) * (2*Real.log V) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le V) (by positivity)
      _ = 4 := by dsimp [t]; field_simp
  have hexp : ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) ≤
      (∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4 := by
    have h := Finset.prod_le_prod
      (fun p hp => add_nonneg zero_le_one (mul_nonneg (hg p hp) (Real.exp_pos _).le)) hloc
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot)
      (Finset.prod_nonneg (fun p hp => by linarith [hg p hp])))
  have h32 : t * (64 * Real.log (V : ℝ)) = 32 := by dsimp [t]; field_simp; norm_num
  have hterm (d : ℕ) (hd : d ∈ P.divisors) :
      (if (d : ℝ)^2 ≤ s.level then 0 else ∏ p ∈ d.primeFactors, g p) ≤
      Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) := by
    have hdsq := s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have dsub := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) s.prodPrimes_squarefree.ne_zero
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hnon : 0 ≤ ∏ p ∈ d.primeFactors, g p :=
      Finset.prod_nonneg fun p hp => hg p (dsub hp)
    split_ifs with hdlev
    · positivity
    · rw [show Real.exp (-32) * ((∏ p ∈ d.primeFactors, g p) *
          Real.exp (∑ p ∈ d.primeFactors, u p)) =
          (∏ p ∈ d.primeFactors, g p) * Real.exp ((∑ p ∈ d.primeFactors, u p)-32) by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring]
      conv_lhs => rw [← mul_one (∏ p ∈ d.primeFactors, g p)]
      apply mul_le_mul_of_nonneg_left _ hnon
      rw [Real.one_le_exp_iff]
      have hpr : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) = Real.log d := by
        rw [← Real.log_prod, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]
        exact fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdsq.ne_zero
      have hVpos : (0 : ℝ) < V := by positivity
      have hdlog : 64*Real.log (V : ℝ) ≤ Real.log d := by
        have H := Real.log_le_log (pow_pos hVpos 128) (lt_of_not_ge (hlevel ▸ hdlev)).le
        rw [Real.log_pow, Real.log_pow] at H
        norm_num at H
        linarith
      dsimp [u]
      rw [← Finset.mul_sum, hpr]
      linarith only [mul_le_mul_of_nonneg_left hdlog ht.le,h32]
  calc
    _ ≤ ∑ d ∈ P.divisors, Real.exp (-32) * ∏ p ∈ d.primeFactors, (g p * Real.exp (u p)) :=
      Finset.sum_le_sum hterm
    _ = Real.exp (-32) * ∏ p ∈ P.primeFactors, (1+g p * Real.exp (u p)) := by
      rw [← Finset.mul_sum, sum_divisors_prime_product s.prodPrimes_squarefree]
    _ ≤ Real.exp (-32) * ((∏ p ∈ P.primeFactors, (1+g p)) * Real.exp 4) :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm (Real.exp (-32)), mul_assoc, ← Real.exp_add]
      have he : Real.exp ((-32) + 4) ≤ 1/2 := by
        have h := Real.add_one_le_exp 28
        rw [show ((-32) + 4 : ℝ) = -28 by norm_num, Real.exp_neg]
        apply (inv_le_comm₀ (Real.exp_pos _) (by positivity)).2
        norm_num at *
        linarith
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left he
        (Finset.prod_nonneg (fun p hp => by linarith [hg p hp]))

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat

noncomputable def singlePrimeWeight (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ)⁻¹

theorem singlePrimeWeight_nonneg (p : ℕ) : 0 ≤ singlePrimeWeight p := by
  unfold singlePrimeWeight
  positivity

theorem sum_singlePrimeWeight_le {V : ℕ} (hV : 2 ≤ V) :
    (∑ p ∈ Nat.primesLE V, singlePrimeWeight p) ≤ Real.log (1+Real.log V) + 6 := by
  let P := Nat.primesLE V
  have hmain : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Real.log (1+Real.log V)+4 := by
    have hpos (p : ℕ) (hp : p ∈ P) : (0:ℝ) < 1-(p:ℝ)⁻¹ := by
      apply sub_pos.mpr
      apply inv_lt_one_of_one_lt₀
      exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hc := Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp)))
      (primeEulerProduct_le hV)
    have hpV : (1:ℝ) < V := by exact_mod_cast hV
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_prod] at hc
    · have hbound : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, Real.log ((1-(p:ℝ)⁻¹)⁻¹) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (hpos p hp)]
      linarith
    · exact fun p hp => (inv_pos.mpr (hpos p hp)).ne'
  have htail : (∑ p ∈ P, 2 / ((p : ℝ)^2)) ≤ 2 := by
    have hsub : P ⊆ Icc 2 V := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 2 / ((p : ℝ)^2))
      hsub (by intros; positivity)
    refine h.trans ?_
    have hrewrite : (∑ p ∈ Icc 2 V, 2 / (p : ℝ)^2) =
        2 * ∑ p ∈ Icc 2 V, (1 : ℝ)/(p*p) := by
      rw [Finset.mul_sum]
      simp only [sq,mul_one_div]
    rw [hrewrite]
    have hh := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le (X := V) (Y := 2) (by decide))
      (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hc : (∑ p ∈ P, singlePrimeWeight p) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹) + ∑ p ∈ P, 2 / ((p : ℝ)^2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
    rw [singlePrimeWeight, Nat.cast_sub (by exact_mod_cast (show (1:ℝ) ≤ p by linarith)), Nat.cast_one]
    field_simp [hp0.ne',hp1.ne']
    nlinarith
  linarith


end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

def oddPrimesLE (V : ℕ) := (Nat.primesLE V).erase 2
def oddPrimorial (V : ℕ) := ∏ p ∈ oddPrimesLE V, p
def pairRootCount (a b p : ℕ) : ℕ := if p ∣ a*b then 1 else 2

theorem oddPrimorial_sqfree (V : ℕ) : Squarefree (oddPrimorial V) := by
  apply (squarefree_primorial V).squarefree_of_dvd
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)

theorem oddPrimorial_factors (V : ℕ) :
    (oddPrimorial V).primeFactors = oddPrimesLE V :=
  Nat.primeFactors_prod fun _ hp => (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hp)).2

theorem pairRootCount_bounds (a b V : ℕ) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ oddPrimorial V) : 0 < pairRootCount a b p ∧ pairRootCount a b p < p := by
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd,(oddPrimorial_sqfree V).ne_zero⟩
  rw [oddPrimorial_factors] at hpm
  have h2 := (Finset.mem_erase.mp hpm).1
  have hp2 := hp.two_le
  unfold pairRootCount
  split_ifs <;> omega

noncomputable def primeEulerFactor (p : ℕ) : ℝ := 1-(p : ℝ)⁻¹

theorem primeEulerFactor_bounds {p : ℕ} (hp : p.Prime) :
    0 < primeEulerFactor p ∧ primeEulerFactor p ≤ 1 := by
  unfold primeEulerFactor
  constructor
  · apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  · exact sub_le_self _ (by positivity)

theorem totient_cast_euler (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, primeEulerFactor p := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa [primeEulerFactor,Rat.cast_sum,Rat.cast_prod] using h

theorem pairEulerProduct_ge {a b V : ℕ} (hab : (a*b) ≠ 0) (hV : 2 ≤ V) :
    (Real.log (V : ℝ))^2 * ((a*b).totient : ℝ) / ((a*b : ℕ) : ℝ) / 4 ≤
      ∏ p ∈ oddPrimesLE V, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
  let P := oddPrimesLE V
  let α := primeEulerFactor
  let δ := fun p : ℕ => if p ∣ a*b then α p else 1
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨hn2,hm⟩ := Finset.mem_erase.mp h
    have hp := (Nat.mem_primesLE.mp hm).2
    have hp2 := hp.two_le
    exact ⟨hp,by omega⟩
  have hα (p : ℕ) (h : p ∈ P) : 0 < α p ∧ α p ≤ 1 := primeEulerFactor_bounds (hp p h).1
  have hprod :
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p ≤
        ∏ p ∈ P, (1 - (pairRootCount a b p : ℝ) / p)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro p h; dsimp [δ]; split_ifs <;> positivity [(hα p h).1]
    · intro p h
      have hpR : (3:ℝ) ≤ p := by exact_mod_cast (hp p h).2
      have hp0 : (0:ℝ)<p := by linarith
      by_cases hpab : p ∣ a*b
      · simp only [pairRootCount,δ,if_pos hpab,Nat.cast_one]
        rw [inv_pow, show 1-(1:ℝ)/p = α p by simp only [α,primeEulerFactor,one_div]]
        field_simp [(hα p h).1.ne']
        rfl
      · simp only [pairRootCount,δ,if_neg hpab,Nat.cast_ofNat,mul_one,inv_pow]
        have hgap : 0 < 1-(2:ℝ)/p := sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
        apply inv_anti₀ hgap
        dsimp [α,primeEulerFactor]
        rw [div_eq_mul_inv]
        nlinarith [sq_nonneg ((p:ℝ)⁻¹)]
  have hδ : (∏ p ∈ (a*b).primeFactors, α p) ≤ ∏ p ∈ P, δ p := by
    have he : P.filter (fun p => p ∣ a*b) = P ∩ (a*b).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter,Nat.mem_primeFactors]
      exact ⟨fun ⟨h,hpab⟩ => ⟨h,(hp p h).1,hpab,hab⟩,fun ⟨h,_,hpab,_⟩ => ⟨h,hpab⟩⟩
    dsimp [δ]
    rw [← Finset.prod_filter,he]
    apply Finset.prod_le_prod_of_subset_of_le_one Finset.inter_subset_right
    · intro p hp; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le
    · intro p hp _; exact (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).2
  have h2mem : 2 ∈ Nat.primesLE V := Nat.mem_primesLE.mpr ⟨hV,Nat.prime_two⟩
  have he2 : (α 2)⁻¹ * ∏ p ∈ P, (α p)⁻¹ =
      ∏ p ∈ Nat.primesLE V, (α p)⁻¹ := Finset.mul_prod_erase _ (fun p => (α p)⁻¹) h2mem
  have hh : (α 2)⁻¹ = 2 := by norm_num [α,primeEulerFactor]
  have hpl : Real.log (V : ℝ) / 2 ≤ ∏ p ∈ P, (α p)⁻¹ := by
    have h := primeEulerProduct_ge V
    change Real.log (V : ℝ) ≤ ∏ p ∈ Nat.primesLE V, (α p)⁻¹ at h
    rw [← he2,hh] at h
    linarith
  have hlog : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ V by omega))
  have hmain : (Real.log (V : ℝ)/2)^2 * (∏ p ∈ (a*b).primeFactors, α p) ≤
      (∏ p ∈ P, (α p)⁻¹)^2 * ∏ p ∈ P, δ p := by
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hpl _) hδ
    · exact Finset.prod_nonneg (fun _ hp => (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors hp)).1.le)
    · positivity
  refine le_trans ?_ (hmain.trans hprod)
  rw [totient_cast_euler]
  have hne : (((a*b : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hab
  field_simp
  dsimp [α]
  apply le_of_eq
  ring

end OMA.TotientPrimePairs

namespace OMA.TotientPrimePairs

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.omega

theorem linearPair_sieve_bound {a b E V N : ℕ} (hV : 2 ≤ V)
    (hE : E ≠ 0)
    (hroots : ∀ p : ℕ, p.Prime → (residues (linearPair a b 1 1) p).card = pairRootCount E 1 p) :
    (((range N).filter (fun n => (oddPrimorial V).Coprime (linearPair a b 1 1 n))).card : ℝ) ≤
      8 * N * (E : ℝ) / E.totient /
        (Real.log (V : ℝ))^2 + (V : ℝ)^640 := by
  classical
  let F := linearPair a b 1 1
  let K := pairRootCount E 1
  let P := oddPrimorial V
  let Z := (V : ℝ)^128
  have hP := oddPrimorial_sqfree V
  have hZ : 1 ≤ Z := one_le_pow₀ (by exact_mod_cast (show 1 ≤ V by omega))
  have hK (p : ℕ) (hp : p.Prime) (hpdvd : p ∣ P) : 0 < K p ∧ K p < p :=
    pairRootCount_bounds E 1 V hp hpdvd
  let s := intervalSieve F K N P Z hP hZ hK
  have hbound := SelbergSieve.selberg_bound_simple s
  have hprime : P.primeFactors ⊆ Nat.primesLE V := by
    rw [oddPrimorial_factors]
    exact Finset.erase_subset _ _
  have hnu (p : ℕ) (hp : p ∈ P.primeFactors) : s.nu p ≤ 2/(p:ℝ) := by
    change residueDensity K p ≤ _
    rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [K,pairRootCount]
    split_ifs <;> norm_num
  have hprod := selberg_product_lower s hV rfl hprime hnu
  have hprod0 := pairEulerProduct_ge (a := E) (b := 1) (by simpa using hE) hV
  have hprod' : (Real.log (V:ℝ))^2 * ((E*1).totient : ℝ) /
        ((E*1:ℕ):ℝ) / 8 ≤ s.selbergBoundingSum := by
    change (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) / 2 ≤ s.selbergBoundingSum at hprod
    refine le_trans ?_ hprod
    have hh :
        (∏ p ∈ P.primeFactors, (1-s.nu p)⁻¹) =
        ∏ p ∈ oddPrimesLE V, (1-(K p : ℝ)/p)⁻¹ := by
      have he : P.primeFactors = oddPrimesLE V := oddPrimorial_factors V
      rw [← he]
      apply Finset.prod_congr rfl
      intro p hp
      change (1-residueDensity K p)⁻¹ = _
      rw [residueDensity_prime (Nat.prime_of_mem_primeFactors hp)]
    rw [hh]
    linarith only [hprod0]
  have htote : 0 < (E.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hE)
  have hlog : 0 < Real.log (V:ℝ) := Real.log_pos (by exact_mod_cast hV)
  have ht : 0 < (Real.log (V:ℝ))^2 * ((E*1).totient:ℝ) / ((E*1:ℕ):ℝ) / 8 := by
    simp only [mul_one]
    positivity
  have hmain : s.totalMass / s.selbergBoundingSum ≤
      8 * N * (E : ℝ) / E.totient /
        (Real.log (V : ℝ))^2 := by
    calc
      _ ≤ s.totalMass /
          ((Real.log (V:ℝ))^2 * ((E*1).totient:ℝ) / ((E*1:ℕ):ℝ) / 8) :=
        div_le_div_of_nonneg_left (by change (0:ℝ) ≤ N; positivity) ht hprod'
      _ = _ := by
        change (N:ℝ) / _ = _
        simp only [mul_one]
        field_simp [hlog.ne',htote.ne',show (E:ℝ) ≠ 0 by exact_mod_cast hE]
  have herror :
      (∑ d ∈ P.divisors, if (d:ℝ) ≤ Z then (3:ℝ)^ω d * |s.rem d| else 0) ≤ (V:ℝ)^640 := by
    rw [← Finset.sum_filter]
    let D := P.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Z)
    have hrem (d : ℕ) (hd : d ∈ D) : |s.rem d| ≤ Z := by
      obtain ⟨hdiv,hle⟩ := Finset.mem_filter.mp hd
      have hdP := Nat.dvd_of_mem_divisors hdiv
      have hdsq := hP.squarefree_of_dvd hdP
      let R := residues F d
      have hR : R ⊆ range d := Finset.filter_subset _ _
      have hclasses (n : ℕ) : d ∣ F n ↔ n%d ∈ R := by
        have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
        change d ∣ F n ↔ n%d ∈ (range d).filter (fun x => d ∣ F x)
        simp only [Finset.mem_filter,Finset.mem_range,Nat.mod_lt _ hdpos,true_and]
        exact linearPair_periodic a b 1 1 d n (n%d) (by simp [Nat.ModEq])
      have hRcard : R.card = ∏ p ∈ d.primeFactors, K p := by
        rw [residues_card_crt F (linearPair_periodic a b 1 1) hdsq]
        exact Finset.prod_congr rfl fun p hp =>
          hroots p (Nat.prime_of_mem_primeFactors hp)
      exact (intervalSieve_abs_rem_le F K N P Z hP hZ hK hdP R hR hclasses hRcard).trans
        ((by exact_mod_cast (Finset.card_le_card hR).trans_eq (Finset.card_range d) :
          (R.card : ℝ) ≤ d).trans hle)
    calc
      _ ≤ ∑ d ∈ D, (3:ℝ)^ω d * Z := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (hrem d hd) (by positivity)
      _ ≤ Z * (Z * (1+Real.log Z)^3) := by
        rw [← Finset.sum_mul,mul_comm Z]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [D]
        rw [Finset.sum_filter]
        exact Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (h := 3) Z hZ hP
      _ ≤ Z * (Z * Z^3) := by
        have h1 : 0 ≤ 1+Real.log Z := by linarith [Real.log_nonneg hZ]
        have h2 : 1+Real.log Z ≤ Z := by linarith [Real.log_le_sub_one_of_pos (show 0 < Z by positivity)]
        gcongr
      _ = _ := by dsimp [Z]; ring
  rw [intervalSieve_siftedSum F K N P Z hP hZ hK] at hbound
  exact hbound.trans (add_le_add hmain herror)

end OMA.TotientPrimePairs
namespace OMA.TotientPrimePairs
open Finset Real Nat
lemma telescoping_odd_prime_prod {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors.filter (2 < ·), (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.sqrt (2 * (Nat.log 2 m : ℝ) + 3) := by
  let S := m.primeFactors.filter (2 < ·)
  let r := S.card
  -- Sort S into strictly increasing order: S.orderEmbOfFin rfl
  let f : Fin r ↪o ℕ := S.orderEmbOfFin rfl
  have hf_ge : ∀ i : Fin r, 2 * i.val + 3 ≤ f i := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      have hmem : f ⟨0, hi⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨0, hi⟩
      have hgt2 : 2 < f ⟨0, hi⟩ := (mem_filter.mp hmem).2
      dsimp only; omega
    | succ j ih =>
      have hj : j < r := Nat.lt_of_succ_lt hi
      have hprev := ih hj
      have hlt : f ⟨j, hj⟩ < f ⟨j + 1, hi⟩ := f.strictMono (by exact Nat.lt_succ_self j)
      -- Both are odd primes, so their difference is at least 2!
      have hp1 : (f ⟨j, hj⟩).Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j, hj⟩)).1
      have hp2 : (f ⟨j + 1, hi⟩).Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j + 1, hi⟩)).1
      have hgt1 : 2 < f ⟨j, hj⟩ := (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j, hj⟩)).2
      have hgt2 : 2 < f ⟨j + 1, hi⟩ := (mem_filter.mp (S.orderEmbOfFin_mem rfl ⟨j + 1, hi⟩)).2
      have hodd1 := hp1.odd_of_ne_two (by omega)
      have hodd2 := hp2.odd_of_ne_two (by omega)
      rcases hodd1 with ⟨a, ha⟩; rcases hodd2 with ⟨b, hb⟩
      dsimp only at hprev ⊢; omega
  have hprod_eq : ∏ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) = ∏ i : Fin r, (f i : ℝ) / ((f i : ℝ) - 1) := by
    symm
    refine Finset.prod_bij (fun i _ => f i) (fun i _ => S.orderEmbOfFin_mem rfl i)
      (fun _ _ _ _ h => f.injective h) ?_ (fun _ _ => rfl)
    intro p hp
    have hmem : p ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hp
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, mem_univ i, rfl⟩
  have hsq_le : (∏ i : Fin r, (f i : ℝ) / ((f i : ℝ) - 1)) ^ 2 ≤ 2 * (r : ℝ) + 1 := by
    rw [← Finset.prod_pow]
    have hstep : ∀ i : Fin r, ((f i : ℝ) / ((f i : ℝ) - 1)) ^ 2 ≤
        (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) := by
      intro i
      have hge : (2 * (i.val : ℝ) + 3) ≤ (f i : ℝ) := by exact_mod_cast hf_ge i
      have h1 : (f i : ℝ) / ((f i : ℝ) - 1) ≤ (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have h2 : ((2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 2)) ^ 2 ≤
          (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hnn : 0 ≤ (f i : ℝ) / ((f i : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
      exact (pow_le_pow_left₀ hnn h1 2).trans h2
    have htel : ∀ n : ℕ, ∏ j ∈ range n, ((2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) = 2 * (n : ℝ) + 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        push_cast
        have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]; ring
    calc ∏ i : Fin r, ((f i : ℝ) / ((f i : ℝ) - 1)) ^ 2
        ≤ ∏ i : Fin r, (2 * (i.val : ℝ) + 3) / (2 * (i.val : ℝ) + 1) :=
          prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => hstep i)
      _ = ∏ j ∈ range r, (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1) :=
          Fin.prod_univ_eq_prod_range (fun j => (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1)) r
      _ = 2 * (r : ℝ) + 1 := htel r
  have hr_le : r ≤ Nat.log 2 m := by
    have h2r : 2 ^ r ≤ m := by
      calc 2 ^ r = ∏ _p ∈ S, 2 := by simp [r]
        _ ≤ ∏ p ∈ S, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        _ ≤ ∏ p ∈ m.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    exact Nat.le_log_of_pow_le (by norm_num) h2r
  rw [hprod_eq, Real.le_sqrt (prod_nonneg fun i _ => by
    have h3 : 3 ≤ f i := by have := hf_ge i; omega
    have h3R : (3 : ℝ) ≤ f i := by exact_mod_cast h3
    exact div_nonneg (by linarith) (by linarith)) (by positivity)]
  have hrR : (r : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hr_le
  linarith
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset

def exceptional (a b : ℕ) := a*b*Nat.dist a b

private def rootSet (p a : ℕ) := (range p).filter (fun t => p ∣ a*t+1)

private lemma rootSet_empty {p a : ℕ} (hp : p.Prime) (ha : p ∣ a) : rootSet p a = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro t _ h
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_mul_of_dvd_left ha t))

private lemma rootSet_single {p a : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) :
    ∃ r : ℕ, rootSet p a = {r} := by
  obtain ⟨r,hr,h⟩ := linear_root_nat hp ha (c := 1)
  refine ⟨r, ?_⟩
  ext t
  simp only [rootSet,mem_filter,mem_range,mem_singleton]
  exact ⟨fun ⟨ht,h'⟩ => (h t ht).mp h', fun e => e ▸ ⟨hr,(h r hr).mpr rfl⟩⟩

private lemma roots_dist {p a b : ℕ} : p ∣ Nat.dist a b ↔ (a : ZMod p) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist, Nat.sub_eq_zero_of_le h, zero_add, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist, Nat.sub_eq_zero_of_le h, add_zero, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩

theorem roots_count {p a b : ℕ} (hp : p.Prime) (hc : a.Coprime b) :
    (residues (linearPair a b 1 1) p).card = pairRootCount (exceptional a b) 1 p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have union_eq : residues (linearPair a b 1 1) p = rootSet p a ∪ rootSet p b := by
    ext t
    simp [residues, rootSet, linearPair, hp.dvd_mul, and_or_left]
  rw [union_eq]
  simp only [pairRootCount,exceptional,mul_one,hp.dvd_mul]
  by_cases ha : p ∣ a
  · have hb : ¬p ∣ b := fun hb => hp.not_dvd_one (hc ▸ Nat.dvd_gcd ha hb)
    obtain ⟨s,hs⟩ := rootSet_single hp hb
    simp [rootSet_empty hp ha,hs,ha]
  by_cases hb : p ∣ b
  · obtain ⟨s,hs⟩ := rootSet_single hp ha
    simp [rootSet_empty hp hb,hs,hb]
  obtain ⟨r,hr⟩ := rootSet_single hp ha
  obtain ⟨s,hs⟩ := rootSet_single hp hb
  have rmem : r ∈ rootSet p a := by simp [hr]
  have qmem : s ∈ rootSet p b := by simp [hs]
  have ar := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp rmem).2
  have bs := (ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp qmem).2
  push_cast at ar bs
  rw [hr,hs]
  by_cases hd : p ∣ Nat.dist a b
  · have hab := roots_dist.mp hd
    have eq : (r : ZMod p) = s := by
      apply mul_left_cancel₀ (fun h => hb ((ZMod.natCast_eq_zero_iff _ p).mp h))
      rw [hab] at ar
      linear_combination ar-bs
    have ers : r = s := by
      have e := congrArg ZMod.val eq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp rmem).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp qmem).1)] using e
    simp [ers,hd]
  · have ne : r ≠ s := by
      intro ers
      subst s
      apply hd
      apply roots_dist.mpr
      linear_combination (a : ZMod p)*bs - (b : ZMod p)*ar
    simp [ha,hb,hd,ne]

theorem exceptional_ratio {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ 2 * Real.sqrt (2 * (Nat.log 2 n : ℝ) + 3) := by
  let f := fun p : ℕ => (p:ℝ) / ((p:ℝ)-1)
  have heq : (n:ℝ) / n.totient = ∏ p ∈ n.primeFactors, f p := by
    rw [totient_cast_euler, div_mul_eq_div_div, div_self (by positivity), one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    dsimp [f,primeEulerFactor]
    field_simp
  rw [heq]
  have split : n.primeFactors = n.primeFactors.filter (2 < ·) ∪ n.primeFactors.filter (· = 2) := by
    ext p
    by_cases h : p ∈ n.primeFactors
    · have hp := (Nat.prime_of_mem_primeFactors h).two_le
      simp [h]; omega
    · simp [h]
  have dj : Disjoint (n.primeFactors.filter (2 < ·)) (n.primeFactors.filter (· = 2)) := by
    apply disjoint_left.mpr
    intro p h k
    have := (mem_filter.mp h).2
    have := (mem_filter.mp k).2
    omega
  nth_rw 1 [split]
  rw [prod_union dj,mul_comm]
  apply mul_le_mul _ (telescoping_odd_prime_prod hn) _ (by norm_num)
  · by_cases h : 2 ∈ n.primeFactors <;> simp [h,f,Finset.filter_eq']
    norm_num
  · apply prod_nonneg
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact div_nonneg (by positivity) (by linarith)
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset OMA.S_oeis_a301587

private noncomputable def weight (d : ℕ) := (d:ℝ)⁻¹

private def factors (D : ℕ) : Finset ℕ :=
  insert 1 (((Nat.primesLE (D+1)) ×ˢ range (D+1)).image
    (fun t : ℕ × ℕ => t.1^t.2 * (t.1-1)))

private def products (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => (A ×ˢ products A k).image (fun t => t.1*t.2)

private lemma prod_mem_products {A s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, f p ∈ A) :
    ∏ p ∈ s, f p ∈ products A s.card := by
  induction s using Finset.induction_on with
  | empty => simp [products]
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp,prod_insert hp,products]
    apply mem_image.mpr
    exact ⟨(f p, ∏ i ∈ s, f i), mem_product.mpr ⟨hf _ (mem_insert_self ..),
      ih (fun i hi => hf i (mem_insert_of_mem hi))⟩,rfl⟩

private lemma products_mono {A : Finset ℕ} (hA : 1 ∈ A) : Monotone (products A) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact mem_image.mpr ⟨(1,x),mem_product.mpr ⟨hA,hx⟩,one_mul x⟩

private lemma totient_in_products {d D k : ℕ} (hd : IsTotient d) (hle : d ≤ D)
    (hval : ¬ 2^k ∣ d) : d ∈ products (factors D) k := by
  obtain ⟨x,hx,rfl⟩ := hd
  let s := x.primeFactors
  let f := fun q => q ^ (x.factorization q - 1) * (q - 1)
  have he : x.totient = ∏ q ∈ s, f q := Nat.totient_eq_prod_factorization hx.ne'
  have hf (q : ℕ) (hq : q ∈ s) : f q ∈ factors D := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have hpow : 0 < q ^ (x.factorization q - 1) := pow_pos pr.pos _
    have hq1 := pr.one_lt
    have hfd : f q ≤ x.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hx)
      (he ▸ Finset.dvd_prod_of_mem f hq)
    have hbound : q ^ (x.factorization q - 1) * (q-1) ≤ D := hfd.trans hle
    have heval : x.factorization q - 1 < 2^(x.factorization q - 1) := Nat.lt_two_pow_self
    have hp2 := Nat.pow_le_pow_left pr.two_le (x.factorization q - 1)
    have hqD : q ≤ D+1 := by nlinarith [Nat.sub_add_cancel pr.one_le]
    have heD : x.factorization q - 1 ≤ D := by nlinarith [Nat.sub_add_cancel pr.one_le]
    exact mem_insert_of_mem (mem_image.mpr ⟨(q,x.factorization q - 1),
      mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hqD,pr⟩,mem_range.mpr (by omega)⟩,rfl⟩)
  have h₂ : ∀ q ∈ s.erase 2, 2 ∣ f q := by
    intro q hq
    have hmem := mem_erase.mp hq
    obtain ⟨t,ht⟩ := (Nat.prime_of_mem_primeFactors hmem.2).odd_of_ne_two hmem.1
    exact dvd_mul_of_dvd_right (show 2 ∣ q-1 from ⟨t,by omega⟩) _
  have hpow : 2 ^ (s.erase 2).card ∣ x.totient := by
    rw [he,← prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h₂).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset 2 s))
  have herase : (s.erase 2).card < k := by
    by_contra! h
    exact hval ((pow_dvd_pow 2 h).trans hpow)
  have hc : s.card ≤ k := by
    by_cases h : 2 ∈ s
    · have := card_erase_add_one h; omega
    · simpa [erase_eq_of_notMem h] using herase.le
  exact he ▸ products_mono (mem_insert_self .. : 1 ∈ factors D) hc (prod_mem_products hf)

private lemma sum_factors {D : ℕ} (hD : 1 ≤ D) :
    (∑ d ∈ factors D, weight d) ≤ 1 + 2*(Real.log (1+Real.log (D+1:ℕ))+6) := by
  let P := Nat.primesLE (D+1)
  let T := P ×ˢ range (D+1)
  let f := fun t : ℕ × ℕ => t.1^t.2*(t.1-1)
  have hins : (∑ d ∈ factors D, weight d) ≤ 1 + ∑ d ∈ T.image f, weight d := by
    change (∑ d ∈ insert 1 (T.image f), _) ≤ _
    by_cases h : 1 ∈ T.image f
    · rw [insert_eq_of_mem h]; linarith
    · rw [sum_insert h]; simp [weight]
  refine hins.trans (add_le_add le_rfl ?_)
  refine (Finset.sum_image_le_of_nonneg (s := T) (g := f) (f := weight) (fun _ _ => by unfold weight; positivity)).trans ?_
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ p ∈ P, 2 * singlePrimeWeight p := by
      apply sum_le_sum
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      have hpinv : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; exact_mod_cast pr.two_le
      calc
        _ ≤ ∑ e ∈ range (D+1), (1/(2:ℝ))^e * singlePrimeWeight p := by
          apply sum_le_sum
          intro e _
          simp only [f, weight, Nat.cast_mul,Nat.cast_pow,mul_inv,← inv_pow,singlePrimeWeight]
          gcongr
        _ = (∑ e ∈ range (D+1), (1/(2:ℝ))^e) * singlePrimeWeight p := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (singlePrimeWeight_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact sum_singlePrimeWeight_le (by omega)

private lemma sum_products (A : Finset ℕ) (k : ℕ) :
    (∑ d ∈ products A k, weight d) ≤ (∑ d ∈ A, weight d)^k := by
  induction k with
  | zero => simp [products,weight]
  | succ k ih =>
    unfold products
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by unfold weight; positivity)).trans ?_
    rw [Finset.sum_product, pow_succ']
    simp only [weight, Nat.cast_mul, mul_inv]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left ih
    exact sum_nonneg fun _ _ => by positivity

theorem mass_bound {C : Finset ℕ} {D k : ℕ} (hD : 1 ≤ D)
    (h : ∀ d ∈ C, IsTotient d ∧ d ≤ D ∧ ¬2^k ∣ d) :
    (∑ d ∈ C, (d:ℝ)⁻¹) ≤ (1+2*(Real.log (1+Real.log (D+1:ℕ))+6))^k := by
  have sub : C ⊆ products (factors D) k := fun d hd =>
    totient_in_products (h d hd).1 (h d hd).2.1 (h d hd).2.2
  exact (sum_le_sum_of_subset_of_nonneg (f := weight) sub (fun _ _ _ => by unfold weight; positivity)).trans
    ((sum_products _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by unfold weight; positivity)) (sum_factors hD) _))
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset OMA.S_oeis_a301587
open scoped Classical

noncomputable def primeFiber (m X d : ℕ) :=
  ((Ioc X (2*X)).filter (fun p => p.Prime ∧ p%4=3)).filter
    (fun p => ∃ q : ℕ, q.Prime ∧ m*(p-1)=d*(q-1))

theorem fiber_bound {m X Y V d : ℕ} (hm : 0 < m) (hY : 0 < Y) (hXV : V ≤ X)
    (hV : 2 ≤ V) (hcut : 2*V ≤ Y) (hd : 0 < d) (hneq : d ≠ m) (hD : d ≤ 2*m*X/Y) :
    ((primeFiber m X d).card:ℝ) ≤
      (64 * (m:ℝ) * X * Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) / Real.log V ^ 2) *
        (d:ℝ)⁻¹ + (V:ℝ)^640 := by
  let g := d.gcd m
  let a := d/g
  let b := m/g
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hga : g*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : g*b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left ..)) hgp
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right ..)) hgp
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hgp
  have hne : a ≠ b := by intro h; rw [h] at hga; omega
  have hE : 0 < exceptional a b := Nat.mul_pos (Nat.mul_pos ha hb) (Nat.dist_pos_of_ne hne)
  let N := 2*X/a+1
  let f := fun p : ℕ => (p-1)/a
  let S := primeFiber m X d
  have param {p : ℕ} (hp : p ∈ S) :
      p = a*f p+1 ∧ f p ∈ (range N).filter (fun t => (oddPrimorial V).Coprime (linearPair a b 1 1 t)) := by
    obtain ⟨hpi,q,hq,he⟩ := mem_filter.mp hp
    obtain ⟨hI,hpp,_⟩ := mem_filter.mp hpi
    obtain ⟨hxl,hxu⟩ := mem_Ioc.mp hI
    have ee : b*(p-1)=a*(q-1) := by
      apply Nat.eq_of_mul_eq_mul_left hgp
      simpa only [← mul_assoc,hga,hgb] using he
    have hpa : a ∣ p-1 := hab.dvd_of_dvd_mul_left ⟨q-1,ee⟩
    have haf : a*f p = p-1 := Nat.mul_div_cancel' hpa
    have hbf : b*f p = q-1 := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        a*(b*f p) = b*(a*f p) := by ring
        _ = _ := by rw [haf,ee]
    have pform : p = a*f p+1 := by omega
    have qform : q = b*f p+1 := by have := hq.two_le; omega
    have hqV : V < q := by
      by_contra! h
      have hdy := (Nat.le_div_iff_mul_le hY).mp hD
      have hsmall : 2*(q-1) < Y := by have := hq.two_le; omega
      have hin := Nat.mul_lt_mul_of_pos_left hsmall hd
      have hout : 2*m*X ≤ 2*(m*(p-1)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      nlinarith only [hin,hdy,hout,he]
    refine ⟨pform,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (by omega : p-1 ≤ 2*X))),?_⟩⟩
    by_contra hbad
    obtain ⟨r,hr,hrP,hrF⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hrmem := Nat.mem_primeFactors.mpr ⟨hr,hrP,(oddPrimorial_sqfree V).ne_zero⟩
    rw [oddPrimorial_factors] at hrmem
    have hrV := (Nat.mem_primesLE.mp (mem_of_mem_erase hrmem)).1
    change r ∣ (a*f p+1)*(b*f p+1) at hrF
    rw [← pform,← qform] at hrF
    rcases hr.dvd_mul.mp hrF with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp h; omega
  have hinj : Set.InjOn f (↑S) := by
    intro p hp p' hp' eq
    calc
      p = a*f p+1 := (param hp).1
      _ = a*f p'+1 := by rw [eq]
      _ = p' := (param hp').1.symm
  have hcard := card_le_card (show S.image f ⊆ _ from
    fun t ht => by obtain ⟨p,hp,rfl⟩ := mem_image.mp ht; exact (param hp).2)
  rw [card_image_of_injOn hinj] at hcard
  have hs := linearPair_sieve_bound (a := a) (b := b) (N := N) hV hE.ne' (fun _ hp => roots_count hp hab)
  have h₁ : ((primeFiber m X d).card : ℝ) ≤ _ := (Nat.cast_le.mpr hcard).trans hs
  refine h₁.trans (add_le_add ?_ le_rfl)
  have x1 : 1 ≤ X := by omega
  have hdmax : d ≤ 2*m*X := hD.trans (Nat.div_le_self ..)
  have mmax : m ≤ 2*m*X := by nlinarith
  have amax : a ≤ 2*m*X := (Nat.div_le_self ..).trans hdmax
  have bmax : b ≤ 2*m*X := (Nat.div_le_self ..).trans mmax
  have dmax : Nat.dist a b ≤ 2*m*X := by unfold Nat.dist; omega
  have emax : exceptional a b ≤ (2*m*X)^3 := by
    change a*b*Nat.dist a b ≤ _
    simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul amax bmax) dmax
  have ratio := exceptional_ratio hE
  have ratio' : (exceptional a b:ℝ) / (exceptional a b).totient ≤
      2*Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) := by
    refine ratio.trans ?_
    gcongr
  have hg_le : g ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right ..)
  have hn : N*d ≤ 4*m*X := by
    calc
      N*d = ((2*X/a)*a)*g+d := by dsimp only [N]; rw [← hga]; ring
      _ ≤ (2*X)*m+d := Nat.add_le_add_right (Nat.mul_le_mul (Nat.div_mul_le_self ..) hg_le) _
      _ ≤ _ := by nlinarith
  have hn' : (N:ℝ)*(d:ℝ) ≤ 4*m*X := by exact_mod_cast hn
  have hvlog := Real.log_pos (show (1:ℝ)<V by exact_mod_cast hV)
  have hdR : (0:ℝ)<d := by positivity
  calc
    _ = (8*((N:ℝ)*d)*((exceptional a b:ℝ)/(exceptional a b).totient) /
        Real.log V ^ 2) * (d:ℝ)⁻¹ := by field_simp
    _ ≤ (8*(4*(m:ℝ)*X)*(2*Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3)) /
        Real.log V ^ 2) * (d:ℝ)⁻¹ := by gcongr
    _ = _ := by ring
end OMA.TotientPrimePairs
end

section
namespace OMA.TotientPrimePairs
open Finset Real Filter
open scoped Topology

private theorem floor_ge_sqrt {z : ℝ} (hz : 4 ≤ z) : Real.sqrt z ≤ (⌊z⌋₊ : ℝ) := by
  have hz0 : 0 ≤ z := by linarith
  have hs : 2 ≤ Real.sqrt z := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht : Real.sqrt z ≤ z-1 := by nlinarith [Real.sq_sqrt hz0]
  linarith [Nat.lt_floor_add_one z]

theorem choose_cut {Y : ℕ} (hY : 4 ≤ Y) (hL : 5120 ≤ Real.log Y) :
    ∃ V : ℕ, 2 ≤ V ∧ 2*V ≤ Y ∧ Real.log Y / 2560 ≤ Real.log V ∧ (V:ℝ)^640 ≤ Real.sqrt Y := by
  let z := Real.log Y / 1280
  let V := ⌊Real.exp z⌋₊
  have hz : 4 ≤ z := by dsimp [z]; linarith
  have hex : 4 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have hf := floor_ge_sqrt hex
  have hV : 2 ≤ V := Nat.le_floor (by norm_num; linarith)
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr (Real.exp_pos _)) hf
  rw [Real.log_sqrt (Real.exp_pos _).le,Real.log_exp] at hlog
  have hcast : (0:ℝ) < Y := by positivity
  have hsqrt : (V:ℝ)^640 ≤ Real.sqrt Y := by
    calc
      _ ≤ (Real.exp z)^640 := pow_le_pow_left₀ (Nat.cast_nonneg V) (Nat.floor_le (Real.exp_pos z).le) _
      _ = Real.exp (Real.log Y / 2) := by rw [← Real.exp_nat_mul]; congr 1; dsimp [z]; ring
      _ = _ := by rw [← Real.log_sqrt hcast.le,Real.exp_log (Real.sqrt_pos.mpr hcast)]
  refine ⟨V,hV,?_,?_,hsqrt⟩
  · have v1 : (1:ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    have vsmall := (le_self_pow₀ v1 (by decide : 640 ≠ 0)).trans hsqrt
    have sy : 2 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) hcast.le).mpr (by norm_num; exact_mod_cast hY)
    have cc : (2:ℝ)*V ≤ Y := by nlinarith [Real.sq_sqrt hcast.le]
    exact_mod_cast cc
  · change _ ≤ Real.log (⌊Real.exp z⌋₊ : ℝ)
    dsimp [z] at hlog
    linarith

theorem coefficient_estimates (m Y : ℕ) (hm : 0 < m) (hy : 2*m+2 ≤ Y)
    (hL : (m:ℝ)+6 ≤ Real.log Y) (hLL : 13 ≤ Real.log (Real.log Y)) :
    let X := Y^(m+3)
    let L := Real.log Y
    Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3) ≤ Real.sqrt (12*(m+4:ℝ)+3)*Real.sqrt L ∧
    1+2*(Real.log (1+Real.log ((2*m*X/Y+1:ℕ):ℝ))+6) ≤ 5*Real.log L := by
  intro X L
  have hy1 : 2 ≤ Y := by omega
  have hxpos : 0 < X := pow_pos (by omega) _
  have upper : 2*m*X ≤ Y^(m+4) := by
    rw [pow_succ, mul_comm (Y^(m+3))]
    exact Nat.mul_le_mul_right X (by omega)
  have wpos : 0 < 2*m*X := by positivity
  have powup : (2*m*X)^3 ≤ Y^((m+4)*3) := (Nat.pow_le_pow_left upper 3).trans_eq (pow_mul ..).symm
  have ep : 0 < (2*m*X)^3 := by positivity
  have log2bound := (Nat.pow_log_le_self 2 ep.ne')
  have log2R := Real.log_le_log (show (0:ℝ) < (2:ℝ)^Nat.log 2 ((2*m*X)^3) by positivity)
    (show (2:ℝ)^Nat.log 2 ((2*m*X)^3) ≤ (Y:ℝ)^((m+4)*3) by exact_mod_cast log2bound.trans powup)
  rw [Real.log_pow,Real.log_pow] at log2R
  have Lo : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) m]
  constructor
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hh : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Nat.log 2 ((2*m*X)^3)))
    push_cast at log2R
    change _ ≤ (12*((m:ℝ)+4)+3)*Real.log Y
    dsimp only [L] at Lo
    nlinarith only [log2R, h, Lo]
  · have wp : 2*m*X/Y+1 ≤ Y^(m+5) := by
      rw [pow_succ]
      have ht := Nat.div_le_self (2*m*X) Y
      have : 0 < Y^(m+4) := pow_pos (by omega) _
      nlinarith
    have hw := Real.log_le_log (show (0:ℝ)<((2*m*X/Y+1:ℕ):ℝ) by positivity)
      (show ((2*m*X/Y+1:ℕ):ℝ) ≤ (Y:ℝ)^(m+5) by exact_mod_cast wp)
    rw [Real.log_pow] at hw
    rw [show ((m+5:ℕ):ℝ) = (m:ℝ)+5 by push_cast; rfl] at hw
    have hll : 1+Real.log ((2*m*X/Y+1:ℕ):ℝ) ≤ L^2 := by
      have h' : ((m:ℝ)+5)+1 ≤ L := by dsimp [L]; linarith
      have hb := mul_le_mul_of_nonneg_right h' (by linarith : 0≤L)
      change _ ≤ _ * L at hw
      nlinarith only [hw,Lo,hb]
    have hlog := Real.log_le_log (show 0 < 1+Real.log ((2*m*X/Y+1:ℕ):ℝ) by
      have hh : (1:ℝ) ≤ ((2*m*X/Y+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      linarith [Real.log_nonneg hh]) hll
    rw [Real.log_pow] at hlog
    change 13 ≤ Real.log L at hLL
    linarith

theorem errors_small (m : ℕ) (A B : ℝ) :
    Tendsto (fun Y : ℕ => A * (Real.log (Real.log Y)^(m+2)/Real.sqrt (Real.log Y)) +
      B*(Real.log Y / Real.sqrt Y)) atTop (𝓝 0) := by
  have natTop : Tendsto (fun Y : ℕ => (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := (isLittleO_log_rpow_rpow_atTop (m+2:ℕ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have h := ((h₁.comp (Real.tendsto_log_atTop.comp natTop)).const_mul A).add ((h₂.comp natTop).const_mul B)
  simpa only [Function.comp_def, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_zero, add_zero,Pi.div_apply] using h
end OMA.TotientPrimePairs
end

section
open Finset Filter OMA.S_oeis_a301587 OMA.TotientPrimePairs
open scoped Classical Topology

theorem oeis_a301587_case2Proof : OMA.R_oeis_a301587_R1.H2 := by
  intro m hm ε hε
  let k := m+2
  let K : ℝ := (m:ℝ)+3
  let H : ℝ := Real.sqrt (12*((m:ℝ)+4)+3)
  let A := 64*(m:ℝ)*H*2560^2*5^k*K
  let B := 2*(m:ℝ)*K
  have natTop : Tendsto (fun Y : ℕ => (Y:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logTop := Real.tendsto_log_atTop.comp natTop
  have loglogTop := Real.tendsto_log_atTop.comp logTop
  apply eventually_atTop.mp
  filter_upwards [(errors_small m A B).eventually_lt_const hε, eventually_ge_atTop (2*m+2),
    logTop.eventually_ge_atTop 5120,logTop.eventually_ge_atTop ((m:ℝ)+6),
    loglogTop.eventually_ge_atTop 13] with Y herr hy hL hLm hLL
  let X := Y^(m+3)
  let D := 2*m*X/Y
  let L := Real.log Y
  let C := (Icc 1 D).filter (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2^k ∣ d)
  change ((∑ d ∈ C, (primeFiber m X d).card : ℕ):ℝ) ≤ ε*X/Real.log X
  change 5120 ≤ L at hL
  change (m:ℝ)+6 ≤ L at hLm
  change 13 ≤ Real.log L at hLL
  change A*(Real.log L^k / Real.sqrt L)+B*(L/Real.sqrt Y) < ε at herr
  have hy4 : 4 ≤ Y := by omega
  have hY : 0 < Y := by omega
  have hyr : 0 < (Y:ℝ) := by positivity
  have hYX : Y ≤ X := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (n:=Y) hY (show 1 ≤ m+3 by omega))
  have hX : 0 < (X:ℝ) := by exact_mod_cast hY.trans_le hYX
  have hK : 0 < K := by dsimp [K]; positivity
  have hLp : 0 < L := by linarith
  have hlogX : Real.log X = K*L := by simp [X,K,L,Real.log_pow]
  obtain ⟨V,hV,hcut,hlogV,hpowV⟩ := choose_cut hy4 hL
  have hVpos : 0 < Real.log V := Real.log_pos (by exact_mod_cast hV)
  have Vle : V ≤ X := by omega
  have hD : 1 ≤ D := by
    apply (Nat.le_div_iff_mul_le hY).mpr
    have : 1 ≤ 2*m := by omega
    nlinarith
  have hmass := mass_bound (C := C) (k := k) hD (by
    intro d hd
    obtain ⟨hI,_,ht,hv⟩ := mem_filter.mp hd
    exact ⟨ht,(mem_Icc.mp hI).2,hv⟩)
  obtain ⟨hsqrt, hlogD⟩ := coefficient_estimates m Y hm hy hLm hLL
  let R : ℝ := Real.sqrt (2*(Nat.log 2 ((2*m*X)^3):ℝ)+3)
  change R ≤ H*Real.sqrt L at hsqrt
  change 1+2*(Real.log (1+Real.log ((D+1:ℕ):ℝ))+6) ≤ 5*Real.log L at hlogD
  have hdlog : 0 ≤ Real.log (1+Real.log ((D+1:ℕ):ℝ)) := by
    apply Real.log_nonneg
    have uu : 1 ≤ ((D+1:ℕ):ℝ) := by exact_mod_cast (show 1≤D+1 by omega)
    linarith [Real.log_nonneg uu]
  have hinv : (∑ d ∈ C, (d:ℝ)⁻¹) ≤ (5*Real.log L)^k :=
    hmass.trans (pow_le_pow_left₀ (by linarith) hlogD _)
  have hcD : (C.card:ℝ) ≤ (2*m*X:ℝ)/Y := by
    have hh : C.card ≤ D := (card_le_card (filter_subset ..)).trans_eq (by simp)
    calc
      _ ≤ (D:ℝ) := by exact_mod_cast hh
      _ ≤ _ := by dsimp only [D]; exact_mod_cast Nat.cast_div_le (α := ℝ) (m:=2*m*X) (n:=Y)
  let U := 64*(m:ℝ)*X*R/(Real.log V)^2
  have u0 : 0 ≤ U := by dsimp [U,R]; positivity
  have hU : U ≤ 64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2 := by
    change 64*(m:ℝ)*X*R/(Real.log V)^2 ≤ _
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr)
  have hcalc :
      ((∑ d ∈ C, (primeFiber m X d).card : ℕ):ℝ) ≤
      (64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2)*(5*Real.log L)^k +
        (2*m*X:ℝ)/Y*Real.sqrt Y := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ d ∈ C, (U*(d:ℝ)⁻¹+(V:ℝ)^640) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hi,hn,_,_⟩ := mem_filter.mp hd
        exact fiber_bound hm hY Vle hV hcut (mem_Icc.mp hi).1 hn (mem_Icc.mp hi).2
      _ = U*(∑ d ∈ C, (d:ℝ)⁻¹)+C.card*(V:ℝ)^640 := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add
        (mul_le_mul hU hinv (sum_nonneg fun _ _ => by positivity) (by dsimp [H]; positivity))
        (mul_le_mul hcD hpowV (by positivity) (by positivity))
  refine hcalc.trans ?_
  rw [hlogX]
  apply (le_div_iff₀ (mul_pos hK hLp)).mpr
  have ls : 0 < Real.sqrt L := Real.sqrt_pos.2 hLp
  have ys : 0 < Real.sqrt Y := Real.sqrt_pos.2 hyr
  have key :
      ((64*(m:ℝ)*X*(H*Real.sqrt L)/(L/2560)^2)*(5*Real.log L)^k +
        (2*m*X:ℝ)/Y*Real.sqrt Y)*(K*L) =
      (A*(Real.log L^k/Real.sqrt L)+B*(L/Real.sqrt Y))*X := by
    dsimp only [A,B]
    rw [mul_pow]
    field_simp
    ring_nf
    rw [Real.sq_sqrt hLp.le, Real.sq_sqrt hyr.le]
    ring
  rw [key]
  exact mul_le_mul_of_nonneg_right herr.le hX.le
end


-- Credit: @longvvy


open Finset

namespace OMA_A301587_R1_H3

/-! ### Part 1: Counting multiples in an interval -/

private lemma card_dvd_sub_one_Ioc {X d : ℕ} (hX : 1 ≤ X) (hd : 0 < d) :
    ((Finset.Ioc X (2 * X)).filter (fun p => d ∣ p - 1)).card ≤ X / d + 1 := by
  let k₀ := (X + d - 1) / d
  let S := (Finset.Ioc X (2 * X)).filter (fun p => d ∣ p - 1)
  have hcard : S.card ≤ (Finset.Ico k₀ (k₀ + X / d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p - 1) / d)
    · intro p hp
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨hXp, hp2X⟩, hdvd⟩
      have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdvd
      have hdk0_ge : X ≤ d * k₀ := by
        have hdiv := Nat.div_add_mod (X + d - 1) d
        have hmod := Nat.mod_lt (X + d - 1) hd
        dsimp only [k₀]
        omega
      have hdk0_le : d * k₀ ≤ X + d - 1 := by
        dsimp only [k₀]
        exact Nat.mul_div_le (X + d - 1) d
      have hk0_le : k₀ ≤ (p - 1) / d := by
        by_contra hlt
        have hle : (p - 1) / d + 1 ≤ k₀ := by omega
        have h1 : d * ((p - 1) / d + 1) ≤ d * k₀ := Nat.mul_le_mul_left d hle
        rw [Nat.mul_add, mul_one, hmul] at h1
        omega
      have hdiff : d * ((p - 1) / d - k₀) < X := by
        rw [Nat.mul_sub, hmul]
        omega
      have hdiff_le : (p - 1) / d - k₀ < X / d + 1 := by
        have hlt : (p - 1) / d - k₀ ≤ X / d := by
          by_contra hgt
          have h1 : X / d + 1 ≤ (p - 1) / d - k₀ := by omega
          have h2 : d * (X / d + 1) ≤ d * ((p - 1) / d - k₀) := Nat.mul_le_mul_left d h1
          have hdiv := Nat.div_add_mod X d
          have hmod := Nat.mod_lt X hd
          rw [Nat.mul_add, mul_one] at h2
          omega
        omega
      rw [Finset.mem_coe, Finset.mem_Ico]
      dsimp only
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hp₁ hp₂
      dsimp only at heq
      have h1 : d * ((p₁ - 1) / d) = p₁ - 1 := Nat.mul_div_cancel' hp₁.2
      have h2 : d * ((p₂ - 1) / d) = p₂ - 1 := Nat.mul_div_cancel' hp₂.2
      have hsub : p₁ - 1 = p₂ - 1 := by rw [← h1, ← h2, heq]
      omega
  have hico : (Finset.Ico k₀ (k₀ + X / d + 1)).card = X / d + 1 := by
    rw [Nat.card_Ico, add_assoc, Nat.add_sub_cancel_left]
  rw [hico] at hcard
  exact hcard

private lemma card_dvd_mul_Ioc_real {X m d : ℕ} (hX : 1 ≤ X) (hm : 0 < m) (hd : 0 < d) :
    (((Finset.Ioc X (2 * X)).filter (fun p => d ∣ m * (p - 1))).card : ℝ) ≤
      (m : ℝ) * (X : ℝ) / (d : ℝ) + 1 := by
  let g := Nat.gcd d m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right d m
  let d' := d / g
  let m' := m / g
  have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hg_dvd_m
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hcop : Nat.Coprime d' m' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hfilt :
      (Finset.Ioc X (2 * X)).filter (fun p => d ∣ m * (p - 1)) =
        (Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1) := by
    ext p
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      rw [← hd_eq, ← hm_eq, mul_assoc] at h
      have h1 : d' ∣ m' * (p - 1) := Nat.dvd_of_mul_dvd_mul_left hg_pos h
      exact hcop.dvd_of_dvd_mul_left h1
    · intro h
      rw [← hd_eq, ← hm_eq, mul_assoc]
      exact Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right h m')
  rw [hfilt]
  have hnat : ((Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1)).card ≤ X / d' + 1 :=
    card_dvd_sub_one_Ioc hX hd'_pos
  have hcast :
      (((Finset.Ioc X (2 * X)).filter (fun p => d' ∣ p - 1)).card : ℝ) ≤ ((X / d' : ℕ) : ℝ) + 1 := by
    exact_mod_cast hnat
  have hdiv_le : ((X / d' : ℕ) : ℝ) ≤ (X : ℝ) / (d' : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < d')]
    exact_mod_cast Nat.div_mul_le_self X d'
  have hg_le_m : (g : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hg_dvd_m
  have hfrac : (X : ℝ) / (d' : ℝ) ≤ (m : ℝ) * (X : ℝ) / (d : ℝ) := by
    have hd_cast : (d : ℝ) = (g : ℝ) * (d' : ℝ) := by exact_mod_cast hd_eq.symm
    rw [hd_cast, le_div_iff₀ (by positivity : (0 : ℝ) < (g : ℝ) * (d' : ℝ))]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (d' : ℝ))]
    have hmul : (X : ℝ) * (g : ℝ) ≤ (m : ℝ) * (X : ℝ) := by nlinarith
    nlinarith
  linarith

/-! ### Part 2: Finite telescoping bounds for geometric and inverse-square sums -/

private lemma sum_inv_pow_Ico_le {q : ℕ} (hq : 2 ≤ q) (E : ℕ) :
    ∑ e ∈ Finset.Ico 1 E, (1 : ℝ) / ((q : ℝ) ^ e) ≤ 1 / ((q : ℝ) - 1) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [le_div_iff₀ hq1]
  rw [Finset.sum_mul]
  have htele :
      ∀ n : ℕ, ∑ e ∈ Finset.Ico 1 (n + 1), (1 : ℝ) / ((q : ℝ) ^ e) * ((q : ℝ) - 1) =
        1 - 1 / ((q : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      have hterm :
          (1 : ℝ) / ((q : ℝ) ^ (n + 1)) * ((q : ℝ) - 1) =
            1 / ((q : ℝ) ^ n) - 1 / ((q : ℝ) ^ (n + 1)) := by
        rw [pow_succ]
        field_simp
      linarith
  cases E with
  | zero => simp
  | succ n =>
    rw [htele n]
    have : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ n) := by positivity
    linarith

private lemma sum_inv_two_pow_range_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((2 : ℝ) ^ j) ≤ 2 := by
  have htele :
      ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((2 : ℝ) ^ j) = 2 - 2 / ((2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [htele k]
  have : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ k) := by positivity
  linarith

private lemma sum_inv_sq_pred_Ico_le {B Q : ℕ} (hB : 3 ≤ B) :
    ∑ q ∈ Finset.Ico (B + 1) Q, (1 : ℝ) / (((q : ℝ) - 1) ^ 2) ≤ 1 / ((B : ℝ) - 1) := by
  have hstep :
      ∀ q ∈ Finset.Ico (B + 1) Q,
        (1 : ℝ) / (((q : ℝ) - 1) ^ 2) ≤ 1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1) := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 4 ≤ q by omega)
      linarith
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have heq :
        (1 : ℝ) / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1) =
          1 / (((q : ℝ) - 2) * ((q : ℝ) - 1)) := by
      field_simp
      ring
    rw [heq]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have htele :
      ∀ n : ℕ,
        ∑ q ∈ Finset.Ico (B + 1) (B + 1 + n), (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) =
          1 / ((B : ℝ) - 1) - 1 / ((B : ℝ) + (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Ico (B + 1) (B + 1 + (n + 1)) =
        insert (B + 1 + n) (Finset.Ico (B + 1) (B + 1 + n)) by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      push_cast
      ring
  calc
    ∑ q ∈ Finset.Ico (B + 1) Q, (1 : ℝ) / (((q : ℝ) - 1) ^ 2)
      ≤ ∑ q ∈ Finset.Ico (B + 1) Q, (1 / ((q : ℝ) - 2) - 1 / ((q : ℝ) - 1)) :=
        Finset.sum_le_sum hstep
    _ ≤ 1 / ((B : ℝ) - 1) := by
        by_cases hBQ : B + 1 ≤ Q
        · have hQ : Q = B + 1 + (Q - (B + 1)) := by omega
          rw [hQ, htele]
          have hpos : (0 : ℝ) ≤ 1 / ((B : ℝ) + ((Q - (B + 1) : ℕ) : ℝ) - 1) := by
            have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            have hQ0 : (0 : ℝ) ≤ ((Q - (B + 1) : ℕ) : ℝ) := by positivity
            exact div_nonneg zero_le_one (by linarith)
          linarith
        · have hempty : Finset.Ico (B + 1) Q = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hempty, Finset.sum_empty]
          have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
          exact div_nonneg zero_le_one (by linarith)

/-! ### Part 3: Main reciprocal-sum and growth bounds -/

private lemma cube_le_two_pow {k : ℕ} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have h1 : 3 * k ^ 2 + 3 * k + 1 ≤ k ^ 3 := by
        have hk2 : 4 * k ≤ k ^ 2 := by nlinarith
        nlinarith
      nlinarith
    exact le_trans hstep (Nat.mul_le_mul_left 2 ih)

private lemma sum_recip_Pset_le {Y Qmax Emax : ℕ} (hY : 16 ≤ Y) :
    let B := Y.sqrt
    let Pset := ((Finset.Ico 2 Qmax) ×ˢ (Finset.Ico 1 Emax)).filter
      (fun pe => Y < pe.1 ^ pe.2 * (pe.1 - 1))
    ∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) ≤ 3 / ((B : ℝ) - 1) := by
  intro B Pset
  have hB4 : 4 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hBsq : B * B ≤ Y := Nat.sqrt_le Y
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  let f : ℕ × ℕ → ℝ := fun pe => 1 / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)
  have hf_nn : ∀ pe, 0 ≤ f pe := fun pe => by dsimp only [f]; positivity
  let P_hi := Pset.filter (fun pe => B < pe.1)
  let P_lo := Pset.filter (fun pe => ¬ B < pe.1)
  have hsplit : ∑ pe ∈ Pset, f pe = (∑ pe ∈ P_hi, f pe) + (∑ pe ∈ P_lo, f pe) := by
    exact (Finset.sum_filter_add_sum_filter_not Pset (fun pe => B < pe.1) f).symm
  have hhi : ∑ pe ∈ P_hi, f pe ≤ 1 / ((B : ℝ) - 1) := by
    have hsub : P_hi ⊆ Finset.Ico (B + 1) Qmax ×ˢ Finset.Ico 1 Emax := by
      intro pe hpe
      simp only [P_hi, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hpe ⊢
      omega
    calc
      ∑ pe ∈ P_hi, f pe
        ≤ ∑ pe ∈ Finset.Ico (B + 1) Qmax ×ˢ Finset.Ico 1 Emax, f pe :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pe _ _ => hf_nn pe)
      _ = ∑ q ∈ Finset.Ico (B + 1) Qmax, ∑ e ∈ Finset.Ico 1 Emax, f (q, e) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ q ∈ Finset.Ico (B + 1) Qmax, (1 : ℝ) / (((q : ℝ) - 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.mem_Ico] at hq
          have hq2 : 2 ≤ q := by omega
          have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            linarith
          have hrew :
              ∑ e ∈ Finset.Ico 1 Emax, f (q, e) =
                (1 / ((q : ℝ) - 1)) * ∑ e ∈ Finset.Ico 1 Emax, (1 : ℝ) / ((q : ℝ) ^ e) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            dsimp only [f]
            have hcast : (((q ^ e * (q - 1) : ℕ) : ℝ)) = (q : ℝ) ^ e * ((q : ℝ) - 1) := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [hcast, one_div_mul_one_div, mul_comm]
          rw [hrew]
          have hgeo := sum_inv_pow_Ico_le hq2 Emax
          calc
            (1 / ((q : ℝ) - 1)) * ∑ e ∈ Finset.Ico 1 Emax, (1 : ℝ) / ((q : ℝ) ^ e)
              ≤ (1 / ((q : ℝ) - 1)) * (1 / ((q : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ = 1 / (((q : ℝ) - 1) ^ 2) := by rw [one_div_mul_one_div, sq]
      _ ≤ 1 / ((B : ℝ) - 1) := sum_inv_sq_pred_Ico_le (by omega)
  have hlo : ∑ pe ∈ P_lo, f pe ≤ 2 / ((B : ℝ) - 1) := by
    let g : ℕ → Finset ℕ := fun q => (Finset.Ico 1 Emax).filter (fun e => Y < q ^ e * (q - 1))
    have hsub : P_lo ⊆ ((Finset.Icc 2 B).sigma g).image (fun p => (p.1, p.2)) := by
      intro pe hpe
      simp only [P_lo, Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hpe
      rw [Finset.mem_image]
      refine ⟨⟨pe.1, pe.2⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [g, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hpe.1.1.2.1, hpe.1.1.2.2⟩, hpe.1.2⟩
    have hinj : ∀ a ∈ (Finset.Icc 2 B).sigma g, ∀ b ∈ (Finset.Icc 2 B).sigma g,
        (a.1, a.2) = (b.1, b.2) → a = b := by
      rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    have heach_q : ∀ q ∈ Finset.Icc 2 B, ∑ e ∈ g q, f (q, e) ≤ 2 / (Y : ℝ) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      by_cases hne : (g q).Nonempty
      · let e0 := (g q).min' hne
        have he0_mem : e0 ∈ g q := Finset.min'_mem (g q) hne
        have he0_gt : Y < q ^ e0 * (q - 1) := (Finset.mem_filter.mp he0_mem).2
        have hterm_le : ∀ e ∈ g q, f (q, e) ≤ (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) := by
          intro e he
          have he0_le : e0 ≤ e := Finset.min'_le (g q) e he
          dsimp only [f]
          have hpow : q ^ e = q ^ (e - e0) * q ^ e0 := by
            rw [← pow_add, Nat.sub_add_cancel he0_le]
          have h2pow : 2 ^ (e - e0) ≤ q ^ (e - e0) := Nat.pow_le_pow_left hq.1 _
          have hnat : 2 ^ (e - e0) * Y ≤ q ^ e * (q - 1) := by
            calc
              2 ^ (e - e0) * Y ≤ q ^ (e - e0) * Y := Nat.mul_le_mul_right Y h2pow
              _ ≤ q ^ (e - e0) * (q ^ e0 * (q - 1)) := Nat.mul_le_mul_left _ he0_gt.le
              _ = q ^ e * (q - 1) := by rw [hpow, mul_assoc]
          have hcast : ((2 : ℝ) ^ (e - e0)) * (Y : ℝ) ≤ ((q ^ e * (q - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          calc
            1 / ((q ^ e * (q - 1) : ℕ) : ℝ)
              ≤ 1 / (((2 : ℝ) ^ (e - e0)) * (Y : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) hcast
            _ = (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) := by ring
        have hsum_img :
            ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) ≤
              ∑ j ∈ Finset.range Emax, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          have himg :
              ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) =
                ∑ j ∈ (g q).image (fun e => e - e0), (1 : ℝ) / ((2 : ℝ) ^ j) := by
            symm
            apply Finset.sum_image
            intro a ha b hb hab
            dsimp only at hab
            have ha0 : e0 ≤ a := Finset.min'_le (g q) a ha
            have hb0 : e0 ≤ b := Finset.min'_le (g q) b hb
            omega
          rw [himg]
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
          have he_lt : e < Emax := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
          rw [Finset.mem_range]
          omega
        calc
          ∑ e ∈ g q, f (q, e)
            ≤ ∑ e ∈ g q, (1 / (Y : ℝ)) * (1 / ((2 : ℝ) ^ (e - e0))) :=
              Finset.sum_le_sum hterm_le
          _ = (1 / (Y : ℝ)) * ∑ e ∈ g q, (1 : ℝ) / ((2 : ℝ) ^ (e - e0)) := by
              rw [Finset.mul_sum]
          _ ≤ (1 / (Y : ℝ)) * ∑ j ∈ Finset.range Emax, (1 : ℝ) / ((2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hsum_img (by positivity)
          _ ≤ (1 / (Y : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left (sum_inv_two_pow_range_le Emax) (by positivity)
          _ = 2 / (Y : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    have hcard_Icc : ((Finset.Icc 2 B).card : ℝ) ≤ (B : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show B + 1 - 2 ≤ B by omega)
    have hBY : (B : ℝ) * (2 / (Y : ℝ)) ≤ 2 / ((B : ℝ) - 1) := by
      have hBsq_r : (B : ℝ) * (B : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hBsq
      have h1 : (B : ℝ) * (2 / (Y : ℝ)) ≤ 2 / (B : ℝ) := by
        rw [mul_div_assoc', div_le_div_iff₀ hY_pos hB_pos]
        nlinarith
      have h2 : (2 : ℝ) / (B : ℝ) ≤ 2 / ((B : ℝ) - 1) := by
        rw [div_le_div_iff₀ hB_pos hB1_pos]
        linarith
      linarith
    calc
      ∑ pe ∈ P_lo, f pe
        ≤ ∑ pe ∈ ((Finset.Icc 2 B).sigma g).image (fun p => (p.1, p.2)), f pe :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun pe _ _ => hf_nn pe)
      _ = ∑ p ∈ (Finset.Icc 2 B).sigma g, f (p.1, p.2) :=
          Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)
      _ = ∑ q ∈ Finset.Icc 2 B, ∑ e ∈ g q, f (q, e) := Finset.sum_sigma _ _ _
      _ ≤ ∑ _q ∈ Finset.Icc 2 B, (2 / (Y : ℝ)) := Finset.sum_le_sum heach_q
      _ = ((Finset.Icc 2 B).card : ℝ) * (2 / (Y : ℝ)) := by simp
      _ ≤ (B : ℝ) * (2 / (Y : ℝ)) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ ≤ 2 / ((B : ℝ) - 1) := hBY
  rw [hsplit]
  have h3 : (1 : ℝ) / ((B : ℝ) - 1) + 2 / ((B : ℝ) - 1) = 3 / ((B : ℝ) - 1) := by ring
  linarith

end OMA_A301587_R1_H3

theorem oeis_a301587_case3Proof : OMA.R_oeis_a301587_R1.H3 := by
  classical
  intro m hm ε hε
  let C : ℕ := Nat.ceil (((3 * m + 1) * (m + 3) : ℝ) / ε) + 1
  let K₀ : ℕ := max 10 ((C + 2) ^ 2)
  let Y₀ : ℕ := max (8 * m * (3 * m + 3) ^ 2 + 16) (2 ^ K₀)
  refine ⟨Y₀, fun Y hY => ?_⟩
  dsimp only
  let X : ℕ := Y ^ (m + 3)
  let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
  let R := S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
    Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))
  have hY_big1 : 8 * m * (3 * m + 3) ^ 2 + 16 ≤ Y := le_trans (le_max_left _ _) hY
  have hY_pow : 2 ^ K₀ ≤ Y := le_trans (le_max_right _ _) hY
  have hY16 : 16 ≤ Y := by omega
  have hX_ge_Y4 : Y ^ 4 ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
  have hX_pos : 1 ≤ X := by
    have : 1 ≤ Y ^ 4 := Nat.one_le_pow 4 Y (by omega)
    omega
  let B : ℕ := Y.sqrt
  have hB4 : 4 ≤ B := Nat.le_sqrt.mpr (by omega)
  have hBsq : B * B ≤ Y := Nat.sqrt_le Y
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  let k : ℕ := Nat.log 2 Y
  have hk_ge : K₀ ≤ k := Nat.le_log_of_pow_le (by decide) hY_pow
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk_ge
  have hkC : (C + 2) ^ 2 ≤ k := le_trans (le_max_right _ _) hk_ge
  have h2k_le : 2 ^ k ≤ Y := Nat.pow_log_le_self 2 (by omega)
  have hY_lt_2k : Y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) Y
  have hlogY_le : Real.log (Y : ℝ) ≤ (k + 1 : ℝ) := by
    have h1 : (Y : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hY_lt_2k.le
    have h2 : Real.log (Y : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := by
      have := Real.log_le_log (by positivity) h1
      simpa using this
    rw [Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast at h2 ⊢
    nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : 2 ≤ Y ^ 4 := by
      calc 2 ≤ 16 ^ 4 := by decide
        _ ≤ Y ^ 4 := Nat.pow_le_pow_left hY16 4
    exact_mod_cast (show 1 < X by omega)
  have hlogX_le : Real.log (X : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (k + 1 : ℝ) := by
    have hcast : (X : ℝ) = (Y : ℝ) ^ (m + 3) := by exact_mod_cast rfl
    rw [hcast, Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogY_le (by positivity)
  let Qmax : ℕ := (4 * m * X).sqrt + 1
  let Emax : ℕ := Nat.log 2 (2 * m * X) + 1
  let Pset := ((Finset.Ico 2 Qmax) ×ˢ (Finset.Ico 1 Emax)).filter
    (fun pe => Y < pe.1 ^ pe.2 * (pe.1 - 1))
  have hR_sub :
      R ⊆ Pset.biUnion (fun pe =>
        (Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))) := by
    intro p hp
    simp only [R, S, Finset.mem_filter, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨⟨hXp, hp2X⟩, _, _⟩, q, e, hq, he, hgt, hdvd⟩
    have hq2 : 2 ≤ q := hq.two_le
    have hmp_pos : 0 < m * (p - 1) := Nat.mul_pos hm (by omega)
    have hmp_le : m * (p - 1) ≤ 2 * m * X := by
      calc
        m * (p - 1) ≤ m * (2 * X) := Nat.mul_le_mul_left m (by omega)
        _ = 2 * m * X := by ring
    have hd_le : q ^ e * (q - 1) ≤ 2 * m * X := le_trans (Nat.le_of_dvd hmp_pos hdvd) hmp_le
    have hq_sq : q * q ≤ 4 * m * X := by
      have h1 : q * q ≤ 2 * (q * (q - 1)) := by
        zify [show 1 ≤ q by omega]
        nlinarith only [show (2 : ℤ) ≤ (q : ℤ) by omega]
      have h2 : q * (q - 1) ≤ q ^ e * (q - 1) :=
        Nat.mul_le_mul_right (q - 1) (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he))
      nlinarith only [h1, h2, hd_le]
    have hq_lt : q < Qmax := by
      have : q ≤ (4 * m * X).sqrt := Nat.le_sqrt.mpr hq_sq
      dsimp only [Qmax]; omega
    have he_lt : e < Emax := by
      have h2e : 2 ^ e ≤ 2 * m * X := by
        calc
          2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq2 e
          _ = q ^ e * 1 := (mul_one _).symm
          _ ≤ q ^ e * (q - 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 2 * m * X := hd_le
      have : e ≤ Nat.log 2 (2 * m * X) := Nat.le_log_of_pow_le (by decide) h2e
      dsimp only [Emax]; omega
    rw [Finset.mem_biUnion]
    refine ⟨(q, e), ?_, ?_⟩
    · simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨hq2, hq_lt⟩, ⟨he, he_lt⟩⟩, hgt⟩
    · simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hXp, hp2X⟩, hdvd⟩
  have hR_card :
      (R.card : ℝ) ≤
        (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) +
          (Pset.card : ℝ) := by
    have h1 :
        R.card ≤ ∑ pe ∈ Pset,
          ((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card :=
      le_trans (Finset.card_le_card hR_sub) Finset.card_biUnion_le
    have h2 :
        (R.card : ℝ) ≤ ∑ pe ∈ Pset,
          (((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card : ℝ) := by
      exact_mod_cast h1
    have h3 :
        ∑ pe ∈ Pset,
            (((Finset.Ioc X (2 * X)).filter (fun p => pe.1 ^ pe.2 * (pe.1 - 1) ∣ m * (p - 1))).card : ℝ) ≤
          ∑ pe ∈ Pset, ((m : ℝ) * (X : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) + 1) := by
      apply Finset.sum_le_sum
      intro pe hpe
      have hgt : Y < pe.1 ^ pe.2 * (pe.1 - 1) := (Finset.mem_filter.mp hpe).2
      exact OMA_A301587_R1_H3.card_dvd_mul_Ioc_real hX_pos hm (by omega)
    have h4 :
        ∑ pe ∈ Pset, ((m : ℝ) * (X : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ) + 1) =
          (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) +
            (Pset.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro pe _; ring
    linarith
  have hrecip := OMA_A301587_R1_H3.sum_recip_Pset_le (Qmax := Qmax) (Emax := Emax) hY16
  -- Bound Pset.card ≤ X / (B - 1)
  have hPset_card : (Pset.card : ℝ) ≤ (X : ℝ) / ((B : ℝ) - 1) := by
    have hcard_le : Pset.card ≤ Qmax * Emax := by
      have hsub : Pset ⊆ Finset.Ico 2 Qmax ×ˢ Finset.Ico 1 Emax := Finset.filter_subset _ _
      calc
        Pset.card ≤ (Finset.Ico 2 Qmax ×ˢ Finset.Ico 1 Emax).card := Finset.card_le_card hsub
        _ = (Qmax - 2) * (Emax - 1) := by simp [Nat.card_Ico]
        _ ≤ Qmax * Emax := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hQsq : Qmax * Qmax ≤ 8 * m * X := by
      let s := (4 * m * X).sqrt
      have hs3 : 3 ≤ s := by
        apply Nat.le_sqrt.mpr
        have hY4 : 16 ^ 4 ≤ X := le_trans (Nat.pow_le_pow_left hY16 4) hX_ge_Y4
        have : 1 ≤ m := hm
        nlinarith only [hY4, this]
      have hssq : s * s ≤ 4 * m * X := Nat.sqrt_le _
      have h2s : (s + 1) * (s + 1) ≤ 2 * (s * s) := by nlinarith only [hs3]
      dsimp only [Qmax]
      nlinarith only [h2s, hssq]
    have hk1_le_B : k + 1 ≤ B := by
      apply Nat.le_sqrt.mpr
      have hsq : (k + 1) * (k + 1) ≤ k ^ 3 := by nlinarith only [hk10]
      exact le_trans hsq (le_trans (OMA_A301587_R1_H3.cube_le_two_pow hk10) h2k_le)
    have hEmax_le : Emax ≤ (3 * m + 3) * B := by
      have hlt : 2 * m * X < 2 ^ (2 * m + (m + 3) * (k + 1)) := by
        have h1 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
        have h2 : X < 2 ^ ((m + 3) * (k + 1)) := by
          calc
            X = Y ^ (m + 3) := rfl
            _ < (2 ^ (k + 1)) ^ (m + 3) := Nat.pow_lt_pow_left hY_lt_2k (by omega)
            _ = 2 ^ ((m + 3) * (k + 1)) := by rw [← pow_mul, Nat.mul_comm]
        rw [pow_add]
        exact Nat.mul_lt_mul'' h1 h2
      have hlog : Nat.log 2 (2 * m * X) < 2 * m + (m + 3) * (k + 1) :=
        Nat.log_lt_of_lt_pow (by positivity) hlt
      have hE0 : Emax ≤ 2 * m + (m + 3) * (k + 1) := by dsimp only [Emax]; omega
      have hmul1 : (m + 3) * (k + 1) ≤ (m + 3) * B := Nat.mul_le_mul_left _ hk1_le_B
      have hmul2 : 2 * m ≤ 2 * m * B := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith only [hE0, hmul1, hmul2]
    have hEB : Emax * B ≤ (3 * m + 3) * Y := by
      calc
        Emax * B ≤ (3 * m + 3) * B * B := Nat.mul_le_mul_right B hEmax_le
        _ = (3 * m + 3) * (B * B) := by ring
        _ ≤ (3 * m + 3) * Y := Nat.mul_le_mul_left _ hBsq
    have hprod_sq : (Qmax * Emax * B) ^ 2 ≤ X ^ 2 := by
      have hcoef : 8 * m * (3 * m + 3) ^ 2 ≤ Y ^ 2 := by
        have hYsq : Y ≤ Y ^ 2 := by nlinarith only [hY16]
        omega
      calc
        (Qmax * Emax * B) ^ 2 = (Qmax * Qmax) * (Emax * B) ^ 2 := by ring
        _ ≤ (8 * m * X) * ((3 * m + 3) * Y) ^ 2 :=
            Nat.mul_le_mul hQsq (Nat.pow_le_pow_left hEB 2)
        _ = (8 * m * (3 * m + 3) ^ 2) * Y ^ 2 * X := by ring
        _ ≤ Y ^ 2 * Y ^ 2 * X := Nat.mul_le_mul_right X (Nat.mul_le_mul_right (Y ^ 2) hcoef)
        _ = Y ^ 4 * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right X hX_ge_Y4
        _ = X ^ 2 := by ring
    have hprod_le : Qmax * Emax * B ≤ X := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hprod_sq
    have hnat_B : Pset.card * B ≤ X := le_trans (Nat.mul_le_mul_right B hcard_le) hprod_le
    have hreal_B : (Pset.card : ℝ) * (B : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat_B
    have h1 : (Pset.card : ℝ) ≤ (X : ℝ) / (B : ℝ) := (le_div_iff₀ hB_pos).mpr hreal_B
    have h2 : (X : ℝ) / (B : ℝ) ≤ (X : ℝ) / ((B : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hB1_pos (by linarith)
    linarith
  have hR_le : (R.card : ℝ) ≤ ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) := by
    have h1 :
        (m : ℝ) * (X : ℝ) * (∑ pe ∈ Pset, (1 : ℝ) / ((pe.1 ^ pe.2 * (pe.1 - 1) : ℕ) : ℝ)) ≤
          (m : ℝ) * (X : ℝ) * (3 / ((B : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    have hsum_eq :
        (m : ℝ) * (X : ℝ) * (3 / ((B : ℝ) - 1)) + (X : ℝ) / ((B : ℝ) - 1) =
          ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) := by
      push_cast; ring
    linarith
  -- Finally show (3 * m + 1) * X / (B - 1) ≤ ε * X / Real.log X
  have hCk_le_B : C * (k + 1) + 1 ≤ B := by
    apply Nat.le_sqrt.mpr
    have hC_pos : 1 ≤ C := by dsimp only [C]; omega
    have hC1_le_k : C + 1 ≤ k := by
      have : C + 1 ≤ (C + 2) ^ 2 := by nlinarith only [hC_pos]
      omega
    have hlin : C * (k + 1) + 1 ≤ (C + 2) * k := by nlinarith only [hC1_le_k, hC_pos, hk10]
    calc
      (C * (k + 1) + 1) * (C * (k + 1) + 1)
        ≤ ((C + 2) * k) * ((C + 2) * k) := Nat.mul_le_mul hlin hlin
      _ = (C + 2) ^ 2 * k ^ 2 := by ring
      _ ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hkC
      _ = k ^ 3 := by ring
      _ ≤ 2 ^ k := OMA_A301587_R1_H3.cube_le_two_pow hk10
      _ ≤ Y := h2k_le
  have hC_ge : (((3 * m + 1) * (m + 3) : ℕ) : ℝ) / ε ≤ (C : ℝ) := by
    have h1 := Nat.le_ceil (((3 * m + 1) * (m + 3) : ℝ) / ε)
    have h2 : ((Nat.ceil (((3 * m + 1) * (m + 3) : ℝ) / ε) : ℕ) : ℝ) ≤ (C : ℝ) := by
      dsimp only [C]; push_cast; linarith
    push_cast at h1 ⊢
    linarith
  have hmul_C : (((3 * m + 1) * (m + 3) : ℕ) : ℝ) ≤ ε * (C : ℝ) := by
    have := (div_le_iff₀ hε).mp hC_ge
    linarith
  have hlog_final : ((3 * m + 1 : ℕ) : ℝ) * Real.log (X : ℝ) ≤ ε * ((B : ℝ) - 1) := by
    have hB_cast : (C : ℝ) * ((k : ℝ) + 1) ≤ (B : ℝ) - 1 := by
      have : ((C * (k + 1) + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hCk_le_B
      push_cast at this
      linarith
    calc
      ((3 * m + 1 : ℕ) : ℝ) * Real.log (X : ℝ)
        ≤ ((3 * m + 1 : ℕ) : ℝ) * (((m + 3 : ℕ) : ℝ) * ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlogX_le (by positivity)
      _ = (((3 * m + 1) * (m + 3) : ℕ) : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
      _ ≤ (ε * (C : ℝ)) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hmul_C (by positivity)
      _ = ε * ((C : ℝ) * ((k : ℝ) + 1)) := by ring
      _ ≤ ε * ((B : ℝ) - 1) := mul_le_mul_of_nonneg_left hB_cast hε.le
  have hfinal : ((3 * m + 1 : ℕ) : ℝ) * (X : ℝ) / ((B : ℝ) - 1) ≤ ε * (X : ℝ) / Real.log (X : ℝ) := by
    rw [div_le_div_iff₀ hB1_pos hlogX_pos]
    have hX_r : (0 : ℝ) ≤ (X : ℝ) := by positivity
    nlinarith only [hlog_final, hX_r]
  exact le_trans hR_le hfinal


theorem OMA.solution : type_of% @OMA.S_oeis_a301587.main :=
  OMA.R_oeis_a301587_R1.main oeis_a301587_case1Proof oeis_a301587_case2Proof oeis_a301587_case3Proof
