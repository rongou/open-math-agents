import OMAReductions.R_oeis_a329478_R1_H3_R1

-- Reduction oeis-a329478.R1.H3.R1.H2.R1 of step oeis-a329478.R1.H3.R1.H2
-- Credit: @MK-Henry

/-!
# The value `e F_p(x) F_p(y) = (12x0² - 2p) σ(e)` for `p = 3x0² + 5y0²`: Witt vectors, two CM curves, Satz E3

Notation: `F(z) = Σ_{n<p} beta(n) zⁿ`, `P₈ = k⁸ + k⁷ + 7k⁶ - 7k⁵ + 7k³ + 7k² - k + 1`, `z = ξ(k)` and `y` the CM
points of the parent reduction, `t10 = 1/10`. For `p ≡ 2, 8 (mod 15)` the Frobenius moves the root `k` to
`τ₂(k)` resp. `τ₈(k)` (explicit polynomials), so two Legendre curves `E_t`, `E_t′` (`t = -ξ(k)`, `t′ = -ξ(k′)`) occur.

* `H1` (proved by the author, from the development of the sibling step `oeis-a329478.R1.H2.R1.H1` and the T2
  package): the second solution `Θ` of the Apéry recurrence modulo `p` with the fixpoint equation
  `F(x) (xᵖ - σ x) + p xᵖ Θ(x) = 0` in every ring with a Frobenius lift modulo `p²`, and: the single value
  `F(x)² = Z c_a(k)` (`a = 2, 8`) already gives `e F(x) F(y) = Z σ(e)`.
* `H2`, `H3` (Satz G3, Satz G3e, the global part): over a local domain `O` of characteristic `0` with maximal ideal
  `(p)` and `⋂ pⁿO = 0`, at a root `k` of `P₈`, for `p = 2m0² + m0 n0 + 2n0² = la lb` with `la = m0 l1 + n0 l2`
  (explicit `l1`, `l2`), `lb` a unit, there are polynomials `A`, `B` of the formal-group shape (`A ≡ a_p Xᵖ`,
  `B ≡ B(0)` modulo `p`) solving the differential equation of an isogeny `E_t → E_t′` of degree `p` with multiplier
  `la` (Tate forms `y² = 4X³ + b2 X² + 2b4 X + b6`), with the stated behaviour at the 5-torsion points.
* `H4`: the Apéry recurrence `(n+2)² β(n+2) = (11n² + 33n + 25) β(n+1) + (n+1)² β(n)`.

Proof of `main`: Satz E3 (two-curve version of Satz E, proved here: Lemma 1 and Lemma 2 of the local analysis for a
source and a target curve, the bridges `b12e_bridges` and the elimination `b12e_finK … finF`) turns the conclusion of
`H2`/`H3` together with `Θ` and the fixpoint congruence into `(F(z) m_a)² ≡ ν̄²` modulo `p²`, `ν̄` the unit among
`ν± = 2(x0 ± y0) + (y0 ∓ x0) γ`; the unit-root algebra (`ν₊ν₋ = -pγ`, `ν₊² + ν₋² = -γZ`) gives
`F(z)² ≡ (12x0² - 2p) c_a(k)`. Then, as in the sibling step: `O = W(GaloisField p 4)` (15 divides `p⁴ - 1`), the
Teichmüller lift of an element of order 15 gives the eight roots of `P₈` with exact Frobenius `k ↦ τ_a(k)`;
interpolation modulo `Φ₁₅` and descent `ζ_A = z(k)` make `F(x)² = Z c_a(k)` hold in every ring `A`; `H1` finishes.
-/

namespace OMA.R_oeis_a329478_R1_H3_R1_H2_R1

open OMA.S_oeis_a329478 Polynomial

/-- Paket A and T2I: the fixpoint equation with an explicit `Θ`, and the product identity from the square. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 → (p % 15 = 2 ∨ p % 15 = 8) →
    ∃ th : ℕ → ℤ, th 0 = 0 ∧ th 1 = 5 ∧ (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) ∧
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * (∑ n ∈ Finset.range p, ((th n : ℤ) : A) * x ^ n) = 0 ∧
      ∀ Z : ℤ, (p % 15 = 2 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) →
        (p % 15 = 8 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))) →
        (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x)

/-- The Apéry recurrence of `beta`. -/
def H4 : Prop := ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * beta (n + 2) = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * beta (n + 1) + ((n : ℤ) + 1) ^ 2 * beta n

section
namespace OMA.B12e
theorem b12e_q {O : Type*} [CommRing O] (c x y : O) (h : c ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {c}) x = Ideal.Quotient.mk (Ideal.span {c}) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact h
theorem b12e_dq {O : Type*} [CommRing O] (c x y : O)
    (h : Ideal.Quotient.mk (Ideal.span {c}) x = Ideal.Quotient.mk (Ideal.span {c}) y) :
    c ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h
theorem b12e_dvd_cancel {O : Type*} [CommRing O] (c v x : O) (hv : IsUnit v) (h : c ∣ v * x) :
    c ∣ x := by
  obtain ⟨w, hw⟩ := hv.exists_left_inv
  obtain ⟨d, hd⟩ := h
  exact ⟨w * d, by linear_combination w * hd - x * hw⟩
theorem b12e_unit_nat {O : Type*} [CommRing O] (p : ℕ)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : ℕ) (hq : Nat.Coprime p q) : IsUnit (q : O) := by
  rcases hloc (q : O) with h | ⟨c, hc⟩
  · exact h
  · exfalso
    apply hnu
    have h1 := Nat.gcd_eq_gcd_ab p q
    rw [Nat.Coprime.gcd_eq_one hq] at h1
    have h2 := congrArg (Int.cast : ℤ → O) h1
    push_cast at h2
    refine isUnit_of_dvd_one ⟨(Nat.gcdA p q : O) + c * (Nat.gcdB p q : O), ?_⟩
    linear_combination h2 + (Nat.gcdB p q : O) * hc
theorem b12e_evalA {O : Type*} [CommRing O] (c : O) (n : ℕ) (A : Polynomial O)
    (hdeg : A.natDegree ≤ n + 1) (hA : ∀ i, 0 < i → i < n + 1 → c ∣ A.coeff i) (x : O) :
    c ∣ A.eval x - (A.coeff 0 + A.coeff (n + 1) * x ^ (n + 1)) := by
  rw [Polynomial.eval_eq_sum_range' (n := n + 1 + 1) (by omega), Finset.sum_range_succ,
    Finset.sum_range_succ']
  obtain ⟨d, hd⟩ : c ∣ ∑ i ∈ Finset.range n, A.coeff (i + 1) * x ^ (i + 1) :=
    Finset.dvd_sum fun i hi => Dvd.dvd.mul_right
      (hA (i + 1) (by omega) (by rw [Finset.mem_range] at hi; omega)) _
  exact ⟨d, by linear_combination hd⟩
theorem b12e_evalB {O : Type*} [CommRing O] (c : O) (B : Polynomial O)
    (hB : ∀ i, 0 < i → c ∣ B.coeff i) (x : O) : c ∣ B.eval x - B.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  obtain ⟨d, hd⟩ : c ∣ ∑ i ∈ Finset.range B.natDegree, B.coeff (i + 1) * x ^ (i + 1) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (hB (i + 1) (by omega)) _
  exact ⟨d, by linear_combination hd⟩
theorem b12e_rescale_C {R : Type*} [CommRing R] (a r : R) :
    PowerSeries.rescale a (PowerSeries.C r) = PowerSeries.C r := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]
theorem b12e_zunit {O : Type*} [CommRing O] (k t10 z : O)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (ht10 : 10 * t10 = 1)
    (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4
      + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)) :
    IsUnit z := by
  have h8 : z * (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 31)
      = 8 := by
    linear_combination
      (-k ^ 7 + 4 * k ^ 6 + k ^ 5 + 46 * k ^ 4 - 14 * k ^ 3 - 25 * k ^ 2 + 6 * k + 31) * hz
      + t10 ^ 3 * (-625 * k ^ 6 + 2875 * k ^ 5 - 1000 * k ^ 4 + 28750 * k ^ 3 - 25000 * k ^ 2
        - 6625 * k + 19125) * hk
      + 8 * (100 * t10 ^ 2 + 10 * t10 + 1) * ht10
  have h2 : IsUnit (2 : O) := IsUnit.of_mul_eq_one (5 * t10) (by linear_combination ht10)
  have h8u : IsUnit (8 : O) := by
    have h := h2.pow 3
    norm_num at h
    exact h
  rw [← h8] at h8u
  exact isUnit_of_mul_isUnit_left h8u
theorem b12e_algK {B : Type*} [CommRing B] (P g H a b lb F Th zp1 T : B) (hP : P ^ 2 = 0)
    (hab : IsUnit (a ^ 2 * b ^ 2)) (h5 : IsUnit (5 : B))
    (hL1 : g ^ 2 * a = b * lb ^ 2) (hL2 : H ^ 2 * b ^ 2 * T = a ^ 2 * lb ^ 2)
    (hB1 : 5 * g = 5 * F - 2 * P * Th) (hB2 : 5 * (zp1 * H) = 5 * F - P * Th) :
    (F ^ 6 - 2 * P * F ^ 5 * Th) * T = zp1 ^ 2 * lb ^ 6 := by
  have k1 : g ^ 4 * H ^ 2 * T = lb ^ 6 := by
    have e : (a ^ 2 * b ^ 2) * (g ^ 4 * H ^ 2 * T) = (a ^ 2 * b ^ 2) * lb ^ 6 := by
      linear_combination (g ^ 2 * a + b * lb ^ 2) * H ^ 2 * b ^ 2 * T * hL1 + b ^ 2 * lb ^ 4 * hL2
    exact hab.mul_right_inj.mp e
  have e3 : (5 * g) ^ 4 * (5 * (zp1 * H)) ^ 2 = (5 * F - 2 * P * Th) ^ 4 * (5 * F - P * Th) ^ 2 := by
    rw [hB1, hB2]
  have k2 : (5 : B) ^ 6 * ((F ^ 6 - 2 * P * F ^ 5 * Th) * T) = (5 : B) ^ 6 * (zp1 ^ 2 * lb ^ 6) := by
    linear_combination (-T) * e3 + 5 ^ 6 * zp1 ^ 2 * k1
      - T * (25625 * F ^ 4 * Th ^ 2 - 11000 * F ^ 3 * P * Th ^ 3 + 2600 * F ^ 2 * P ^ 2 * Th ^ 4
        - 320 * F * P ^ 3 * Th ^ 5 + 16 * P ^ 4 * Th ^ 6) * hP
  exact (h5.pow 6).mul_right_inj.mp k2
theorem b12e_algE {B : Type*} [CommRing B] (P F Th Z zp s e lb : B) (hP : P ^ 2 = 0)
    (hzp : IsUnit zp) (hK : (F ^ 6 - 2 * P * F ^ 5 * Th) * Z = zp ^ 2 * lb ^ 6)
    (hM : F * (zp - s) + P * zp * Th = 0) (hd : zp - s = P * e) :
    F ^ 6 * Z = lb ^ 6 * s ^ 2 := by
  have h : zp ^ 2 * (F ^ 6 * Z) = zp ^ 2 * (lb ^ 6 * s ^ 2) := by
    linear_combination zp * (zp - 2 * (zp - s)) * hK + 2 * F ^ 5 * Z * (zp - 2 * (zp - s)) * hM
      + (4 * F ^ 6 * Z - lb ^ 6 * zp ^ 2) * (zp - s + P * e) * hd
      + (4 * F ^ 6 * Z - lb ^ 6 * zp ^ 2) * e ^ 2 * hP
  exact (hzp.pow 2).mul_right_inj.mp h
theorem b12e_algP {B : Type*} [CommRing B] (F a b lb z zp s c : B) (ha : IsUnit a)
    (hL1 : F ^ 2 * a = b * lb ^ 2) (hev : a * zp = c * z * b) (hc : c ^ 2 = 1) (hs : s = zp) :
    F ^ 2 * z = c * lb ^ 2 * s := by
  have h : a * (F ^ 2 * z) = a * (c * lb ^ 2 * s) := by
    rw [hs]
    linear_combination z * hL1 - c * lb ^ 2 * hev - z * b * lb ^ 2 * hc
  exact ha.mul_right_inj.mp h
theorem b12e_algF {B : Type*} [CommRing B] (P x y w : B) (hP : P ^ 2 = 0)
    (hy : IsUnit (3 * y ^ 2)) (h6 : x ^ 3 = y ^ 3) (h1 : x - y = P * w) : x = y := by
  have hx : x = y + P * w := by linear_combination h1
  subst hx
  have h : (3 * y ^ 2) * (P * w) = 0 := by
    linear_combination h6 - (3 * y * w ^ 2 + P * w ^ 3) * hP
  have h' : P * w = 0 := hy.mul_right_eq_zero.mp h
  linear_combination h'
theorem b12e_finK {O : Type*} [CommRing O] (p : ℕ) (g H a b lb F Th zp1 T : O)
    (ha : IsUnit a) (hb : IsUnit b) (h5 : IsUnit (5 : O))
    (hL1 : (p : O) ^ 2 ∣ g ^ 2 * a - b * lb ^ 2)
    (hL2 : (p : O) ^ 2 ∣ H ^ 2 * b ^ 2 * T - a ^ 2 * lb ^ 2)
    (hB1 : (p : O) ^ 2 ∣ 5 * g - (5 * F - 2 * p * Th))
    (hB2 : (p : O) ^ 2 ∣ 5 * (zp1 * H) - (5 * F - p * Th)) :
    (p : O) ^ 2 ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * T - zp1 ^ 2 * lb ^ 6 := by
  apply b12e_dq
  have e1 := b12e_q _ _ _ hL1
  have e2 := b12e_q _ _ _ hL2
  have e3 := b12e_q _ _ _ hB1
  have e4 := b12e_q _ _ _ hB2
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hab : IsUnit ((Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) a) ^ 2 *
      (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) b) ^ 2) := by
    have h := ((ha.pow 2).mul (hb.pow 2)).map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    simpa only [map_mul, map_pow] using h
  have h5' : IsUnit (5 : O ⧸ Ideal.span {(p : O) ^ 2}) := by
    have h := h5.map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    rwa [map_ofNat] at h
  simp only [map_mul, map_pow, map_sub, map_ofNat] at e1 e2 e3 e4 ⊢
  exact b12e_algK _ _ _ _ _ _ _ _ _ _ hP hab h5' e1 e2 e3 e4
theorem b12e_finE {O : Type*} [CommRing O] (p : ℕ)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F Th Z zp s lb : O) (hzp : IsUnit zp) (hlb : IsUnit lb)
    (hK : (p : O) ^ 2 ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * Z - zp ^ 2 * lb ^ 6)
    (hM : (p : O) ^ 2 ∣ F * (zp - s) + p * zp * Th) :
    (p : O) ∣ zp - s ∧ (p : O) ^ 2 ∣ F ^ 6 * Z - lb ^ 6 * s ^ 2 := by
  have hpp : (p : O) ∣ (p : O) ^ 2 := dvd_pow_self _ two_ne_zero
  have hFu : IsUnit F := by
    rcases hloc F with h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hnu
      have h1 : (p : O) ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * Z :=
        ⟨((p : O) ^ 5 * c ^ 6 - 2 * (p : O) ^ 5 * c ^ 5 * Th) * Z, by rw [hc]; ring⟩
      have h2 : (p : O) ∣ zp ^ 2 * lb ^ 6 := by
        obtain ⟨d, hd⟩ := dvd_sub h1 (hpp.trans hK)
        exact ⟨d, by linear_combination hd⟩
      exact isUnit_of_dvd_unit h2 ((hzp.pow 2).mul (hlb.pow 6))
  obtain ⟨Fi, hFi⟩ := hFu.exists_left_inv
  have hd : (p : O) ∣ zp - s := by
    have h1 : (p : O) ∣ F * (zp - s) := by
      obtain ⟨d, hd⟩ := dvd_sub (hpp.trans hM)
        (dvd_mul_of_dvd_left (dvd_mul_right (p : O) zp) Th)
      exact ⟨d, by linear_combination hd⟩
    have e : zp - s = Fi * (F * (zp - s)) := by linear_combination -(zp - s) * hFi
    rw [e]
    exact Dvd.dvd.mul_left h1 Fi
  refine ⟨hd, ?_⟩
  obtain ⟨e, he⟩ := hd
  apply b12e_dq
  have hK' := b12e_q _ _ _ hK
  have hM' := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hM
  have he' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2})) he
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hzp' : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) zp) := hzp.map _
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat] at hK' hM' he' ⊢
  exact b12e_algE _ _ _ _ _ _ _ _ hP hzp' hK' hM' he'
theorem b12e_finP {O : Type*} [CommRing O] (p : ℕ) (g F a b lb z zp s c : O) (ha : IsUnit a)
    (hg : (p : O) ∣ g - F) (hL1 : (p : O) ^ 2 ∣ g ^ 2 * a - b * lb ^ 2)
    (hev : (p : O) ∣ a * zp - c * z * b) (hc : c ^ 2 = 1) (hs : (p : O) ∣ zp - s) :
    (p : O) ∣ F ^ 2 * z - c * lb ^ 2 * s := by
  apply b12e_dq
  have e0 := b12e_q _ _ _ hg
  have e1 := b12e_q _ _ _ ((dvd_pow_self (p : O) two_ne_zero).trans hL1)
  have e2 := b12e_q _ _ _ hev
  have e3 := b12e_q _ _ _ hs
  have e4 := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O)})) hc
  have hau : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : O)}) a) := ha.map _
  simp only [map_mul, map_pow, map_sub, map_one] at e0 e1 e2 e3 e4 ⊢
  rw [e0] at e1
  exact b12e_algP _ _ _ _ _ _ _ _ hau e1 e2 e4 e3.symm
theorem b12e_finF {O : Type*} [CommRing O] (p : ℕ) (x y : O) (h3 : IsUnit (3 : O))
    (hy : IsUnit y) (h6 : (p : O) ^ 2 ∣ x ^ 3 - y ^ 3) (h1 : (p : O) ∣ x - y) :
    (p : O) ^ 2 ∣ x - y := by
  obtain ⟨w, hw⟩ := h1
  apply b12e_dq
  have e6 := b12e_q _ _ _ h6
  have e1 := congrArg (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2})) hw
  have hP : (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) (p : O)) ^ 2 = 0 := by
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl
  have hu : IsUnit (3 * (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}) y) ^ 2) := by
    have h := (h3.mul (hy.pow 2)).map (Ideal.Quotient.mk (Ideal.span {(p : O) ^ 2}))
    simpa only [map_mul, map_pow, map_ofNat] using h
  simp only [map_mul, map_pow, map_sub] at e6 e1
  exact b12e_algF _ _ _ _ hP hu e6 e1
end OMA.B12e
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_sumX_coeff {R : Type*} [Semiring R] (d : ℕ → R) (n j : ℕ) :
    (∑ i ∈ range (n + 1), Polynomial.C (d i) * Polynomial.X ^ i).coeff j =
      if j < n + 1 then d j else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
lemma b12lok_comp_dvd {R : Type*} [CommRing R] {P Θ : Polynomial R} {n : ℕ}
    (hP : Polynomial.X ^ n ∣ P) (hΘ : Polynomial.X ∣ Θ) : Polynomial.X ^ n ∣ P.comp Θ := by
  obtain ⟨Q, rfl⟩ := hP
  rw [Polynomial.mul_comp, Polynomial.X_pow_comp]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hΘ n) _
theorem b12lok_compcoeff {R : Type*} [CommRing R] (P Θ : Polynomial R) (hΘ : Θ.coeff 0 = 0)
    (n : ℕ) : (P.comp Θ).coeff n = ∑ k ∈ range (n + 1), P.coeff k * (Θ ^ k).coeff n := by
  have hX : Polynomial.X ∣ Θ := Polynomial.X_dvd_iff.mpr hΘ
  have hvan : ∀ k, n < k → (Θ ^ k).coeff n = 0 := by
    intro k hk
    exact (Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX k)) n hk
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul]
  have hs : P.support ⊆ range (P.natDegree + n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
    omega
  rw [Finset.sum_subset hs (fun k _ hk => by
    rw [Polynomial.mem_support_iff, not_not] at hk; rw [hk, zero_mul])]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [hvan k (by omega), mul_zero]
lemma b12lok_natUnit {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  rcases hloc (n : O) with h | h
  · exact h
  · exfalso
    have hc : Nat.Coprime n p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hn)
    have hb := Nat.gcd_eq_gcd_ab n p
    rw [Nat.Coprime.gcd_eq_one hc] at hb
    have h1 : (1 : O) = (n : O) * ((Nat.gcdA n p : ℤ) : O) + (p : O) * ((Nat.gcdB n p : ℤ) : O) := by
      have := congrArg (Int.cast : ℤ → O) hb
      push_cast at this
      exact this
    apply hnu
    have h2 : (p : O) ∣ 1 := by
      rw [h1]; exact dvd_add (Dvd.dvd.mul_right h _) (dvd_mul_right _ _)
    exact isUnit_of_dvd_one h2
lemma b12lok_oddUnit {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (d : ℕ) (hd0 : 0 < d)
    (hd : d < 2 * p) (hne : d ≠ p) : IsUnit (d : O) := by
  refine b12lok_natUnit p hloc hnu d ?_
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c
  · simp at hd0
  · simp at hne
  · nlinarith
lemma b12lok_inv {O : Type*} [CommRing O] (U : Polynomial O) (u : O) (hu : u * U.coeff 0 = 1)
    (N : ℕ) : ∃ V : Polynomial O, Polynomial.X ^ (N + 1) ∣ U * V - 1 := by
  obtain ⟨d, hd⟩ : ∃ d : Polynomial O,
      d = -(Polynomial.C u * (U - Polynomial.C (U.coeff 0))) := ⟨_, rfl⟩
  have hd0 : d.coeff 0 = 0 := by
    rw [hd, Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_zero, sub_self, mul_zero, neg_zero]
  have hXd : Polynomial.X ∣ d := Polynomial.X_dvd_iff.mpr hd0
  have hU' : Polynomial.C u * Polynomial.C (U.coeff 0) = (1 : Polynomial O) := by
    rw [← Polynomial.C_mul, hu, Polynomial.C_1]
  have hUd : U * Polynomial.C u = 1 - d := by
    rw [hd]; linear_combination hU'
  refine ⟨Polynomial.C u * ∑ k ∈ range (N + 1), d ^ k, ?_⟩
  have hg := geom_sum_mul d (N + 1)
  have e : U * (Polynomial.C u * ∑ k ∈ range (N + 1), d ^ k) - 1 = -(d ^ (N + 1)) := by
    linear_combination (∑ k ∈ range (N + 1), d ^ k) * hUd + (-1 : Polynomial O) * hg
  rw [e]
  exact (dvd_neg).mpr (pow_dvd_pow_of_dvd hXd _)
lemma b12lok_pow0 {O : Type*} [CommRing O] (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0) (k : ℕ) :
    (Θ ^ (k + 1)).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero, hΘ0, zero_pow (Nat.succ_ne_zero k)]
lemma b12lok_powstep {O : Type*} [CommRing O] (p : ℕ) (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (n : ℕ) (P : O)
    (hk : ∀ i, i < p → P ∣ (Θ ^ (n + 1)).coeff i) (i : ℕ) (hi : i ≤ p) :
    P * (p : O) ∣ (Θ ^ (n + 1 + 1)).coeff i := by
  rw [pow_succ, Polynomial.coeff_mul]
  refine Finset.dvd_sum (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, hΘ0, mul_zero]; exact dvd_zero _
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, b12lok_pow0 Θ hΘ0 n, zero_mul]; exact dvd_zero _
  exact mul_dvd_mul (hk _ (by omega)) (hΘi _ h2 (by omega))
theorem b12lok_powcoeff {O : Type*} [CommRing O] (p : ℕ) (Θ : Polynomial O)
    (hΘ0 : Θ.coeff 0 = 0) (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (k : ℕ)
    (hk : 2 ≤ k) : (p : O) ^ k ∣ (Θ ^ k).coeff p := by
  have hall : ∀ n, ∀ i, i < p → (p : O) ^ (n + 1) ∣ (Θ ^ (n + 1)).coeff i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      rw [zero_add, pow_one, pow_one]
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, hΘ0]; exact dvd_zero _
      · exact hΘi i h hi
    | succ n ih =>
      intro i hi
      rw [pow_succ (p : O)]
      exact b12lok_powstep p Θ hΘ0 hΘi n _ ih i hi.le
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 + 1 := ⟨k - 2, by omega⟩
  rw [pow_succ (p : O)]
  exact b12lok_powstep p Θ hΘ0 hΘi n _ (hall n) p le_rfl
lemma b12lok_trunc {O : Type*} [CommRing O] (Φ : PowerSeries O) (F : Polynomial O) (c : O)
    (N : ℕ) (h : Φ ^ 2 * (F : PowerSeries O) = PowerSeries.C c) :
    Polynomial.X ^ (N + 1) ∣ (∑ j ∈ range (N + 1),
      Polynomial.C (PowerSeries.coeff j Φ) * Polynomial.X ^ j) ^ 2 * F - Polynomial.C c := by
  obtain ⟨T, hT⟩ : ∃ T : Polynomial O, T = ∑ j ∈ range (N + 1),
      Polynomial.C (PowerSeries.coeff j Φ) * Polynomial.X ^ j := ⟨_, rfl⟩
  rw [← hT]
  have hd : (PowerSeries.X : PowerSeries O) ^ (N + 1) ∣ (T : PowerSeries O) - Φ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, hT, b12lok_sumX_coeff, if_pos hm, sub_self]
  obtain ⟨E, hE⟩ := hd
  have hT' : (T : PowerSeries O) = Φ + PowerSeries.X ^ (N + 1) * E := by
    rw [← hE]; ring
  have key : ((T ^ 2 * F - Polynomial.C c : Polynomial O) : PowerSeries O) =
      PowerSeries.X ^ (N + 1) * (E * (2 * Φ + PowerSeries.X ^ (N + 1) * E) *
        (F : PowerSeries O)) := by
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, hT']
    linear_combination h
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [← Polynomial.coeff_coe, key]
  exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) m hm
lemma b12lok_dvd_deriv {R : Type*} [CommRing R] (n : ℕ) (E : Polynomial R)
    (hE : Polynomial.X ^ (n + 1) ∣ E) : Polynomial.X ^ n ∣ Polynomial.derivative E := by
  obtain ⟨G, rfl⟩ := hE
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
  exact ⟨Polynomial.C ((n + 1 : ℕ) : R) * G + Polynomial.X * Polynomial.derivative G, by ring⟩
lemma b12lok_quot_key {R : Type*} [CommRing R] (L P dP Q dQ Y dY E dE c f0 f1 f2 f3 f4 : R)
    (hP : P = Q * Y - E) (hdP : dP = dQ * Y + Q * dY - dE)
    (h : L * (dP * Q - P * dQ) ^ 2 =
      c * (f0 * Q ^ 4 + f1 * P * Q ^ 3 + f2 * P ^ 2 * Q ^ 2 + f3 * P ^ 3 * Q + f4 * P ^ 4)) :
    Q ^ 4 * (L * dY ^ 2 - c * (f0 + f1 * Y + f2 * Y ^ 2 + f3 * Y ^ 3 + f4 * Y ^ 4)) =
      L * (Q * dE - dQ * E) * (2 * Q ^ 2 * dY - (Q * dE - dQ * E)) -
        c * E * (f1 * Q ^ 3 + f2 * Q ^ 2 * (2 * P + E) +
          f3 * Q * (3 * P ^ 2 + 3 * P * E + E ^ 2) +
          f4 * (4 * P ^ 3 + 6 * P ^ 2 * E + 4 * P * E ^ 2 + E ^ 3)) := by
  subst hP hdP
  linear_combination h
theorem b12lok_quot {O : Type*} [CommRing O] [IsDomain O] (n k : ℕ) (hk : k ≤ 1)
    (c f0 f1 f2 f3 f4 : O) (L P Q Y : Polynomial O) (hQ0 : Q.coeff 0 ≠ 0)
    (hY : Polynomial.X ^ (n + 1) ∣ Q * Y - P) (hL : Polynomial.X ^ k ∣ L)
    (h : L * (Polynomial.derivative P * Q - P * Polynomial.derivative Q) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Q ^ 4 + Polynomial.C f1 * P * Q ^ 3 +
        Polynomial.C f2 * P ^ 2 * Q ^ 2 + Polynomial.C f3 * P ^ 3 * Q +
        Polynomial.C f4 * P ^ 4)) :
    Polynomial.X ^ (n + k) ∣ L * (Polynomial.derivative Y) ^ 2 -
      Polynomial.C c * (Polynomial.C f0 + Polynomial.C f1 * Y + Polynomial.C f2 * Y ^ 2 +
        Polynomial.C f3 * Y ^ 3 + Polynomial.C f4 * Y ^ 4) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = Q * Y - P := ⟨_, rfl⟩
  rw [← hEdef] at hY
  have hP : P = Q * Y - E := by rw [hEdef]; ring
  have hdP : Polynomial.derivative P = Polynomial.derivative Q * Y +
      Q * Polynomial.derivative Y - Polynomial.derivative E := by
    rw [hEdef, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  have key := b12lok_quot_key L P (Polynomial.derivative P) Q (Polynomial.derivative Q) Y
    (Polynomial.derivative Y) E (Polynomial.derivative E) (Polynomial.C c) (Polynomial.C f0)
    (Polynomial.C f1) (Polynomial.C f2) (Polynomial.C f3) (Polynomial.C f4) hP hdP h
  have hT : Polynomial.X ^ n ∣ Q * Polynomial.derivative E - Polynomial.derivative Q * E :=
    dvd_sub (Dvd.dvd.mul_left (b12lok_dvd_deriv n E hY) _)
      (Dvd.dvd.mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hY) _)
  have h1 : Polynomial.X ^ (n + k) ∣
      L * (Q * Polynomial.derivative E - Polynomial.derivative Q * E) := by
    rw [pow_add, mul_comm L]; exact mul_dvd_mul hT hL
  have h2 : Polynomial.X ^ (n + k) ∣ Polynomial.C c * E :=
    Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans hY) _
  have hall : Polynomial.X ^ (n + k) ∣ Q ^ 4 * (L * (Polynomial.derivative Y) ^ 2 -
      Polynomial.C c * (Polynomial.C f0 + Polynomial.C f1 * Y + Polynomial.C f2 * Y ^ 2 +
        Polynomial.C f3 * Y ^ 3 + Polynomial.C f4 * Y ^ 4)) := by
    rw [key]
    exact dvd_sub (Dvd.dvd.mul_right h1 _) (Dvd.dvd.mul_right h2 _)
  refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left (n + k) ?_ hall
  intro hX
  exact hQ0 (Polynomial.X_dvd_iff.mp (Polynomial.prime_X.dvd_of_dvd_pow hX))
lemma b12lok_integ {K : Type*} [Field K] [CharZero K] (n : ℕ) (D : Polynomial K)
    (h0 : D.coeff 0 = 0) (h : Polynomial.X ^ n ∣ Polynomial.derivative D) :
    Polynomial.X ^ (n + 1) ∣ D := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro d hd
  rcases d with _ | d
  · exact h0
  · have h1 := h d (by omega)
    rw [Polynomial.coeff_derivative] at h1
    have h2 : ((d : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    exact (mul_eq_zero.mp h1).resolve_right h2
lemma b12lok_term1 {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (x : O) (n : ℕ)
    (hn : IsUnit (n : O)) : ∃ y : O, ι x / (n : K) = ι y := by
  obtain ⟨u, hu⟩ := hn
  refine ⟨x * ↑u⁻¹, ?_⟩
  have h1 : (n : K) * ι (↑u⁻¹ : O) = 1 := by
    rw [← map_natCast ι, ← hu, ← map_mul, Units.mul_inv, map_one]
  have hn0 : (n : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [div_eq_iff hn0, map_mul]
  linear_combination (-(ι x)) * h1
lemma b12lok_sumint {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (s : Finset ℕ)
    (t : ℕ → K) (h : ∀ j ∈ s, ∃ y : O, t j = ι y) : ∃ y : O, ∑ j ∈ s, t j = ι y := by
  refine Finset.sum_induction t (fun x => ∃ y : O, x = ι y) ?_ ⟨0, (map_zero ι).symm⟩ h
  rintro a b ⟨y1, rfl⟩ ⟨y2, rfl⟩
  exact ⟨y1 + y2, (map_add ι y1 y2).symm⟩
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_refl_eval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j).eval x =
      x ^ p * Q.eval x⁻¹ := by
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (n := p + 1) (by omega),
    Finset.mul_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_range_reflect (fun j => Q.coeff (p - j) * x ^ j) (p + 1)]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [show p + 1 - 1 - j = p - j by omega, show p - (p - j) = j by omega,
    pow_sub₀ x hx (by omega : j ≤ p), inv_pow]
  ring
lemma b12lok_refl_XD_coeff {K : Type*} [Field K] (Q : Polynomial K) (m : ℕ) :
    (Polynomial.X * Polynomial.derivative Q).coeff m = Q.coeff m * m := by
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring
lemma b12lok_refl_deriv {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) :
    Polynomial.X * Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) =
      Polynomial.C (p : K) *
          (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j) -
        ∑ j ∈ range (p + 1), Polynomial.C ((Polynomial.X * Polynomial.derivative Q).coeff (p - j)) *
          Polynomial.X ^ j := by
  ext m
  simp only [b12lok_refl_XD_coeff, b12lok_sumX_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  split_ifs with hm
  · rw [Nat.cast_sub (by omega)]
    ring
  · simp
lemma b12lok_refl_deval {K : Type*} [Field K] (p : ℕ) (Q : Polynomial K) (hQ : Q.natDegree ≤ p)
    (x : K) (hx : x ≠ 0) :
    x * (Polynomial.derivative
        (∑ j ∈ range (p + 1), Polynomial.C (Q.coeff (p - j)) * Polynomial.X ^ j)).eval x =
      x ^ p * ((p : K) * Q.eval x⁻¹ - x⁻¹ * (Polynomial.derivative Q).eval x⁻¹) := by
  have hXD : (Polynomial.X * Polynomial.derivative Q).natDegree ≤ p := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [b12lok_refl_XD_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have e := congrArg (Polynomial.eval x) (b12lok_refl_deriv p Q)
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, b12lok_refl_eval p Q hQ x hx,
    b12lok_refl_eval p _ hXD x hx, Polynomial.eval_mul, Polynomial.eval_X] at e
  rw [e]
  ring
theorem b12lok_reflK {K : Type*} [Field K] [CharZero K] (p : ℕ)
    (c e0 e1 e2 e3 f0 f1 f2 f3 f4 : K) (A B : Polynomial K)
    (hA : A.natDegree ≤ p) (hB : B.natDegree ≤ p)
    (h : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
        (Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X ^ 2 +
          Polynomial.C e1 * Polynomial.X + Polynomial.C e0) =
      Polynomial.C c * (Polynomial.C f0 * B ^ 4 + Polynomial.C f1 * A * B ^ 3 +
        Polynomial.C f2 * A ^ 2 * B ^ 2 + Polynomial.C f3 * A ^ 3 * B + Polynomial.C f4 * A ^ 4))
    (At Bt : Polynomial K)
    (hAt : At = ∑ j ∈ range (p + 1), Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j)
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j) :
    Polynomial.X * (Polynomial.C e3 + Polynomial.C e2 * Polynomial.X +
        Polynomial.C e1 * Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X ^ 3) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Bt ^ 4 + Polynomial.C f1 * At * Bt ^ 3 +
        Polynomial.C f2 * At ^ 2 * Bt ^ 2 + Polynomial.C f3 * At ^ 3 * Bt +
        Polynomial.C f4 * At ^ 4) := by
  have : Infinite K := CharZero.infinite K
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite ({0}ᶜ : Set K) := (Set.finite_singleton (0 : K)).infinite_compl
  refine hinf.mono (fun x hx => ?_)
  have hx0 : x ≠ 0 := hx
  show _ = _
  have eA := b12lok_refl_eval p A hA x hx0
  have eB := b12lok_refl_eval p B hB x hx0
  have dA := b12lok_refl_deval p A hA x hx0
  have dB := b12lok_refl_deval p B hB x hx0
  rw [← hAt] at eA dA
  rw [← hBt] at eB dB
  have hh := congrArg (Polynomial.eval x⁻¹) h
  have hxy : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hh ⊢
  generalize x⁻¹ = y at eA eB dA dB hh hxy
  generalize x ^ p = P at eA eB dA dB
  generalize (Polynomial.derivative At).eval x = u at dA ⊢
  generalize (Polynomial.derivative Bt).eval x = v at dB ⊢
  generalize At.eval x = Ax at eA ⊢
  generalize Bt.eval x = Bx at eB ⊢
  generalize A.eval y = α at eA dA hh
  generalize B.eval y = β at eB dB hh
  generalize (Polynomial.derivative A).eval y = α' at dA hh
  generalize (Polynomial.derivative B).eval y = β' at dB hh
  subst eA eB
  have hD : u * (P * β) - P * α * v = -(P ^ 2 * y ^ 2 * (α' * β - α * β')) := by
    apply mul_left_cancel₀ hx0
    linear_combination (P * β) * dA - (P * α) * dB + P ^ 2 * y * (α' * β - α * β') * hxy
  rw [hD]
  linear_combination P ^ 4 * hh + P ^ 4 * (α' * β - α * β') ^ 2 *
    (e3 * y ^ 3 + e2 * y ^ 2 * (x * y + 1) + e1 * y * (x ^ 2 * y ^ 2 + x * y + 1) +
      e0 * (x ^ 3 * y ^ 3 + x ^ 2 * y ^ 2 + x * y + 1)) * hxy
theorem b12lok_refl {O : Type*} [CommRing O] [IsDomain O] [CharZero O] (p : ℕ)
    (c e0 e1 e2 e3 f0 f1 f2 f3 f4 : O) (A B : Polynomial O)
    (hA : A.natDegree ≤ p) (hB : B.natDegree ≤ p)
    (h : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
        (Polynomial.C e3 * Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X ^ 2 +
          Polynomial.C e1 * Polynomial.X + Polynomial.C e0) =
      Polynomial.C c * (Polynomial.C f0 * B ^ 4 + Polynomial.C f1 * A * B ^ 3 +
        Polynomial.C f2 * A ^ 2 * B ^ 2 + Polynomial.C f3 * A ^ 3 * B + Polynomial.C f4 * A ^ 4))
    (At Bt : Polynomial O)
    (hAt : At = ∑ j ∈ range (p + 1), Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j)
    (hBt : Bt = ∑ j ∈ range (p + 1), Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j) :
    Polynomial.X * (Polynomial.C e3 + Polynomial.C e2 * Polynomial.X +
        Polynomial.C e1 * Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X ^ 3) *
        (Polynomial.derivative At * Bt - At * Polynomial.derivative Bt) ^ 2 =
      Polynomial.C c * (Polynomial.C f0 * Bt ^ 4 + Polynomial.C f1 * At * Bt ^ 3 +
        Polynomial.C f2 * At ^ 2 * Bt ^ 2 + Polynomial.C f3 * At ^ 3 * Bt +
        Polynomial.C f4 * At ^ 4) := by
  obtain ⟨ι, hι⟩ : ∃ ι : O →+* FractionRing O, ι = algebraMap O (FractionRing O) := ⟨_, rfl⟩
  have hinj : Function.Injective ι := by rw [hι]; exact IsFractionRing.injective O _
  apply Polynomial.map_injective ι hinj
  have hm := congrArg (Polynomial.map ι) h
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map] at hm ⊢
  refine b12lok_reflK p (ι c) (ι e0) (ι e1) (ι e2) (ι e3) (ι f0) (ι f1) (ι f2) (ι f3) (ι f4)
    (A.map ι) (B.map ι) (Polynomial.natDegree_map_le.trans hA)
    (Polynomial.natDegree_map_le.trans hB) hm (At.map ι) (Bt.map ι) ?_ ?_
  · rw [hAt, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_map]
  · rw [hBt, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coeff_map]
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_Mcoeff {K : Type*} [Field K] (N : ℕ) (g : ℕ → K) (Λ : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (k : ℕ) (hk : k ≤ N + 1) :
    (Polynomial.X * Λ ^ 2).coeff k = ∑ j ∈ range k,
      g j * g (k - 1 - j) / ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, pow_two, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    dsimp only
    rw [hΛ, b12lok_sumX_coeff, b12lok_sumX_coeff, if_pos (by omega), if_pos (by omega),
      show k + 1 - 1 - j = k - j by omega, div_mul_div_comm]
theorem b12lok_lem1 {K : Type*} [Field K] [CharZero K] (N : ℕ) (g : ℕ → K) (F Λ G : Polynomial K)
    (hΛ : Λ = ∑ j ∈ range (N + 1), Polynomial.C (g j / (2 * (j : K) + 1)) * Polynomial.X ^ j)
    (hG : G = ∑ j ∈ range (N + 1), Polynomial.C (g j) * Polynomial.X ^ j)
    (hGF : Polynomial.X ^ (N + 1) ∣ G ^ 2 * F - 1) :
    Polynomial.X ^ (N + 2) ∣ Polynomial.X * F * (Polynomial.derivative (Polynomial.X * Λ ^ 2)) ^ 2 -
      Polynomial.X * Λ ^ 2 := by
  have key : Λ + Polynomial.C 2 * (Polynomial.X * Polynomial.derivative Λ) = G := by
    ext n
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hG, b12lok_sumX_coeff]
    rcases n with _ | k
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, add_zero, hΛ, b12lok_sumX_coeff]
      simp
    · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, hΛ]
      simp only [b12lok_sumX_coeff]
      split_ifs with h1
      · have hne : ((2 * (k + 1) + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at hne ⊢
        field_simp
        ring
      · simp
  have hM' : Polynomial.derivative (Polynomial.X * Λ ^ 2) = Λ * G := by
    rw [← key, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sq]
    ring
  rw [hM']
  have e : Polynomial.X * F * (Λ * G) ^ 2 - Polynomial.X * Λ ^ 2 =
      (Polynomial.X * Λ ^ 2) * (G ^ 2 * F - 1) := by ring
  rw [e, show N + 2 = 1 + (N + 1) by omega, pow_add, pow_one]
  exact mul_dvd_mul (dvd_mul_right Polynomial.X _) hGF
lemma b12lok_low_split {K : Type*} [Field K] (n : ℕ) (Θ : Polynomial K) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ) :
    ∃ s : ℕ, ∃ T : Polynomial K, s + 1 ≤ n ∧ Θ = Polynomial.X ^ (s + 1) * T ∧
      T.coeff 0 ≠ 0 ∧ T.coeff 0 = Θ.coeff (s + 1) := by
  rw [Polynomial.X_pow_dvd_iff] at hne
  push Not at hne
  obtain ⟨d, hd, hdne⟩ := hne
  have hex : ∃ r, Θ.coeff r ≠ 0 := ⟨d, hdne⟩
  classical
  set r := Nat.find hex with hr
  have hrne : Θ.coeff r ≠ 0 := Nat.find_spec hex
  have hrd : r ≤ d := Nat.find_min' hex hdne
  have hlt : ∀ i < r, Θ.coeff i = 0 := by
    intro i hi
    by_contra hc
    exact Nat.find_min hex hi hc
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0] at hrne
    exact hrne hΘ0
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hdvd : Polynomial.X ^ r ∣ Θ := (Polynomial.X_pow_dvd_iff).2 hlt
  obtain ⟨T, hT⟩ := hdvd
  have hT0 : T.coeff 0 = Θ.coeff r := by
    rw [hT, ← Polynomial.coeff_X_pow_mul T r 0, zero_add]
  refine ⟨s, T, by omega, ?_, ?_, ?_⟩
  · rw [hT, hs]
  · rw [hT0]; exact hrne
  · rw [hT0, hs]
lemma b12lok_low_deriv {K : Type*} [Field K] (s : ℕ) (T : Polynomial K) :
    Polynomial.derivative (Polynomial.X ^ (s + 1) * T) =
      Polynomial.X ^ s * (Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T) := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1]
  ring
lemma b12lok_low_coeff {K : Type*} [Field K] (k : ℕ) (A : Polynomial K) :
    (Polynomial.X ^ k * A).coeff k = A.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_X_pow_mul A k 0, zero_add]
theorem b12lok_low {K : Type*} [Field K] [CharZero K] (n : ℕ) (c : K) (hc : c ≠ 0)
    (F H Θ : Polynomial K) (hF : F.coeff 0 = 1) (hH : H.coeff 0 = 1) (hΘ0 : Θ.coeff 0 = 0)
    (hne : ¬ Polynomial.X ^ (n + 1) ∣ Θ)
    (h : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C c * Θ * H) :
    Θ.coeff 1 = c := by
  obtain ⟨s, T, hsn, hT, hT0, hT0'⟩ := b12lok_low_split n Θ hΘ0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hH' : H.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hH]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative Θ = Polynomial.X ^ s * U := by
    rw [hT, b12lok_low_deriv]
  have hc0 := (Polynomial.X_pow_dvd_iff.1 h) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 - Polynomial.C c * Θ * H =
      Polynomial.X ^ (s + 1) * (Polynomial.X ^ s * (F * U ^ 2) - Polynomial.C c * T * H) := by
    rw [hd, hT]; ring
  rw [hsplit, b12lok_low_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hF', hH', hU, Polynomial.eval_add] at hc0
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_mul, add_zero, mul_one] at hc0
    have : T.eval 0 * (T.eval 0 - c) = 0 := by linear_combination hc0
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hT'
    · rw [← hT0', Polynomial.coeff_zero_eq_eval_zero]; linear_combination h1
  · have : (0 : K) ^ s = 0 := zero_pow (by omega)
    rw [this] at hc0
    simp only [zero_mul, zero_sub, mul_one, neg_eq_zero, mul_eq_zero] at hc0
    rcases hc0 with h1 | h1
    · exact absurd h1 hc
    · exact absurd h1 hT'
theorem b12lok_uniq {K : Type*} [Field K] [CharZero K] (n : ℕ) (F P Q : Polynomial K)
    (hF : F.coeff 0 = 1) (hP0 : P.coeff 0 = 0) (hP1 : P.coeff 1 = 1) (hQ0 : Q.coeff 0 = 0)
    (hQ1 : Q.coeff 1 = 1)
    (hP : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P)
    (hQ : Polynomial.X ^ (n + 1) ∣ Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) :
    Polynomial.X ^ (n + 1) ∣ P - Q := by
  by_contra hne
  have hD0 : (P - Q).coeff 0 = 0 := by rw [Polynomial.coeff_sub, hP0, hQ0, sub_self]
  obtain ⟨s, T, hsn, hT, hT0, -⟩ := b12lok_low_split n (P - Q) hD0 hne
  have hF' : F.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hF]
  have hT' : T.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hT0
  have hP' : (Polynomial.derivative P).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hP1]; simp
  have hQ' : (Polynomial.derivative Q).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hQ1]; simp
  set U := Polynomial.C ((s : K) + 1) * T + Polynomial.X * Polynomial.derivative T with hU
  have hd : Polynomial.derivative P - Polynomial.derivative Q = Polynomial.X ^ s * U := by
    rw [← Polynomial.derivative_sub, hT, b12lok_low_deriv]
  have hsub := dvd_sub hP hQ
  have hc0 := (Polynomial.X_pow_dvd_iff.1 hsub) (s + 1) (by omega)
  have hsplit : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
      (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
      Polynomial.X ^ (s + 1) *
        (F * U * (Polynomial.derivative P + Polynomial.derivative Q) - T) := by
    have e1 : Polynomial.X * F * (Polynomial.derivative P) ^ 2 - P -
        (Polynomial.X * F * (Polynomial.derivative Q) ^ 2 - Q) =
        Polynomial.X * F * (Polynomial.derivative P - Polynomial.derivative Q) *
          (Polynomial.derivative P + Polynomial.derivative Q) - (P - Q) := by ring
    rw [e1, hd, hT]; ring
  rw [hsplit, b12lok_low_coeff] at hc0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, hF', hU, hP', hQ', zero_mul, add_zero, one_mul] at hc0
  have h2 : ((2 * s + 1 : ℕ) : K) * T.eval 0 = 0 := by
    push_cast; linear_combination hc0
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (2 * s)))
  · exact hT' h3
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_cast (K : Type*) [Field K] (j : ℕ) : (2 * (j : K) + 1) = ((2 * j + 1 : ℕ) : K) := by
  push_cast; ring
lemma b12lok_sumint2 {O K : Type*} [CommRing O] [Field K] (ι : O →+* K) (c : O) (s : Finset ℕ)
    (t : ℕ → K) (h : ∀ j ∈ s, ∃ y : O, t j = ι (c * y)) : ∃ y : O, ∑ j ∈ s, t j = ι (c * y) := by
  refine Finset.sum_induction t (fun x => ∃ y : O, x = ι (c * y)) ?_
    ⟨0, by rw [mul_zero, map_zero]⟩ h
  rintro a b ⟨y1, rfl⟩ ⟨y2, rfl⟩
  exact ⟨y1 + y2, by rw [mul_add, map_add]⟩
theorem b12lok_mu {O K : Type*} [CommRing O] [Field K] [CharZero K] (ι : O →+* K)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) (g : ℕ → O) :
    (∀ k, k ≤ m → ∃ y : O, ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) = ι y) ∧
    (∀ k, k < p → ∃ y : O, (p : K) * ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) = ι y) ∧
    (∃ y : O, (p : K) ^ 2 * ∑ j ∈ range p, ι (g j) * ι (g (p - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((p - 1 - j : ℕ) : K) + 1)) = ι (g m ^ 2 + (p : O) ^ 2 * y)) := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hU : ∀ j, 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p → IsUnit ((2 * j + 1 : ℕ) : O) :=
    fun j h1 h2 => b12lok_oddUnit p hloc hnu _ (by omega) h1 h2
  have hT1 : ∀ (x : O) (j : ℕ), 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p →
      ∃ y : O, ι x / (2 * (j : K) + 1) = ι y := by
    intro x j h1 h2
    rw [b12lok_cast K j]; exact b12lok_term1 ι x _ (hU j h1 h2)
  have hT2 : ∀ (x : O) (j j' : ℕ), 2 * j + 1 < 2 * p → 2 * j + 1 ≠ p → 2 * j' + 1 < 2 * p →
      2 * j' + 1 ≠ p → ∃ y : O, ι x / ((2 * (j : K) + 1) * (2 * (j' : K) + 1)) = ι y := by
    intro x j j' h1 h2 h3 h4
    obtain ⟨y1, hy1⟩ := hT1 x j h1 h2
    obtain ⟨y2, hy2⟩ := hT1 y1 j' h3 h4
    exact ⟨y2, by rw [← div_div, hy1, hy2]⟩
  have hpm : 2 * (m : K) + 1 = (p : K) := by rw [b12lok_cast K m, ← hm]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    refine b12lok_sumint ι _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    beta_reduce
    rw [← map_mul]
    exact hT2 _ j (k - 1 - j) (by omega) (by omega) (by omega) (by omega)
  · intro k hk
    rw [Finset.mul_sum]
    refine b12lok_sumint ι _ _ (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    beta_reduce
    rw [← map_mul]
    by_cases h1 : 2 * j + 1 = p
    · have e1 : 2 * (j : K) + 1 = (p : K) := by rw [b12lok_cast K j, h1]
      rw [e1, ← mul_div_assoc, mul_div_mul_left _ _ hpK]
      exact hT1 _ (k - 1 - j) (by omega) (by omega)
    · by_cases h2 : 2 * (k - 1 - j) + 1 = p
      · have e2 : 2 * ((k - 1 - j : ℕ) : K) + 1 = (p : K) := by
          rw [b12lok_cast K (k - 1 - j), h2]
        rw [e2, mul_comm (2 * (j : K) + 1), ← mul_div_assoc, mul_div_mul_left _ _ hpK]
        exact hT1 _ j (by omega) h1
      · rw [← mul_div_assoc, ← map_natCast ι p, ← map_mul]
        exact hT2 _ j (k - 1 - j) (by omega) h1 (by omega) h2
  · have hmem : m ∈ range p := by rw [Finset.mem_range]; omega
    obtain ⟨y, hy⟩ := b12lok_sumint ι ((range p).erase m) (fun j => ι (g j) * ι (g (p - 1 - j)) /
        ((2 * (j : K) + 1) * (2 * ((p - 1 - j : ℕ) : K) + 1))) (fun j hj => by
      rw [Finset.mem_erase, Finset.mem_range] at hj
      beta_reduce
      rw [← map_mul]
      exact hT2 _ j (p - 1 - j) (by omega) (by omega) (by omega) (by omega))
    beta_reduce at hy
    refine ⟨y, ?_⟩
    rw [← Finset.add_sum_erase _ _ hmem, hy, show p - 1 - m = m by omega, hpm]
    rw [map_add, map_mul, map_pow, map_pow, map_natCast]
    field_simp
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_mulcoeff {R : Type*} [CommRing R] (P Q : Polynomial R) (i : ℕ) :
    (P * Q).coeff i = P.coeff 0 * Q.coeff i +
      ∑ a ∈ range i, P.coeff (a + 1) * Q.coeff (i - (a + 1)) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b),
    Finset.sum_range_succ', Nat.sub_zero, add_comm]
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
lemma b12lok_sqrtinv {O : Type*} [CommRing O] (Q : Polynomial O) (hQ0 : Q.coeff 0 = 1)
    (v : O) (hv : 2 * v = 1) (N : ℕ) :
    ∃ Φ : Polynomial O, Φ.coeff 0 = 1 ∧ Polynomial.X ^ (N + 1) ∣ Φ ^ 2 * Q - 1 := by
  induction N with
  | zero =>
    refine ⟨1, Polynomial.coeff_one_zero, ?_⟩
    rw [zero_add, pow_one, one_pow, one_mul, Polynomial.X_dvd_iff, Polynomial.coeff_sub, hQ0,
      Polynomial.coeff_one_zero, sub_self]
  | succ N ih =>
    obtain ⟨Φ, h0, T, hT⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c : O, c = v * T.coeff 0 := ⟨_, rfl⟩
    refine ⟨Φ - Polynomial.C c * Polynomial.X ^ (N + 1), ?_, ?_⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega),
        mul_zero, sub_zero, h0]
    · have hc2 : Polynomial.C (2 * c) = 2 * Polynomial.C c := by
        rw [Polynomial.C_mul, map_ofNat Polynomial.C 2]
      have e : (Φ - Polynomial.C c * Polynomial.X ^ (N + 1)) ^ 2 * Q - 1 =
          Polynomial.X ^ (N + 1) * (T - Polynomial.C (2 * c) * (Φ * Q) +
            Polynomial.C c ^ 2 * Polynomial.X ^ (N + 1) * Q) := by
        linear_combination hT + Polynomial.X ^ (N + 1) * Φ * Q * hc2
      have hW : Polynomial.X ∣ T - Polynomial.C (2 * c) * (Φ * Q) +
          Polynomial.C c ^ 2 * Polynomial.X ^ (N + 1) * Q := by
        rw [Polynomial.X_dvd_iff]
        subst hc
        simp [Polynomial.mul_coeff_zero, h0, hQ0]
        linear_combination (-(T.coeff 0)) * hv
      rw [e, pow_succ]
      exact mul_dvd_mul_left _ hW
lemma b12lok_antider {K : Type*} [Field K] [CharZero K] (N : ℕ) (d : ℕ → K) (P : Polynomial K)
    (hP : ∀ j, j < N + 1 → P.coeff j = d j) :
    Polynomial.X ^ (N + 1) ∣ Polynomial.derivative (Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (d j / ((j : K) + 1)) * Polynomial.X ^ j) - P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_X_mul,
    b12lok_sumX_coeff, if_pos hk, hP k hk]
  have h1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [div_mul_cancel₀ _ h1, sub_self]
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
end OMA.B12lok
end
section
open Polynomial
theorem b12br_unit {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (k : ℕ) (hk : ¬ p ∣ k) : ∃ w : B, (k : B) * w = 1 := by
  have hc : Nat.Coprime k (p ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hk))
  have h := Nat.gcd_eq_gcd_ab k (p ^ 2)
  rw [hc.gcd_eq_one] at h
  refine ⟨(Nat.gcdA k (p ^ 2) : B), ?_⟩
  have h' := congrArg (Int.cast : ℤ → B) h
  push_cast at h'
  linear_combination -h' - (Nat.gcdB k (p ^ 2) : B) * hpp
theorem b12br_unit_lt {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (k : ℕ) (hk0 : 0 < k) (hkp : k < p) :
    ∃ w : B, (k : B) * w = 1 :=
  b12br_unit p hp hpp k (fun h => absurd (Nat.le_of_dvd hk0 h) (by omega))
theorem b12br_cancel_sq {B : Type*} [CommRing B] (k w x y : B) (hw : k * w = 1)
    (h : k ^ 2 * x = k ^ 2 * y) : x = y := by
  linear_combination w ^ 2 * h - (1 + k * w) * (x - y) * hw
theorem b12br_perturb {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (u th a : ℕ → B) (κ : B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (ha1 : a 1 - 3 * a 0 = (p : B) * κ * (2 * a 1 - 11 * a 0))
    (ha : ∀ n : ℕ, n + 2 < p → ((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n
      = (p : B) * κ * (2 * ((n : B) + 2) * a (n + 2) - (22 * (n : B) + 33) * a (n + 1)
        - 2 * ((n : B) + 1) * a n)) :
    ∀ i : ℕ, i < p → a i = a 0 * (u i - (p : B) * κ * th i) := by
  have hp2 := hp.two_le
  have key : ∀ n : ℕ, n + 1 < p → a n = a 0 * (u n - (p : B) * κ * th n) ∧
      a (n + 1) = a 0 * (u (n + 1) - (p : B) * κ * th (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by rw [hu0, hth0]; ring, ?_⟩
      rw [hu1, hth1]
      linear_combination (1 + 2 * (p : B) * κ) * ha1 + (2 * κ ^ 2 * (2 * a 1 - 11 * a 0)) * hpp
    | succ n ih =>
      intro hn
      obtain ⟨h0, h1⟩ := ih (by omega)
      refine ⟨h1, ?_⟩
      show a (n + 2) = a 0 * (u (n + 2) - (p : B) * κ * th (n + 2))
      have hA := ha n (by omega)
      have hR := hrel n (by omega)
      have hU := hur n
      obtain ⟨w, hw⟩ := b12br_unit_lt p hp hpp (n + 2) (by omega) (by omega)
      push_cast at hw
      have t1 : ((n : B) + 2) ^ 2 * ((p : B) * a (n + 2))
          = ((n : B) + 2) ^ 2 * ((p : B) * a 0 * u (n + 2)) := by
        linear_combination (p : B) * hA + (p : B) * (11 * (n : B) ^ 2 + 33 * n + 25) * h1
          + (p : B) * ((n : B) + 1) ^ 2 * h0 - (p : B) * a 0 * hU
          - κ * (a 0 * ((n : B) + 1) ^ 2 * th n
            + a 0 * (11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1)
            + 2 * ((n : B) + 1) * a n + (22 * (n : B) + 33) * a (n + 1)
            - 2 * ((n : B) + 2) * a (n + 2)) * hpp
      have s1 := b12br_cancel_sq _ w _ _ hw t1
      have t2 : ((n : B) + 2) ^ 2 * a (n + 2)
          = ((n : B) + 2) ^ 2 * (a 0 * (u (n + 2) - (p : B) * κ * th (n + 2))) := by
        linear_combination hA + (11 * (n : B) ^ 2 + 33 * n + 25) * h1 + ((n : B) + 1) ^ 2 * h0
          - a 0 * hU + κ * a 0 * hR + 2 * ((n : B) + 2) * κ * s1
          - (p : B) * κ * (22 * (n : B) + 33) * h1 - (p : B) * κ * 2 * ((n : B) + 1) * h0
          + a 0 * κ ^ 2 * (2 * ((n : B) + 1) * th n + (22 * (n : B) + 33) * th (n + 1)) * hpp
      exact b12br_cancel_sq _ w _ _ hw t2
  intro i hi
  rcases i with _ | i
  · exact (key 0 (by omega)).1
  · exact (key i (by omega)).2
theorem b12br_coeff_theta {B : Type*} [CommRing B] (f : B[X]) (k : ℕ) :
    coeff (X * derivative f) k = (k : B) * coeff f k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring
theorem b12br_coeffL_add_two {B : Type*} [CommRing B] (f : B[X]) (i : ℕ) :
    coeff ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
      - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f) (i + 2)
      = ((i : B) + 2) ^ 2 * coeff f (i + 2) - (11 * (i : B) ^ 2 + 33 * i + 25) * coeff f (i + 1)
        - ((i : B) + 1) ^ 2 * coeff f i := by
  have h2 : ∀ j : ℕ, coeff (X * derivative (X * derivative f)) j = (j : B) * ((j : B) * coeff f j) := by
    intro j; rw [b12br_coeff_theta, b12br_coeff_theta]
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative (X * derivative f) = T2 at h2 ⊢
  generalize X * derivative f = T1 at h1 ⊢
  have e : (1 - 11 * X - X ^ 2) * T2 - (11 * X + 2 * X ^ 2) * T1
      - (3 * X + X ^ 2) * f = T2 - 11 * (X * T2) - X * (X * T2) - 11 * (X * T1)
        - 2 * (X * (X * T1)) - 3 * (X * f) - X * (X * f) := by ring
  have hX2 : ∀ q : B[X], coeff (X * q) (i + 2) = coeff q (i + 1) := fun q => coeff_X_mul q (i + 1)
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX2, coeff_X_mul, h1, h2]
  push_cast
  ring
theorem b12br_coeffL_one {B : Type*} [CommRing B] (f : B[X]) :
    coeff ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
      - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f) 1
      = coeff f 1 - 3 * coeff f 0 := by
  have h2 : ∀ j : ℕ, coeff (X * derivative (X * derivative f)) j = (j : B) * ((j : B) * coeff f j) := by
    intro j; rw [b12br_coeff_theta, b12br_coeff_theta]
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative (X * derivative f) = T2 at h2 ⊢
  generalize X * derivative f = T1 at h1 ⊢
  have e : (1 - 11 * X - X ^ 2) * T2 - (11 * X + 2 * X ^ 2) * T1
      - (3 * X + X ^ 2) * f = T2 - 11 * (X * T2) - X * (X * T2) - 11 * (X * T1)
        - 2 * (X * (X * T1)) - 3 * (X * f) - X * (X * f) := by ring
  have hX1 : ∀ q : B[X], coeff (X * q) 1 = coeff q 0 := fun q => coeff_X_mul q 0
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX1, coeff_X_mul_zero, h1, h2]
  push_cast
  ring
theorem b12br_coeffL'_add_two {B : Type*} [CommRing B] (f : B[X]) (i : ℕ) :
    coeff (2 * (1 - 11 * X - X ^ 2) * (X * derivative f) - (11 * X + 2 * X ^ 2) * f) (i + 2)
      = 2 * ((i : B) + 2) * coeff f (i + 2) - (22 * (i : B) + 33) * coeff f (i + 1)
        - 2 * ((i : B) + 1) * coeff f i := by
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative f = T1 at h1 ⊢
  have e : 2 * (1 - 11 * X - X ^ 2) * T1 - (11 * X + 2 * X ^ 2) * f
      = 2 * T1 - 22 * (X * T1) - 2 * (X * (X * T1)) - 11 * (X * f) - 2 * (X * (X * f)) := by ring
  have hX2 : ∀ q : B[X], coeff (X * q) (i + 2) = coeff q (i + 1) := fun q => coeff_X_mul q (i + 1)
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX2, coeff_X_mul, h1]
  push_cast
  ring
theorem b12br_coeffL'_one {B : Type*} [CommRing B] (f : B[X]) :
    coeff (2 * (1 - 11 * X - X ^ 2) * (X * derivative f) - (11 * X + 2 * X ^ 2) * f) 1
      = 2 * coeff f 1 - 11 * coeff f 0 := by
  have h1 : ∀ j : ℕ, coeff (X * derivative f) j = (j : B) * coeff f j := b12br_coeff_theta f
  generalize X * derivative f = T1 at h1 ⊢
  have e : 2 * (1 - 11 * X - X ^ 2) * T1 - (11 * X + 2 * X ^ 2) * f
      = 2 * T1 - 22 * (X * T1) - 2 * (X * (X * T1)) - 11 * (X * f) - 2 * (X * (X * f)) := by ring
  have hX1 : ∀ q : B[X], coeff (X * q) 1 = coeff q 0 := fun q => coeff_X_mul q 0
  rw [e]
  simp only [coeff_sub, coeff_ofNat_mul, hX1, coeff_X_mul_zero, h1]
  push_cast
  ring
end
section
theorem b12br_cert1 {S : Type*} [CommRing S] (s x g gx gxx gs gss gsx : S)
    (cxx cx c0 csx cs css kss ks k0 : S)
    (h_cxx : cxx = -20*x^2 - 220*x + 20)
    (h_cx : cx = -24*x^2 - 44*x - 16)
    (h_c0 : c0 = 0)
    (h_csx : csx = 32*x^2 + 352*x - 32)
    (h_cs : cs = 48*x^2 + 64*x)
    (h_css : css = 16*x^2 - 112*x)
    (h_kss : kss = 16*x^2 - 12*x)
    (h_ks : ks = 48*x^2 - 36*x)
    (h_k0 : k0 = 36*x^2 - 27*x)
    (hQ : g ^ 2 * (s^3*x^2 + 2*s^2*x^2 + 2*s^2*x + s*x^2 + 6*s*x + s + 4) = 4)
    (r1 : 8 * gx = -(2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * g ^ 3)
    (r2 : 8 * gs = -(3*s^3*x^2 + 4*s^2*x^2 + 4*s^2*x + s*x^2 + 6*s*x + s) * g ^ 3)
    (r3 : 8 * gxx = -((4*s^3*x^2 + 8*s^2*x^2 + 2*s^2*x + 4*s*x^2 + 6*s*x) * g ^ 3 + (2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * (3 * g ^ 2 * gx)))
    (r4 : 8 * gss = -((9*s^3*x^2 + 8*s^2*x^2 + 8*s^2*x + s*x^2 + 6*s*x + s) * g ^ 3 + (3*s^3*x^2 + 4*s^2*x^2 + 4*s^2*x + s*x^2 + 6*s*x + s) * (3 * g ^ 2 * gs)))
    (r5 : 8 * gsx = -((6*s^3*x^2 + 8*s^2*x^2 + 4*s^2*x + 2*s*x^2 + 6*s*x) * g ^ 3 + (2*s^3*x^2 + 4*s^2*x^2 + 2*s^2*x + 2*s*x^2 + 6*s*x) * (3 * g ^ 2 * gs))) :
    16 * (cxx * gxx + cx * gx + c0 * g + csx * gsx + cs * gs + css * gss + s * (kss * gss + ks * gs + k0 * g)) = 0 := by
  subst h_cxx h_cx h_c0 h_csx h_cs h_css h_kss h_ks h_k0
  linear_combination (30*g^2*s^3*x^4 + 330*g^2*s^3*x^3 - 30*g^2*s^3*x^2 + 60*g^2*s^2*x^4 + 690*g^2*s^2*x^3 + 270*g^2*s^2*x^2 - 30*g^2*s^2*x + 30*g^2*s*x^4 + 420*g^2*s*x^3 + 960*g^2*s*x^2 - 90*g^2*s*x - 48*x^2 - 88*x - 32) * r1
    + (-36*g^2*s^4*x^4 + 27*g^2*s^4*x^3 - 132*g^2*s^3*x^4 - 288*g^2*s^3*x^3 + 84*g^2*s^3*x^2 - 156*g^2*s^2*x^4 - 879*g^2*s^2*x^3 - 54*g^2*s^2*x^2 + 57*g^2*s^2*x - 60*g^2*s*x^4 - 660*g^2*s*x^3 - 1044*g^2*s*x^2 + 228*g^2*s*x + 96*s*x^2 - 72*s*x + 96*x^2 + 128*x) * r2
    + (-40*x^2 - 440*x + 40) * r3
    + (32*s*x^2 - 24*s*x + 32*x^2 - 224*x) * r4
    + (64*x^2 + 704*x - 64) * r5
    + (108*g^3*s^4*x^4 - 81*g^3*s^4*x^3 + 264*g^3*s^3*x^4 + 186*g^3*s^3*x^3 - 138*g^3*s^3*x^2 + 156*g^3*s^2*x^4 + 279*g^3*s^2*x^3 + 54*g^3*s^2*x^2 - 57*g^3*s^2*x - 144*g*s*x^2 + 108*g*s*x) * hQ
theorem b12br_cert2 {S : Type*} [CommRing S] (s x g gx gxx gs gss gsx : S)
    (css kxx kx k0 ksx ks kss : S)
    (h_css : css = 4*x - 3)
    (h_kxx : kxx = -5*x^2 - 55*x + 5)
    (h_kx : kx = -8*x^2 - 33*x - 2)
    (h_k0 : k0 = 4*x^2 + x - 3)
    (h_ksx : ksx = 2*x^2 + 22*x - 2)
    (h_ks : ks = 16*x^2 + 21*x - 6)
    (h_kss : kss = 7*x^2 + 5*x - 3)
    (hQ : g ^ 2 * (4*s^3*x + s^2*x^2 + 6*s^2*x + s^2 + 2*s*x + 2*s + 1) = 1)
    (r1 : 2 * gx = -(4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * g ^ 3)
    (r2 : 2 * gs = -(12*s^3*x + 2*s^2*x^2 + 12*s^2*x + 2*s^2 + 2*s*x + 2*s) * g ^ 3)
    (r3 : 2 * gxx = -((4*s^3*x + 4*s^2*x^2 + 6*s^2*x + 2*s*x) * g ^ 3 + (4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * (3 * g ^ 2 * gx)))
    (r4 : 2 * gss = -((36*s^3*x + 4*s^2*x^2 + 24*s^2*x + 4*s^2 + 2*s*x + 2*s) * g ^ 3 + (12*s^3*x + 2*s^2*x^2 + 12*s^2*x + 2*s^2 + 2*s*x + 2*s) * (3 * g ^ 2 * gs)))
    (r5 : 2 * gsx = -((12*s^3*x + 4*s^2*x^2 + 12*s^2*x + 2*s*x) * g ^ 3 + (4*s^3*x + 2*s^2*x^2 + 6*s^2*x + 2*s*x) * (3 * g ^ 2 * gs))) :
    2 * (css * gss + s * (kxx * gxx + kx * gx + k0 * g + ksx * gsx + ks * gs + kss * gss)) = 0 := by
  subst h_css h_kxx h_kx h_k0 h_ksx h_ks h_kss
  linear_combination (30*g^2*s^4*x^3 + 330*g^2*s^4*x^2 - 30*g^2*s^4*x + 15*g^2*s^3*x^4 + 210*g^2*s^3*x^3 + 480*g^2*s^3*x^2 - 45*g^2*s^3*x + 15*g^2*s^2*x^3 + 165*g^2*s^2*x^2 - 15*g^2*s^2*x - 8*s*x^2 - 33*s*x - 2*s) * r1
    + (-138*g^2*s^4*x^3 - 222*g^2*s^4*x^2 + 66*g^2*s^4*x - 27*g^2*s^3*x^4 - 225*g^2*s^3*x^3 - 366*g^2*s^3*x^2 + 111*g^2*s^3*x + 9*g^2*s^3 - 39*g^2*s^2*x^3 - 165*g^2*s^2*x^2 + 42*g^2*s^2*x + 18*g^2*s^2 - 12*g^2*s*x^2 - 3*g^2*s*x + 9*g^2*s + 16*s*x^2 + 21*s*x - 6*s) * r2
    + (-5*s*x^2 - 55*s*x + 5*s) * r3
    + (7*s*x^2 + 5*s*x - 3*s + 4*x - 3) * r4
    + (2*s*x^2 + 22*s*x - 2*s) * r5
    + (384*g^3*s^4*x^3 + 336*g^3*s^4*x^2 - 168*g^3*s^4*x + 24*g^3*s^3*x^4 + 120*g^3*s^3*x^3 + 282*g^3*s^3*x^2 - 162*g^3*s^3*x - 18*g^3*s^3 + 24*g^3*s^2*x^3 + 30*g^3*s^2*x^2 - 12*g^3*s^2*x - 18*g^3*s^2 - 8*g*s*x^2 - 2*g*s*x + 6*g*s) * hQ
end
section
theorem b12br_choose_pred_mod (p : ℕ) (hp : p.Prime) :
    ∀ k, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  have h2le := hp.two_le
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [show p - 1 + 1 = p by omega] at h
    have hd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
    have h' := congrArg (Nat.cast : ℕ → ZMod p) h
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, Nat.cast_add, ih (by omega)] at h'
    rw [pow_succ]
    linear_combination -h'
theorem b12br_sum_inv_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
  haveI := Fact.mk hp
  have h2le := hp.two_le
  have hrefl : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ :=
    Finset.sum_range_reflect (fun i => (((i + 1 : ℕ) : ZMod p))⁻¹) (p - 1)
  have hneg : ∑ j ∈ Finset.range (p - 1), (((p - 1 - 1 - j + 1 : ℕ) : ZMod p))⁻¹
      = -∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hc : ((p - 1 - 1 - j + 1 : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hs : (p - 1 - 1 - j + 1) + (j + 1) = p := by omega
      have h0 := congrArg (Nat.cast : ℕ → ZMod p) hs
      rw [Nat.cast_add (p - 1 - 1 - j + 1) (j + 1), ZMod.natCast_self] at h0
      linear_combination h0
    rw [hc, inv_neg]
  rw [hneg] at hrefl
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h3 : (2 : ZMod p) * ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p))⁻¹ = 0 := by
    linear_combination -hrefl
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h h2
  · exact h
theorem b12br_fact_double (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * ∏ j ∈ Finset.range m, (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, ih,
      Nat.factorial_succ, Finset.prod_range_succ]
    ring
theorem b12br_transfer (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2))
    (hx : ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  have h0 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
  rw [hc]
  push_cast at h0 ⊢
  linear_combination (c : ZMod (p ^ 2)) * h0
theorem b12br_central (p m : ℕ) (hp : p.Prime) (hpm : p = 2 * m + 1) :
    ((p : ℤ) ^ 2 ∣ (-1) ^ m * ((2 * m).factorial : ℤ) - 16 ^ m * ((m.factorial : ℤ)) ^ 2) := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2le := hp.two_le
  have hp2 : p ≠ 2 := by omega
  obtain ⟨e, he⟩ : ∃ e : ZMod (p ^ 2), e = (p : ZMod (p ^ 2)) := ⟨_, rfl⟩
  have hee : e ^ 2 = 0 := by
    rw [he, ← Nat.cast_pow, ZMod.natCast_self]
  have hinv : ∀ k : ℕ, ∃ w : ZMod (p ^ 2), 0 < k → k < p → (k : ZMod (p ^ 2)) * w = 1 := by
    intro k
    by_cases hk : 0 < k ∧ k < p
    · have hnd : ¬ p ∣ k := fun h => absurd (Nat.le_of_dvd hk.1 h) (by omega)
      have hc : Nat.Coprime k (p ^ 2) :=
        Nat.Coprime.pow_right 2 (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hnd))
      exact ⟨(k : ZMod (p ^ 2))⁻¹, fun _ _ => ZMod.coe_mul_inv_eq_one k hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose w hw using hinv
  have hφw : ∀ k : ℕ, 0 < k → k < p →
      ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (w k) = ((k : ℕ) : ZMod p)⁻¹ := by
    intro k hk0 hkp
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) (hw k hk0 hkp)
    rw [map_mul, map_natCast, map_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have huniq : ∀ k : ℕ, 0 < k → k < p → ∀ y : ZMod (p ^ 2), (k : ZMod (p ^ 2)) * y = 1 →
      y = w k := by
    intro k hk0 hkp y hy
    linear_combination w k * hy - y * hw k hk0 hkp
  have i2 := hw 2 (by norm_num) (by omega)
  push_cast at i2
  have hprod : ∀ j : ℕ, j ≤ m → ∏ i ∈ Finset.range j, (e - 2 * ((i : ZMod (p ^ 2)) + 1))
      = (-2) ^ j * (j.factorial : ZMod (p ^ 2))
        * (1 - e * w 2 * ∑ i ∈ Finset.range j, w (i + 1)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.prod_range_succ, ih (by omega), Finset.sum_range_succ, Nat.factorial_succ]
      have hj1 := hw (j + 1) (by omega) (by omega)
      push_cast at hj1 ⊢
      linear_combination (-2) ^ j * (j.factorial : ZMod (p ^ 2))
          * (-(w 2 * ∑ i ∈ Finset.range j, w (i + 1))) * hee
        - (-2) ^ j * (j.factorial : ZMod (p ^ 2)) * e * i2
        - 2 * (-2) ^ j * (j.factorial : ZMod (p ^ 2)) * e * w 2 * hj1
  have hrefl : ∏ j ∈ Finset.range m, (2 * (((m - 1 - j : ℕ)) : ZMod (p ^ 2)) + 1)
      = ∏ j ∈ Finset.range m, (2 * ((j : ℕ) : ZMod (p ^ 2)) + 1) :=
    Finset.prod_range_reflect (fun j => (2 * ((j : ℕ) : ZMod (p ^ 2)) + 1)) m
  have hfact : ((2 * m).factorial : ZMod (p ^ 2)) = 2 ^ m * (m.factorial : ZMod (p ^ 2))
      * ((-2) ^ m * (m.factorial : ZMod (p ^ 2))
        * (1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1))) := by
    rw [b12br_fact_double]
    push_cast
    rw [← hrefl, ← hprod m le_rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : (2 * (m - 1 - i) + 1) + 2 * (i + 1) = p := by omega
    have h0 := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hs
    push_cast at h0
    linear_combination h0 - he
  have hbin : (2 : ZMod (p ^ 2)) ^ (2 * m + 1)
      = 2 + e * ∑ i ∈ Finset.range (2 * m), (-1) ^ i * w (i + 1) := by
    have h := Nat.sum_range_choose (2 * m + 1)
    have h' := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h
    push_cast at h'
    rw [← h', Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self,
      Nat.choose_zero_right, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (2 * m), (((2 * m + 1).choose (i + 1) : ℕ) : ZMod (p ^ 2))
        = e * ((-1) ^ i * w (i + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hc := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (Nat.add_one_mul_choose_eq (2 * m) i)
      push_cast at hc
      have hW := hw (i + 1) (by omega) (by omega)
      push_cast at hW
      have ht : e * ((((2 * m).choose i : ℕ) : ZMod (p ^ 2)) - (-1) ^ i) = 0 := by
        rw [he]
        apply b12br_transfer p hp
        rw [map_sub, map_natCast, map_pow, map_neg, map_one]
        have := b12br_choose_pred_mod p hp i (by omega)
        rw [show p - 1 = 2 * m by omega] at this
        rw [this, sub_self]
      have hpe : ((2 : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) + 1) = e := by
        rw [he, hpm]; push_cast; ring
      rw [hpe] at hc
      linear_combination -(((2 * m + 1).choose (i + 1) : ℕ) : ZMod (p ^ 2)) * hW
        - w (i + 1) * hc + w (i + 1) * ht
    rw [Finset.sum_congr rfl hterm]
    push_cast
    ring
  have hpair : ∀ j : ℕ, j ≤ m → ∑ i ∈ Finset.range (2 * j), (-1) ^ i * w (i + 1)
      = ∑ i ∈ Finset.range (2 * j), w (i + 1) - ∑ i ∈ Finset.range j, w (i + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have h2w : 2 * w (2 * j + 1 + 1) = w (j + 1) := by
        apply huniq (j + 1) (by omega) (by omega)
        have := hw (2 * j + 1 + 1) (by omega) (by omega)
        push_cast at this ⊢
        linear_combination this
      have e1 : ((-1 : ZMod (p ^ 2))) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      have e2 : ((-1 : ZMod (p ^ 2))) ^ (2 * j + 1) = -1 := by rw [pow_add, e1]; ring
      rw [e1, e2]
      linear_combination -h2w
  have hH2 : e * ∑ i ∈ Finset.range (2 * m), w (i + 1) = 0 := by
    rw [he]
    apply b12br_transfer p hp
    rw [map_sum]
    have hs := b12br_sum_inv_zero p hp hp2
    rw [show p - 1 = 2 * m by omega] at hs
    rw [← hs]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact hφw (i + 1) (by omega) (by omega)
  have hT : (4 : ZMod (p ^ 2)) ^ m = 1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1) := by
    have h4 : (4 : ZMod (p ^ 2)) ^ m = 2 ^ (2 * m) := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hb := hbin
    rw [hpair m le_rfl, pow_succ (2 : ZMod (p ^ 2)) (2 * m)] at hb
    linear_combination w 2 * hb + (1 - 2 ^ (2 * m)) * i2 + w 2 * hH2
  have hc : ((-1 : ZMod (p ^ 2))) ^ m * 2 ^ m * (-2) ^ m = 4 ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h16 : (16 : ZMod (p ^ 2)) ^ m = ((4 : ZMod (p ^ 2)) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmain : ((-1 : ZMod (p ^ 2))) ^ m * ((2 * m).factorial : ZMod (p ^ 2))
      = 16 ^ m * ((m.factorial : ZMod (p ^ 2))) ^ 2 := by
    rw [hfact]
    linear_combination ((m.factorial : ZMod (p ^ 2))) ^ 2
      * ((1 - e * w 2 * ∑ i ∈ Finset.range m, w (i + 1)) * hc - 4 ^ m * hT - h16)
  have hz : (((-1) ^ m * ((2 * m).factorial : ℤ) - 16 ^ m * ((m.factorial : ℤ)) ^ 2 : ℤ)
      : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hmain
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hz
  push_cast at this
  exact this
end
section
open Polynomial
theorem b12br_isUnit {S : Type*} [CommRing S] (a b : S) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, by rw [mul_comm]; exact h⟩, rfl⟩
theorem b12br_fd_zero {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) : D 0 = 0 := by
  have h := hA 0 0
  simp only [add_zero] at h
  linear_combination -h
theorem b12br_fd_one {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) : D 1 = 0 := by
  have h := hM 1 1
  simp only [mul_one, one_mul] at h
  linear_combination -h
theorem b12br_fd_nat {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (hM : ∀ a b, D (a * b) = a * D b + b * D a) :
    ∀ n : ℕ, D (n : S) = 0 := by
  intro n
  induction n with
  | zero => rw [Nat.cast_zero]; exact b12br_fd_zero D hA
  | succ n ih => rw [Nat.cast_succ, hA, ih, b12br_fd_one D hM, add_zero]
theorem b12br_fd_ofNat {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : S)) = 0 := by
  have h := b12br_fd_nat D hA hM (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at h
theorem b12br_fd_neg {S : Type*} [CommRing S] (D : S → S)
    (hA : ∀ a b, D (a + b) = D a + D b) (a : S) : D (-a) = -D a := by
  have h := hA a (-a)
  rw [add_neg_cancel, b12br_fd_zero D hA] at h
  linear_combination -h
theorem b12br_fd_sq {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) (a : S) : D (a ^ 2) = 2 * a * D a := by
  rw [sq, hM]; ring
theorem b12br_fd_cube {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a) (a : S) : D (a ^ 3) = 3 * a ^ 2 * D a := by
  rw [pow_succ, hM, b12br_fd_sq D hM]; ring
theorem b12br_Dx_exists (B : Type*) [CommRing B] :
    ∃ D : PowerSeries B[X] → PowerSeries B[X], (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ (f : PowerSeries B[X]) (n : ℕ),
        PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f) := by
  refine ⟨fun f => PowerSeries.mk fun n => X * derivative (PowerSeries.coeff n f), ?_, ?_, ?_⟩
  · intro a b
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, map_add, mul_add]
  · intro a b
    refine PowerSeries.ext fun n => ?_
    rw [map_add, mul_comm b, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mul, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [PowerSeries.coeff_mk, derivative_mul]
    ring
  · intro f n
    exact PowerSeries.coeff_mk _ _
theorem b12br_Ds_exists (R : Type*) [CommRing R] :
    ∃ D : PowerSeries R → PowerSeries R, (∀ a b, D (a + b) = D a + D b) ∧
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f := by
  refine ⟨fun f => PowerSeries.X * PowerSeries.derivative R f, ?_, ?_, ?_⟩
  · intro a b
    simp only [map_add, mul_add]
  · intro a b
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  · intro f n
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
theorem b12br_Dx_C {B : Type*} [CommRing B] (D : PowerSeries B[X] → PowerSeries B[X])
    (hD : ∀ (f : PowerSeries B[X]) (n : ℕ),
      PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f)) (r : B[X]) :
    D (PowerSeries.C r) = PowerSeries.C (X * derivative r) := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp
theorem b12br_Dx_X {B : Type*} [CommRing B] (D : PowerSeries B[X] → PowerSeries B[X])
    (hD : ∀ (f : PowerSeries B[X]) (n : ℕ),
      PowerSeries.coeff n (D f) = X * derivative (PowerSeries.coeff n f)) :
    D PowerSeries.X = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp
theorem b12br_Ds_C {R : Type*} [CommRing R] (D : PowerSeries R → PowerSeries R)
    (hD : ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f)
    (r : R) : D (PowerSeries.C r) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_C, map_zero]
  split_ifs with h <;> simp [h]
theorem b12br_Ds_X {R : Type*} [CommRing R] (D : PowerSeries R → PowerSeries R)
    (hD : ∀ (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (D f) = (n : R) * PowerSeries.coeff n f) :
    D PowerSeries.X = PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rw [hD, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]
theorem b12br_der_rule {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (g Q k : S) (hk : D k = 0) (hg : IsUnit g) (h : g ^ 2 * Q = k) :
    2 * Q * D g + D Q * g = 0 := by
  have h1 := congrArg D h
  rw [hM, b12br_fd_sq D hM, hk] at h1
  obtain ⟨v, hv⟩ := hg.exists_left_inv
  linear_combination v * h1 - (g * D Q + 2 * Q * D g) * hv
theorem b12br_der_rule3 {S : Type*} [CommRing S] (D : S → S)
    (hM : ∀ a b, D (a * b) = a * D b + b * D a)
    (g Q k : S) (hk : D k = 0) (hg : IsUnit g) (h : g ^ 2 * Q = k) :
    2 * k * D g = -(D Q) * g ^ 3 := by
  have r := b12br_der_rule D hM g Q k hk hg h
  linear_combination g ^ 2 * r - 2 * D g * h
theorem b12br_der_apply {S : Type*} [CommRing S] (E : S → S)
    (hA : ∀ a b, E (a + b) = E a + E b) (hM : ∀ a b, E (a * b) = a * E b + b * E a)
    (c A A' g Dg : S) (hc : E c = 0) (hAA : E A = A')
    (h : c * Dg = -A * g ^ 3) : c * E Dg = -(A' * g ^ 3 + A * (3 * g ^ 2 * E g)) := by
  have h1 := congrArg E h
  rw [hM, hc, hM, b12br_fd_neg E hA, hAA, b12br_fd_cube E hM] at h1
  linear_combination h1
theorem b12br_sqrt_unique {A : Type*} [CommRing A] (h2 : IsUnit (2 : A)) (Q G H : PowerSeries A)
    (hG0 : PowerSeries.constantCoeff G = 1) (hH0 : PowerSeries.constantCoeff H = 1)
    (hG : G ^ 2 * Q = 1) (hH : H ^ 2 * Q = 1) : G = H := by
  have hQ : IsUnit Q := b12br_isUnit Q (G ^ 2) (by rw [mul_comm]; exact hG)
  have hS : IsUnit (G + H) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, hG0, hH0]
    norm_num
    exact h2
  have h0 : (G - H) * ((G + H) * Q) = 0 := by linear_combination hG - hH
  have h1 := ((hS.mul hQ).mul_left_eq_zero).mp h0
  linear_combination h1
theorem b12br_sqrt_exists {A : Type*} [CommRing A] (i4 : A) (h4 : 4 * i4 = 1) (Q : PowerSeries A)
    (hQ0 : PowerSeries.constantCoeff Q = 1) :
    ∃ G : PowerSeries A, PowerSeries.constantCoeff G = 1 ∧ G ^ 2 * Q = 1 := by
  obtain ⟨Cat, hCat⟩ : ∃ Cat : PowerSeries A, Cat ^ 2 * PowerSeries.X + 1 = Cat := by
    refine ⟨PowerSeries.map (Nat.castRingHom A) PowerSeries.catalanSeries, ?_⟩
    have h := congrArg (PowerSeries.map (Nat.castRingHom A))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using h
  have hK0 : (1 - 2 * PowerSeries.X * Cat) ^ 2 = 1 - 4 * (PowerSeries.X : PowerSeries A) := by
    linear_combination (4 * PowerSeries.X) * hCat
  obtain ⟨a, ha⟩ : ∃ a : PowerSeries A, a = PowerSeries.C i4 * (1 - Q) := ⟨_, rfl⟩
  have ha0 : PowerSeries.constantCoeff a = 0 := by
    rw [ha, map_mul, map_sub, map_one, hQ0, PowerSeries.constantCoeff_C]
    ring
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  have h4' : 4 * PowerSeries.C i4 = (1 : PowerSeries A) := by
    have h := congrArg (PowerSeries.C (R := A)) h4
    rw [map_mul, map_one, map_ofNat] at h
    exact h
  obtain ⟨K, hK⟩ : ∃ K : PowerSeries A,
      K = PowerSeries.substAlgHom hs (1 - 2 * PowerSeries.X * Cat) := ⟨_, rfl⟩
  have hKsq : K ^ 2 = Q := by
    rw [hK, ← map_pow, hK0, map_sub, map_one, map_mul, map_ofNat, PowerSeries.substAlgHom_X, ha]
    linear_combination -(1 - Q) * h4'
  have hK0c : PowerSeries.constantCoeff K = 1 := by
    rw [hK, map_sub, map_one, map_mul, map_mul, map_ofNat, PowerSeries.substAlgHom_X]
    have h0 : PowerSeries.constantCoeff
        (2 * a * (PowerSeries.substAlgHom hs Cat : PowerSeries A)) = 0 := by
      rw [map_mul, map_mul, ha0]; ring
    rw [map_sub, map_one, h0, sub_zero]
  have hKu : IsUnit K := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hK0c]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hKu.exists_left_inv
  refine ⟨v, ?_, ?_⟩
  · have h := congrArg PowerSeries.constantCoeff hv
    rw [map_mul, hK0c, mul_one, map_one] at h
    exact h
  · rw [← hKsq]
    linear_combination (v * K + 1) * hv
theorem b12br_rec {B : Type*} [CommRing B] (k : B) (q1 q2 q3 : B[X]) (G : PowerSeries B[X])
    (hG : IsUnit G)
    (hQ : G ^ 2 * (PowerSeries.C (C k) + PowerSeries.C q1 * PowerSeries.X
      + PowerSeries.C q2 * PowerSeries.X ^ 2 + PowerSeries.C q3 * PowerSeries.X ^ 3)
      = PowerSeries.C (C k)) :
    C (2 * k) * PowerSeries.coeff 1 G + q1 * PowerSeries.coeff 0 G = 0 ∧
    C (4 * k) * PowerSeries.coeff 2 G + C 3 * (q1 * PowerSeries.coeff 1 G)
      + C 2 * (q2 * PowerSeries.coeff 0 G) = 0 ∧
    ∀ n : ℕ, C (2 * k * ((n : B) + 3)) * PowerSeries.coeff (n + 3) G
      + C (2 * (n : B) + 5) * (q1 * PowerSeries.coeff (n + 2) G)
      + C (2 * (n : B) + 4) * (q2 * PowerSeries.coeff (n + 1) G)
      + C (2 * (n : B) + 3) * (q3 * PowerSeries.coeff n G) = 0 := by
  obtain ⟨D, hDA, hDM, hD⟩ := b12br_Ds_exists B[X]
  have hDC := b12br_Ds_C D hD
  have hDX := b12br_Ds_X D hD
  have hr := b12br_der_rule D hDM G _ _ (hDC (C k)) hG hQ
  simp only [hDA, hDM, b12br_fd_sq D hDM, b12br_fd_cube D hDM, hDC, hDX] at hr
  have hH : PowerSeries.C (C (2 * k)) * D G + PowerSeries.X * (PowerSeries.C (2 * q1) * D G
      + PowerSeries.C q1 * G + PowerSeries.X * (PowerSeries.C (2 * q2) * D G
      + PowerSeries.C (2 * q2) * G + PowerSeries.X * (PowerSeries.C (2 * q3) * D G
      + PowerSeries.C (3 * q3) * G))) = 0 := by
    simp only [map_mul, map_ofNat]
    linear_combination hr
  have hX1 : ∀ φ : PowerSeries B[X], PowerSeries.coeff 1 (PowerSeries.X * φ)
      = PowerSeries.coeff 0 φ := fun φ => PowerSeries.coeff_succ_X_mul 0 φ
  have hX2 : ∀ φ : PowerSeries B[X], PowerSeries.coeff 2 (PowerSeries.X * φ)
      = PowerSeries.coeff 1 φ := fun φ => PowerSeries.coeff_succ_X_mul 1 φ
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff 1) hH
    simp only [map_add, PowerSeries.coeff_C_mul, hX1, PowerSeries.coeff_zero_X_mul, hD,
      map_zero] at h
    simp only [map_mul, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · have h := congrArg (PowerSeries.coeff 2) hH
    simp only [map_add, PowerSeries.coeff_C_mul, hX2, hX1, PowerSeries.coeff_zero_X_mul, hD,
      map_zero] at h
    simp only [map_mul, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
  · intro n
    have h := congrArg (PowerSeries.coeff (n + 1 + 1 + 1)) hH
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hD,
      map_zero] at h
    rw [show n + 3 = n + 1 + 1 + 1 from rfl, show n + 2 = n + 1 + 1 from rfl]
    simp only [map_mul, map_add, map_natCast, map_ofNat] at h ⊢
    push_cast at h ⊢
    linear_combination h
theorem b12br_degree {B : Type*} [CommRing B] (k : B) (g : ℕ → B[X]) (q1 q2 q3 : B[X]) (d N : ℕ)
    (hq1 : natDegree q1 ≤ d) (hq2 : natDegree q2 ≤ 2 * d) (hq3 : natDegree q3 ≤ 3 * d)
    (hg0 : natDegree (g 0) = 0)
    (hunit : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ w : B, 2 * k * (n : B) * w = 1)
    (h1 : C (2 * k) * g 1 + q1 * g 0 = 0)
    (h2 : C (4 * k) * g 2 + C 3 * (q1 * g 1) + C 2 * (q2 * g 0) = 0)
    (h3 : ∀ n : ℕ, C (2 * k * ((n : B) + 3)) * g (n + 3) + C (2 * (n : B) + 5) * (q1 * g (n + 2))
      + C (2 * (n : B) + 4) * (q2 * g (n + 1)) + C (2 * (n : B) + 3) * (q3 * g n) = 0) :
    ∀ n : ℕ, n ≤ N → natDegree (g n) ≤ d * n := by
  have hcan : ∀ (a w : B) (f h : B[X]), a * w = 1 → C a * f = h → natDegree f ≤ natDegree h := by
    intro a w f h haw hf
    have e : f = C w * h := by
      rw [← hf, ← mul_assoc, ← map_mul, mul_comm w a, haw, map_one, one_mul]
    rw [e]
    exact natDegree_C_mul_le w h
  have hCm : ∀ (a : B) (q f : B[X]) (D : ℕ), natDegree (q * f) ≤ D →
      natDegree (C a * (q * f)) ≤ D := fun a q f D h => (natDegree_C_mul_le a _).trans h
  have hmul : ∀ (q f : B[X]) (D1 D2 D : ℕ), natDegree q ≤ D1 → natDegree f ≤ D2 → D1 + D2 = D →
      natDegree (q * f) ≤ D := by
    intro q f D1 D2 D hq hf hD
    rw [← hD]
    exact natDegree_mul_le.trans (add_le_add hq hf)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · rw [hg0]; exact Nat.zero_le _
    · obtain ⟨w, hw⟩ := hunit 1 le_rfl hn
      have e : C (2 * k) * g 1 = -(q1 * g 0) := by linear_combination h1
      have hw' : 2 * k * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      exact hmul _ _ d 0 _ hq1 (by rw [hg0]) (by ring)
    · obtain ⟨w, hw⟩ := hunit 2 (by norm_num) hn
      have e : C (4 * k) * g 2 = -(C 3 * (q1 * g 1) + C 2 * (q2 * g 0)) := by
        linear_combination h2
      have hw' : 4 * k * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact hCm _ _ _ _ (hmul _ _ d (d * 1) _ hq1 (ih 1 (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _ (hmul _ _ (2 * d) (d * 0) _ hq2 (ih 0 (by omega) (by omega)) (by ring))
    · obtain ⟨w, hw⟩ := hunit (n + 3) (by omega) hn
      have e : C (2 * k * ((n : B) + 3)) * g (n + 3) = -(C (2 * (n : B) + 5) * (q1 * g (n + 2))
          + C (2 * (n : B) + 4) * (q2 * g (n + 1)) + C (2 * (n : B) + 3) * (q3 * g n)) := by
        linear_combination h3 n
      have hw' : 2 * k * ((n : B) + 3) * w = 1 := by push_cast at hw; linear_combination hw
      refine (hcan _ w _ _ hw' e).trans ?_
      rw [natDegree_neg]
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact hCm _ _ _ _
          (hmul _ _ d (d * (n + 2)) _ hq1 (ih (n + 2) (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _
          (hmul _ _ (2 * d) (d * (n + 1)) _ hq2 (ih (n + 1) (by omega) (by omega)) (by ring))
      · exact hCm _ _ _ _ (hmul _ _ (3 * d) (d * n) _ hq3 (ih n (by omega) (by omega)) (by ring))
end
section
open Polynomial
theorem b12br_perturb_c {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) (u th a : ℕ → B) (c d w : B) (hw : c * w = 1)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (ha1 : c * (a 1 - 3 * a 0) = (p : B) * d * (2 * a 1 - 11 * a 0))
    (ha : ∀ n : ℕ, n + 2 < p → c * (((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n)
      = (p : B) * d * (2 * ((n : B) + 2) * a (n + 2) - (22 * (n : B) + 33) * a (n + 1)
        - 2 * ((n : B) + 1) * a n)) :
    ∀ i : ℕ, i < p → a i = a 0 * (u i - (p : B) * (d * w) * th i) := by
  apply b12br_perturb p hp hpp u th a (d * w) hu0 hu1 hur hth0 hth1 hrel
  · linear_combination w * ha1 - (a 1 - 3 * a 0) * hw
  · intro n hn
    linear_combination w * ha n hn - (((n : B) + 2) ^ 2 * a (n + 2)
        - (11 * (n : B) ^ 2 + 33 * n + 25) * a (n + 1) - ((n : B) + 1) ^ 2 * a n) * hw
theorem b12br_coeff_sum {B : Type*} [CommRing B] (p : ℕ) (v : ℕ → B) (i : ℕ) :
    coeff (∑ n ∈ Finset.range p, C (v n) * X ^ n) i = if i < p then v i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
theorem b12br_fact_unit {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime)
    (hpp : ((p : ℕ) : B) ^ 2 = 0) : ∀ j : ℕ, j < p → IsUnit ((j.factorial : ℕ) : B) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    obtain ⟨w, hw⟩ := b12br_unit_lt p hp hpp (j + 1) (by omega) hj
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (b12br_isUnit _ w hw).mul (ih (by omega))
theorem b12br_bridge1 {B : Type*} [CommRing B] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (i2 : B) (h2 : 2 * i2 = 1) (G : PowerSeries B[X])
    (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (C (i2 ^ 2) * (1 + 6 * X + X ^ 2)) * PowerSeries.X
      + PowerSeries.C (C i2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (C (i2 ^ 2) * X ^ 2) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff m G
      = 5 * ∑ n ∈ Finset.range p, C (u n) * X ^ n
        - 2 * (p : B[X]) * ∑ n ∈ Finset.range p, C (th n) * X ^ n := by
  have hp2 := hp.two_le
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : PowerSeries B[X], j = PowerSeries.C (C i2) := ⟨_, rfl⟩
  have hj2 : 2 * j = 1 := by
    have h := congrArg (fun b : B => PowerSeries.C (C b)) h2
    simp only [map_mul, map_ofNat, map_one] at h
    rw [hj]; exact h
  have hGu : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hG0]; exact isUnit_one
  have hQ' : G ^ 2 * (PowerSeries.C (C 4) + PowerSeries.C (1 + 6 * X + X ^ 2) * PowerSeries.X
      + PowerSeries.C (2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (X ^ 2) * PowerSeries.X ^ 3) = PowerSeries.C (C 4) := by
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hG ⊢
    rw [← hj] at hG
    linear_combination 4 * hG - G ^ 2 * ((1 + 6 * PowerSeries.C X + PowerSeries.C X ^ 2)
      * PowerSeries.X * (1 + 2 * j) + 2 * (PowerSeries.C X * (1 + PowerSeries.C X))
      * PowerSeries.X ^ 2 + PowerSeries.C X ^ 2 * PowerSeries.X ^ 3 * (1 + 2 * j)) * hj2
  obtain ⟨hr1, hr2, hr3⟩ := b12br_rec 4 _ _ _ G hGu hQ'
  have hdeg := b12br_degree 4 (fun n => PowerSeries.coeff n G) (1 + 6 * X + X ^ 2)
    (2 * (X * (1 + X))) (X ^ 2) 2 (m' + 1) (by compute_degree!) (by compute_degree!)
    (by compute_degree!)
    (by simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, natDegree_one])
    (by
      intro n hn1 hnm
      obtain ⟨wn, hwn⟩ := b12br_unit_lt p hp hpp n (by omega) (by omega)
      exact ⟨i2 ^ 3 * wn, by linear_combination (2 * i2) ^ 3 * hwn
        + (4 * i2 ^ 2 + 2 * i2 + 1) * h2⟩)
    hr1 hr2 hr3
  have hc : ∀ n : ℕ, 8 * ((n : B) + 1) * (PowerSeries.coeff (n + 1) G).eval 0
      + (2 * (n : B) + 1) * (PowerSeries.coeff n G).eval 0 = 0 := by
    intro n
    match n with
    | 0 =>
      have h := congrArg (eval 0) hr1
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((0 : ℕ) : B) + 1) * (PowerSeries.coeff 1 G).eval 0
        + (2 * ((0 : ℕ) : B) + 1) * (PowerSeries.coeff 0 G).eval 0 = 0
      push_cast
      linear_combination h
    | 1 =>
      have h := congrArg (eval 0) hr2
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((1 : ℕ) : B) + 1) * (PowerSeries.coeff 2 G).eval 0
        + (2 * ((1 : ℕ) : B) + 1) * (PowerSeries.coeff 1 G).eval 0 = 0
      push_cast
      linear_combination h
    | n + 2 =>
      have h := congrArg (eval 0) (hr3 n)
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
        eval_zero] at h
      show 8 * (((n + 2 : ℕ) : B) + 1) * (PowerSeries.coeff (n + 3) G).eval 0
        + (2 * ((n + 2 : ℕ) : B) + 1) * (PowerSeries.coeff (n + 2) G).eval 0 = 0
      push_cast
      linear_combination h
  have hfac : ∀ n : ℕ, 16 ^ n * ((n.factorial : ℕ) : B) ^ 2 * (PowerSeries.coeff n G).eval 0
      = (-1) ^ n * (((2 * n).factorial : ℕ) : B) := by
    intro n
    induction n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      linear_combination (16 ^ n * ((n.factorial : ℕ) : B) ^ 2 * (2 * ((n : B) + 1))) * hc n
        - ((2 * (n : B) + 2) * (2 * (n : B) + 1)) * ih
  have hcen : (-1) ^ (m' + 1) * (((2 * (m' + 1)).factorial : ℕ) : B)
      = 16 ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2 := by
    obtain ⟨z, hz⟩ := b12br_central p (m' + 1) hp hpm
    have h := congrArg (Int.cast : ℤ → B) hz
    push_cast at h
    linear_combination h + z * hpp
  have hγ0 : (PowerSeries.coeff (m' + 1) G).eval 0 = 1 := by
    have hu16 : IsUnit ((16 : B) ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2) := by
      refine IsUnit.mul (IsUnit.pow _ ?_) (IsUnit.pow _ (b12br_fact_unit p hp hpp _ (by omega)))
      have h16 : (16 : B) * i2 ^ 4 = 1 := by
        linear_combination (4 * i2 ^ 2 + 1) * (2 * i2 + 1) * h2
      exact b12br_isUnit _ (i2 ^ 4) h16
    have h0 : ((PowerSeries.coeff (m' + 1) G).eval 0 - 1)
        * ((16 : B) ^ (m' + 1) * (((m' + 1).factorial : ℕ) : B) ^ 2) = 0 := by
      linear_combination hfac (m' + 1) + hcen
    have := (hu16.mul_left_eq_zero).mp h0
    linear_combination this
  obtain ⟨Dx, hDxA, hDxM, hDx⟩ := b12br_Dx_exists B
  obtain ⟨Ds, hDsA, hDsM, hDs⟩ := b12br_Ds_exists B[X]
  obtain ⟨x, hx⟩ : ∃ x : PowerSeries B[X], x = PowerSeries.C X := ⟨_, rfl⟩
  have hDxx : Dx x = x := by
    rw [hx, b12br_Dx_C Dx hDx, derivative_X, mul_one]
  have hDxs : Dx PowerSeries.X = 0 := b12br_Dx_X Dx hDx
  have hDsx : Ds x = 0 := by rw [hx]; exact b12br_Ds_C Ds hDs X
  have hDss : Ds PowerSeries.X = PowerSeries.X := b12br_Ds_X Ds hDs
  have hQx : G ^ 2 * (PowerSeries.X ^ 3 * x ^ 2 + 2 * PowerSeries.X ^ 2 * x ^ 2
      + 2 * PowerSeries.X ^ 2 * x + PowerSeries.X * x ^ 2 + 6 * PowerSeries.X * x
      + PowerSeries.X + 4) = 4 := by
    rw [hx]
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hQ'
    linear_combination hQ'
  generalize hs : (PowerSeries.X : PowerSeries B[X]) = s at hQx hDxs hDss
  have hDxQ : Dx (s ^ 3 * x ^ 2 + 2 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + s * x ^ 2 + 6 * s * x
      + s + 4) = 2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDxa : Dx (2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
      + 6 * s * x) = 4 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 4 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDsQ : Ds (s ^ 3 * x ^ 2 + 2 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + s * x ^ 2 + 6 * s * x
      + s + 4) = 3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
        + 6 * s * x + s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsc : Ds (3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
      + 6 * s * x + s) = 9 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 8 * s ^ 2 * x + s * x ^ 2
        + 6 * s * x + s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsa : Ds (2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x + 2 * s * x ^ 2
      + 6 * s * x) = 6 * s ^ 3 * x ^ 2 + 8 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + 2 * s * x ^ 2
        + 6 * s * x := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have r1 : 8 * Dx G = -(2 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 2 * s ^ 2 * x
      + 2 * s * x ^ 2 + 6 * s * x) * G ^ 3 := by
    have h := b12br_der_rule3 Dx hDxM G _ 4 (b12br_fd_ofNat Dx hDxA hDxM 4) hGu hQx
    rw [hDxQ] at h
    linear_combination h
  have r2 : 8 * Ds G = -(3 * s ^ 3 * x ^ 2 + 4 * s ^ 2 * x ^ 2 + 4 * s ^ 2 * x + s * x ^ 2
      + 6 * s * x + s) * G ^ 3 := by
    have h := b12br_der_rule3 Ds hDsM G _ 4 (b12br_fd_ofNat Ds hDsA hDsM 4) hGu hQx
    rw [hDsQ] at h
    linear_combination h
  have r3 := b12br_der_apply Dx hDxA hDxM 8 _ _ G (Dx G) (b12br_fd_ofNat Dx hDxA hDxM 8) hDxa r1
  have r4 := b12br_der_apply Ds hDsA hDsM 8 _ _ G (Ds G) (b12br_fd_ofNat Ds hDsA hDsM 8) hDsc r2
  have r5 := b12br_der_apply Ds hDsA hDsM 8 _ _ G (Dx G) (b12br_fd_ofNat Ds hDsA hDsM 8) hDsa r1
  have hcert := b12br_cert1 s x G (Dx G) (Dx (Dx G)) (Ds G) (Ds (Ds G)) (Ds (Dx G))
    (PowerSeries.C (-20 * X ^ 2 - 220 * X + 20)) (PowerSeries.C (-24 * X ^ 2 - 44 * X - 16)) 0
    (PowerSeries.C (32 * X ^ 2 + 352 * X - 32)) (PowerSeries.C (48 * X ^ 2 + 64 * X))
    (PowerSeries.C (16 * X ^ 2 - 112 * X)) (PowerSeries.C (16 * X ^ 2 - 12 * X))
    (PowerSeries.C (48 * X ^ 2 - 36 * X)) (PowerSeries.C (36 * X ^ 2 - 27 * X))
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    rfl
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    hQx r1 r2 r3 r4 r5
  have h16 : IsUnit (16 : PowerSeries B[X]) :=
    b12br_isUnit _ (j ^ 4) (by linear_combination (4 * j ^ 2 + 1) * (2 * j + 1) * hj2)
  have hcert' := (h16.mul_right_eq_zero).mp hcert
  subst hs
  have hco := congrArg (PowerSeries.coeff (m' + 1)) hcert'
  simp only [map_add, add_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hDx, hDs,
    map_zero, zero_mul] at hco
  have hpX : ((p : ℕ) : B[X]) ^ 2 = 0 := by
    rw [← map_natCast C, ← map_pow, hpp, map_zero]
  have hL : C (20 : B) * ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative
      (PowerSeries.coeff (m' + 1) G))) - (11 * X + 2 * X ^ 2) * (X * derivative
        (PowerSeries.coeff (m' + 1) G)) - (3 * X + X ^ 2) * PowerSeries.coeff (m' + 1) G)
      = C (8 * (p : B)) * (2 * (1 - 11 * X - X ^ 2) * (X * derivative
        (PowerSeries.coeff (m' + 1) G)) - (11 * X + 2 * X ^ 2) * PowerSeries.coeff (m' + 1) G) := by
    rw [hpm] at hpX ⊢
    simp only [map_mul, map_natCast, map_ofNat] at hpX ⊢
    push_cast at hpX hco ⊢
    linear_combination hco + (X * (28 - 4 * X) * PowerSeries.coeff (m' + 1) G
      + X * (3 - 4 * X) * PowerSeries.coeff m' G) * hpX
  obtain ⟨w5, hw5⟩ := b12br_unit_lt p hp hpp 5 (by norm_num) hp5
  push_cast at hw5
  have hw20 : (20 : B) * (i2 ^ 2 * w5) = 1 := by
    linear_combination 4 * i2 ^ 2 * hw5 + (2 * i2 + 1) * h2
  have hpert := b12br_perturb_c p hp hpp u th (fun i => coeff (PowerSeries.coeff (m' + 1) G) i)
    20 8 (i2 ^ 2 * w5) hw20 hu0 hu1 hur hth0 hth1 hrel
    (by
      beta_reduce
      have h := congrArg (fun f => coeff f 1) hL
      simp only [coeff_C_mul, b12br_coeffL_one, b12br_coeffL'_one] at h
      linear_combination h)
    (by
      intro n _
      beta_reduce
      have h := congrArg (fun f => coeff f (n + 2)) hL
      simp only [coeff_C_mul, b12br_coeffL_add_two, b12br_coeffL'_add_two] at h
      linear_combination h)
  beta_reduce at hpert
  have ha0 : coeff (PowerSeries.coeff (m' + 1) G) 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; exact hγ0
  ext i
  simp only [coeff_sub, coeff_ofNat_mul, mul_assoc, coeff_natCast_mul, b12br_coeff_sum]
  by_cases hi : i < p
  · rw [if_pos hi, if_pos hi, hpert i hi, ha0]
    linear_combination (-2 * (p : B) * th i) * hw20
  · rw [if_neg hi, if_neg hi]
    have hlt : natDegree (PowerSeries.coeff (m' + 1) G) < i :=
      lt_of_le_of_lt (hdeg (m' + 1) le_rfl) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    ring
end
section
open Polynomial
theorem b12br_bridge2 {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (G : PowerSeries B[X]) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff (p - 1) G
      = 5 * ∑ n ∈ Finset.range p, C (u n) * X ^ n
        - (p : B[X]) * ∑ n ∈ Finset.range p, C (th n) * X ^ n := by
  have hp2 := hp.two_le
  obtain ⟨n0, hn0⟩ : ∃ n0, p = n0 + 1 := ⟨p - 1, by omega⟩
  rw [show p - 1 = n0 by omega]
  obtain ⟨i2, h2⟩ := b12br_unit_lt p hp hpp 2 (by norm_num) (by omega)
  push_cast at h2
  obtain ⟨j, hj⟩ : ∃ j : PowerSeries B[X], j = PowerSeries.C (C i2) := ⟨_, rfl⟩
  have hj2 : 2 * j = 1 := by
    have h := congrArg (fun b : B => PowerSeries.C (C b)) h2
    simp only [map_mul, map_ofNat, map_one] at h
    rw [hj]; exact h
  have hGu : IsUnit G := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hG0]; exact isUnit_one
  have hQ' : G ^ 2 * (PowerSeries.C (C 1) + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3) = PowerSeries.C (C 1) := by
    simp only [map_one]; exact hG
  obtain ⟨hr1, hr2, hr3⟩ := b12br_rec 1 _ _ _ G hGu hQ'
  have hdeg := b12br_degree 1 (fun n => PowerSeries.coeff n G) (2 * (1 + X))
    (X ^ 2 + 6 * X + 1) (4 * X) 1 n0 (by compute_degree!) (by compute_degree!)
    (by compute_degree!)
    (by simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, natDegree_one])
    (by
      intro n hn1 hnm
      obtain ⟨wn, hwn⟩ := b12br_unit_lt p hp hpp n (by omega) (by omega)
      exact ⟨i2 * wn, by linear_combination (2 * i2) * hwn + h2⟩)
    hr1 hr2 hr3
  have hcan : ∀ k : ℕ, 1 ≤ k → k < p → ∀ y z : B, 2 * (k : B) * y = 2 * (k : B) * z → y = z := by
    intro k hk1 hkp y z hyz
    obtain ⟨wk, hwk⟩ := b12br_unit_lt p hp hpp k (by omega) hkp
    linear_combination (i2 * wk) * hyz - (y - z) * (2 * i2 * hwk + h2)
  have hc0 : (PowerSeries.coeff 0 G).eval 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, eval_one]
  have hc1 : 2 * (PowerSeries.coeff 1 G).eval 0 + 2 * (PowerSeries.coeff 0 G).eval 0 = 0 := by
    have h := congrArg (eval 0) hr1
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hc2 : 4 * (PowerSeries.coeff 2 G).eval 0 + 6 * (PowerSeries.coeff 1 G).eval 0
      + 2 * (PowerSeries.coeff 0 G).eval 0 = 0 := by
    have h := congrArg (eval 0) hr2
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hc3 : ∀ n : ℕ, 2 * ((n : B) + 3) * (PowerSeries.coeff (n + 3) G).eval 0
      + 2 * (2 * (n : B) + 5) * (PowerSeries.coeff (n + 2) G).eval 0
      + (2 * (n : B) + 4) * (PowerSeries.coeff (n + 1) G).eval 0 = 0 := by
    intro n
    have h := congrArg (eval 0) (hr3 n)
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_ofNat,
      eval_zero] at h
    linear_combination h
  have hcv : ∀ n : ℕ, n + 1 < p → (PowerSeries.coeff n G).eval 0 = (-1) ^ n ∧
      (PowerSeries.coeff (n + 1) G).eval 0 = (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨by rw [hc0]; ring, ?_⟩
      show (PowerSeries.coeff 1 G).eval 0 = (-1) ^ 1
      apply hcan 1 le_rfl (by omega)
      push_cast
      linear_combination hc1 - 2 * hc0
    | succ n ih =>
      intro hn
      obtain ⟨h0, h1⟩ := ih (by omega)
      refine ⟨h1, ?_⟩
      rcases n with _ | n
      · show (PowerSeries.coeff 2 G).eval 0 = (-1) ^ 2
        apply hcan 2 (by norm_num) (by omega)
        have h1' : (PowerSeries.coeff 1 G).eval 0 = -1 := by simpa using h1
        push_cast
        linear_combination hc2 - 6 * h1' - 2 * hc0
      · show (PowerSeries.coeff (n + 3) G).eval 0 = (-1) ^ (n + 3)
        apply hcan (n + 3) (by omega) (by omega)
        have h1'' : (PowerSeries.coeff (n + 2) G).eval 0 = (-1) ^ (n + 2) := h1
        push_cast
        linear_combination hc3 n - 2 * (2 * (n : B) + 5) * h1'' - (2 * (n : B) + 4) * h0
  have hγ0 : (PowerSeries.coeff n0 G).eval 0 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, n0 = 2 * m := by
      have hodd := hp.eq_one_or_self_of_dvd 2
      rcases Nat.even_or_odd n0 with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso
        have h2d : 2 ∣ p := ⟨m + 1, by omega⟩
        rcases hodd h2d with h | h <;> omega
    rcases n0 with _ | n1
    · omega
    · rw [(hcv n1 (by omega)).2, hm]
      rw [pow_mul]; norm_num
  obtain ⟨Dx, hDxA, hDxM, hDx⟩ := b12br_Dx_exists B
  obtain ⟨Ds, hDsA, hDsM, hDs⟩ := b12br_Ds_exists B[X]
  obtain ⟨x, hx⟩ : ∃ x : PowerSeries B[X], x = PowerSeries.C X := ⟨_, rfl⟩
  have hDxx : Dx x = x := by
    rw [hx, b12br_Dx_C Dx hDx, derivative_X, mul_one]
  have hDxs : Dx PowerSeries.X = 0 := b12br_Dx_X Dx hDx
  have hDsx : Ds x = 0 := by rw [hx]; exact b12br_Ds_C Ds hDs X
  have hDss : Ds PowerSeries.X = PowerSeries.X := b12br_Ds_X Ds hDs
  have hQx : G ^ 2 * (4 * PowerSeries.X ^ 3 * x + PowerSeries.X ^ 2 * x ^ 2
      + 6 * PowerSeries.X ^ 2 * x + PowerSeries.X ^ 2 + 2 * PowerSeries.X * x
      + 2 * PowerSeries.X + 1) = 1 := by
    rw [hx]
    simp only [map_mul, map_add, map_pow, map_one, map_ofNat] at hG
    linear_combination hG
  generalize hs : (PowerSeries.X : PowerSeries B[X]) = s at hQx hDxs hDss
  have hDxQ : Dx (4 * s ^ 3 * x + s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + s ^ 2 + 2 * s * x + 2 * s + 1)
      = 4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM, b12br_fd_one Dx hDxM]
    ring
  have hDxa : Dx (4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      = 4 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x := by
    simp only [hDxA, hDxM, b12br_fd_sq Dx hDxM, b12br_fd_cube Dx hDxM, hDxx, hDxs,
      b12br_fd_ofNat Dx hDxA hDxM]
    ring
  have hDsQ : Ds (4 * s ^ 3 * x + s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + s ^ 2 + 2 * s * x + 2 * s + 1)
      = 12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2 + 2 * s * x + 2 * s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM, b12br_fd_one Ds hDsM]
    ring
  have hDsc : Ds (12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2 + 2 * s * x
      + 2 * s) = 36 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 24 * s ^ 2 * x + 4 * s ^ 2 + 2 * s * x
        + 2 * s := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have hDsa : Ds (4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      = 12 * s ^ 3 * x + 4 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s * x := by
    simp only [hDsA, hDsM, b12br_fd_sq Ds hDsM, b12br_fd_cube Ds hDsM, hDsx, hDss,
      b12br_fd_ofNat Ds hDsA hDsM]
    ring
  have r1 : 2 * Dx G = -(4 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 6 * s ^ 2 * x + 2 * s * x)
      * G ^ 3 := by
    have h := b12br_der_rule3 Dx hDxM G _ 1 (b12br_fd_one Dx hDxM) hGu hQx
    rw [hDxQ] at h
    linear_combination h
  have r2 : 2 * Ds G = -(12 * s ^ 3 * x + 2 * s ^ 2 * x ^ 2 + 12 * s ^ 2 * x + 2 * s ^ 2
      + 2 * s * x + 2 * s) * G ^ 3 := by
    have h := b12br_der_rule3 Ds hDsM G _ 1 (b12br_fd_one Ds hDsM) hGu hQx
    rw [hDsQ] at h
    linear_combination h
  have r3 := b12br_der_apply Dx hDxA hDxM 2 _ _ G (Dx G) (b12br_fd_ofNat Dx hDxA hDxM 2) hDxa r1
  have r4 := b12br_der_apply Ds hDsA hDsM 2 _ _ G (Ds G) (b12br_fd_ofNat Ds hDsA hDsM 2) hDsc r2
  have r5 := b12br_der_apply Ds hDsA hDsM 2 _ _ G (Dx G) (b12br_fd_ofNat Ds hDsA hDsM 2) hDsa r1
  have hcert := b12br_cert2 s x G (Dx G) (Dx (Dx G)) (Ds G) (Ds (Ds G)) (Ds (Dx G))
    (PowerSeries.C (4 * X - 3)) (PowerSeries.C (-5 * X ^ 2 - 55 * X + 5))
    (PowerSeries.C (-8 * X ^ 2 - 33 * X - 2)) (PowerSeries.C (4 * X ^ 2 + X - 3))
    (PowerSeries.C (2 * X ^ 2 + 22 * X - 2)) (PowerSeries.C (16 * X ^ 2 + 21 * X - 6))
    (PowerSeries.C (7 * X ^ 2 + 5 * X - 3))
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    (by rw [hx]; simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat] <;> ring)
    hQx r1 r2 r3 r4 r5
  have h2u : IsUnit (2 : PowerSeries B[X]) := b12br_isUnit _ j hj2
  have hcert' := (h2u.mul_right_eq_zero).mp hcert
  subst hs
  have hco := congrArg (PowerSeries.coeff (n0 + 1)) hcert'
  simp only [map_add, add_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hDx, hDs,
    map_zero] at hco
  have hpX : ((p : ℕ) : B[X]) ^ 2 = 0 := by
    rw [← map_natCast C, ← map_pow, hpp, map_zero]
  have hL : C (5 : B) * ((1 - 11 * X - X ^ 2) * (X * derivative (X * derivative
      (PowerSeries.coeff n0 G))) - (11 * X + 2 * X ^ 2) * (X * derivative
        (PowerSeries.coeff n0 G)) - (3 * X + X ^ 2) * PowerSeries.coeff n0 G)
      = C (1 * (p : B)) * (2 * (1 - 11 * X - X ^ 2) * (X * derivative
        (PowerSeries.coeff n0 G)) - (11 * X + 2 * X ^ 2) * PowerSeries.coeff n0 G) := by
    rw [hn0] at hpX ⊢
    simp only [map_mul, map_one, map_natCast, map_ofNat] at hpX ⊢
    push_cast at hpX hco ⊢
    linear_combination hco + ((3 - 5 * X - 7 * X ^ 2) * PowerSeries.coeff n0 G
      + (3 - 4 * X) * PowerSeries.coeff (n0 + 1) G) * hpX
  obtain ⟨w5, hw5⟩ := b12br_unit_lt p hp hpp 5 (by norm_num) hp5
  push_cast at hw5
  have hpert := b12br_perturb_c p hp hpp u th (fun i => coeff (PowerSeries.coeff n0 G) i)
    5 1 w5 hw5 hu0 hu1 hur hth0 hth1 hrel
    (by
      beta_reduce
      have h := congrArg (fun f => coeff f 1) hL
      simp only [coeff_C_mul, b12br_coeffL_one, b12br_coeffL'_one] at h
      linear_combination h)
    (by
      intro n _
      beta_reduce
      have h := congrArg (fun f => coeff f (n + 2)) hL
      simp only [coeff_C_mul, b12br_coeffL_add_two, b12br_coeffL'_add_two] at h
      linear_combination h)
  beta_reduce at hpert
  have ha0 : coeff (PowerSeries.coeff n0 G) 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]; exact hγ0
  ext i
  simp only [coeff_sub, coeff_ofNat_mul, coeff_natCast_mul, b12br_coeff_sum]
  by_cases hi : i < p
  · rw [if_pos hi, if_pos hi, hpert i hi, ha0]
    linear_combination (-(p : B) * th i) * hw5
  · rw [if_neg hi, if_neg hi]
    have hlt : natDegree (PowerSeries.coeff n0 G) < i :=
      lt_of_le_of_lt (hdeg n0 le_rfl) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hlt]
    ring
end
section
open Polynomial
theorem b12br_bridge1_eval {B : Type*} [CommRing B] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (i2 : B) (h2 : 2 * i2 = 1) (z : B) (Gz : PowerSeries B)
    (hGz0 : PowerSeries.constantCoeff Gz = 1)
    (hGz : Gz ^ 2 * (1 + PowerSeries.C (i2 ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C (i2 * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C (i2 ^ 2 * z ^ 2) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff m Gz
      = 5 * ∑ n ∈ Finset.range p, u n * z ^ n - 2 * (p : B) * ∑ n ∈ Finset.range p, th n * z ^ n := by
  have h4 : 4 * C (i2 ^ 2) = (1 : B[X]) := by
    have h := congrArg (fun b : B => C b) (show 4 * i2 ^ 2 = 1 by linear_combination (2 * i2 + 1) * h2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact h
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists (C (i2 ^ 2)) h4
    (1 + PowerSeries.C (C (i2 ^ 2) * (1 + 6 * X + X ^ 2)) * PowerSeries.X
      + PowerSeries.C (C i2 * (X * (1 + X))) * PowerSeries.X ^ 2
      + PowerSeries.C (C (i2 ^ 2) * X ^ 2) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hBr := b12br_bridge1 p m hp hp5 hpm hpp u th hu0 hu1 hur hth0 hth1 hrel i2 h2 G hG0 hG
  have h2u : IsUnit (2 : B) := b12br_isUnit _ i2 h2
  have hmap : PowerSeries.map (evalRingHom z) G = Gz := by
    apply b12br_sqrt_unique h2u _ _ _ _ hGz0 _ hGz
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    · have h := congrArg (PowerSeries.map (evalRingHom z)) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        coe_evalRingHom, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, eval_ofNat] at h
      simp only [map_mul, map_add, map_pow, map_one]
      linear_combination h
  have hc : PowerSeries.coeff m Gz = eval z (PowerSeries.coeff m G) := by
    rw [← hmap, PowerSeries.coeff_map, coe_evalRingHom]
  rw [hc]
  have h := congrArg (eval z) hBr
  simp only [eval_mul, eval_sub, eval_finset_sum, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_natCast] at h
  linear_combination h
theorem b12br_bridge2_eval {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpp : ((p : ℕ) : B) ^ 2 = 0)
    (u th : ℕ → B) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : B) + 2) ^ 2 * u (n + 2)
      = (11 * (n : B) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : B) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : B) + 1) ^ 2 * th n
        - 2 * ((n : B) + 2) * u (n + 2) + (22 * (n : B) + 33) * u (n + 1)
        + 2 * ((n : B) + 1) * u n)) = 0)
    (z : B) (Gz : PowerSeries B) (hGz0 : PowerSeries.constantCoeff Gz = 1)
    (hGz : Gz ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1) :
    5 * PowerSeries.coeff (p - 1) Gz
      = 5 * ∑ n ∈ Finset.range p, u n * z ^ n - (p : B) * ∑ n ∈ Finset.range p, th n * z ^ n := by
  obtain ⟨i2, h2⟩ := b12br_unit_lt p hp hpp 2 (by norm_num) (by omega)
  push_cast at h2
  have h4 : 4 * C (i2 ^ 2) = (1 : B[X]) := by
    have h := congrArg (fun b : B => C b) (show 4 * i2 ^ 2 = 1 by linear_combination (2 * i2 + 1) * h2)
    simp only [map_mul, map_ofNat, map_one] at h
    exact h
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists (C (i2 ^ 2)) h4
    (1 + PowerSeries.C (2 * (1 + X)) * PowerSeries.X
      + PowerSeries.C (X ^ 2 + 6 * X + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * X) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hBr := b12br_bridge2 p hp hp5 hpp u th hu0 hu1 hur hth0 hth1 hrel G hG0 hG
  have h2u : IsUnit (2 : B) := b12br_isUnit _ i2 h2
  have hmap : PowerSeries.map (evalRingHom z) G = Gz := by
    apply b12br_sqrt_unique h2u _ _ _ _ hGz0 _ hGz
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    · have h := congrArg (PowerSeries.map (evalRingHom z)) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        coe_evalRingHom, eval_mul, eval_C, eval_add, eval_one, eval_pow, eval_X, eval_ofNat] at h
      simp only [map_mul, map_add, map_pow, map_one]
      linear_combination h
  have hc : PowerSeries.coeff (p - 1) Gz = eval z (PowerSeries.coeff (p - 1) G) := by
    rw [← hmap, PowerSeries.coeff_map, coe_evalRingHom]
  rw [hc]
  have h := congrArg (eval z) hBr
  simp only [eval_mul, eval_sub, eval_finset_sum, eval_C, eval_pow, eval_X, eval_ofNat,
    eval_natCast] at h
  linear_combination h
end
section
namespace OMA.B12e
theorem b12e_bridges {O : Type*} [CommRing O] (p m : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hpm : p = 2 * m + 1) (B : Type*) [CommRing B] (f : O →+* B)
    (hf : ∀ x : O, f x = 0 ↔ (p : O) ^ 2 ∣ x)
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (i2 z : O) (h2 : 2 * i2 = 1)
    (G : PowerSeries O) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (1 + PowerSeries.C (i2 ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C (i2 * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C (i2 ^ 2 * z ^ 2) * PowerSeries.X ^ 3) = 1)
    (K : PowerSeries O) (hK0 : PowerSeries.constantCoeff K = 1)
    (hK : K ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1) :
    (p : O) ^ 2 ∣ 5 * PowerSeries.coeff m G - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - 2 * (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) ∧
    (p : O) ^ 2 ∣ 5 * PowerSeries.coeff (p - 1) K - (5 * ∑ n ∈ Finset.range p, u n * z ^ n
        - (p : O) * ∑ n ∈ Finset.range p, th n * z ^ n) := by
  have hpp : ((p : ℕ) : B) ^ 2 = 0 := by
    rw [← map_natCast f p, ← map_pow]
    exact (hf _).mpr dvd_rfl
  have hur' : ∀ n : ℕ, ((n : B) + 2) ^ 2 * f (u (n + 2))
      = (11 * (n : B) ^ 2 + 33 * n + 25) * f (u (n + 1)) + ((n : B) + 1) ^ 2 * f (u n) := by
    intro n
    have h := congrArg f (hur n)
    simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h
    exact h
  have hrel' : ∀ n : ℕ, n + 2 < p → (p : B) * (((n : B) + 2) ^ 2 * f (th (n + 2))
      - ((11 * (n : B) ^ 2 + 33 * n + 25) * f (th (n + 1)) + ((n : B) + 1) ^ 2 * f (th n)
        - 2 * ((n : B) + 2) * f (u (n + 2)) + (22 * (n : B) + 33) * f (u (n + 1))
        + 2 * ((n : B) + 1) * f (u n))) = 0 := by
    intro n hn
    have h := (hf _).mpr (hrel n hn)
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one] at h
    exact h
  have hu0' : f (u 0) = 1 := by rw [hu0, map_one]
  have hu1' : f (u 1) = 3 := by rw [hu1, map_ofNat]
  have hth0' : f (th 0) = 0 := by rw [hth0, map_zero]
  have hth1' : f (th 1) = 5 := by rw [hth1, map_ofNat]
  have hF : f (∑ n ∈ Finset.range p, u n * z ^ n) = ∑ n ∈ Finset.range p, f (u n) * f z ^ n := by
    rw [map_sum]
    simp only [map_mul, map_pow]
  have hT : f (∑ n ∈ Finset.range p, th n * z ^ n)
      = ∑ n ∈ Finset.range p, f (th n) * f z ^ n := by
    rw [map_sum]
    simp only [map_mul, map_pow]
  constructor
  · have h2' : 2 * f i2 = 1 := by
      have h := congrArg f h2
      simp only [map_mul, map_ofNat, map_one] at h
      exact h
    have hG0' : PowerSeries.constantCoeff (PowerSeries.map f G) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_one]
    have hG' : PowerSeries.map f G ^ 2 * (1 + PowerSeries.C (f i2 ^ 2 * (1 + 6 * f z + f z ^ 2))
        * PowerSeries.X + PowerSeries.C (f i2 * (f z * (1 + f z))) * PowerSeries.X ^ 2
        + PowerSeries.C (f i2 ^ 2 * f z ^ 2) * PowerSeries.X ^ 3) = 1 := by
      have h := congrArg (PowerSeries.map f) hG
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        map_ofNat] at h ⊢
      linear_combination h
    have hb := b12br_bridge1_eval p m hp hp5 hpm hpp (fun n => f (u n)) (fun n => f (th n))
      hu0' hu1' hur' hth0' hth1' hrel' (f i2) h2' (f z) (PowerSeries.map f G) hG0' hG'
    rw [PowerSeries.coeff_map] at hb
    beta_reduce at hb
    rw [← hf]
    simp only [map_sub, map_mul, map_ofNat, map_natCast]
    rw [hF, hT]
    linear_combination hb
  · have hK0' : PowerSeries.constantCoeff (PowerSeries.map f K) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hK0, map_one]
    have hK' : PowerSeries.map f K ^ 2 * (1 + PowerSeries.C (2 * (1 + f z)) * PowerSeries.X
        + PowerSeries.C (f z ^ 2 + 6 * f z + 1) * PowerSeries.X ^ 2
        + PowerSeries.C (4 * f z) * PowerSeries.X ^ 3) = 1 := by
      have h := congrArg (PowerSeries.map f) hK
      simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_C, PowerSeries.map_X,
        map_ofNat] at h ⊢
      linear_combination h
    have hb := b12br_bridge2_eval p hp hp5 hpp (fun n => f (u n)) (fun n => f (th n))
      hu0' hu1' hur' hth0' hth1' hrel' (f z) (PowerSeries.map f K) hK0' hK'
    rw [PowerSeries.coeff_map] at hb
    beta_reduce at hb
    rw [← hf]
    simp only [map_sub, map_mul, map_ofNat, map_natCast]
    rw [hF, hT]
    linear_combination hb
end OMA.B12e
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_L1K2 {O K : Type*} [CommRing O] [IsDomain O] [Field K] [CharZero K]
    (ι : O →+* K) (hinj : Function.Injective ι)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F : Polynomial O) (hF0 : F.coeff 0 = 1) (G : PowerSeries O)
    (hG0 : PowerSeries.constantCoeff G = 1) (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (F2 : Polynomial O) (hF20 : F2.coeff 0 = 1) (G2 : PowerSeries O)
    (hG20 : PowerSeries.constantCoeff G2 = 1) (hG2 : G2 ^ 2 * (F2 : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p)
    (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ)
    (hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F2.comp Θ) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → O, g = fun j => PowerSeries.coeff j G := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℕ → O, g = fun j => PowerSeries.coeff j G2 := ⟨_, rfl⟩
  have hg0 : g 0 = 1 := by
    rw [hg]; show PowerSeries.coeff 0 G = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  have hg20 : g2 0 = 1 := by
    rw [hg2]; show PowerSeries.coeff 0 G2 = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG20]
  have hGt := b12lok_trunc G F 1 p (by rw [map_one]; exact hG)
  have hGt2 := b12lok_trunc G2 F2 1 p (by rw [map_one]; exact hG2)
  obtain ⟨Fk, hFk⟩ : ∃ Fk : Polynomial K, Fk = F.map ι := ⟨_, rfl⟩
  obtain ⟨Fk2, hFk2⟩ : ∃ Fk : Polynomial K, Fk = F2.map ι := ⟨_, rfl⟩
  obtain ⟨Gk, hGk⟩ : ∃ Gk : Polynomial K,
      Gk = ∑ j ∈ range (p + 1), Polynomial.C (ι (g j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨Gk2, hGk2⟩ : ∃ Gk : Polynomial K,
      Gk = ∑ j ∈ range (p + 1), Polynomial.C (ι (g2 j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hGF : Polynomial.X ^ (p + 1) ∣ Gk ^ 2 * Fk - 1 := by
    rw [hGk, hFk, hg]
    convert Polynomial.map_dvd ι hGt using 1
    · simp only [Polynomial.map_pow, Polynomial.map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_C, Polynomial.map_X, map_one, Polynomial.C_1, Polynomial.map_one]
  have hGF2 : Polynomial.X ^ (p + 1) ∣ Gk2 ^ 2 * Fk2 - 1 := by
    rw [hGk2, hFk2, hg2]
    convert Polynomial.map_dvd ι hGt2 using 1
    · simp only [Polynomial.map_pow, Polynomial.map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
        Polynomial.map_C, Polynomial.map_X, map_one, Polynomial.C_1, Polynomial.map_one]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Polynomial K, Λ = ∑ j ∈ range (p + 1),
      Polynomial.C (ι (g j) / (2 * (j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨Λ2, hΛ2⟩ : ∃ Λ : Polynomial K, Λ = ∑ j ∈ range (p + 1),
      Polynomial.C (ι (g2 j) / (2 * (j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Polynomial K, M = Polynomial.X * Λ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : Polynomial K, M = Polynomial.X * Λ2 ^ 2 := ⟨_, rfl⟩
  have hL1 : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative M) ^ 2 - M := by
    have h1 := b12lok_lem1 p (fun j => ι (g j)) Fk Λ Gk hΛ hGk hGF
    rw [← hM] at h1
    exact (pow_dvd_pow Polynomial.X (by omega : p + 1 ≤ p + 2)).trans h1
  have hL12 : Polynomial.X ^ (p + 1) ∣
      Polynomial.X * Fk2 * (Polynomial.derivative M2) ^ 2 - M2 := by
    have h1 := b12lok_lem1 p (fun j => ι (g2 j)) Fk2 Λ2 Gk2 hΛ2 hGk2 hGF2
    rw [← hM2] at h1
    exact (pow_dvd_pow Polynomial.X (by omega : p + 1 ≤ p + 2)).trans h1
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → K, μ = fun k => ∑ j ∈ range k, ι (g j) * ι (g (k - 1 - j)) /
      ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := ⟨_, rfl⟩
  obtain ⟨μ2, hμ2⟩ : ∃ μ : ℕ → K, μ = fun k => ∑ j ∈ range k, ι (g2 j) * ι (g2 (k - 1 - j)) /
      ((2 * (j : K) + 1) * (2 * ((k - 1 - j : ℕ) : K) + 1)) := ⟨_, rfl⟩
  have hMc : ∀ k, k ≤ p + 1 → M.coeff k = μ k := by
    intro k hk; rw [hM, hμ]; exact b12lok_Mcoeff p (fun j => ι (g j)) Λ hΛ k hk
  have hMc2 : ∀ k, k ≤ p + 1 → M2.coeff k = μ2 k := by
    intro k hk; rw [hM2, hμ2]; exact b12lok_Mcoeff p (fun j => ι (g2 j)) Λ2 hΛ2 k hk
  obtain ⟨-, -, hmu3⟩ := b12lok_mu ι p hp5 m hm hloc hnu g
  obtain ⟨hmu1, hmu2, hmu3b⟩ := b12lok_mu ι p hp5 m hm hloc hnu g2
  have hμ0 : μ 0 = 0 := by rw [hμ]; simp
  have hμ1 : μ 1 = 1 := by rw [hμ]; simp [hg0]
  have hμ20 : μ2 0 = 0 := by rw [hμ2]; simp
  have hμ21 : μ2 1 = 1 := by rw [hμ2]; simp [hg20]
  have hM0 : M.coeff 0 = 0 := by rw [hMc 0 (by omega), hμ0]
  have hM1 : M.coeff 1 = 1 := by rw [hMc 1 (by omega), hμ1]
  have hM20 : M2.coeff 0 = 0 := by rw [hMc2 0 (by omega), hμ20]
  have hM21 : M2.coeff 1 = 1 := by rw [hMc2 1 (by omega), hμ21]
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlk : ι la * ι lb = (p : K) := by rw [← map_mul, hll, map_natCast]
  have hla0 : ι la ≠ 0 := by
    intro h; rw [h, zero_mul] at hlk; exact hpne hlk.symm
  have hπ20 : ι la ^ 2 ≠ 0 := pow_ne_zero 2 hla0
  have hF0k : Fk.coeff 0 = 1 := by rw [hFk, Polynomial.coeff_map, hF0, map_one]
  have hF0k2 : Fk2.coeff 0 = 1 := by rw [hFk2, Polynomial.coeff_map, hF20, map_one]
  obtain ⟨Θk, hΘk⟩ : ∃ Θk : Polynomial K, Θk = Θ.map ι := ⟨_, rfl⟩
  have hΘk0 : Θk.coeff 0 = 0 := by rw [hΘk, Polynomial.coeff_map, hΘ0, map_zero]
  have hnek : ¬ Polynomial.X ^ (p + 1) ∣ Θk := by
    intro h; apply hne
    rw [Polynomial.X_pow_dvd_iff] at h ⊢
    intro d hd
    have h1 := h d hd
    rw [hΘk, Polynomial.coeff_map] at h1
    exact hinj (by rw [h1, map_zero])
  obtain ⟨H, hH⟩ : ∃ H : Polynomial K, H = Fk2.comp Θk := ⟨_, rfl⟩
  have hDk : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative Θk) ^ 2 -
      Polynomial.C (ι la ^ 2) * Θk * H := by
    rw [hH, hFk, hFk2, hΘk]
    convert Polynomial.map_dvd ι hD using 1
    · simp only [Polynomial.map_pow, Polynomial.map_X]
    · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_comp, Polynomial.derivative_map, map_pow]
  have hXΘ : Polynomial.X ∣ Θk := Polynomial.X_dvd_iff.mpr hΘk0
  have hH0 : H.coeff 0 = 1 := by
    rw [hH, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero Θk, hΘk0, ← Polynomial.coeff_zero_eq_eval_zero, hF0k2]
  have hθ1 : Θk.coeff 1 = ι la ^ 2 :=
    b12lok_low p (ι la ^ 2) hπ20 Fk H Θk hF0k hH0 hΘk0 hnek hDk
  have hL1c : Polynomial.X ^ (p + 1) ∣
      Θk * H * ((Polynomial.derivative M2).comp Θk) ^ 2 - M2.comp Θk := by
    have h1 := b12lok_comp_dvd hL12 hXΘ
    have e : (Polynomial.X * Fk2 * (Polynomial.derivative M2) ^ 2 - M2).comp Θk =
        Θk * H * ((Polynomial.derivative M2).comp Θk) ^ 2 - M2.comp Θk := by
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      rw [hH]
    rwa [e] at h1
  obtain ⟨Kp, hK⟩ : ∃ Kp : Polynomial K, Kp = Polynomial.C ((ι la ^ 2)⁻¹) * M2.comp Θk :=
    ⟨_, rfl⟩
  have hcc : Polynomial.C ((ι la ^ 2)⁻¹) * Polynomial.C (ι la ^ 2) = (1 : Polynomial K) := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hπ20, Polynomial.C_1]
  have hKD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * Fk * (Polynomial.derivative Kp) ^ 2 - Kp := by
    obtain ⟨R1, hR1⟩ := hDk
    obtain ⟨R2, hR2⟩ := hL1c
    refine ⟨Polynomial.C ((ι la ^ 2)⁻¹) * R2 +
      Polynomial.C ((ι la ^ 2)⁻¹) ^ 2 * ((Polynomial.derivative M2).comp Θk) ^ 2 * R1, ?_⟩
    rw [hK, Polynomial.derivative_C_mul, Polynomial.derivative_comp]
    linear_combination Polynomial.C ((ι la ^ 2)⁻¹) ^ 2 *
        ((Polynomial.derivative M2).comp Θk) ^ 2 * hR1 +
      Polynomial.C ((ι la ^ 2)⁻¹) * hR2 +
      Polynomial.C ((ι la ^ 2)⁻¹) * Θk * H * ((Polynomial.derivative M2).comp Θk) ^ 2 * hcc
  have hK0 : Kp.coeff 0 = 0 := by
    rw [hK, Polynomial.coeff_C_mul, b12lok_compcoeff M2 Θk hΘk0 0]; simp [hM20]
  have hK1 : Kp.coeff 1 = 1 := by
    rw [hK, Polynomial.coeff_C_mul, b12lok_compcoeff M2 Θk hΘk0 1, Finset.sum_range_succ,
      Finset.sum_range_one, hM20, hM21, pow_one, hθ1, zero_mul, zero_add, one_mul]
    exact inv_mul_cancel₀ hπ20
  have huniq := b12lok_uniq p Fk Kp M hF0k hK0 hK1 hM0 hM1 hKD hL1
  have hcompp : (M2.comp Θk).coeff p = ι la ^ 2 * μ p := by
    have h2 := (Polynomial.X_pow_dvd_iff.mp huniq) p (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero, hK, Polynomial.coeff_C_mul, hMc p (by omega)] at h2
    rw [← h2, ← mul_assoc, mul_inv_cancel₀ hπ20, one_mul]
  have hsum : ∑ k ∈ range (p + 1), μ2 k * ι ((Θ ^ k).coeff p) = ι la ^ 2 * μ p := by
    rw [← hcompp, b12lok_compcoeff M2 Θk hΘk0 p]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [hMc2 k (by omega), hΘk, ← Polynomial.map_pow, Polynomial.coeff_map]
  have e : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
  simp only [hμ20, hμ21, zero_mul, add_zero, one_mul, zero_add, pow_one] at hsum
  obtain ⟨Z, hZ⟩ := b12lok_sumint2 ι ((p : O) ^ 2) (range (p - 1))
    (fun i => μ2 (i + 1 + 1) * ι ((Θ ^ (i + 1 + 1)).coeff p)) (fun i hi => by
      rw [Finset.mem_range] at hi
      beta_reduce
      obtain ⟨w, hw⟩ := b12lok_powcoeff p Θ hΘ0 hΘi (i + 1 + 1) (by omega)
      rw [hw]
      rcases le_or_gt (i + 1 + 1) m with h | h
      · obtain ⟨y, hy⟩ := hmu1 (i + 1 + 1) h
        have hy' : μ2 (i + 1 + 1) = ι y := by rw [hμ2]; exact hy
        rw [hy', ← map_mul]
        exact ⟨y * (p : O) ^ i * w, by congr 1; ring⟩
      · rcases lt_or_eq_of_le (show i + 1 + 1 ≤ p by omega) with h' | h'
        · obtain ⟨y, hy⟩ := hmu2 (i + 1 + 1) h'
          have hy' : (p : K) * μ2 (i + 1 + 1) = ι y := by rw [hμ2]; exact hy
          obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          subst hj
          have e1 : μ2 (j + 1 + 1 + 1) * ι ((p : O) ^ (j + 1 + 1 + 1) * w) =
              ((p : K) * μ2 (j + 1 + 1 + 1)) * ι ((p : O) ^ (j + 2) * w) := by
            rw [show (p : O) ^ (j + 1 + 1 + 1) * w = (p : O) * ((p : O) ^ (j + 2) * w) by ring,
              map_mul, map_natCast]
            ring
          rw [e1, hy', ← map_mul]
          exact ⟨y * (p : O) ^ j * w, by congr 1; ring⟩
        · obtain ⟨Y, hY⟩ := hmu3b
          have hY' : (p : K) ^ 2 * μ2 p = ι (g2 m ^ 2 + (p : O) ^ 2 * Y) := by rw [hμ2]; exact hY
          rw [h']
          obtain ⟨j, hj⟩ : ∃ j, p = j + 4 := ⟨p - 4, by omega⟩
          have e1 : μ2 p * ι ((p : O) ^ p * w) =
              ((p : K) ^ 2 * μ2 p) * ι ((p : O) ^ (j + 2) * w) := by
            rw [show (p : O) ^ p * w = (p : O) ^ 2 * ((p : O) ^ (j + 2) * w) by
                rw [← mul_assoc, ← pow_add, show 2 + (j + 2) = p by omega],
              map_mul, map_pow, map_natCast]
            ring
          rw [e1, hY', ← map_mul]
          exact ⟨(g2 m ^ 2 + (p : O) ^ 2 * Y) * (p : O) ^ j * w, by congr 1; ring⟩)
  beta_reduce at hZ
  rw [hZ] at hsum
  obtain ⟨Y, hY⟩ := hmu3
  have hY' : (p : K) ^ 2 * μ p = ι (g m ^ 2 + (p : O) ^ 2 * Y) := by rw [hμ]; exact hY
  have hO : lb ^ 2 * Θ.coeff p + lb ^ 2 * ((p : O) ^ 2 * Z) = g m ^ 2 + (p : O) ^ 2 * Y := by
    apply hinj
    simp only [map_add, map_mul, map_pow, map_natCast] at hsum hY' ⊢
    linear_combination (ι lb) ^ 2 * hsum + hY' + μ p * (ι la * ι lb + (p : K)) * hlk
  have hgm : g m = PowerSeries.coeff m G := by rw [hg]
  rw [hgm] at hO
  exact ⟨lb ^ 2 * Z - Y, by linear_combination -hO⟩
theorem b12lok_L1_2 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (F : Polynomial O) (hF0 : F.coeff 0 = 1) (G : PowerSeries O)
    (hG0 : PowerSeries.constantCoeff G = 1) (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (F2 : Polynomial O) (hF20 : F2.coeff 0 = 1) (G2 : PowerSeries O)
    (hG20 : PowerSeries.constantCoeff G2 = 1) (hG2 : G2 ^ 2 * (F2 : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p)
    (Θ : Polynomial O) (hΘ0 : Θ.coeff 0 = 0)
    (hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i) (hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ)
    (hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F2.comp Θ) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2 :=
  b12lok_L1K2 (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
    p hp5 m hm hloc hnu F hF0 G hG0 hG F2 hF20 G2 hG20 hG2 la lb hll Θ hΘ0 hΘi hne hD
theorem b12lok_L1app2 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (m : ℕ) (hm : p = 2 * m + 1)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (b2 b4 b6 b2p b4p b6p i4 : O) (hi4 : 4 * i4 = 1) (q : Polynomial O)
    (hq : q = 4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6)
    (F : Polynomial O) (hF : F = 1 + Polynomial.C (i4 * b2) * Polynomial.X +
      Polynomial.C (2 * i4 * b4) * Polynomial.X ^ 2 + Polynomial.C (i4 * b6) * Polynomial.X ^ 3)
    (G : PowerSeries O) (hG0 : PowerSeries.constantCoeff G = 1)
    (hG : G ^ 2 * (F : PowerSeries O) = 1)
    (F2 : Polynomial O) (hF2 : F2 = 1 + Polynomial.C (i4 * b2p) * Polynomial.X +
      Polynomial.C (2 * i4 * b4p) * Polynomial.X ^ 2 + Polynomial.C (i4 * b6p) * Polynomial.X ^ 3)
    (G2 : PowerSeries O) (hG20 : PowerSeries.constantCoeff G2 = 1)
    (hG2 : G2 ^ 2 * (F2 : PowerSeries O) = 1)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (A B : Polynomial O) (hAdeg : A.natDegree ≤ p) (hAp : IsUnit (A.coeff p))
    (hAi : ∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i)
    (hBdeg : B.natDegree ≤ p - 1) (hB0 : IsUnit (B.coeff 0))
    (hBi : ∀ i, 0 < i → (p : O) ∣ B.coeff i)
    (hDGL : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 * q =
      Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2p * A ^ 2 * B ^ 2 +
        Polynomial.C (2 * b4p) * A * B ^ 3 + Polynomial.C b6p * B ^ 4)) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff m G) ^ 2 * A.coeff p - B.coeff 0 * lb ^ 2 := by
  have h4 : (Polynomial.C (4 : O)) = 4 := map_ofNat Polynomial.C 4
  have hBp : B.coeff p = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨At, hAt⟩ : ∃ At : Polynomial O, At = ∑ j ∈ range (p + 1),
      Polynomial.C (A.coeff (p - j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Polynomial O, Bt = ∑ j ∈ range (p + 1),
      Polynomial.C (B.coeff (p - j)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hAtc : ∀ j, j ≤ p → At.coeff j = A.coeff (p - j) := by
    intro j hj; rw [hAt, b12lok_sumX_coeff, if_pos (by omega)]
  have hBtc : ∀ j, j ≤ p → Bt.coeff j = B.coeff (p - j) := by
    intro j hj; rw [hBt, b12lok_sumX_coeff, if_pos (by omega)]
  have hrefl := b12lok_refl p (la ^ 2) b6 (2 * b4) b2 4 b6p (2 * b4p) b2p 4 0 A B hAdeg
    (hBdeg.trans (Nat.sub_le p 1)) (by
      rw [hq] at hDGL
      rw [h4, Polynomial.C_0]
      linear_combination hDGL) At Bt hAt hBt
  obtain ⟨u, hu⟩ : ∃ u : O, u * A.coeff p = 1 := by
    obtain ⟨v, hv⟩ := hAp; exact ⟨↑v⁻¹, by rw [← hv, Units.inv_mul]⟩
  have hAt0 : At.coeff 0 = A.coeff p := by rw [hAtc 0 (by omega), Nat.sub_zero]
  obtain ⟨V, hV⟩ := b12lok_inv At u (by rw [hAt0]; exact hu) p
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Polynomial O, Θ = Bt * V := ⟨_, rfl⟩
  have hdiv : Polynomial.X ^ (p + 1) ∣ At * Θ - Bt := by
    rw [hΘ, show At * (Bt * V) - Bt = Bt * (At * V - 1) by ring]
    exact Dvd.dvd.mul_left hV Bt
  have hcoef : ∀ i, i ≤ p → (At * Θ).coeff i = Bt.coeff i := by
    intro i hi
    have h1 := (Polynomial.X_pow_dvd_iff.mp hdiv) i (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h1
  have hApu : A.coeff p ≠ 0 := hAp.ne_zero
  have hΘ0 : Θ.coeff 0 = 0 := by
    have h := hcoef 0 (by omega)
    rw [Polynomial.mul_coeff_zero, hAt0, hBtc 0 (by omega), Nat.sub_zero, hBp] at h
    exact (mul_eq_zero.mp h).resolve_left hApu
  have hΘi : ∀ i, 0 < i → i < p → (p : O) ∣ Θ.coeff i := by
    intro i hi1 hi2
    have h := hcoef i (by omega)
    rw [b12lok_mulcoeff, hAt0, hBtc i (by omega)] at h
    have hs : (p : O) ∣ ∑ a ∈ range i, At.coeff (a + 1) * Θ.coeff (i - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rw [hAtc (a + 1) (by omega)]
      exact Dvd.dvd.mul_right (hAi _ (by omega) (by omega)) _
    have h2 : (p : O) ∣ A.coeff p * Θ.coeff i := by
      have e : A.coeff p * Θ.coeff i = B.coeff (p - i) -
          ∑ a ∈ range i, At.coeff (a + 1) * Θ.coeff (i - (a + 1)) := by rw [← h]; ring
      rw [e]; exact dvd_sub (hBi _ (by omega)) hs
    have e2 : Θ.coeff i = u * (A.coeff p * Θ.coeff i) := by rw [← mul_assoc, hu, one_mul]
    rw [e2]; exact Dvd.dvd.mul_left h2 u
  have hΘp : (p : O) ^ 2 ∣ A.coeff p * Θ.coeff p - B.coeff 0 := by
    have h := hcoef p le_rfl
    rw [b12lok_mulcoeff, hAt0, hBtc p le_rfl, Nat.sub_self] at h
    have hs : (p : O) ^ 2 ∣ ∑ a ∈ range p, At.coeff (a + 1) * Θ.coeff (p - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rcases lt_or_eq_of_le (show a + 1 ≤ p by omega) with h1 | h1
      · rw [pow_two]
        refine mul_dvd_mul ?_ (hΘi _ (by omega) (by omega))
        rw [hAtc (a + 1) (by omega)]; exact hAi _ (by omega) (by omega)
      · rw [h1, Nat.sub_self, hΘ0, mul_zero]; exact dvd_zero _
    have e : A.coeff p * Θ.coeff p - B.coeff 0 =
        -(∑ a ∈ range p, At.coeff (a + 1) * Θ.coeff (p - (a + 1))) := by rw [← h]; ring
    rw [e]; exact (dvd_neg).mpr hs
  have hne : ¬ Polynomial.X ^ (p + 1) ∣ Θ := by
    intro hX
    have h0 := (Polynomial.X_pow_dvd_iff.mp hX) p (by omega)
    rw [h0, mul_zero, zero_sub] at hΘp
    apply hnu
    have h1 : (p : O) ∣ B.coeff 0 :=
      (dvd_neg).mp ((dvd_pow_self (p : O) two_ne_zero).trans hΘp)
    exact isUnit_of_dvd_unit h1 hB0
  have hq1 := b12lok_quot p 1 le_rfl (la ^ 2) 0 4 b2p (2 * b4p) b6p
    (Polynomial.X * (Polynomial.C 4 + Polynomial.C b2 * Polynomial.X +
      Polynomial.C (2 * b4) * Polynomial.X ^ 2 + Polynomial.C b6 * Polynomial.X ^ 3))
    Bt At Θ (by rw [hAt0]; exact hApu) hdiv (by rw [pow_one]; exact dvd_mul_right _ _)
    (by linear_combination hrefl)
  have hD : Polynomial.X ^ (p + 1) ∣ Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
      Polynomial.C (la ^ 2) * Θ * F2.comp Θ := by
    have hC4 : Polynomial.C i4 * Polynomial.C 4 = (1 : Polynomial O) := by
      rw [← Polynomial.C_mul, mul_comm, hi4, Polynomial.C_1]
    have e : Polynomial.X * F * (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * Θ * F2.comp Θ = Polynomial.C i4 *
        (Polynomial.X * (Polynomial.C 4 + Polynomial.C b2 * Polynomial.X +
          Polynomial.C (2 * b4) * Polynomial.X ^ 2 + Polynomial.C b6 * Polynomial.X ^ 3) *
          (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * (Polynomial.C 0 + Polynomial.C 4 * Θ + Polynomial.C b2p * Θ ^ 2 +
          Polynomial.C (2 * b4p) * Θ ^ 3 + Polynomial.C b6p * Θ ^ 4)) := by
      rw [hF, hF2]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        Polynomial.one_comp, Polynomial.pow_comp]
      simp only [Polynomial.C_mul, Polynomial.C_0]
      linear_combination (-(Polynomial.X * (Polynomial.derivative Θ) ^ 2 -
        Polynomial.C (la ^ 2) * Θ)) * hC4
    rw [e]; exact Dvd.dvd.mul_left hq1 _
  have hF0 : F.coeff 0 = 1 := by rw [hF]; simp
  have hF20 : F2.coeff 0 = 1 := by rw [hF2]; simp
  have hL := b12lok_L1_2 p hp5 m hm hloc hnu F hF0 G hG0 hG F2 hF20 G2 hG20 hG2 la lb hll Θ hΘ0
    hΘi hne hD
  have e : (PowerSeries.coeff m G) ^ 2 * A.coeff p - B.coeff 0 * lb ^ 2 =
      A.coeff p * ((PowerSeries.coeff m G) ^ 2 - Θ.coeff p * lb ^ 2) +
        lb ^ 2 * (A.coeff p * Θ.coeff p - B.coeff 0) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hL _) (Dvd.dvd.mul_left hΘp _)
end OMA.B12lok
end
section
namespace OMA.B12lok
open Finset
theorem b12lok_L2K2 {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [Field K] [CharZero K]
    (ι : O →+* K) (hinj : Function.Injective ι)
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : Polynomial O) (q0 : O) (hq0 : q.coeff 0 = q0) (hq0u : IsUnit q0)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C q0) (q2 : Polynomial O)
    (la lb : O) (hll : la * lb = p)
    (r0 : O) (hr0 : IsUnit (q2.eval r0))
    (R : Polynomial O) (hR0 : R.coeff 0 = r0) (hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i)
    (hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q2.comp R) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * q2.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
  have hpN : p - 1 = N := by omega
  rw [hpN]
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpO : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → O, cc = fun j => PowerSeries.coeff j H := ⟨_, rfl⟩
  have hcc0 : cc 0 = 1 := by
    rw [hcc]; show PowerSeries.coeff 0 H = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0]
  obtain ⟨Ht, hHt⟩ : ∃ Ht : Polynomial O,
      Ht = ∑ j ∈ range (N + 1), Polynomial.C (cc j) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hHq : Polynomial.X ^ p ∣ Ht ^ 2 * q - Polynomial.C q0 := by
    rw [hN, hHt, hcc]; exact b12lok_trunc H q q0 N hH
  have hHt0 : Ht.coeff 0 = 1 := by rw [hHt, b12lok_sumX_coeff, if_pos (by omega), hcc0]
  obtain ⟨w, hw⟩ : ∃ w : O, q2.eval r0 * w = 1 := by
    obtain ⟨v, hv⟩ := hr0; exact ⟨↑v⁻¹, by rw [← hv, Units.mul_inv]⟩
  obtain ⟨v2, hv2⟩ : ∃ v : O, 2 * v = 1 := by
    have h2 := b12lok_natUnit p hloc hnu 2 (by
      intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
    obtain ⟨v, hv⟩ := h2
    exact ⟨↑v⁻¹, by rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, ← hv, Units.mul_inv]⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs : Polynomial O,
      Qs = Polynomial.C w * q2.comp (Polynomial.X + Polynomial.C r0) := ⟨_, rfl⟩
  have hQs0 : Qs.coeff 0 = 1 := by
    rw [hQs, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [mul_comm, hw]
  obtain ⟨Φ, hΦ0, hΦ⟩ := b12lok_sqrtinv Qs hQs0 v2 hv2 N
  rw [← hN] at hΦ
  obtain ⟨S, hS⟩ : ∃ S : Polynomial O, S = R - Polynomial.C r0 := ⟨_, rfl⟩
  have hS0 : S.coeff 0 = 0 := by
    rw [hS, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hR0, sub_self]
  have hXS : Polynomial.X ∣ S := Polynomial.X_dvd_iff.mpr hS0
  have hSi : ∀ i, 0 < i → S.coeff i = R.coeff i := by
    intro i hi; rw [hS, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
  have hSi' : ∀ i, 0 < i → i < p → (p : O) ∣ S.coeff i := by
    intro i h1 h2; rw [hSi i h1]; exact hRi i h1 h2
  have hΦS : Polynomial.X ^ p ∣ (Φ.comp S) ^ 2 * (Polynomial.C w * q2.comp R) - 1 := by
    have h1 := b12lok_comp_dvd hΦ hXS
    have e : (Φ ^ 2 * Qs - 1).comp S = (Φ.comp S) ^ 2 * (Polynomial.C w * q2.comp R) - 1 := by
      rw [hQs, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.one_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, hS, sub_add_cancel]
    rwa [e] at h1
  obtain ⟨f, hf⟩ : ∃ f : Polynomial O, f = Polynomial.derivative R * Φ.comp S := ⟨_, rfl⟩
  have hwC : Polynomial.C (q2.eval r0) * Polynomial.C w = (1 : Polynomial O) := by
    rw [← Polynomial.C_mul, hw, Polynomial.C_1]
  have hq0ne : q.coeff 0 ≠ 0 := by rw [hq0]; exact hq0u.ne_zero
  have hf2 : Polynomial.X ^ p ∣ f ^ 2 * Polynomial.C q0 -
      Polynomial.C (la ^ 2 * q2.eval r0) * Ht ^ 2 := by
    have hall : Polynomial.X ^ p ∣ q * (f ^ 2 * Polynomial.C q0 -
        Polynomial.C (la ^ 2 * q2.eval r0) * Ht ^ 2) := by
      have e : q * (f ^ 2 * Polynomial.C q0 - Polynomial.C (la ^ 2 * q2.eval r0) * Ht ^ 2) =
          Polynomial.C q0 * (Φ.comp S) ^ 2 * ((Polynomial.derivative R) ^ 2 * q -
            Polynomial.C (la ^ 2) * q2.comp R) +
          Polynomial.C (la ^ 2 * q0 * q2.eval r0) *
            ((Φ.comp S) ^ 2 * (Polynomial.C w * q2.comp R) - 1) -
          Polynomial.C (la ^ 2 * q2.eval r0) * (Ht ^ 2 * q - Polynomial.C q0) := by
        rw [hf]
        simp only [Polynomial.C_mul]
        linear_combination (-(Polynomial.C q0 * Polynomial.C (la ^ 2) * (Φ.comp S) ^ 2 *
          q2.comp R)) * hwC
      rw [e]
      exact dvd_sub (dvd_add (Dvd.dvd.mul_left hD _) (Dvd.dvd.mul_left hΦS _))
        (Dvd.dvd.mul_left hHq _)
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_left p ?_ hall
    intro hX; exact hq0ne (Polynomial.X_dvd_iff.mp hX)
  obtain ⟨a, ha⟩ : ∃ a : O, a = R.coeff 1 := ⟨_, rfl⟩
  have hf0 : f.coeff 0 = a := by
    rw [hf, Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero (Φ.comp S),
      Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero S, hS0,
      ← Polynomial.coeff_zero_eq_eval_zero, hΦ0, Polynomial.coeff_derivative, ha]
    simp
  have hc2 : a ^ 2 * q0 = la ^ 2 * q2.eval r0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp hf2) 0 (by omega)
    simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, sq,
      hf0, hHt0] at h1
    linear_combination h1
  have hla0 : la ≠ 0 := by intro h; rw [h, zero_mul] at hll; exact hpO hll.symm
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at hc2
    have h1 : la ^ 2 * q2.eval r0 = 0 := by rw [← hc2]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hla0 (pow_eq_zero_iff (by norm_num) |>.mp h2)
    · exact hr0.ne_zero h2
  have hfa : Polynomial.X ^ p ∣ f - Polynomial.C a * Ht := by
    have h1 : Polynomial.X ^ p ∣ (f - Polynomial.C a * Ht) * (f + Polynomial.C a * Ht) := by
      obtain ⟨z, hz⟩ := hq0u
      have hzz : Polynomial.C (↑z⁻¹ : O) * Polynomial.C q0 = (1 : Polynomial O) := by
        rw [← Polynomial.C_mul, ← hz, Units.inv_mul, Polynomial.C_1]
      have e : (f - Polynomial.C a * Ht) * (f + Polynomial.C a * Ht) =
          Polynomial.C (↑z⁻¹ : O) * (f ^ 2 * Polynomial.C q0 -
            Polynomial.C (la ^ 2 * q2.eval r0) * Ht ^ 2) := by
        rw [← hc2]
        simp only [Polynomial.C_mul, Polynomial.C_pow]
        linear_combination (-(f ^ 2 - Polynomial.C a ^ 2 * Ht ^ 2)) * hzz
      rw [e]; exact Dvd.dvd.mul_left hf2 _
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_right p ?_ h1
    intro hX
    have h2 := Polynomial.X_dvd_iff.mp hX
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hf0, hHt0, mul_one] at h2
    have h3 : (2 : O) * a = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact two_ne_zero h4
    · exact ha0 h4
  obtain ⟨l2, hl2⟩ : ∃ l2 : Polynomial K, l2 = Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (ι (Φ.coeff j) / ((j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1 : Polynomial K, l1 = Polynomial.X * ∑ j ∈ range (N + 1),
      Polynomial.C (ι (cc j) / ((j : K) + 1)) * Polynomial.X ^ j := ⟨_, rfl⟩
  have hA2 : Polynomial.X ^ p ∣ Polynomial.derivative l2 - Φ.map ι := by
    rw [hl2, hN]
    exact b12lok_antider N (fun j => ι (Φ.coeff j)) (Φ.map ι)
      (fun j _ => Polynomial.coeff_map _ _)
  have hA1 : Polynomial.X ^ p ∣ Polynomial.derivative l1 - Ht.map ι := by
    rw [hl1, hN]
    exact b12lok_antider N (fun j => ι (cc j)) (Ht.map ι)
      (fun j hj => by rw [Polynomial.coeff_map, hHt, b12lok_sumX_coeff, if_pos hj])
  obtain ⟨Sk, hSk⟩ : ∃ Sk : Polynomial K, Sk = S.map ι := ⟨_, rfl⟩
  have hSk0 : Sk.coeff 0 = 0 := by rw [hSk, Polynomial.coeff_map, hS0, map_zero]
  have hXSk : Polynomial.X ∣ Sk := Polynomial.X_dvd_iff.mpr hSk0
  have hdSk : Polynomial.derivative Sk = (Polynomial.derivative R).map ι := by
    rw [hSk, hS, Polynomial.derivative_map, Polynomial.derivative_sub, Polynomial.derivative_C,
      sub_zero]
  have hfK : Polynomial.X ^ p ∣ (f - Polynomial.C a * Ht).map ι := by
    have h1 := Polynomial.map_dvd ι hfa
    rwa [Polynomial.map_pow, Polynomial.map_X] at h1
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Polynomial K, Dp = l2.comp Sk - Polynomial.C (ι a) * l1 := ⟨_, rfl⟩
  have hDd : Polynomial.X ^ p ∣ Polynomial.derivative Dp := by
    have e : Polynomial.derivative Dp =
        (Polynomial.derivative l2 - Φ.map ι).comp Sk * Polynomial.derivative Sk -
          Polynomial.C (ι a) * (Polynomial.derivative l1 - Ht.map ι) +
          (f - Polynomial.C a * Ht).map ι := by
      rw [hDp, hf]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_comp,
        Polynomial.derivative_C_mul, Polynomial.sub_comp, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_comp]
      rw [← hSk, ← hdSk]
      ring
    rw [e]
    exact dvd_add (dvd_sub (Dvd.dvd.mul_right (b12lok_comp_dvd hA2 hXSk) _)
      (Dvd.dvd.mul_left hA1 _)) hfK
  have hDp0 : Dp.coeff 0 = 0 := by
    rw [hDp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, b12lok_compcoeff l2 Sk hSk0 0, hl1, hl2]
    simp
  have hDp1 := (Polynomial.X_pow_dvd_iff.mp (b12lok_integ p Dp hDp0 hDd)) p (by omega)
  rw [hDp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_zero] at hDp1
  have hl1p : l1.coeff p = ι (cc N) / (p : K) := by
    rw [hl1, hN, Polynomial.coeff_X_mul, b12lok_sumX_coeff, if_pos (by omega)]
    push_cast; ring
  have hl2c : ∀ k, k < N + 1 → l2.coeff (k + 1) = ι (Φ.coeff k) / ((k : K) + 1) := by
    intro k hk; rw [hl2, Polynomial.coeff_X_mul, b12lok_sumX_coeff, if_pos hk]
  have hl20 : l2.coeff 0 = 0 := by rw [hl2, Polynomial.coeff_X_mul_zero]
  have hl21 : l2.coeff 1 = 1 := by
    have h1 := hl2c 0 (by omega)
    simp only [hΦ0, map_one, Nat.cast_zero, zero_add, div_one] at h1
    exact h1
  have hSkp : ∀ k, (Sk ^ k).coeff p = ι ((S ^ k).coeff p) := by
    intro k; rw [hSk, ← Polynomial.map_pow, Polynomial.coeff_map]
  rw [b12lok_compcoeff l2 Sk hSk0 p, hl1p] at hDp1
  simp only [hSkp] at hDp1
  have e : p + 1 = (p - 1) + 1 + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_range_succ'] at hDp1
  simp only [hl20, hl21, zero_add, zero_mul, add_zero, one_mul, pow_one] at hDp1
  obtain ⟨Z, hZ⟩ := b12lok_sumint2 ι ((p : O) ^ 2) (range (p - 1))
    (fun i => l2.coeff (i + 1 + 1) * ι ((S ^ (i + 1 + 1)).coeff p)) (fun i hi => by
      rw [Finset.mem_range] at hi
      beta_reduce
      obtain ⟨w, hw⟩ := b12lok_powcoeff p S hS0 hSi' (i + 1 + 1) (by omega)
      rw [hw, hl2c (i + 1) (by omega)]
      rcases lt_or_eq_of_le (show i + 1 + 1 ≤ p by omega) with h | h
      · have hu : IsUnit ((i + 1 + 1 : ℕ) : O) := b12lok_natUnit p hloc hnu _ (by
          intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
        obtain ⟨y, hy⟩ := b12lok_term1 ι (Φ.coeff (i + 1)) _ hu
        have e1 : ((i + 1 : ℕ) : K) + 1 = ((i + 1 + 1 : ℕ) : K) := by push_cast; ring
        rw [e1, hy, ← map_mul]
        exact ⟨y * (p : O) ^ i * w, by congr 1; ring⟩
      · have e1 : ((i + 1 : ℕ) : K) + 1 = (p : K) := by rw [← h]; push_cast; ring
        obtain ⟨j, hj⟩ : ∃ j, p = j + 3 := ⟨p - 3, by omega⟩
        have e2 : ι (Φ.coeff (i + 1)) / (((i + 1 : ℕ) : K) + 1) * ι ((p : O) ^ (i + 1 + 1) * w) =
            ι (Φ.coeff (i + 1)) * ι ((p : O) ^ (i + 1) * w) := by
          rw [e1, show (p : O) ^ (i + 1 + 1) * w = (p : O) * ((p : O) ^ (i + 1) * w) by ring,
            map_mul ι (p : O), map_natCast, ← mul_assoc, div_mul_cancel₀ _ hpK]
        rw [e2, ← map_mul]
        exact ⟨Φ.coeff (i + 1) * (p : O) ^ j * w, by
          congr 1; rw [show i + 1 = j + 2 by omega]; ring⟩)
  beta_reduce at hZ
  rw [hZ] at hDp1
  have hSp : S.coeff p = R.coeff p := hSi p (by omega)
  rw [hSp] at hDp1
  have hdiv : (p : K) * (ι a * (ι (cc N) / (p : K))) = ι a * ι (cc N) := by field_simp
  have hO : (p : O) * (R.coeff p + (p : O) ^ 2 * Z) = a * cc N := by
    apply hinj
    have h1 : (p : K) * (ι ((p : O) ^ 2 * Z) + ι (R.coeff p)) = ι a * ι (cc N) := by
      linear_combination (p : K) * hDp1 + hdiv
    simp only [map_mul, map_add, map_pow, map_natCast] at h1 ⊢
    linear_combination h1
  have hccN : cc N = PowerSeries.coeff N H := by rw [hcc]
  rw [hccN] at hO
  have h1 : (p : O) ^ 2 * ((PowerSeries.coeff N H) ^ 2 * q2.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2) = (p : O) ^ 2 * (lb ^ 2 * q0 * Z *
        (2 * R.coeff p + (p : O) ^ 2 * Z) * (p : O) ^ 2) := by
    linear_combination (-(lb ^ 2 * (PowerSeries.coeff N H) ^ 2)) * hc2 +
      (-((PowerSeries.coeff N H) ^ 2 * q2.eval r0 * ((p : O) + la * lb))) * hll +
      (-(lb ^ 2 * q0 * (a * PowerSeries.coeff N H + (p : O) * (R.coeff p + (p : O) ^ 2 * Z)))) * hO
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 hpO) h1
  rw [h2]
  exact Dvd.intro_left _ rfl
theorem b12lok_L2_2 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (q : Polynomial O) (q0 : O) (hq0 : q.coeff 0 = q0) (hq0u : IsUnit q0)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C q0) (q2 : Polynomial O)
    (la lb : O) (hll : la * lb = p)
    (r0 : O) (hr0 : IsUnit (q2.eval r0))
    (R : Polynomial O) (hR0 : R.coeff 0 = r0) (hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i)
    (hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q2.comp R) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * q2.eval r0 -
      q0 * (R.coeff p) ^ 2 * lb ^ 2 :=
  b12lok_L2K2 (algebraMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
    p hp5 hloc hnu q q0 hq0 hq0u H hH0 hH q2 la lb hll r0 hr0 R hR0 hRi hD
theorem b12lok_L2app2 {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (b2 b4 b6 : O) (q : Polynomial O)
    (hq : q = 4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6)
    (t0 : O) (ht0 : IsUnit t0) (hb6 : b6 = t0 ^ 2)
    (H : PowerSeries O) (hH0 : PowerSeries.constantCoeff H = 1)
    (hH : H ^ 2 * (q : PowerSeries O) = PowerSeries.C b6)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (A B : Polynomial O) (hAdeg : A.natDegree ≤ p) (hAp : IsUnit (A.coeff p))
    (hAi : ∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i)
    (hBdeg : B.natDegree ≤ p - 1) (hB0 : IsUnit (B.coeff 0))
    (hBi : ∀ i, 0 < i → (p : O) ∣ B.coeff i)
    (b2p b4p b6p : O)
    (hDGL : (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 * q =
      Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2p * A ^ 2 * B ^ 2 +
        Polynomial.C (2 * b4p) * A * B ^ 3 + Polynomial.C b6p * B ^ 4))
    (qh : O) (hqh : qh = 4 * A.coeff 0 ^ 3 + b2p * A.coeff 0 ^ 2 * B.coeff 0 +
      2 * b4p * A.coeff 0 * B.coeff 0 ^ 2 + b6p * B.coeff 0 ^ 3) (hqhu : IsUnit qh) :
    (p : O) ^ 2 ∣ (PowerSeries.coeff (p - 1) H) ^ 2 * qh -
      b6 * (A.coeff p) ^ 2 * B.coeff 0 * lb ^ 2 := by
  have h4 : (Polynomial.C (4 : O)) = 4 := map_ofNat Polynomial.C 4
  obtain ⟨q2, hq2⟩ : ∃ q2 : Polynomial O, q2 = 4 * Polynomial.X ^ 3 + Polynomial.C b2p * Polynomial.X ^ 2 +
      Polynomial.C (2 * b4p) * Polynomial.X + Polynomial.C b6p := ⟨_, rfl⟩
  have hBp : B.coeff p = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨u, hu⟩ : ∃ u : O, u * B.coeff 0 = 1 := by
    obtain ⟨v, hv⟩ := hB0; exact ⟨↑v⁻¹, by rw [← hv, Units.inv_mul]⟩
  obtain ⟨V, hV⟩ := b12lok_inv B u hu p
  obtain ⟨R, hR⟩ : ∃ R : Polynomial O, R = A * V := ⟨_, rfl⟩
  have hdiv : Polynomial.X ^ (p + 1) ∣ B * R - A := by
    rw [hR, show B * (A * V) - A = A * (B * V - 1) by ring]
    exact Dvd.dvd.mul_left hV A
  have hcoef : ∀ i, i ≤ p → (B * R).coeff i = A.coeff i := by
    intro i hi
    have h1 := (Polynomial.X_pow_dvd_iff.mp hdiv) i (by omega)
    rwa [Polynomial.coeff_sub, sub_eq_zero] at h1
  have hR0 : R.coeff 0 = u * A.coeff 0 := by
    have h := hcoef 0 (by omega)
    rw [Polynomial.mul_coeff_zero] at h
    rw [← h, ← mul_assoc, hu, one_mul]
  have hRi : ∀ i, 0 < i → i < p → (p : O) ∣ R.coeff i := by
    intro i hi1 hi2
    have h := hcoef i (by omega)
    rw [b12lok_mulcoeff] at h
    have hs : (p : O) ∣ ∑ a ∈ range i, B.coeff (a + 1) * R.coeff (i - (a + 1)) :=
      Finset.dvd_sum (fun a _ => Dvd.dvd.mul_right (hBi _ (by omega)) _)
    have h2 : (p : O) ∣ B.coeff 0 * R.coeff i := by
      have e : B.coeff 0 * R.coeff i = A.coeff i -
          ∑ a ∈ range i, B.coeff (a + 1) * R.coeff (i - (a + 1)) := by rw [← h]; ring
      rw [e]; exact dvd_sub (hAi _ hi1 hi2) hs
    have e2 : R.coeff i = u * (B.coeff 0 * R.coeff i) := by rw [← mul_assoc, hu, one_mul]
    rw [e2]; exact Dvd.dvd.mul_left h2 u
  have hRp : (p : O) ^ 2 ∣ B.coeff 0 * R.coeff p - A.coeff p := by
    have h := hcoef p le_rfl
    rw [b12lok_mulcoeff] at h
    have hs : (p : O) ^ 2 ∣ ∑ a ∈ range p, B.coeff (a + 1) * R.coeff (p - (a + 1)) := by
      refine Finset.dvd_sum (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rcases lt_or_eq_of_le (show a + 1 ≤ p by omega) with h1 | h1
      · rw [pow_two]
        exact mul_dvd_mul (hBi _ (by omega)) (hRi _ (by omega) (by omega))
      · rw [h1, hBp, zero_mul]; exact dvd_zero _
    have e : B.coeff 0 * R.coeff p - A.coeff p =
        -(∑ a ∈ range p, B.coeff (a + 1) * R.coeff (p - (a + 1))) := by rw [← h]; ring
    rw [e]; exact (dvd_neg).mpr hs
  have hq1 := b12lok_quot p 0 (by norm_num) (la ^ 2) b6p (2 * b4p) b2p 4 0 q A B R hB0.ne_zero
    hdiv (by rw [pow_zero]; exact one_dvd _) (by
      rw [h4, Polynomial.C_0]
      linear_combination hDGL)
  have hD : Polynomial.X ^ p ∣ (Polynomial.derivative R) ^ 2 * q -
      Polynomial.C (la ^ 2) * q2.comp R := by
    have e : (Polynomial.derivative R) ^ 2 * q - Polynomial.C (la ^ 2) * q2.comp R =
        q * (Polynomial.derivative R) ^ 2 - Polynomial.C (la ^ 2) * (Polynomial.C b6p +
          Polynomial.C (2 * b4p) * R + Polynomial.C b2p * R ^ 2 + Polynomial.C 4 * R ^ 3 +
          Polynomial.C 0 * R ^ 4) := by
      rw [hq2, ← h4]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.C_0]
      ring
    rw [e]; exact hq1
  have hev : q2.eval (u * A.coeff 0) = 4 * (u * A.coeff 0) ^ 3 + b2p * (u * A.coeff 0) ^ 2 +
      2 * b4p * (u * A.coeff 0) + b6p := by
    rw [hq2, ← h4]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    try ring
  have hqr : qh = B.coeff 0 ^ 3 * q2.eval (u * A.coeff 0) := by
    rw [hev, hqh]
    linear_combination (-(4 * A.coeff 0 ^ 3 * (1 + u * B.coeff 0 + (u * B.coeff 0) ^ 2) +
      b2p * A.coeff 0 ^ 2 * B.coeff 0 * (1 + u * B.coeff 0) + 2 * b4p * A.coeff 0 * B.coeff 0 ^ 2)) * hu
  have hr0u : IsUnit (q2.eval (u * A.coeff 0)) := by
    rw [hqr] at hqhu; exact isUnit_of_mul_isUnit_right hqhu
  have hq0 : q.coeff 0 = b6 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hq, ← h4]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hb6u : IsUnit b6 := by rw [hb6]; exact ht0.pow 2
  have hL := b12lok_L2_2 p hp5 hloc hnu q b6 hq0 hb6u H hH0 hH q2 la lb hll (u * A.coeff 0) hr0u R
    hR0 hRi hD
  have e : (PowerSeries.coeff (p - 1) H) ^ 2 * qh - b6 * (A.coeff p) ^ 2 * B.coeff 0 * lb ^ 2 =
      B.coeff 0 ^ 3 * ((PowerSeries.coeff (p - 1) H) ^ 2 * q2.eval (u * A.coeff 0) -
        b6 * (R.coeff p) ^ 2 * lb ^ 2) +
      b6 * lb ^ 2 * B.coeff 0 * (B.coeff 0 * R.coeff p + A.coeff p) *
        (B.coeff 0 * R.coeff p - A.coeff p) := by
    rw [hqr]; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hL _) (Dvd.dvd.mul_left hRp _)
end OMA.B12lok
end
section
namespace OMA.B12e3
open OMA.B12e
theorem b12e3_case5 (m0 n0 : ℤ) (p : ℕ) (h : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ)) :
    ((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4 → p % 5 = 2) ∧
    ((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3 → p % 5 = 3) ∧
    ((m0 - n0) % 5 = 0 → p % 5 = 0) := by
  obtain ⟨a, r, hjr, hr0, hr5, hmod⟩ : ∃ a r : ℤ, m0 - n0 = r + 5 * a ∧ 0 ≤ r ∧ r < 5 ∧
      (m0 - n0) % 5 = r :=
    ⟨(m0 - n0) / 5, (m0 - n0) % 5, by omega, by omega, by omega, rfl⟩
  have hp' : 4 * (p : ℤ) = 3 * r ^ 2 + 5 * ((m0 + n0) ^ 2 + 15 * a ^ 2 + 6 * a * r) := by
    rw [← h]
    linear_combination (3 * (m0 - n0) + 3 * r + 15 * a) * hjr
  obtain ⟨W, hW⟩ : ∃ W : ℤ, 4 * (p : ℤ) = 3 * r ^ 2 + 5 * W := ⟨_, hp'⟩
  rw [hmod]
  clear hp' hjr hmod h
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;> interval_cases r <;>
    (norm_num at hW; omega)
theorem b12e3_core {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (zp tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1)
    (hb4p : b4p = -(tp * (1 - tp))) (hb6p : b6p = tp ^ 2)
    (la lb : O) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2p * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4p) * A * B ^ 3 + Polynomial.C b6p * B ^ 4) ∧
      A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t)
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) * (z ^ p - zp)
      + (p : O) * z ^ p * ∑ n ∈ Finset.range p, th n * z ^ n) :
    (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 6 - lb ^ 6 ∧
    (p : O) ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2 ∧
    (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by omega
  have hk' : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0 := by
    linear_combination hk
  have hzu : IsUnit z := b12e_zunit k t10 z hk' ht10 hz
  have htu : IsUnit t := by rw [ht]; exact hzu.neg
  have hb6u : IsUnit b6 := by rw [hb6]; exact htu.pow 2
  have h2 : 2 * (5 * t10) = 1 := by linear_combination ht10
  have hi4 : 4 * (5 * t10) ^ 2 = 1 := by linear_combination (2 * (5 * t10) + 1) * h2
  have h5 : IsUnit (5 : O) := IsUnit.of_mul_eq_one (2 * t10) (by linear_combination ht10)
  obtain ⟨A, Bq, ⟨hAdeg, hAp, hAi, hBdeg, hB0, hBi⟩, hDGL, hA0, hAt⟩ := hglob
  obtain ⟨G, hG0, hG⟩ := b12br_sqrt_exists ((5 * t10) ^ 2) hi4
    (1 + PowerSeries.C ((5 * t10) ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
      + PowerSeries.C ((5 * t10) * (z * (1 + z))) * PowerSeries.X ^ 2
      + PowerSeries.C ((5 * t10) ^ 2 * z ^ 2) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hFQ : ((1 + Polynomial.C ((5 * t10) ^ 2 * b2) * Polynomial.X
      + Polynomial.C (2 * (5 * t10) ^ 2 * b4) * Polynomial.X ^ 2
      + Polynomial.C ((5 * t10) ^ 2 * b6) * Polynomial.X ^ 3 : Polynomial O) : PowerSeries O)
      = 1 + PowerSeries.C ((5 * t10) ^ 2 * (1 + 6 * z + z ^ 2)) * PowerSeries.X
        + PowerSeries.C ((5 * t10) * (z * (1 + z))) * PowerSeries.X ^ 2
        + PowerSeries.C ((5 * t10) ^ 2 * z ^ 2) * PowerSeries.X ^ 3 := by
    have e1 : (5 * t10) ^ 2 * b2 = (5 * t10) ^ 2 * (1 + 6 * z + z ^ 2) := by rw [hb2, ht]; ring
    have e2 : 2 * (5 * t10) ^ 2 * b4 = (5 * t10) * (z * (1 + z)) := by
      rw [hb4, ht]
      linear_combination ((5 * t10) * z * (1 + z)) * h2
    have e3 : (5 * t10) ^ 2 * b6 = (5 * t10) ^ 2 * z ^ 2 := by rw [hb6, ht]; ring
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one]
    rw [e1, e2, e3]
  obtain ⟨G2, hG20, hG2⟩ := b12br_sqrt_exists ((5 * t10) ^ 2) hi4
    (1 + PowerSeries.C ((5 * t10) ^ 2 * b2p) * PowerSeries.X
      + PowerSeries.C (2 * (5 * t10) ^ 2 * b4p) * PowerSeries.X ^ 2
      + PowerSeries.C ((5 * t10) ^ 2 * b6p) * PowerSeries.X ^ 3)
    (by simp [PowerSeries.constantCoeff_X])
  have hFQ2 : ((1 + Polynomial.C ((5 * t10) ^ 2 * b2p) * Polynomial.X
      + Polynomial.C (2 * (5 * t10) ^ 2 * b4p) * Polynomial.X ^ 2
      + Polynomial.C ((5 * t10) ^ 2 * b6p) * Polynomial.X ^ 3 : Polynomial O) : PowerSeries O)
      = 1 + PowerSeries.C ((5 * t10) ^ 2 * b2p) * PowerSeries.X
        + PowerSeries.C (2 * (5 * t10) ^ 2 * b4p) * PowerSeries.X ^ 2
        + PowerSeries.C ((5 * t10) ^ 2 * b6p) * PowerSeries.X ^ 3 := by
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one]
  have hL1 := OMA.B12lok.b12lok_L1app2 p hp5 m hm hloc hnu b2 b4 b6 b2p b4p b6p ((5 * t10) ^ 2) hi4
    _ rfl _ rfl G hG0 (by rw [hFQ]; exact hG) _ rfl G2 hG20 (by rw [hFQ2]; exact hG2) la lb hll hlb
    A Bq hAdeg hAp hAi hBdeg hB0 hBi hDGL
  obtain ⟨ib6, hib6⟩ := hb6u.exists_left_inv
  have hqc : ((4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2
      + Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6 : Polynomial O) : PowerSeries O)
      = 4 * PowerSeries.X ^ 3 + PowerSeries.C b2 * PowerSeries.X ^ 2
        + PowerSeries.C (2 * b4) * PowerSeries.X + PowerSeries.C b6 := by
    have h4C : (4 : Polynomial O) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
    rw [h4C]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
      Polynomial.coe_X]
    rw [show (PowerSeries.C (4 : O)) = 4 from map_ofNat _ 4]
  obtain ⟨H, hH0, hH⟩ := b12br_sqrt_exists ((5 * t10) ^ 2) hi4
    (PowerSeries.C ib6 * (4 * PowerSeries.X ^ 3 + PowerSeries.C b2 * PowerSeries.X ^ 2
        + PowerSeries.C (2 * b4) * PowerSeries.X + PowerSeries.C b6))
    (by simp [PowerSeries.constantCoeff_X, hib6])
  have hHq : H ^ 2 * ((4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2
      + Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6 : Polynomial O) : PowerSeries O)
      = PowerSeries.C b6 := by
    rw [hqc]
    have hCC : PowerSeries.C ib6 * PowerSeries.C b6 = (1 : PowerSeries O) := by
      rw [← map_mul, hib6, map_one]
    linear_combination (PowerSeries.C b6) * hH - (H ^ 2 * (4 * PowerSeries.X ^ 3
      + PowerSeries.C b2 * PowerSeries.X ^ 2 + PowerSeries.C (2 * b4) * PowerSeries.X
      + PowerSeries.C b6)) * hCC
  have hK0 : PowerSeries.constantCoeff (PowerSeries.rescale z H) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hH0]
  have hK : (PowerSeries.rescale z H) ^ 2 * (1 + PowerSeries.C (2 * (1 + z)) * PowerSeries.X
      + PowerSeries.C (z ^ 2 + 6 * z + 1) * PowerSeries.X ^ 2
      + PowerSeries.C (4 * z) * PowerSeries.X ^ 3) = 1 := by
    have h := congrArg (PowerSeries.rescale z) hHq
    rw [hqc, hb2, hb4, hb6, ht] at h
    simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_one, map_ofNat,
      PowerSeries.rescale_X, b12e_rescale_C] at h
    have hCz : PowerSeries.C ib6 * PowerSeries.C z ^ 2 = (1 : PowerSeries O) := by
      have h' := congrArg PowerSeries.C hib6
      rw [hb6, ht] at h'
      simp only [map_mul, map_pow, map_neg, map_one] at h'
      linear_combination h'
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    linear_combination (PowerSeries.C ib6) * h - ((PowerSeries.rescale z H) ^ 2 *
      (1 + 2 * (1 + PowerSeries.C z) * PowerSeries.X
        + (PowerSeries.C z ^ 2 + 6 * PowerSeries.C z + 1) * PowerSeries.X ^ 2
        + 4 * PowerSeries.C z * PowerSeries.X ^ 3) - 1) * hCz
  obtain ⟨hbr1, hbr2⟩ := b12e_bridges p m hp (by omega) hm (O ⧸ Ideal.span {(p : O) ^ 2})
    (Ideal.Quotient.mk _) (fun x => Ideal.Quotient.eq_zero_iff_dvd _ _) u th hu0 hu1 hur hth0
    hth1 hrel (5 * t10) z h2 G hG0 hG (PowerSeries.rescale z H) hK0 hK
  rw [PowerSeries.coeff_rescale] at hbr2
  obtain ⟨F, hF⟩ : ∃ F : O, F = ∑ n ∈ Finset.range p, u n * z ^ n := ⟨_, rfl⟩
  obtain ⟨Th, hTh⟩ : ∃ Th : O, Th = ∑ n ∈ Finset.range p, th n * z ^ n := ⟨_, rfl⟩
  rw [← hF, ← hTh] at hbr1 hbr2 hM
  rw [← hF]
  obtain ⟨g, hg⟩ : ∃ g : O, g = PowerSeries.coeff m G := ⟨_, rfl⟩
  obtain ⟨Hc, hHc⟩ : ∃ Hc : O, Hc = PowerSeries.coeff (p - 1) H := ⟨_, rfl⟩
  rw [← hg] at hL1 hbr1
  rw [← hHc] at hbr2
  have hpp : (p : O) ∣ (p : O) ^ 2 := dvd_pow_self _ two_ne_zero
  have hgF : (p : O) ∣ g - F := by
    obtain ⟨c, hc⟩ := hbr1
    exact b12e_dvd_cancel _ 5 _ h5 ⟨(p : O) * c - 2 * Th, by linear_combination hc⟩
  have hgu : IsUnit g := by
    rcases hloc g with h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hnu
      have h1 : (p : O) ∣ Bq.coeff 0 * lb ^ 2 := by
        obtain ⟨d, hd⟩ := hpp.trans hL1
        exact ⟨(p : O) * c ^ 2 * A.coeff p - d, by rw [hc] at hd; linear_combination -hd⟩
      exact isUnit_of_dvd_unit h1 (hB0.mul (hlb.pow 2))
  have hFu : IsUnit F := by
    rcases hloc F with h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hnu
      have h1 : (p : O) ∣ g := by
        obtain ⟨d, hd⟩ := hgF
        exact ⟨d + c, by linear_combination hd + hc⟩
      exact isUnit_of_dvd_unit h1 hgu
  have hd : (p : O) ∣ z ^ p - zp := by
    obtain ⟨Fi, hFi⟩ := hFu.exists_left_inv
    have h1 : (p : O) ∣ F * (z ^ p - zp) := by
      obtain ⟨d, hd⟩ := dvd_sub (hpp.trans hM) (dvd_mul_of_dvd_left (dvd_mul_right (p : O) (z ^ p)) Th)
      exact ⟨d, by linear_combination hd⟩
    have e : z ^ p - zp = Fi * (F * (z ^ p - zp)) := by linear_combination -(z ^ p - zp) * hFi
    rw [e]
    exact Dvd.dvd.mul_left h1 Fi
  have hzpu : IsUnit zp := by
    rcases hloc zp with h | ⟨c, hc⟩
    · exact h
    · exfalso
      apply hnu
      have h1 : (p : O) ∣ z ^ p := by
        obtain ⟨d, hd⟩ := hd
        exact ⟨d + c, by linear_combination hd + hc⟩
      exact isUnit_of_dvd_unit h1 (hzu.pow p)
  have htpu : IsUnit tp := by rw [htp]; exact hzpu.neg
  have hb6pu : IsUnit b6p := by rw [hb6p]; exact htpu.pow 2
  have hqh : 4 * A.coeff 0 ^ 3 + b2p * A.coeff 0 ^ 2 * Bq.coeff 0 +
      2 * b4p * A.coeff 0 * Bq.coeff 0 ^ 2 + b6p * Bq.coeff 0 ^ 3 = b6p * Bq.coeff 0 ^ 3 := by
    rw [hA0]; ring
  have hL2 := OMA.B12lok.b12lok_L2app2 p hp5 hloc hnu b2 b4 b6 _ rfl t htu hb6 H hH0 hHq la lb hll
    hlb A Bq hAdeg hAp hAi hBdeg hB0 hBi b2p b4p b6p hDGL _ rfl
    (by rw [hqh]; exact hb6pu.mul (hB0.pow 3))
  rw [hqh, ← hHc] at hL2
  have hL2' : (p : O) ^ 2 ∣ Hc ^ 2 * Bq.coeff 0 ^ 2 * (b6p * ib6) - A.coeff p ^ 2 * lb ^ 2 := by
    apply b12e_dvd_cancel _ (Bq.coeff 0) _ hB0
    obtain ⟨c, hc⟩ := hL2
    exact ⟨ib6 * c, by linear_combination ib6 * hc + A.coeff p ^ 2 * Bq.coeff 0 * lb ^ 2 * hib6⟩
  have hK1 := b12e_finK p g Hc (A.coeff p) (Bq.coeff 0) lb F Th (z ^ (p - 1)) (b6p * ib6) hAp hB0
    h5 hL1 hL2' hbr1 hbr2
  have hzz : z ^ (p - 1) * z = z ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  have hKz : (p : O) ^ 2 ∣ (F ^ 6 - 2 * p * F ^ 5 * Th) * zp ^ 2 - (z ^ p) ^ 2 * lb ^ 6 := by
    obtain ⟨c, hc⟩ := hK1
    have hb6z : b6 = z ^ 2 := by rw [hb6, ht]; ring
    have hb6pz : b6p = zp ^ 2 := by rw [hb6p, htp]; ring
    refine ⟨b6 * c, ?_⟩
    rw [← hb6pz, ← hzz]
    linear_combination b6 * hc - (F ^ 6 - 2 * p * F ^ 5 * Th) * b6p * hib6
      + (z ^ (p - 1)) ^ 2 * lb ^ 6 * hb6z
  obtain ⟨-, hE⟩ := b12e_finE p hloc hnu F Th (zp ^ 2) (z ^ p) zp lb (hzu.pow p) hlb hKz hM
  have h6 : (p : O) ^ 2 ∣ F ^ 6 - lb ^ 6 := by
    apply b12e_dvd_cancel _ (zp ^ 2) _ (hzpu.pow 2)
    obtain ⟨c, hc⟩ := hE
    exact ⟨c, by linear_combination hc⟩
  have htpp : t ^ p = -(z ^ p) := by
    rw [ht]
    exact Odd.neg_pow ⟨m, hm⟩ z
  have eA := b12e_evalA (p : O) (p - 1) A (by omega) (fun i hi1 hi2 => hAi i hi1 (by omega)) t
  rw [Nat.sub_add_cancel hp.one_lt.le] at eA
  obtain ⟨c1, hc1⟩ := eA
  obtain ⟨c2, hc2⟩ := b12e_evalB (p : O) Bq hBi t
  have hev : (p : O) ∣ A.coeff p * z ^ p - 1 * zp * Bq.coeff 0 :=
    ⟨c1 + zp * c2, by
      linear_combination hc1 + zp * hc2 - hAt + hA0 + A.coeff p * htpp
        - Polynomial.eval t Bq * htp⟩
  have hP := b12e_finP p g F (A.coeff p) (Bq.coeff 0) lb zp (z ^ p) zp 1 hAp hgF hL1 hev
    (one_pow 2) hd
  have h1 : (p : O) ∣ F ^ 2 - lb ^ 2 := by
    apply b12e_dvd_cancel _ zp _ hzpu
    obtain ⟨c, hc⟩ := hP
    exact ⟨c, by linear_combination hc⟩
  have h3 : IsUnit (3 : O) := by
    have h := b12e_unit_nat p hloc hnu 3
      ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))
    exact_mod_cast h
  refine ⟨h6, h1, b12e_finF p _ _ h3 (hlb.pow 2) ?_ h1⟩
  obtain ⟨c, hc⟩ := h6
  exact ⟨c, by linear_combination hc⟩
theorem b12e3_satzE3_fix {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = 9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7)
    (hl2 : 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2p * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4p) * A * B ^ 3 + Polynomial.C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0))
    (hp5 : p % 5 = 2)
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) * (z ^ p - zp)
      + (p : O) * z ^ p * ∑ n ∈ Finset.range p, th n * z ^ n) :
    (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2 := by
  obtain ⟨A, B, hsh, hdgl, h14, -⟩ := hglob
  obtain ⟨-, hc23, hc0⟩ := b12e3_case5 m0 n0 p hmn
  have hj : (m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4 := by
    have : (m0 - n0) % 5 = 0 ∨ (m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 2 ∨
        (m0 - n0) % 5 = 3 ∨ (m0 - n0) % 5 = 4 := by omega
    rcases this with h | h | h | h | h
    · have := hc0 h; omega
    · exact Or.inl h
    · have := hc23 (Or.inl h); omega
    · have := hc23 (Or.inr h); omega
    · exact Or.inr h
  exact (b12e3_core p hp13 hloc hnu k hk t10 ht10 z hz t b2 b4 b6 ht hb2 hb4 hb6
    zp tp b2p b4p b6p htp hb2p hb4p hb6p la lb hll hlb ⟨A, B, hsh, hdgl, h14 hj⟩ u th hu0 hu1 hur
    hth0 hth1 hrel hM).2.2
theorem b12e3_satzE3e {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp13 : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = -5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 8 * l1 = -1 + 2 * k + 7 * k ^ 2 - 14 * k ^ 3 + 14 * k ^ 4 - 7 * k ^ 5 - k ^ 7)
    (hl2 : 20 * l2 = 7 - 2 * k + 51 * k ^ 2 - 10 * k ^ 3 - 10 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb)
    (hglob : ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧
      IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2p * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4p) * A * B ^ 3 + Polynomial.C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0))
    (hp5 : p % 5 = 3)
    (u th : ℕ → O) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * u (n + 2)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : O) + 1) ^ 2 * u n)
    (hth0 : th 0 = 0) (hth1 : th 1 = 5)
    (hrel : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * th (n + 2)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : O) + 1) ^ 2 * th n
        - 2 * ((n : O) + 2) * u (n + 2) + (22 * (n : O) + 33) * u (n + 1)
        + 2 * ((n : O) + 1) * u n)))
    (hM : (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) * (z ^ p - zp)
      + (p : O) * z ^ p * ∑ n ∈ Finset.range p, th n * z ^ n) :
    (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 6 - lb ^ 6 ∧
    (p : O) ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2 ∧
    (p : O) ^ 2 ∣ (∑ n ∈ Finset.range p, u n * z ^ n) ^ 2 - lb ^ 2 := by
  obtain ⟨A, B, hsh, hdgl, h23, -⟩ := hglob
  obtain ⟨hc14, -, hc0⟩ := b12e3_case5 m0 n0 p hmn
  have hj : (m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3 := by
    have : (m0 - n0) % 5 = 0 ∨ (m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 2 ∨
        (m0 - n0) % 5 = 3 ∨ (m0 - n0) % 5 = 4 := by omega
    rcases this with h | h | h | h | h
    · have := hc0 h; omega
    · have := hc14 (Or.inl h); omega
    · exact Or.inl h
    · exact Or.inr h
    · have := hc14 (Or.inr h); omega
  exact b12e3_core p hp13 hloc hnu k hk t10 ht10 z hz t b2 b4 b6 ht hb2 hb4 hb6
    zp tp b2p b4p b6p htp hb2p hb4p hb6p la lb hll hlb ⟨A, B, hsh, hdgl, h23 hj⟩ u th hu0 hu1 hur
    hth0 hth1 hrel hM
end OMA.B12e3
end
section
namespace OMA.B12e3x
open Polynomial OMA.S_oeis_a329478 OMA.B12e3
set_option maxHeartbeats 8000000 in
theorem b12x_E3_of_G3
    (hrec : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * beta (n + 2) = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * beta (n + 1) + ((n : ℤ) + 1) ^ 2 * beta n)
    (hG3 : ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x)
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = 9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7)
    (hl2 : 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb),
    ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0))
    (hG3e : ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x)
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = -5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 8 * l1 = -1 + 2 * k + 7 * k ^ 2 - 14 * k ^ 3 + 14 * k ^ 4 - 7 * k ^ 5 - k ^ 7)
    (hl2 : 20 * l2 = 7 - 2 * k + 51 * k ^ 2 - 10 * k ^ 3 - 10 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb),
    ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0)) :
    ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ (gm ν0 νb : O) (m0 n0 : ℤ), gm = t * (6 - 46 * k - 52 * k ^ 2 + 30 * k ^ 3 + 30 * k ^ 4 - 42 * k ^ 5 - 8 * k ^ 6 - 6 * k ^ 7) → 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = p →
      ν0 = 2 * (m0 : O) + (n0 : O) * gm → ν0 * νb = -((p : O) * gm) → (p : O) ∣ ν0 → IsUnit νb →
      (p % 15 = 2 → (p : O) ^ 2 ∣ (F * (t * (3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7))) ^ 2 - νb ^ 2) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ (F * (t ^ 2 * (-35 + 10 * k - 255 * k ^ 2 + 50 * k ^ 3 + 50 * k ^ 4 - 105 * k ^ 5 - 20 * k ^ 6 - 15 * k ^ 7))) ^ 2 - νb ^ 2) := by
  intro p hp h5 O _ _ _ hloc hnu hsep k t z s F Θ th hk ht hz hF hΘ hth0 hth1 hrel hs2 hs8 hM gm ν0 νb m0 n0
    hgm hmn hν0 hνν hpν hνb
  haveI := Fact.mk hp
  subst hF hΘ
  have hu0 : ((beta 0 : ℤ) : O) = 1 := by norm_num [beta]
  have hu1 : ((beta 1 : ℤ) : O) = 3 := by norm_num [beta, Finset.sum_range_succ]
  have hur : ∀ n : ℕ, ((n : O) + 2) ^ 2 * ((beta (n + 2) : ℤ) : O)
      = (11 * (n : O) ^ 2 + 33 * n + 25) * ((beta (n + 1) : ℤ) : O) + ((n : O) + 1) ^ 2 * ((beta n : ℤ) : O) := by
    intro n
    have h := congrArg (Int.cast : ℤ → O) (hrec n)
    push_cast at h
    exact h
  have hrel' : ∀ n : ℕ, n + 2 < p → (p : O) ^ 2 ∣ (p : O) * (((n : O) + 2) ^ 2 * ((th (n + 2) : ℤ) : O)
      - ((11 * (n : O) ^ 2 + 33 * n + 25) * ((th (n + 1) : ℤ) : O) + ((n : O) + 1) ^ 2 * ((th n : ℤ) : O)
        - 2 * ((n : O) + 2) * ((beta (n + 2) : ℤ) : O) + (22 * (n : O) + 33) * ((beta (n + 1) : ℤ) : O)
        + 2 * ((n : O) + 1) * ((beta n : ℤ) : O))) := by
    intro n hn
    obtain ⟨d, hd⟩ := hrel n hn
    refine ⟨(d : O), ?_⟩
    have h := congrArg (Int.cast : ℤ → O) hd
    push_cast at h
    linear_combination (p : O) * h
  have hth0' : ((th 0 : ℤ) : O) = 0 := by rw [hth0]; simp
  have hth1' : ((th 1 : ℤ) : O) = 5 := by rw [hth1]; norm_num
  have hgam : gm ^ 2 - gm + 4 = 0 := by
    linear_combination (gm + t * (-6*k^7 - 8*k^6 - 42*k^5 + 30*k^4 + 30*k^3 - 52*k^2 - 46*k + 6) - 1) * hgm + (36*k^6*t^2 + 6*k^5*t + 256*k^4*t^2 - 112*k^3*t^2 - 336*k^2*t^2 + 284*k*t^2 + 376*t^2) * hk + (6*k^13*t + 6*k^12*t + 42*k^11*t - 42*k^10*t + 42*k^8*t + 36*k^7*t - 14*k^6*t - 36*k^5*t + 30*k^4*t + 30*k^3*t - 52*k^2*t - 46*k*t - 34*t - 4) * ht
  have hgm0 : gm ≠ 0 := by
    intro h
    rw [h] at hgam
    norm_num at hgam
  obtain ⟨Fs, hFs⟩ : ∃ Fs : O, Fs = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n := ⟨_, rfl⟩
  have hp8 : p ≠ 8 := by
    rintro rfl
    norm_num at hp
  refine ⟨fun h15 => ?_, fun h15 => ?_⟩
  · have hp13 : 13 ≤ p := by omega
    have hp5 : p % 5 = 2 := by omega
    obtain ⟨kp, hkpd⟩ : ∃ kp : O, kp = t * (-2*k^7 - k^6 - 13*k^5 + 20*k^4 - 10*k^3 - 24*k^2 - 17*k + 9) := ⟨_, rfl⟩
    have hkp : 10 * kp = 9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - k ^ 6 - 2 * k ^ 7 := by
      linear_combination 10 * hkpd + (-2*k^7 - k^6 - 13*k^5 + 20*k^4 - 10*k^3 - 24*k^2 - 17*k + 9) * ht
    have e2 : kp ^ 2 = t ^ 2 * (-40*k^7 - 20*k^6 - 220*k^5 + 500*k^4 + 200*k^3 - 280*k^2 - 340*k + 60) := by
      linear_combination kp * hkpd + t * (-2*k^7 - k^6 - 13*k^5 + 20*k^4 - 10*k^3 - 24*k^2 - 17*k + 9) * hkpd + t ^ 2 * (4*k^6 + 25*k^4 - 51*k^3 + 45*k^2 + 55*k + 21) * hk
    have e3 : kp ^ 3 = t ^ 3 * (-1200*k^7 - 2100*k^6 - 9700*k^5 + 2000*k^4 + 5000*k^3 - 400*k^2 - 4700*k + 100) := by
      linear_combination kp * e2 + t ^ 2 * (-40*k^7 - 20*k^6 - 220*k^5 + 500*k^4 + 200*k^3 - 280*k^2 - 340*k + 60) * hkpd + t ^ 3 * (80*k^6 + 420*k^4 - 1180*k^3 + 200*k^2 + 1060*k + 440) * hk
    have e4 : kp ^ 4 = t ^ 4 * (6000*k^7 - 2000*k^6 + 10000*k^5 - 160000*k^4 - 190000*k^3 - 118000*k^2 - 34000*k - 30000) := by
      linear_combination kp * e3 + t ^ 3 * (-1200*k^7 - 2100*k^6 - 9700*k^5 + 2000*k^4 + 5000*k^3 - 400*k^2 - 4700*k + 100) * hkpd + t ^ 4 * (2400*k^6 + 3000*k^5 + 17300*k^4 - 12500*k^3 - 3500*k^2 + 20900*k + 30900) * hk
    have e5 : kp ^ 5 = t ^ 5 * (500000*k^7 + 1250000*k^6 + 5050000*k^5 + 3000000*k^4 + 500000*k^3 - 500000*k^2 + 250000*k - 350000) := by
      linear_combination kp * e4 + t ^ 4 * (6000*k^7 - 2000*k^6 + 10000*k^5 - 160000*k^4 - 190000*k^3 - 118000*k^2 - 34000*k - 30000) * hkpd + t ^ 5 * (-12000*k^6 + 10000*k^5 - 22000*k^4 + 324000*k^3 + 210000*k^2 + 34000*k + 80000) * hk
    have e6 : kp ^ 6 = t ^ 6 * (-15600000*k^7 - 24800000*k^6 - 112400000*k^5 + 76000000*k^4 + 172000000*k^3 + 107800000*k^2 - 1600000*k + 13200000) := by
      linear_combination kp * e5 + t ^ 5 * (500000*k^7 + 1250000*k^6 + 5050000*k^5 + 3000000*k^4 + 500000*k^3 - 500000*k^2 + 250000*k - 350000) * hkpd + t ^ 6 * (-1000000*k^6 - 2000000*k^5 - 8850000*k^4 - 1450000*k^3 - 250000*k^2 - 6550000*k - 16350000) * hk
    have e7 : kp ^ 7 = t ^ 7 * (-112000000*k^7 - 621000000*k^6 - 2111000000*k^5 - 4450000000*k^4 - 3490000000*k^3 - 1184000000*k^2 - 57000000*k - 197000000) := by
      linear_combination kp * e6 + t ^ 6 * (-15600000*k^7 - 24800000*k^6 - 112400000*k^5 + 76000000*k^4 + 172000000*k^3 + 107800000*k^2 - 1600000*k + 13200000) * hkpd + t ^ 7 * (31200000*k^6 + 34000000*k^5 + 200000000*k^4 - 248800000*k^3 - 212000000*k^2 + 134000000*k + 315800000) * hk
    have hzp : s = t ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
        4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7) := by
      linear_combination hs2 h15 + (-(t ^ 3 * -1000)) * hkpd + (-(t ^ 3 * 4625)) * e2 + (-(t ^ 3 * 3250)) * e3 + (-(t ^ 3 * -6750)) * e4 + (-(t ^ 3 * 4125)) * e5 + (-(t ^ 3 * 250)) * e6 + (-(t ^ 3 * 625)) * e7 + (7000000000*k^7*t^9 + 1090000000*k^7*t^8 - 97250000*k^7*t^7 - 5675000*k^7*t^6 - 177500*k^7*t^5 + 750*k^7*t^4 - 125*k^7*t^3 + 38812500000*k^6*t^9 + 4501250000*k^6*t^8 - 65500000*k^6*t^7 - 7900000*k^6*t^6 - 107500*k^6*t^5 - 1500*k^6*t^4 - 250*k^6*t^3 + 131937500000*k^5*t^9 + 16003750000*k^5*t^8 - 482750000*k^5*t^7 - 41525000*k^5*t^6 - 1000000*k^5*t^5 + 1750*k^5*t^4 - 1125*k^5*t^3 + 278125000000*k^4*t^9 + 25912500000*k^4*t^8 + 1353750000*k^4*t^7 + 27375000*k^4*t^6 + 2087500*k^4*t^5 - 22500*k^4*t^4 - 250*k^4*t^3 + 218125000000*k^3*t^9 + 17512500000*k^3*t^8 + 1545000000*k^3*t^7 + 26250000*k^3*t^6 + 1000000*k^3*t^5 + 7500*k^3*t^4 - 250*k^3*t^3 + 74000000000*k^2*t^9 + 4705000000*k^2*t^8 + 676750000*k^2*t^7 - 11975000*k^2*t^6 - 1067500*k^2*t^5 + 22750*k^2*t^4 - 125*k^2*t^3 + 3562500000*k*t^9 + 396250000*k*t^8 - 63500000*k*t^7 - 29300000*k*t^6 - 1402500*k*t^5 + 17000*k*t^4 + 12312500000*t^9 + 901250000*t^8 + 234500000*t^7 + 3200000*t^6 + 287500*t^5 + 1000*t^4 + 1000*t^3) * ht
    obtain ⟨l1, hl1d⟩ : ∃ l1 : O, l1 = (-100*k^7*t^2 - 25*k^6*t^2 - 675*k^5*t^2 + 1200*k^4*t^2 - 850*k^3*t^2 - 200*k^2*t^2 - 325*k*t^2 + 75*t^2) := ⟨_, rfl⟩
    obtain ⟨l2, hl2d⟩ : ∃ l2 : O, l2 = (2*k^7*t + k^6*t + 9*k^5*t - 20*k^4*t - 20*k^3*t + 74*k^2*t - 53*k*t + 3*t) := ⟨_, rfl⟩
    have hl1 : 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7 := by
      linear_combination 4 * hl1d + (-40*k^7*t - 4*k^7 - 10*k^6*t - k^6 - 270*k^5*t - 27*k^5 + 480*k^4*t + 48*k^4 - 340*k^3*t - 34*k^3 - 80*k^2*t - 8*k^2 - 130*k*t - 13*k + 30*t + 3) * ht
    have hl2 : 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7 := by
      linear_combination 10 * hl2d + (2*k^7 + k^6 + 9*k^5 - 20*k^4 - 20*k^3 + 74*k^2 - 53*k + 3) * ht
    have hgl : gm * l1 = 2 * l2 := by
      linear_combination l1 * hgm + t * (-6*k^7 - 8*k^6 - 42*k^5 + 30*k^4 + 30*k^3 - 52*k^2 - 46*k + 6) * hl1d - 2 * hl2d + (6*k^6*t + 35*k^5*t^2 + 39*k^4*t - 59*k^3*t + 115*k^2*t^2 + 505*k*t^2 - 15*t^2) * hk + (60*k^14*t^2 + 6*k^14*t + 95*k^13*t^2 + 6*k^13*t + 845*k^12*t^2 + 81*k^12*t - 375*k^11*t^2 - 62*k^11*t + 2010*k^10*t^2 + 214*k^10*t - 5820*k^9*t^2 - 644*k^9*t + 6090*k^8*t^2 + 455*k^8*t + 5670*k^7*t^2 + 271*k^7*t - 4995*k^6*t^2 - 132*k^6*t - 3395*k^5*t^2 - 434*k^5*t + 4920*k^4*t^2 + 58*k^4*t + 2325*k^3*t^2 - 99*k^3*t + 985*k^2*t^2 + 148*k^2*t - 540*k*t^2 - 106*k*t + 45*t^2 + 6*t) * ht
    obtain ⟨il2, hil2d⟩ : ∃ il2 : O, il2 = (1125*k^7*t^4 + 25*k^6*t^3 + 6625*k^5*t^4 - 1375*k^4*t^3 + 625*k^3*t^3 + 19125*k^2*t^4 + 13*k*t - 3625*t^4) := ⟨_, rfl⟩
    have hil2 : l2 * il2 = 1 := by
      linear_combination il2 * hl2d + (2*k^7*t + k^6*t + 9*k^5*t - 20*k^4*t - 20*k^3*t + 74*k^2*t - 53*k*t + 3*t) * hil2d + (225*k^6*t^4 - 625*k^5*t^5 + 85*k^4*t^3 - 295*k^3*t^3 - 35*k^2*t^3 + 12025*k*t^4 - 110875*t^5) * hk + (225*k^14*t^4 + 175*k^13*t^4 + 2400*k^12*t^4 + 85*k^12*t^3 - 1150*k^11*t^4 - 210*k^11*t^3 + 3275*k^10*t^4 + 265*k^10*t^3 - 1100*k^9*t^4 - 2695*k^9*t^3 - 5775*k^8*t^4 + 1560*k^8*t^3 - 26*k^8*t^2 + 77375*k^7*t^4 + 710*k^7*t^3 - 13*k^7*t^2 + 3825*k^6*t^4 - 2640*k^6*t^3 - 117*k^6*t^2 - 117075*k^5*t^4 + 205*k^5*t^3 + 260*k^5*t^2 + 148775*k^4*t^4 + 2735*k^4*t^3 + 260*k^4*t^2 - 16500*k^3*t^4 - 9880*k^3*t^3 - 962*k^3*t^2 + 56525*k^2*t^4 + 6855*k^2*t^3 + 689*k^2*t^2 + 8125*k*t^4 - 390*k*t^3 - 39*k*t^2 + 10000*t^4 + 1000*t^3 + 100*t^2 + 10*t + 1) * ht
    obtain ⟨lb, hlbd⟩ : ∃ lb : O, lb = -(νb * il2) := ⟨_, rfl⟩
    have hil2u : IsUnit il2 := IsUnit.of_mul_eq_one l2 (by rw [mul_comm]; exact hil2)
    have hlb : IsUnit lb := by rw [hlbd]; exact (hνb.mul hil2u).neg
    have hll : ((m0 : O) * l1 + (n0 : O) * l2) * lb = p := by
      apply mul_left_cancel₀ hgm0
      rw [hlbd]
      linear_combination (-(m0 : O) * νb * il2) * hgl + (l2 * νb * il2) * hν0 + (-(ν0 * νb)) * hil2 - hνν
    have hglob := hG3 O p hp13 hloc hnu hsep k hk t ht z hz (-z) _ _ _ rfl rfl rfl rfl kp hkp s hzp
      (-s) _ _ _ rfl rfl rfl rfl l1 l2 hl1 hl2 m0 n0 (by exact_mod_cast hmn) _ lb rfl hll hlb
    have hc := b12e3_satzE3_fix p hp13 hloc hnu k hk t ht z hz (-z) _ _ _ rfl rfl rfl rfl kp hkp s hzp
      (-s) _ _ _ rfl rfl rfl rfl l1 l2 hl1 hl2 m0 n0 (by exact_mod_cast hmn) _ lb rfl hll hlb hglob hp5
      (fun n => ((beta n : ℤ) : O)) (fun n => ((th n : ℤ) : O)) hu0 hu1 hur hth0' hth1' hrel' hM
    beta_reduce at hc
    rw [← hFs] at hc ⊢
    obtain ⟨c, hc⟩ := hc
    refine ⟨l2 ^ 2 * c, ?_⟩
    linear_combination l2 ^ 2 * hc + νb ^ 2 * (l2 * il2 + 1) * hil2 + l2 ^ 2 * (lb - νb * il2) * hlbd
      - Fs ^ 2 * (t * (3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) + l2) * hl2d
  · have hp13 : 13 ≤ p := by omega
    have hp5 : p % 5 = 3 := by omega
    obtain ⟨kp, hkpd⟩ : ∃ kp : O, kp = t * (-2*k^7 - k^6 - 15*k^5 + 20*k^4 - 20*k^3 + 6*k^2 - 17*k - 5) := ⟨_, rfl⟩
    have hkp : 10 * kp = -5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7 := by
      linear_combination 10 * hkpd + (-2*k^7 - k^6 - 15*k^5 + 20*k^4 - 20*k^3 + 6*k^2 - 17*k - 5) * ht
    have e2 : kp ^ 2 = t ^ 2 * (-40*k^7 - 20*k^6 - 240*k^5 + 400*k^4 - 680*k^2 + 360*k - 80) := by
      linear_combination kp * hkpd + t * (-2*k^7 - k^6 - 15*k^5 + 20*k^4 - 20*k^3 + 6*k^2 - 17*k - 5) * hkpd + t ^ 2 * (4*k^6 + 33*k^4 - 55*k^3 + 89*k^2 - 85*k + 105) * hk
    have e3 : kp ^ 3 = t ^ 3 * (1800*k^7 - 100*k^6 + 11900*k^5 - 25000*k^4 + 21000*k^3 + 2600*k^2 - 1700*k + 1300) := by
      linear_combination kp * e2 + t ^ 2 * (-40*k^7 - 20*k^6 - 240*k^5 + 400*k^4 - 680*k^2 + 360*k - 80) * hkpd + t ^ 3 * (80*k^6 + 540*k^4 - 1040*k^3 + 860*k^2 + 360*k - 900) * hk
    have e4 : kp ^ 4 = t ^ 4 * (16000*k^7 + 38000*k^6 + 94000*k^5 + 40000*k^4 - 420000*k^3 + 642000*k^2 - 154000*k + 58000) := by
      linear_combination kp * e3 + t ^ 3 * (1800*k^7 - 100*k^6 + 11900*k^5 - 25000*k^4 + 21000*k^3 + 2600*k^2 - 1700*k + 1300) * hkpd + t ^ 4 * (-3600*k^6 + 2000*k^5 - 27500*k^4 + 63900*k^3 - 90900*k^2 + 75900*k - 64500) * hk
    have e5 : kp ^ 5 = t ^ 5 * (-2000000*k^7 - 750000*k^6 - 13050000*k^5 + 22000000*k^4 - 10500000*k^3 - 15000000*k^2 + 3250000*k - 2050000) := by
      linear_combination kp * e4 + t ^ 4 * (16000*k^7 + 38000*k^6 + 94000*k^5 + 40000*k^4 - 420000*k^3 + 642000*k^2 - 154000*k + 58000) * hkpd + t ^ 5 * (-32000*k^6 - 60000*k^5 - 182000*k^4 - 46000*k^3 + 730000*k^2 - 1706000*k + 1760000) * hk
    have e6 : kp ^ 6 = t ^ 6 * (23400000*k^7 - 18800000*k^6 + 162000000*k^5 - 444000000*k^4 + 559000000*k^3 - 280200000*k^2 + 80400000*k - 16000000) := by
      linear_combination kp * e5 + t ^ 5 * (-2000000*k^7 - 750000*k^6 - 13050000*k^5 + 22000000*k^4 - 10500000*k^3 - 15000000*k^2 + 3250000*k - 2050000) * hkpd + t ^ 6 * (4000000*k^6 - 500000*k^5 + 29350000*k^4 - 57550000*k^3 + 68350000*k^2 - 35550000*k + 26250000) * hk
    have e7 : kp ^ 7 = t ^ 7 * (1318000000*k^7 + 999000000*k^6 + 8433000000*k^5 - 11080000000*k^4 - 1050000000*k^3 + 18206000000*k^2 - 4307000000*k + 2111000000) := by
      linear_combination kp * e6 + t ^ 6 * (23400000*k^7 - 18800000*k^6 + 162000000*k^5 - 444000000*k^4 + 559000000*k^3 - 280200000*k^2 + 80400000*k - 16000000) * hkpd + t ^ 7 * (-46800000*k^6 + 61000000*k^5 - 389600000*k^4 + 1111000000*k^3 - 1904800000*k^2 + 2146000000*k - 2031000000) * hk
    have hzp : s = t ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
        4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7) := by
      linear_combination hs8 h15 + (-(t ^ 3 * -1000)) * hkpd + (-(t ^ 3 * 4625)) * e2 + (-(t ^ 3 * 3250)) * e3 + (-(t ^ 3 * -6750)) * e4 + (-(t ^ 3 * 4125)) * e5 + (-(t ^ 3 * 250)) * e6 + (-(t ^ 3 * 625)) * e7 + (-82375000000*k^7*t^9 - 8822500000*k^7*t^8 - 57250000*k^7*t^7 + 5075000*k^7*t^6 - 77500*k^7*t^5 + 10750*k^7*t^4 + 875*k^7*t^3 - 62437500000*k^6*t^9 - 5773750000*k^6*t^8 - 268000000*k^6*t^7 - 1150000*k^6*t^6 - 82500*k^6*t^5 + 1000*k^6*t^4 - 527062500000*k^5*t^9 - 56756250000*k^5*t^8 - 292500000*k^5*t^7 + 34200000*k^5*t^6 - 447500*k^5*t^5 + 66250*k^5*t^4 + 5125*k^5*t^3 + 692500000000*k^4*t^9 + 80350000000*k^4*t^8 - 1040000000*k^4*t^7 - 77000000*k^4*t^6 + 425000*k^4*t^5 - 142500*k^4*t^4 - 12250*k^4*t^3 + 65625000000*k^3*t^9 - 7412500000*k^3*t^8 + 3590000000*k^3*t^7 + 75500000*k^3*t^6 + 725000*k^3*t^5 + 72500*k^3*t^4 + 5250*k^3*t^3 - 1137875000000*k^2*t^9 - 106782500000*k^2*t^8 - 4490750000*k^2*t^7 - 15725000*k^2*t^6 - 2417500*k^2*t^5 + 72750*k^2*t^4 + 7875*k^2*t^3 + 269187500000*k*t^9 + 24908750000*k*t^8 + 1150250000*k*t^7 + 11075000*k*t^6 + 1660000*k*t^5 - 500*k*t^4 - 1750*k*t^3 - 131937500000*t^9 - 12793750000*t^8 - 433750000*t^7 - 4225000*t^6 - 845000*t^5 - 47500*t^4 - 5250*t^3) * ht
    obtain ⟨l1, hl1d⟩ : ∃ l1 : O, l1 = (-125*k^7*t^3 - 875*k^5*t^3 + 1750*k^4*t^3 - 1750*k^3*t^3 + 875*k^2*t^3 + 250*k*t^3 - 125*t^3) := ⟨_, rfl⟩
    obtain ⟨l2, hl2d⟩ : ∃ l2 : O, l2 = (15*k^7*t^2 + 20*k^6*t^2 + 105*k^5*t^2 - 50*k^4*t^2 - 50*k^3*t^2 + 255*k^2*t^2 - 10*k*t^2 + 35*t^2) := ⟨_, rfl⟩
    have hl1 : 8 * l1 = -1 + 2 * k + 7 * k ^ 2 - 14 * k ^ 3 + 14 * k ^ 4 - 7 * k ^ 5 - k ^ 7 := by
      linear_combination 8 * hl1d + (-100*k^7*t^2 - 10*k^7*t - k^7 - 700*k^5*t^2 - 70*k^5*t - 7*k^5 + 1400*k^4*t^2 + 140*k^4*t + 14*k^4 - 1400*k^3*t^2 - 140*k^3*t - 14*k^3 + 700*k^2*t^2 + 70*k^2*t + 7*k^2 + 200*k*t^2 + 20*k*t + 2*k - 100*t^2 - 10*t - 1) * ht
    have hl2 : 20 * l2 = 7 - 2 * k + 51 * k ^ 2 - 10 * k ^ 3 - 10 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 := by
      linear_combination 20 * hl2d + (30*k^7*t + 3*k^7 + 40*k^6*t + 4*k^6 + 210*k^5*t + 21*k^5 - 100*k^4*t - 10*k^4 - 100*k^3*t - 10*k^3 + 510*k^2*t + 51*k^2 - 20*k*t - 2*k + 70*t + 7) * ht
    have hgl : gm * l1 = 2 * l2 := by
      linear_combination l1 * hgm + t * (-6*k^7 - 8*k^6 - 42*k^5 + 30*k^4 + 30*k^3 - 52*k^2 - 46*k + 6) * hl1d - 2 * hl2d + (75*k^6*t^3 + 25*k^5*t^3 + 5*k^4*t - 875*k^3*t^3 + 5*k^2*t + 15*k*t^2 - 775*t^3) * hk + (75*k^14*t^3 + 100*k^13*t^3 + 1050*k^12*t^3 + 50*k^12*t^2 + 5*k^12*t - 725*k^11*t^3 + 50*k^11*t^2 + 5*k^11*t + 2950*k^10*t^3 + 400*k^10*t^2 + 40*k^10*t - 8450*k^9*t^3 - 285*k^9*t^2 - 30*k^9*t + 9700*k^8*t^3 + 365*k^8*t^2 + 35*k^8*t + 675*k^7*t^3 + 135*k^7*t^2 - 8650*k^6*t^3 + 285*k^6*t^2 + 35*k^6*t + 4425*k^5*t^3 + 510*k^5*t^2 + 30*k^5*t + 4925*k^4*t^3 + 405*k^4*t^2 + 40*k^4*t - 6750*k^3*t^3 - 45*k^3*t^2 - 5*k^3*t + 25*k^2*t^3 + 545*k^2*t^2 + 5*k^2*t + 725*k*t^3 - 5*k*t^2 - 75*t^3 + 70*t^2) * ht
    obtain ⟨il2, hil2d⟩ : ∃ il2 : O, il2 = (-135*k^7*t^2 - 13*k^6*t - 92*k^5*t + 10*k^4 + k^3 - 1095*k^2*t^2 - 96*k*t + 31*t) := ⟨_, rfl⟩
    have hil2 : l2 * il2 = 1 := by
      linear_combination il2 * hl2d + (15*k^7*t^2 + 20*k^6*t^2 + 105*k^5*t^2 - 50*k^4*t^2 - 50*k^3*t^2 + 255*k^2*t^2 - 10*k*t^2 + 35*t^2) * hil2d + (-2025*k^6*t^4 - 2625*k^5*t^4 - 13775*k^4*t^4 + 7675*k^3*t^4 + 8525*k^2*t^4 - 3585*k*t^3 + 85*t^3) * hk + (195*k^13*t^3 + 1640*k^12*t^3 + 1705*k^11*t^3 - 150*k^11*t^2 + 6860*k^10*t^3 - 215*k^10*t^2 - 19535*k^9*t^3 - 1070*k^9*t^2 + 605*k^8*t^3 + 395*k^8*t^2 + 5275*k^7*t^3 + 550*k^7*t^2 + 9685*k^6*t^3 - 2500*k^6*t^2 - 6980*k^5*t^3 - 155*k^5*t^2 - 31745*k^4*t^3 - 340*k^4*t^2 + 1180*k^3*t^3 - 35*k^3*t^2 - 4685*k^2*t^3 + 100*t^2 + 10*t + 1) * ht
    have hm8 : t ^ 2 * (-15*k^7 - 20*k^6 - 105*k^5 + 50*k^4 + 50*k^3 - 255*k^2 + 10*k - 35) = -l2 := by
      linear_combination hl2d + 0
    obtain ⟨lb, hlbd⟩ : ∃ lb : O, lb = -(νb * il2) := ⟨_, rfl⟩
    have hil2u : IsUnit il2 := IsUnit.of_mul_eq_one l2 (by rw [mul_comm]; exact hil2)
    have hlb : IsUnit lb := by rw [hlbd]; exact (hνb.mul hil2u).neg
    have hll : ((m0 : O) * l1 + (n0 : O) * l2) * lb = p := by
      apply mul_left_cancel₀ hgm0
      rw [hlbd]
      linear_combination (-(m0 : O) * νb * il2) * hgl + (l2 * νb * il2) * hν0 + (-(ν0 * νb)) * hil2 - hνν
    have hglob := hG3e O p hp13 hloc hnu hsep k hk t ht z hz (-z) _ _ _ rfl rfl rfl rfl kp hkp s hzp
      (-s) _ _ _ rfl rfl rfl rfl l1 l2 hl1 hl2 m0 n0 (by exact_mod_cast hmn) _ lb rfl hll hlb
    have hc := (b12e3_satzE3e p hp13 hloc hnu k hk t ht z hz (-z) _ _ _ rfl rfl rfl rfl kp hkp s hzp
      (-s) _ _ _ rfl rfl rfl rfl l1 l2 hl1 hl2 m0 n0 (by exact_mod_cast hmn) _ lb rfl hll hlb hglob hp5
      (fun n => ((beta n : ℤ) : O)) (fun n => ((th n : ℤ) : O)) hu0 hu1 hur hth0' hth1' hrel' hM).2.2
    beta_reduce at hc
    rw [← hFs] at hc ⊢
    obtain ⟨c, hc⟩ := hc
    refine ⟨l2 ^ 2 * c, ?_⟩
    linear_combination l2 ^ 2 * hc + νb ^ 2 * (l2 * il2 + 1) * hil2 + l2 ^ 2 * (lb - νb * il2) * hlbd
      + Fs ^ 2 * (t ^ 2 * (-35 + 10 * k - 255 * k ^ 2 + 50 * k ^ 3 + 50 * k ^ 4 - 105 * k ^ 5 - 20 * k ^ 6 - 15 * k ^ 7) - l2) * hm8
end OMA.B12e3x
end
set_option maxHeartbeats 4000000 in
/-- Satz G3 (`p ≡ 2 mod 15`): the isogeny polynomials `A`, `B` from `E_t` to `E_t′`, `k′ = τ₂(k)`. -/
def H2 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x)
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = 9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7)
    (hl2 : 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb),
    ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0)

section
namespace OMA.B12ueb3
open Polynomial
theorem b12v_pick_alg {O : Type*} [CommRing O] (P F Zo m c gm gmi ν0 νb r : O) (hgg : gm * gmi = 1)
    (hmc : m ^ 2 * c = -gm) (hsq : ν0 ^ 2 + νb ^ 2 = -(gm * Zo)) (hr : ν0 = P * r)
    (hd : P ^ 2 ∣ (F * m) ^ 2 - νb ^ 2) : P ^ 2 ∣ F ^ 2 - Zo * c := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨-(gmi * c) * (d - r ^ 2), ?_⟩
  linear_combination (-(gmi * c)) * hd - (gmi * c) * hsq + (gmi * c * (ν0 + P * r)) * hr + (gmi * F ^ 2) * hmc
    - (F ^ 2 - Zo * c) * hgg
theorem b12v_HV_of_E3 (beta : ℕ → ℤ) (hE : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ (gm ν0 νb : O) (m0 n0 : ℤ), gm = t * (6 - 46 * k - 52 * k ^ 2 + 30 * k ^ 3 + 30 * k ^ 4 - 42 * k ^ 5 - 8 * k ^ 6 - 6 * k ^ 7) → 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = p →
      ν0 = 2 * (m0 : O) + (n0 : O) * gm → ν0 * νb = -((p : O) * gm) → (p : O) ∣ ν0 → IsUnit νb →
      (p % 15 = 2 → (p : O) ^ 2 ∣ (F * (t * (3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7))) ^ 2 - νb ^ 2) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ (F * (t ^ 2 * (-35 + 10 * k - 255 * k ^ 2 + 50 * k ^ 3 + 50 * k ^ 4 - 105 * k ^ 5 - 20 * k ^ 6 - 15 * k ^ 7))) ^ 2 - νb ^ 2)) : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
      (p % 15 = 2 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))) := by
  intro p hp h5 O _ _ _ hloc hnu hsep k t z s F Θ th hk ht hz hF hΘ hth0 hth1 hrel hs2 hs8 hM x0 y0 hxy
  have hE' := hE p hp h5 O hloc hnu hsep k t z s F Θ th hk ht hz hF hΘ hth0 hth1 hrel hs2 hs8 hM
  obtain ⟨gm, hgm⟩ : ∃ g : O, g = t * (6 - 46 * k - 52 * k ^ 2 + 30 * k ^ 3 + 30 * k ^ 4 - 42 * k ^ 5 - 8 * k ^ 6 - 6 * k ^ 7) := ⟨_, rfl⟩
  have hgam : gm ^ 2 - gm + 4 = 0 := by
    rw [hgm]; linear_combination (36*k ^ 6*t ^ 2 + 60*k ^ 5*t ^ 2 + 256*k ^ 4*t ^ 2 - 112*k ^ 3*t ^ 2 - 336*k ^ 2*t ^ 2 + 284*k*t ^ 2 + 376*t ^ 2) * hk + (-6*k ^ 7*t - 8*k ^ 6*t - 42*k ^ 5*t + 30*k ^ 4*t + 30*k ^ 3*t - 52*k ^ 2*t - 46*k*t - 34*t - 4) * ht
  obtain ⟨gi, hgi⟩ : ∃ g : O, g = 25 * t ^ 2 * (1 - gm) := ⟨_, rfl⟩
  have hgg : gm * gi = 1 := by
    rw [hgi]; linear_combination (-25 * t ^ 2) * hgam + (10 * t + 1) * ht
  have hmc2 : (t * (3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)) ^ 2 * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7)) = -gm := by
    rw [hgm]; linear_combination (-1900*k ^ 13*t ^ 5 - 4200*k ^ 12*t ^ 5 - 22575*k ^ 11*t ^ 5 + 3975*k ^ 10*t ^ 5 + 29000*k ^ 9*t ^ 5 + 104400*k ^ 8*t ^ 5 + 142200*k ^ 7*t ^ 5 - 836050*k ^ 6*t ^ 5 + 551650*k ^ 5*t ^ 5 + 945000*k ^ 4*t ^ 5 - 1840100*k ^ 3*t ^ 5 + 1499200*k ^ 2*t ^ 5 - 702175*k*t ^ 5 + 68775*t ^ 5) * hk + (6000*k ^ 7*t ^ 4 + 600*k ^ 7*t ^ 3 + 60*k ^ 7*t ^ 2 + 6*k ^ 7*t + 8000*k ^ 6*t ^ 4 + 800*k ^ 6*t ^ 3 + 80*k ^ 6*t ^ 2 + 8*k ^ 6*t + 42000*k ^ 5*t ^ 4 + 4200*k ^ 5*t ^ 3 + 420*k ^ 5*t ^ 2 + 42*k ^ 5*t - 30000*k ^ 4*t ^ 4 - 3000*k ^ 4*t ^ 3 - 300*k ^ 4*t ^ 2 - 30*k ^ 4*t - 30000*k ^ 3*t ^ 4 - 3000*k ^ 3*t ^ 3 - 300*k ^ 3*t ^ 2 - 30*k ^ 3*t + 52000*k ^ 2*t ^ 4 + 5200*k ^ 2*t ^ 3 + 520*k ^ 2*t ^ 2 + 52*k ^ 2*t + 46000*k*t ^ 4 + 4600*k*t ^ 3 + 460*k*t ^ 2 + 46*k*t - 6000*t ^ 4 - 600*t ^ 3 - 60*t ^ 2 - 6*t) * ht
  have hmc8 : (t ^ 2 * (-35 + 10 * k - 255 * k ^ 2 + 50 * k ^ 3 + 50 * k ^ 4 - 105 * k ^ 5 - 20 * k ^ 6 - 15 * k ^ 7)) ^ 2 * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7)) = -gm := by
    rw [hgm]; linear_combination (-76500*k ^ 13*t ^ 6 - 103875*k ^ 12*t ^ 6 - 910750*k ^ 11*t ^ 6 + 734125*k ^ 10*t ^ 6 - 915000*k ^ 9*t ^ 6 + 5249000*k ^ 8*t ^ 6 - 1959250*k ^ 7*t ^ 6 - 20128000*k ^ 6*t ^ 6 + 34677750*k ^ 5*t ^ 6 + 3140000*k ^ 4*t ^ 6 - 33398500*k ^ 3*t ^ 6 + 27942625*k ^ 2*t ^ 6 - 641750*k*t ^ 6 + 6192125*t ^ 6) * hk + (60000*k ^ 7*t ^ 5 + 6000*k ^ 7*t ^ 4 + 600*k ^ 7*t ^ 3 + 60*k ^ 7*t ^ 2 + 6*k ^ 7*t + 80000*k ^ 6*t ^ 5 + 8000*k ^ 6*t ^ 4 + 800*k ^ 6*t ^ 3 + 80*k ^ 6*t ^ 2 + 8*k ^ 6*t + 420000*k ^ 5*t ^ 5 + 42000*k ^ 5*t ^ 4 + 4200*k ^ 5*t ^ 3 + 420*k ^ 5*t ^ 2 + 42*k ^ 5*t - 300000*k ^ 4*t ^ 5 - 30000*k ^ 4*t ^ 4 - 3000*k ^ 4*t ^ 3 - 300*k ^ 4*t ^ 2 - 30*k ^ 4*t - 300000*k ^ 3*t ^ 5 - 30000*k ^ 3*t ^ 4 - 3000*k ^ 3*t ^ 3 - 300*k ^ 3*t ^ 2 - 30*k ^ 3*t + 520000*k ^ 2*t ^ 5 + 52000*k ^ 2*t ^ 4 + 5200*k ^ 2*t ^ 3 + 520*k ^ 2*t ^ 2 + 52*k ^ 2*t + 460000*k*t ^ 5 + 46000*k*t ^ 4 + 4600*k*t ^ 3 + 460*k*t ^ 2 + 46*k*t - 60000*t ^ 5 - 6000*t ^ 4 - 600*t ^ 3 - 60*t ^ 2 - 6*t) * ht
  have hxyO : (p : O) = 3 * (x0 : O) ^ 2 + 5 * (y0 : O) ^ 2 := by
    have := congrArg (Int.cast : ℤ → O) hxy
    push_cast at this
    exact this
  obtain ⟨np, hnp⟩ : ∃ v : O, v = 2 * ((x0 + y0 : ℤ) : O) + ((y0 - x0 : ℤ) : O) * gm := ⟨_, rfl⟩
  obtain ⟨nm, hnm⟩ : ∃ v : O, v = 2 * ((x0 - y0 : ℤ) : O) + ((-x0 - y0 : ℤ) : O) * gm := ⟨_, rfl⟩
  have hprod : np * nm = -((p : O) * gm) := by
    rw [hnp, hnm]; push_cast
    linear_combination ((x0 : O) ^ 2 - (y0 : O) ^ 2) * hgam + (gm) * hxyO
  have hsq : np ^ 2 + nm ^ 2 = -(gm * ((12 * x0 ^ 2 - 2 * p : ℤ) : O)) := by
    rw [hnp, hnm]; push_cast
    linear_combination (2*(x0 : O) ^ 2 + 2*(y0 : O) ^ 2) * hgam + (-2*gm) * hxyO
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hNp : 2 * (x0 + y0) ^ 2 + (x0 + y0) * (y0 - x0) + 2 * (y0 - x0) ^ 2 = (p : ℤ) := by
    linear_combination -hxy
  have hNm : 2 * (x0 - y0) ^ 2 + (x0 - y0) * (-x0 - y0) + 2 * (-x0 - y0) ^ 2 = (p : ℤ) := by
    linear_combination -hxy
  rcases hloc np with hu | ⟨r, hr⟩
  · obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hprod' : nm * np = -((p : O) * gm) := by rw [mul_comm]; exact hprod
    have hdiv : nm = (p : O) * (-(v * gm)) := by linear_combination (-nm) * hv + v * hprod'
    have hc := hE' gm nm np (x0 - y0) (-x0 - y0) hgm hNm hnm hprod' ⟨_, hdiv⟩ hu
    have hsq' : nm ^ 2 + np ^ 2 = -(gm * ((12 * x0 ^ 2 - 2 * p : ℤ) : O)) := by linear_combination hsq
    exact ⟨fun h => b12v_pick_alg _ _ _ _ _ gm gi nm np _ hgg hmc2 hsq' hdiv (hc.1 h),
      fun h => b12v_pick_alg _ _ _ _ _ gm gi nm np _ hgg hmc8 hsq' hdiv (hc.2 h)⟩
  · have h1 : (p : O) * (r * nm + gm) = 0 := by linear_combination hprod - nm * hr
    have h2 := (mul_eq_zero.mp h1).resolve_left hp0
    have hun : IsUnit nm := IsUnit.of_mul_eq_one (-(r * gi)) (by linear_combination (-gi) * h2 + hgg)
    have hc := hE' gm np nm (x0 + y0) (y0 - x0) hgm hNp hnp hprod ⟨r, hr⟩ hun
    exact ⟨fun h => b12v_pick_alg _ _ _ _ _ gm gi np nm r hgg hmc2 hsq hr (hc.1 h),
      fun h => b12v_pick_alg _ _ _ _ _ gm gi np nm r hgg hmc8 hsq hr (hc.2 h)⟩
theorem b12v_nd10 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : ¬ p ∣ 10 := by
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> first | (norm_num at hp; done) | (norm_num at hd; done) | omega
theorem b12v_inv10 (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : ∃ c m : ℤ, 10 * c = 1 + (p : ℤ) ^ 2 * m := by
  have hnd := b12v_nd10 p hp h5
  have hco : IsCoprime (10 : ℤ) ((p : ℤ) ^ 2) := by
    apply IsCoprime.pow_right
    have : Nat.Coprime 10 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
    exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
  obtain ⟨a, b, hab⟩ := hco
  exact ⟨a, -b, by linear_combination hab⟩
section Witt
variable (p : ℕ) [hpf : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p]
theorem b12v_W_dvd_of_coeff [PerfectRing κ p] (x : WittVector p κ) (hx : x.coeff 0 = 0) :
    (p : WittVector p κ) ∣ x := by
  by_cases h0 : x = 0
  · rw [h0]; exact dvd_zero _
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  cases m with
  | zero =>
    exfalso
    have hu : IsUnit (WittVector.constantCoeff x) := by
      rw [hb, pow_zero, one_mul]; exact (b.isUnit).map _
    rw [WittVector.constantCoeff_apply, hx] at hu
    exact not_isUnit_zero hu
  | succ m => exact ⟨(p : WittVector p κ) ^ m * b, by rw [hb, pow_succ']; ring⟩
theorem b12v_W_loc [PerfectRing κ p] : ∀ x : WittVector p κ, IsUnit x ∨ (p : WittVector p κ) ∣ x := by
  intro x
  by_cases h : x.coeff 0 = 0
  · exact Or.inr (b12v_W_dvd_of_coeff p x h)
  · exact Or.inl (WittVector.isUnit_of_coeff_zero_ne_zero x h)
theorem b12v_W_nu : ¬ IsUnit (p : WittVector p κ) := (WittVector.irreducible (k := κ) p).not_isUnit
theorem b12v_W_sep [PerfectRing κ p] :
    ∀ x : WittVector p κ, x ≠ 0 → ∃ n : ℕ, ¬ (p : WittVector p κ) ^ (n + 1) ∣ x := by
  intro x hx
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x hx
  refine ⟨m, fun ⟨c, hc⟩ => b12v_W_nu p (κ := κ) ?_⟩
  have hp0 : (p : WittVector p κ) ^ m ≠ 0 := pow_ne_zero _ (WittVector.p_nonzero p κ)
  have h1 : (p : WittVector p κ) ^ m * ((b : WittVector p κ) - p * c) = 0 := by
    rw [mul_sub, ← hb, hc]; ring
  have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp0)
  exact isUnit_of_dvd_unit ⟨c, h2⟩ b.isUnit
theorem b12v_W_intdvd : ∀ (j : ℕ) (n : ℤ), (p : WittVector p κ) ^ j ∣ (n : WittVector p κ) →
    (p : ℤ) ^ j ∣ n := by
  intro j
  induction j with
  | zero => intro n _; simp
  | succ j ih =>
    intro n hn
    have hp1 : (p : WittVector p κ) ∣ (n : WittVector p κ) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero j)) hn
    obtain ⟨c, hc⟩ := hp1
    have h0 : (n : κ) = 0 := by
      have := congrArg WittVector.constantCoeff hc
      rw [map_intCast, map_mul, map_natCast, CharP.cast_eq_zero κ p, zero_mul] at this
      exact this
    obtain ⟨n1, rfl⟩ := (CharP.intCast_eq_zero_iff κ p n).mp h0
    have hp0 : (p : WittVector p κ) ≠ 0 := WittVector.p_nonzero p κ
    have h2 : (p : WittVector p κ) ^ j ∣ (n1 : WittVector p κ) := by
      rw [pow_succ', Int.cast_mul, Int.cast_natCast] at hn
      exact (mul_dvd_mul_iff_left hp0).mp hn
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih n1 h2)
theorem b12v_W_charZero : CharZero (WittVector p κ) := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h := b12v_W_intdvd p (κ := κ) n ((n : ℕ) : ℤ) (by rw [Int.cast_natCast, hn]; exact dvd_zero _)
  have h' : p ^ n ∣ n := by exact_mod_cast h
  exact Nat.eq_zero_of_dvd_of_lt h' (Nat.lt_pow_self hpf.out.one_lt)
theorem b12v_W_frob [PerfectRing κ p] (a : WittVector p κ) :
    ∃ b : WittVector p κ, WittVector.frobenius a = a ^ p + (p : WittVector p κ) * b := by
  have h0 : (WittVector.frobenius a - a ^ p).coeff 0 = 0 := by
    rw [← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.coeff_frobenius_charP, sub_self]
  obtain ⟨b, hb⟩ := b12v_W_dvd_of_coeff p _ h0
  exact ⟨b, by linear_combination hb⟩
theorem b12v_W_unit (n : ℕ) (hn : ¬ p ∣ n) : IsUnit (n : WittVector p κ) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  exact fun h => hn ((CharP.cast_eq_zero_iff κ p n).mp h)
end Witt
theorem b12v_zeta (p : ℕ) [Fact p.Prime] (h15 : p % 15 = 2 ∨ p % 15 = 8) :
    ∃ u : (GaloisField p 4)ˣ, orderOf u = 15 := by
  have hpm : p ^ 4 % 15 = 1 := by
    rcases h15 with h | h <;> simp [Nat.pow_mod, h]
  have h15d : 15 ∣ p ^ 4 - 1 := by
    generalize p ^ 4 = N at hpm ⊢
    omega
  have hcard : Nat.card (GaloisField p 4)ˣ = p ^ 4 - 1 := by
    rw [Nat.card_units, GaloisField.card p 4 (by norm_num)]
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField p 4)ˣ) 3
    (by rw [hcard]; exact dvd_trans (by norm_num) h15d)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField p 4)ˣ) 5
    (by rw [hcard]; exact dvd_trans (by norm_num) h15d)
  refine ⟨a * b, ?_⟩
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
theorem b12v_pow15 {R : Type*} [Monoid R] (w : R) (h : w ^ 15 = 1) (n : ℕ) : w ^ n = w ^ (n % 15) := by
  conv_lhs => rw [← Nat.div_add_mod n 15, pow_add, pow_mul, h, one_pow, one_mul]
theorem b12v_cyc {R : Type*} [CommRing R] [IsDomain R] (w : R) (h15 : w ^ 15 = 1) (h3 : w ^ 3 ≠ 1)
    (h5 : w ^ 5 ≠ 1) : w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1 = 0 := by
  have e1 : (w ^ 5 - 1) * (w ^ 10 + w ^ 5 + 1) = 0 := by linear_combination h15
  have e2 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h5)
  have e3 : (w ^ 2 + w + 1) * (w ^ 8 - w ^ 7 + w ^ 5 - w ^ 4 + w ^ 3 - w + 1) = 0 := by linear_combination e2
  have e4 : w ^ 2 + w + 1 ≠ 0 := fun h => h3 (by linear_combination (w - 1) * h)
  exact (mul_eq_zero.mp e3).resolve_left e4
theorem b12v_prod_dvd {Q : Type*} [CommRing Q] (l : List Q) (hl : l.Pairwise fun a b => IsUnit (a - b))
    (f : Q[X]) (hz : ∀ a ∈ l, f.eval a = 0) : (l.map fun a => X - C a).prod ∣ f := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    have hfa : f.IsRoot a := hz a (List.mem_cons_self ..)
    have hf : (X - C a) * (f /ₘ (X - C a)) = f := mul_divByMonic_eq_iff_isRoot.mpr hfa
    have hg : ∀ b ∈ l, (f /ₘ (X - C a)).eval b = 0 := by
      intro b hb
      have h1 := hz b (List.mem_cons_of_mem a hb)
      rw [← hf, eval_mul, eval_sub, eval_X, eval_C] at h1
      have hu : IsUnit (b - a) := by rw [← neg_sub]; exact (hl.1 b hb).neg
      exact hu.mul_right_eq_zero.mp h1
    rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [← hf]
    exact mul_dvd_mul_left _ (ih hl.2 _ hg)
theorem b12v_interp {Q : Type*} [CommRing Q] [Nontrivial Q] (l : List Q)
    (hl : l.Pairwise fun a b => IsUnit (a - b)) (f : Q[X]) (hz : ∀ a ∈ l, f.eval a = 0)
    (hdeg : f.natDegree < l.length) : f = 0 := by
  obtain ⟨h, hh⟩ := b12v_prod_dvd l hl f hz
  by_contra hf0
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hf0 hh
  have e : (l.map fun a => X - C a).prod = ((l : Multiset Q).map fun a => X - C a).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hmon : ((l : Multiset Q).map fun a => X - C a).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hd := natDegree_multiset_prod_X_sub_C_eq_card (l : Multiset Q)
  rw [hh, e, hmon.natDegree_mul' hh0, hd, Multiset.coe_card] at hdeg
  omega
set_option maxHeartbeats 8000000 in
theorem b12v_root (beta : ℕ → ℤ) (p : ℕ) [hpf : Fact p.Prime] (h5 : 5 < p)
    (x0 y0 : ℤ) (hxy : (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2) (Z : ℤ) (hZ : Z = 12 * x0 ^ 2 - 2 * p)
    (hv : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
      (p % 15 = 2 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))))
    (th : ℕ → ℤ) (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0)
    (w : WittVector p (GaloisField p 4)) (hw15 : w ^ 15 = 1) (hw3 : w ^ 3 ≠ 1) (hw5 : w ^ 5 ≠ 1)
    (hwf : WittVector.frobenius w = w ^ p) (tW : WittVector p (GaloisField p 4)) (htW : 10 * tW = 1)
    (kW zW : WittVector p (GaloisField p 4)) (hkW : kW = (w ^ 2 + w ^ 4 + w ^ 5 + w ^ 7)) (hzW : zW = tW ^ 3 * (875 - 1000 * kW + 4625 * kW ^ 2 + 3250 * kW ^ 3 - 6750 * kW ^ 4 + 4125 * kW ^ 5 + 250 * kW ^ 6 + 625 * kW ^ 7)) :
    (p % 15 = 2 → (p : WittVector p (GaloisField p 4)) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : WittVector p (GaloisField p 4)) * zW ^ n) ^ 2 -
      ((Z : ℤ) : WittVector p (GaloisField p 4)) * (tW ^ 3 * (975 - 100 * kW - 75 * kW ^ 2 - 750 * kW ^ 3 - 1750 * kW ^ 4 - 4575 * kW ^ 5 - 1050 * kW ^ 6 - 475 * kW ^ 7))) ∧
    (p % 15 = 8 → (p : WittVector p (GaloisField p 4)) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : WittVector p (GaloisField p 4)) * zW ^ n) ^ 2 -
      ((Z : ℤ) : WittVector p (GaloisField p 4)) * (tW ^ 2 * (4565 + 785 * kW - 3480 * kW ^ 2 - 2250 * kW ^ 3 + 5600 * kW ^ 4 - 1805 * kW ^ 5 + 105 * kW ^ 6 - 340 * kW ^ 7))) := by
  have : CharZero (WittVector p (GaloisField p 4)) := b12v_W_charZero p
  have hloc := b12v_W_loc p (κ := GaloisField p 4)
  have hnu := b12v_W_nu p (κ := GaloisField p 4)
  have hsep := b12v_W_sep p (κ := GaloisField p 4)
  have hΦ := b12v_cyc w hw15 hw3 hw5
  have hk8 : kW ^ 8 + kW ^ 7 + 7 * kW ^ 6 - 7 * kW ^ 5 + 7 * kW ^ 3 + 7 * kW ^ 2 - kW + 1 = 0 := by
    rw [hkW]; linear_combination (w ^ 48 + w ^ 47 + 9*w ^ 46 + 16*w ^ 45 + 44*w ^ 44 + 99*w ^ 43 + 175*w ^ 42 + 364*w ^ 41 + 587*w ^ 40 + 986*w ^ 39 + 1552*w ^ 38 + 2211*w ^ 37 + 3218*w ^ 36 + 4213*w ^ 35 + 5439*w ^ 34 + 6701*w ^ 33 + 7745*w ^ 32 + 8803*w ^ 31 + 9314*w ^ 30 + 9579*w ^ 29 + 9290*w ^ 28 + 8576*w ^ 27 + 7532*w ^ 26 + 6104*w ^ 25 + 4787*w ^ 24 + 3247*w ^ 23 + 2105*w ^ 22 + 1124*w ^ 21 + 348*w ^ 20 + 48*w ^ 19 - 244*w ^ 18 - 251*w ^ 17 - 172*w ^ 16 - 131*w ^ 15 - 5*w ^ 14 + 57*w ^ 13 + 79*w ^ 12 + 121*w ^ 11 + 93*w ^ 10 + 85*w ^ 9 + 63*w ^ 8 + 33*w ^ 7 + 25*w ^ 6 + 4*w ^ 5 + 5*w ^ 4 - w ^ 3 + w + 1) * hΦ
  obtain ⟨yW, hyW⟩ : ∃ yW : WittVector p (GaloisField p 4), yW = tW ^ 3 * (-121875 - 21000 * kW + 93375 * kW ^ 2 + 60750 * kW ^ 3 - 149250 * kW ^ 4 + 50875 * kW ^ 5 - 2250 * kW ^ 6 + 9375 * kW ^ 7) := ⟨_, rfl⟩
  have hσt : WittVector.frobenius tW = tW := by
    have h := congrArg WittVector.frobenius htW
    rw [map_mul, map_ofNat, map_one] at h
    linear_combination tW * h - WittVector.frobenius tW * htW
  have hwp : w ^ p = w ^ (p % 15) := b12v_pow15 w hw15 p
  have hs2 : p % 15 = 2 → WittVector.frobenius zW = tW ^ 3 * (-125 + 125 * kW ^ 2 + 250 * kW ^ 3 + 250 * kW ^ 4 + 1125 * kW ^ 5 + 250 * kW ^ 6 + 125 * kW ^ 7) := by
    intro h
    have hσw : WittVector.frobenius w = w ^ 2 := by rw [hwf, hwp, h]
    have hσk : WittVector.frobenius kW = w ^ 6 - 2*w ^ 5 + w ^ 4 - w ^ 2 + w - 1 := by
      rw [hkW]; simp only [map_add, map_pow, hσw]
      linear_combination (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 2 + 1) * hΦ
    rw [hzW]; simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, hσt, hσk]
    rw [hkW]; linear_combination (tW ^ 3 * (-125*w ^ 41 - 125*w ^ 40 - 1000*w ^ 39 - 1750*w ^ 38 - 4375*w ^ 37 - 9500*w ^ 36 - 15625*w ^ 35 - 30125*w ^ 34 - 54750*w ^ 33 - 24750*w ^ 32 - 288250*w ^ 31 + 305625*w ^ 30 - 999875*w ^ 29 + 724750*w ^ 28 - 849375*w ^ 27 - 978750*w ^ 26 + 1962750*w ^ 25 - 3995250*w ^ 24 + 3154375*w ^ 23 - 2030625*w ^ 22 - 1646875*w ^ 21 + 3855000*w ^ 20 - 5611875*w ^ 19 + 4396875*w ^ 18 - 2241125*w ^ 17 - 860625*w ^ 16 + 2895000*w ^ 15 - 3769875*w ^ 14 + 3142625*w ^ 13 - 1754750*w ^ 12 + 184750*w ^ 11 + 922000*w ^ 10 - 1382125*w ^ 9 + 1213250*w ^ 8 - 733000*w ^ 7 + 219125*w ^ 6 + 102125*w ^ 5 - 222375*w ^ 4 + 184625*w ^ 3 - 104125*w ^ 2 + 42125*w - 7875)) * hΦ
  have hs8 : p % 15 = 8 → WittVector.frobenius zW = tW ^ 3 * (6125 + 1750 * kW - 7875 * kW ^ 2 - 5250 * kW ^ 3 + 12250 * kW ^ 4 - 5125 * kW ^ 5 - 875 * kW ^ 7) := by
    intro h
    have hσw : WittVector.frobenius w = w ^ 8 := by rw [hwf, hwp, h]
    have hσk : WittVector.frobenius kW = -w ^ 6 - w ^ 5 + w ^ 2 - 1 := by
      rw [hkW]; simp only [map_add, map_pow, hσw]
      linear_combination (w ^ 48 + w ^ 47 + w ^ 46 - w ^ 43 - w ^ 42 - w ^ 41 + w ^ 33 + 2*w ^ 32 + 2*w ^ 31 + w ^ 30 - w ^ 28 - 2*w ^ 27 - 2*w ^ 26 - w ^ 25 + w ^ 24 + w ^ 23 + w ^ 22 - w ^ 19 + w ^ 17 + 2*w ^ 16 + w ^ 15 - w ^ 13 - 2*w ^ 12 - 2*w ^ 11 - w ^ 10 + w ^ 9 + 2*w ^ 8 + 2*w ^ 7 + w ^ 6 - w ^ 4 - w ^ 3 + w + 1) * hΦ
    rw [hzW]; simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, hσt, hσk]
    rw [hkW]; linear_combination (tW ^ 3 * (875*w ^ 41 + 875*w ^ 40 + 7000*w ^ 39 + 12250*w ^ 38 + 30625*w ^ 37 + 66500*w ^ 36 + 109375*w ^ 35 + 212875*w ^ 34 + 319625*w ^ 33 + 484125*w ^ 32 + 701750*w ^ 31 + 915250*w ^ 30 + 1266750*w ^ 29 + 1601250*w ^ 28 + 1932750*w ^ 27 + 2110000*w ^ 26 + 1957500*w ^ 25 + 1645125*w ^ 24 + 1305750*w ^ 23 + 1218000*w ^ 22 + 1233625*w ^ 21 + 1085000*w ^ 20 + 465750*w ^ 19 - 441000*w ^ 18 - 939250*w ^ 17 - 795875*w ^ 16 - 116125*w ^ 15 + 415750*w ^ 14 + 243250*w ^ 13 - 240875*w ^ 12 - 497750*w ^ 11 - 283500*w ^ 10 + 188875*w ^ 9 + 376000*w ^ 8 + 180000*w ^ 7 - 68375*w ^ 6 - 127750*w ^ 5 - 41875*w ^ 4 + 48250*w ^ 3 + 34125*w ^ 2 - 14125*w - 14125)) * hΦ
  have hI : Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2} ≤ (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}).comap WittVector.frobenius := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at *
    obtain ⟨c, rfl⟩ := ha
    exact ⟨WittVector.frobenius c, by rw [map_mul, map_pow, map_natCast]⟩
  have hM : (p : WittVector p (GaloisField p 4)) ^ 2 ∣ (∑ n ∈ Finset.range p, ((beta n : ℤ) : WittVector p (GaloisField p 4)) * zW ^ n) *
      (zW ^ p - WittVector.frobenius zW) + (p : WittVector p (GaloisField p 4)) * zW ^ p * ∑ n ∈ Finset.range p, ((th n : ℤ) : WittVector p (GaloisField p 4)) * zW ^ n := by
    have hpp : ((p : ℕ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ^ 2 = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hσ : ∀ a : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}, ∃ b : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2},
        Ideal.quotientMap _ WittVector.frobenius hI a = a ^ p + ((p : ℕ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) * b := by
      intro a
      obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b0, hb0⟩ := b12v_W_frob p a0
      exact ⟨Ideal.Quotient.mk _ b0, by rw [Ideal.quotientMap_mk, hb0, map_add, map_mul, map_pow, map_natCast]⟩
    have hk' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) hk8
    have ht' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) htW
    have hz' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) hzW
    have hy' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) hyW
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero, map_neg] at hk' ht' hz' hy'
    have key := hPA _ _ _ _ _ (Ideal.quotientMap _ WittVector.frobenius hI) hk' ht' hz' hy' hpp hσ
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_add, map_sub, map_mul, map_pow, map_sum, map_intCast, map_natCast]
    simpa only [Ideal.quotientMap_mk] using key
  have hc := hv p hpf.out h5 _ hloc hnu hsep kW tW zW (WittVector.frobenius zW) _ _ th hk8 htW hzW rfl rfl
    hth0 hth1 hrel hs2 hs8 hM x0 y0 hxy
  rw [hZ]
  exact hc
set_option maxHeartbeats 8000000 in
theorem b12v_sqA2 (beta : ℕ → ℤ) (p : ℕ) [hpf : Fact p.Prime] (h5 : 5 < p) (h15 : p % 15 = 2)
    (x0 y0 : ℤ) (hxy : (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2) (hv : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
      (p % 15 = 2 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))))
    (th : ℕ → ℤ) (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0)
    (A : Type) [CommRing A] (k t x : A) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (ht : 10 * t = 1) (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0) :
    (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((12 * x0 ^ 2 - 2 * p : ℤ) : A) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7)) := by
  obtain ⟨c, m, hcm⟩ := b12v_inv10 p hpf.out h5
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = 12 * x0 ^ 2 - 2 * p := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨H, hH⟩ : ∃ H : ℤ[X], H = (∑ n ∈ Finset.range p, C (beta n) * ((C c ^ 3 * (875 - 1000 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) + 4625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 + 3250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 - 6750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 + 4125 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 + 250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 + 625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7))) ^ n) ^ 2 - C Z * (C c ^ 3 * (975 - 100 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) - 75 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 - 750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 - 1750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 - 4575 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 - 1050 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 - 475 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7)) := ⟨_, rfl⟩
  have hev : ∀ (R : Type) [CommRing R] (v : R), aeval v H = (∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) * (((c : ℤ) : R) ^ 3 * (975 - 100 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) - 75 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 - 750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 1750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 - 4575 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 - 1050 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 - 475 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7)) := by
    intro R _ v
    rw [hH]
    simp only [map_sub, map_mul, map_pow, map_add, map_sum, aeval_X, aeval_C, algebraMap_int_eq,
      eq_intCast, map_ofNat, map_intCast]
  have hev' : ∀ (R : Type) [CommRing R] (v : R), (H.map (Int.castRingHom R)).eval v = (∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) * (((c : ℤ) : R) ^ 3 * (975 - 100 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) - 75 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 - 750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 1750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 - 4575 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 - 1050 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 - 475 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7)) := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hev R v
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ[X], Φ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := ⟨_, rfl⟩
  have hΦm : Φ.Monic := by rw [hΦ]; monicity!
  have hΦd : Φ.natDegree = 8 := by rw [hΦ]; compute_degree!
  have hΦ1 : Φ ≠ 1 := by intro h; rw [h, natDegree_one] at hΦd; omega
  have hΦev : ∀ (R : Type) [CommRing R] (v : R), aeval v Φ = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [hΦ]
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]
  have hΦev' : ∀ (R : Type) [CommRing R] (v : R), (Φ.map (Int.castRingHom R)).eval v = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hΦev R v
  have hcoef : ∀ i : ℕ, (p : ℤ) ^ 2 ∣ (H %ₘ Φ).coeff i := by
    have : CharZero (WittVector p (GaloisField p 4)) := b12v_W_charZero p
    obtain ⟨u, hu⟩ := b12v_zeta p (Or.inl h15)
    have hfin : IsOfFinOrder (u : GaloisField p 4) := orderOf_pos_iff.mp (by rw [orderOf_units, hu]; norm_num)
    have hord : orderOf (u : GaloisField p 4) = 15 := by rw [orderOf_units, hu]
    have hζ1 : ∀ n : ℕ, (WittVector.teichmuller p (u : GaloisField p 4)) ^ n = 1 ↔ 15 ∣ n := by
      intro n
      constructor
      · intro h
        have h' := congrArg WittVector.constantCoeff h
        rw [map_pow, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h'
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h'
      · rintro ⟨j, rfl⟩
        rw [← map_pow, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, map_one]
    have hζu : ∀ a b : ℕ, a % 15 ≠ b % 15 → IsUnit ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a - (WittVector.teichmuller p (u : GaloisField p 4)) ^ b) := by
      intro a b hab
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_pow, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_ne_zero]
      intro h
      have := hfin.pow_inj_mod.mp h
      rw [hord] at this
      exact hab this
    have hζf : WittVector.frobenius (WittVector.teichmuller p (u : GaloisField p 4)) = (WittVector.teichmuller p (u : GaloisField p 4)) ^ p := by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
    have hnd := b12v_nd10 p hpf.out h5
    obtain ⟨tW, htW⟩ : ∃ tW : WittVector p (GaloisField p 4), 10 * tW = 1 := by
      have h10 := b12v_W_unit p (κ := GaloisField p 4) 10 hnd
      rw [Nat.cast_ofNat] at h10
      exact h10.exists_right_inv
    have hcQ : ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) = Ideal.Quotient.mk _ tW := by
      have hp2 : ((p : ℕ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ^ 2 = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})), ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have h10 : (10 : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) * ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) = 1 := by
        have := congrArg (Int.cast : ℤ → WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) hcm
        push_cast at this
        rw [this, hp2, zero_mul, add_zero]
      have ht' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) htW
      rw [map_mul, map_ofNat, map_one] at ht'
      linear_combination (Ideal.Quotient.mk _ tW) * h10 - ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) * ht'
    have : Nontrivial (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) := by
      rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff two_ne_zero]
      exact b12v_W_nu p
    have hw : ∀ a ∈ ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ), ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 15 = 1 ∧
        ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 3 ≠ 1 ∧ ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 5 ≠ 1 := by
      intro a ha
      refine ⟨by rw [← pow_mul, hζ1]; exact Dvd.intro_left a rfl, ?_, ?_⟩
      · rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hvan : ∀ a ∈ ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ),
        (H.map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).eval (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) = 0 := by
      intro a ha
      obtain ⟨hw15, hw3, hw5⟩ := hw a ha
      have hwf : WittVector.frobenius ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) = ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ p := by
        rw [map_pow, hζf, ← pow_mul, ← pow_mul, mul_comm]
      obtain ⟨kW, hkW⟩ : ∃ kW : WittVector p (GaloisField p 4), kW = ((WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 2 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 4 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 5 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 7) := ⟨_, rfl⟩
      obtain ⟨zW, hzW⟩ : ∃ zW : WittVector p (GaloisField p 4), zW = tW ^ 3 * (875 - 1000 * kW + 4625 * kW ^ 2 + 3250 * kW ^ 3 - 6750 * kW ^ 4 + 4125 * kW ^ 5 + 250 * kW ^ 6 + 625 * kW ^ 7) := ⟨_, rfl⟩
      have hdv := (b12v_root beta p h5 x0 y0 hxy Z hZ hv th hth0 hth1 hrel hPA _ hw15 hw3 hw5 hwf
        tW htW kW zW hkW hzW).1 h15
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr hdv)
      rw [hzW, hkW] at h0
      rw [hev', hcQ]
      simpa only [map_sub, map_mul, map_pow, map_add, map_sum, map_intCast, map_ofNat] using h0
    have hl : List.Pairwise (fun a b => IsUnit (a - b)) (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) := by
      rw [List.pairwise_map]
      have hd : ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).Pairwise (fun a b => a % 15 ≠ b % 15) := by decide
      exact hd.imp fun {a b} hab => by rw [← map_sub]; exact (hζu a b hab).map _
    have hz : ∀ v ∈ (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)), ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).eval v = 0 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      have hsplit := modByMonic_add_div H Φ
      rw [eq_sub_of_add_eq hsplit, Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, hvan a ha, hΦev']
      obtain ⟨hw15, hw3, hw5⟩ := hw a ha
      have hc := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) (b12v_cyc _ hw15 hw3 hw5)
      simp only [map_add, map_sub, map_pow, map_one, map_zero] at hc ⊢
      rw [hc, zero_mul, sub_zero]
    have hdeg : ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).natDegree < List.length (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) := by
      have h1 := natDegree_modByMonic_lt H hΦm hΦ1
      have h2 := natDegree_map_le (f := Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) (p := H %ₘ Φ)
      simp only [List.length_map, List.length_cons, List.length_nil]
      omega
    have hzero := b12v_interp _ hl _ hz hdeg
    intro i
    have hci := congrArg (fun f => f.coeff i) hzero
    simp only [coeff_map, coeff_zero, eq_intCast] at hci
    rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hci
    exact b12v_W_intdvd p 2 _ hci
  obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).mpr hcoef
  obtain ⟨s, hs⟩ : ∃ s : A, 40 * s = 1 := ⟨25 * t ^ 3, by linear_combination (100 * t ^ 2 + 10 * t + 1) * ht⟩
  obtain ⟨vA, hvA⟩ : ∃ v : A, v = s * (-3 + 92 * k + 127 * k ^ 2 - 26 * k ^ 3 - 82 * k ^ 4 + 107 * k ^ 5 + 18 * k ^ 6 + 15 * k ^ 7) := ⟨_, rfl⟩
  have hΦA : vA ^ 8 - vA ^ 7 + vA ^ 5 - vA ^ 4 + vA ^ 3 - vA + 1 = 0 := by
    rw [hvA]; linear_combination (2562890625*k ^ 48*s ^ 8 + 22040859375*k ^ 47*s ^ 8 + 209610281250*k ^ 46*s ^ 8 + 1018513237500*k ^ 45*s ^ 8 + 5137752796875*k ^ 44*s ^ 8 + 15564505752000*k ^ 43*s ^ 8 + 51029238808575*k ^ 42*s ^ 8 + 88890514903440*k ^ 41*s ^ 8 + 213192858000681*k ^ 40*s ^ 8 + 120738372580026*k ^ 39*s ^ 8 + 532562862574008*k ^ 38*s ^ 8 + 28677257012079*k ^ 37*s ^ 8 + 2617867363503087*k ^ 36*s ^ 8 + 1279214195020200*k ^ 35*s ^ 8 + 5467595469784692*k ^ 34*s ^ 8 - 1907477194122504*k ^ 33*s ^ 8 - 718391252690867*k ^ 32*s ^ 8 + 17428616828942899*k ^ 31*s ^ 8 + 23473558388493264*k ^ 30*s ^ 8 + 28358430218460418*k ^ 29*s ^ 8 - 43829299446980266*k ^ 28*s ^ 8 - 76498121613306643*k ^ 27*s ^ 8 + 229361559358499131*k ^ 26*s ^ 8 + 236089791268650860*k ^ 25*s ^ 8 - 418185260504880894*k ^ 24*s ^ 8 - 255936333748574692*k ^ 23*s ^ 8 + 756177995374164339*k ^ 22*s ^ 8 + 375983903162528947*k ^ 21*s ^ 8 - 812186832091579474*k ^ 20*s ^ 8 - 279117635063198642*k ^ 19*s ^ 8 + 871017023331796344*k ^ 18*s ^ 8 + 362162656951697677*k ^ 17*s ^ 8 - 575672797581698299*k ^ 16*s ^ 8 - 234775675118696880*k ^ 15*s ^ 8 + 407410447779598836*k ^ 14*s ^ 8 + 250431395246466928*k ^ 13*s ^ 8 - 128364357503114521*k ^ 12*s ^ 8 - 112514844532344143*k ^ 11*s ^ 8 + 52551841525745984*k ^ 10*s ^ 8 + 72921649080702966*k ^ 9*s ^ 8 + 13670888775143993*k ^ 8*s ^ 8 - 11359779347469976*k ^ 7*s ^ 8 - 4860833680664593*k ^ 6*s ^ 8 + 1001408088036960*k ^ 5*s ^ 8 + 865071218041547*k ^ 4*s ^ 8 + 5431538405116*k ^ 3*s ^ 8 - 86576929267302*k ^ 2*s ^ 8 - 7748985606631*k*s ^ 8 + 7042132382041*s ^ 8) * hk + (170859375*k ^ 49*s ^ 7 + 1435218750*k ^ 48*s ^ 7 + 13698365625*k ^ 47*s ^ 7 + 65222718750*k ^ 46*s ^ 7 + 330109880625*k ^ 45*s ^ 7 + 973372883175*k ^ 44*s ^ 7 + 3217640480145*k ^ 43*s ^ 7 + 5290533842787*k ^ 42*s ^ 7 + 13220957548071*k ^ 41*s ^ 7 + 5308059874131*k ^ 40*s ^ 7 + 34909036510698*k ^ 39*s ^ 7 - 5503526148519*k ^ 38*s ^ 7 + 181004283681900*k ^ 37*s ^ 7 + 50194650505923*k ^ 36*s ^ 7 + 379546968136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 - 214565349332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 + 33403237342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 + 1133267192082446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 + 1468296002739951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 + 1858893438607430*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 - 3288745250546748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 - 4457480019394111*k ^ 28*s ^ 7 + 4490386200*k ^ 28*s ^ 6 + 112259655*k ^ 28*s ^ 5 + 50625*k ^ 28*s ^ 4 + 15865848773773622*k ^ 27*s ^ 7 - 191401210200*k ^ 27*s ^ 6 - 4785030255*k ^ 27*s ^ 5 + 243000*k ^ 27*s ^ 4 + 13522563159132603*k ^ 26*s ^ 7 + 199594334400*k ^ 26*s ^ 6 + 4989858360*k ^ 26*s ^ 5 + 1881900*k ^ 26*s ^ 4 - 27490347200308806*k ^ 25*s ^ 7 - 1028416071080*k ^ 25*s ^ 6 - 25710401777*k ^ 25*s ^ 5 + 4443120*k ^ 25*s ^ 4 - 13245746830903370*k ^ 24*s ^ 7 - 445057597600*k ^ 24*s ^ 6 - 11126439940*k ^ 24*s ^ 5 + 17465166*k ^ 24*s ^ 4 + 47793011627461785*k ^ 23*s ^ 7 - 991365786400*k ^ 23*s ^ 6 - 24784144660*k ^ 23*s ^ 5 + 11569716*k ^ 23*s ^ 4 + 21223346002549020*k ^ 22*s ^ 7 + 838757939400*k ^ 22*s ^ 6 + 20968948485*k ^ 22*s ^ 5 + 44454900*k ^ 22*s ^ 4 - 48356871325706735*k ^ 21*s ^ 7 + 2483369469600*k ^ 21*s ^ 6 + 62084236740*k ^ 21*s ^ 5 - 57596544*k ^ 21*s ^ 4 - 3375*k ^ 21*s ^ 3 - 15325337248188320*k ^ 20*s ^ 7 - 8179217175320*k ^ 20*s ^ 6 - 204480429383*k ^ 20*s ^ 5 + 115414849*k ^ 20*s ^ 4 - 12150*k ^ 20*s ^ 3 + 51078807004449710*k ^ 19*s ^ 7 - 9431652764000*k ^ 19*s ^ 6 - 235791319100*k ^ 19*s ^ 5 + 28028104*k ^ 19*s ^ 4 - 86805*k ^ 19*s ^ 3 + 23056178717495835*k ^ 18*s ^ 7 + 14717781657200*k ^ 18*s ^ 6 + 367944541430*k ^ 18*s ^ 5 + 415106534*k ^ 18*s ^ 4 - 123822*k ^ 18*s ^ 3 - 30391044671205556*k ^ 17*s ^ 7 + 8276619310800*k ^ 17*s ^ 6 + 206915482770*k ^ 17*s ^ 5 + 130948800*k ^ 17*s ^ 4 - 468819*k ^ 17*s ^ 3 - 14395717996311863*k ^ 16*s ^ 7 - 26819837720000*k ^ 16*s ^ 6 - 670495943000*k ^ 16*s ^ 5 - 895374856*k ^ 16*s ^ 4 + 207513*k ^ 16*s ^ 3 + 21572583212575212*k ^ 15*s ^ 7 - 12951406899560*k ^ 15*s ^ 6 - 323785172489*k ^ 15*s ^ 5 + 445220316*k ^ 15*s ^ 4 - 572219*k ^ 15*s ^ 3 + 16545511585855836*k ^ 14*s ^ 7 + 24108634972400*k ^ 14*s ^ 6 + 602715874310*k ^ 14*s ^ 5 + 2192103580*k ^ 14*s ^ 4 + 1068465*k ^ 14*s ^ 3 - 4006952756150583*k ^ 13*s ^ 7 + 6810673861800*k ^ 13*s ^ 6 + 170266846545*k ^ 13*s ^ 5 - 506825940*k ^ 13*s ^ 4 - 3026934*k ^ 13*s ^ 3 - 6101082829738350*k ^ 12*s ^ 7 - 23633129000800*k ^ 12*s ^ 6 - 590828225020*k ^ 12*s ^ 5 - 2085845320*k ^ 12*s ^ 4 - 4146443*k ^ 12*s ^ 3 + 1933968397071861*k ^ 11*s ^ 7 - 9961350290400*k ^ 11*s ^ 6 - 249033757260*k ^ 11*s ^ 5 + 1191452880*k ^ 11*s ^ 4 + 4506711*k ^ 11*s ^ 3 + 4342167980254994*k ^ 10*s ^ 7 + 10267001041720*k ^ 10*s ^ 6 + 256675026043*k ^ 10*s ^ 5 + 2382201550*k ^ 10*s ^ 4 + 2972847*k ^ 10*s ^ 3 + 1793687761953781*k ^ 9*s ^ 7 + 3611019116400*k ^ 9*s ^ 6 + 90275477910*k ^ 9*s ^ 5 - 386497416*k ^ 9*s ^ 4 - 8879395*k ^ 9*s ^ 3 - 30286511470323*k ^ 8*s ^ 7 - 6132775045000*k ^ 8*s ^ 6 - 153319376125*k ^ 8*s ^ 5 - 1171520431*k ^ 8*s ^ 4 - 5348442*k ^ 8*s ^ 3 - 184333027364903*k ^ 7*s ^ 7 - 3911570011000*k ^ 7*s ^ 6 - 97789250275*k ^ 7*s ^ 5 + 391707720*k ^ 7*s ^ 4 + 4439451*k ^ 7*s ^ 3 + 600*k ^ 7*s ^ 2 + 15*k ^ 7*s - 6164646680293*k ^ 6*s ^ 7 - 33155142400*k ^ 6*s ^ 6 - 828878560*k ^ 6*s ^ 5 + 835586284*k ^ 6*s ^ 4 + 1880603*k ^ 6*s ^ 3 + 720*k ^ 6*s ^ 2 + 18*k ^ 6*s + 11830033591685*k ^ 5*s ^ 7 + 273683164520*k ^ 5*s ^ 6 + 6842079113*k ^ 5*s ^ 5 + 196160476*k ^ 5*s ^ 4 - 3818329*k ^ 5*s ^ 3 + 4280*k ^ 5*s ^ 2 + 107*k ^ 5*s - 4974893264061*k ^ 4*s ^ 7 - 122906952000*k ^ 4*s ^ 6 - 3072673800*k ^ 4*s ^ 5 - 96503226*k ^ 4*s ^ 4 - 3251665*k ^ 4*s ^ 3 - 3280*k ^ 4*s ^ 2 - 82*k ^ 4*s - 2176765351102*k ^ 3*s ^ 7 - 54471338800*k ^ 3*s ^ 6 - 1361783470*k ^ 3*s ^ 5 - 32450536*k ^ 3*s ^ 4 - 609274*k ^ 3*s ^ 3 - 1040*k ^ 3*s ^ 2 - 26*k ^ 3*s + 738329688289*k ^ 2*s ^ 7 + 18459305800*k ^ 2*s ^ 6 + 461482645*k ^ 2*s ^ 5 + 11481220*k ^ 2*s ^ 4 + 275947*k ^ 2*s ^ 3 + 5080*k ^ 2*s ^ 2 + 127*k ^ 2*s + 369777909476*k*s ^ 7 + 9244436000*k*s ^ 6 + 231110900*k*s ^ 5 + 5778704*k*s ^ 4 + 144716*k*s ^ 3 + 3680*k*s ^ 2 + 92*k*s - 176053309387*s ^ 7 - 4401332680*s ^ 6 - 110033317*s ^ 5 - 2750839*s ^ 4 - 68773*s ^ 3 - 1720*s ^ 2 - 43*s - 1) * hs
  have hgA : (vA ^ 2 + vA ^ 4 + vA ^ 5 + vA ^ 7) = k := by
    rw [hvA]; linear_combination (6834375000*k ^ 41*s ^ 8 + 50574375000*k ^ 40*s ^ 8 + 449519625000*k ^ 39*s ^ 8 + 1853209125000*k ^ 38*s ^ 8 + 8558569350000*k ^ 37*s ^ 8 + 20502678852000*k ^ 36*s ^ 8 + 60863557528800*k ^ 35*s ^ 8 + 63655206043680*k ^ 34*s ^ 8 + 166581583891560*k ^ 33*s ^ 8 - 46284232605480*k ^ 32*s ^ 8 + 520136000184240*k ^ 31*s ^ 8 + 186925374913680*k ^ 30*s ^ 8 + 2228617107328920*k ^ 29*s ^ 8 + 540346638932040*k ^ 28*s ^ 8 - 489502650874720*k ^ 27*s ^ 8 + 511329161165760*k ^ 26*s ^ 8 + 2876316398995520*k ^ 25*s ^ 8 + 19121834913110480*k ^ 24*s ^ 8 + 3405963244181960*k ^ 23*s ^ 8 - 40979503080371480*k ^ 22*s ^ 8 + 17902600065047040*k ^ 21*s ^ 8 + 89738985184286880*k ^ 20*s ^ 8 - 19652255591333160*k ^ 19*s ^ 8 - 98258580283338920*k ^ 18*s ^ 8 + 46957355269624560*k ^ 17*s ^ 8 + 120793099738863520*k ^ 16*s ^ 8 - 20229139118627360*k ^ 15*s ^ 8 - 81868652387422080*k ^ 14*s ^ 8 + 23720376595533240*k ^ 13*s ^ 8 + 71225723826781480*k ^ 12*s ^ 8 + 10277525288377360*k ^ 11*s ^ 8 - 24258472472131280*k ^ 10*s ^ 8 - 1992356468637080*k ^ 9*s ^ 8 + 15149224735534040*k ^ 8*s ^ 8 + 9411700840129280*k ^ 7*s ^ 8 + 1451428543669760*k ^ 6*s ^ 8 - 271829293294080*k ^ 5*s ^ 8 + 143582017311120*k ^ 4*s ^ 8 + 164657196002840*k ^ 3*s ^ 8 + 23477715507480*k ^ 2*s ^ 8 - 8800569020440*k*s ^ 8 + 37055720520*s ^ 8) * hk + (-170859375*k ^ 49*s ^ 7 - 1435218750*k ^ 48*s ^ 7 - 13698365625*k ^ 47*s ^ 7 - 65222718750*k ^ 46*s ^ 7 - 330109880625*k ^ 45*s ^ 7 - 973372883175*k ^ 44*s ^ 7 - 3217640480145*k ^ 43*s ^ 7 - 5290533842787*k ^ 42*s ^ 7 - 13220957548071*k ^ 41*s ^ 7 - 5308059874131*k ^ 40*s ^ 7 - 34909036510698*k ^ 39*s ^ 7 + 5503526148519*k ^ 38*s ^ 7 - 181004283681900*k ^ 37*s ^ 7 - 50194650505923*k ^ 36*s ^ 7 - 379549398136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 + 214550769332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 - 33524899342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 - 1133658778482446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 - 1469966641779951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 - 1861482648665030*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 + 3281173716434748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 + 4457832770290111*k ^ 28*s ^ 7 + 4328386200*k ^ 28*s ^ 6 + 108209655*k ^ 28*s ^ 5 - 50625*k ^ 28*s ^ 4 - 15881191974589622*k ^ 27*s ^ 7 - 192178810200*k ^ 27*s ^ 6 - 4804470255*k ^ 27*s ^ 5 - 243000*k ^ 27*s ^ 4 - 13506836495580603*k ^ 26*s ^ 7 + 193572254400*k ^ 26*s ^ 6 + 4839306360*k ^ 26*s ^ 5 - 1881900*k ^ 26*s ^ 4 + 27407505195262406*k ^ 25*s ^ 7 - 1042634055080*k ^ 25*s ^ 6 - 26065851377*k ^ 25*s ^ 5 - 4443120*k ^ 25*s ^ 4 + 13207906681847370*k ^ 24*s ^ 7 - 500946128800*k ^ 24*s ^ 6 - 12523653220*k ^ 24*s ^ 5 - 17465166*k ^ 24*s ^ 4 - 47873801814021785*k ^ 23*s ^ 7 - 1028388877600*k ^ 23*s ^ 6 - 25709721940*k ^ 23*s ^ 5 - 11569716*k ^ 23*s ^ 4 - 21161935594597020*k ^ 22*s ^ 7 + 696502259400*k ^ 22*s ^ 6 + 17412556485*k ^ 22*s ^ 5 - 44454900*k ^ 22*s ^ 4 + 48562904600906735*k ^ 21*s ^ 7 + 2667462410400*k ^ 21*s ^ 6 + 66686560260*k ^ 21*s ^ 5 + 57461544*k ^ 21*s ^ 4 + 14656195669490720*k ^ 20*s ^ 7 - 8549322292120*k ^ 20*s ^ 6 - 213733057303*k ^ 20*s ^ 5 - 115900849*k ^ 20*s ^ 4 - 51837149043681710*k ^ 19*s ^ 7 - 9526898216800*k ^ 19*s ^ 6 - 238172455420*k ^ 19*s ^ 5 - 31500304*k ^ 19*s ^ 4 - 21932206805591835*k ^ 18*s ^ 7 + 13381516140400*k ^ 18*s ^ 6 + 334537903510*k ^ 18*s ^ 5 - 420059414*k ^ 18*s ^ 4 + 31035212593029556*k ^ 17*s ^ 7 + 7827578734800*k ^ 17*s ^ 6 + 195689468370*k ^ 17*s ^ 5 - 149701560*k ^ 17*s ^ 4 + 12365270193559863*k ^ 16*s ^ 7 - 23941357348800*k ^ 16*s ^ 6 - 598533933720*k ^ 16*s ^ 5 + 903675376*k ^ 16*s ^ 4 - 22667148845628012*k ^ 15*s ^ 7 - 14412733926760*k ^ 15*s ^ 6 - 360318348169*k ^ 15*s ^ 5 - 468109076*k ^ 15*s ^ 4 - 14894697815903836*k ^ 14*s ^ 7 + 17161709276400*k ^ 14*s ^ 6 + 429042731910*k ^ 14*s ^ 5 - 2149724980*k ^ 14*s ^ 4 - 9000*k ^ 14*s ^ 3 - 225*k ^ 14*s ^ 2 + 4608876138374583*k ^ 13*s ^ 7 + 8237410693800*k ^ 13*s ^ 6 + 205935267345*k ^ 13*s ^ 5 + 384884580*k ^ 13*s ^ 4 - 21600*k ^ 13*s ^ 3 - 540*k ^ 13*s ^ 2 + 4466443934954350*k ^ 12*s ^ 7 - 17232843368800*k ^ 12*s ^ 6 - 430821084220*k ^ 12*s ^ 5 + 1914333200*k ^ 12*s ^ 4 - 141360*k ^ 12*s ^ 3 - 3534*k ^ 12*s ^ 2 - 2871987749583861*k ^ 11*s ^ 7 - 13489133522400*k ^ 11*s ^ 6 - 337228338060*k ^ 11*s ^ 5 - 1013411640*k ^ 11*s ^ 4 - 55680*k ^ 11*s ^ 3 - 1392*k ^ 11*s ^ 2 - 3818909427797394*k ^ 10*s ^ 7 + 2814462769720*k ^ 10*s ^ 6 + 70361569243*k ^ 10*s ^ 5 - 2275634870*k ^ 10*s ^ 4 - 308680*k ^ 10*s ^ 3 - 7717*k ^ 10*s ^ 2 - 1476563196993781*k ^ 9*s ^ 7 + 4317095007600*k ^ 9*s ^ 6 + 107927375190*k ^ 9*s ^ 5 + 54800016*k ^ 9*s ^ 4 + 586960*k ^ 9*s ^ 3 + 14674*k ^ 9*s ^ 2 - 324942469281677*k ^ 8*s ^ 7 - 2747949473800*k ^ 8*s ^ 6 - 68698736845*k ^ 8*s ^ 5 + 943995551*k ^ 8*s ^ 4 - 339680*k ^ 8*s ^ 3 - 8492*k ^ 8*s ^ 2 - 170915760715097*k ^ 7*s ^ 7 - 4969649691000*k ^ 7*s ^ 6 - 124241242275*k ^ 7*s ^ 5 - 269592080*k ^ 7*s ^ 4 - 1386560*k ^ 7*s ^ 3 - 34664*k ^ 7*s ^ 2 - 98569892583707*k ^ 6*s ^ 7 - 2585208339200*k ^ 6*s ^ 6 - 64630208480*k ^ 6*s ^ 5 - 759446964*k ^ 6*s ^ 4 + 22880*k ^ 6*s ^ 3 + 572*k ^ 6*s ^ 2 - 22531841998085*k ^ 5*s ^ 7 - 541228374680*k ^ 5*s ^ 6 - 13530709367*k ^ 5*s ^ 5 - 313159236*k ^ 5*s ^ 4 + 893360*k ^ 5*s ^ 3 + 22334*k ^ 5*s ^ 2 - 2041621167939*k ^ 4*s ^ 7 - 52505908800*k ^ 4*s ^ 6 - 1312647720*k ^ 4*s ^ 5 - 52502574*k ^ 4*s ^ 4 - 473480*k ^ 4*s ^ 3 - 11837*k ^ 4*s ^ 2 - 1995872184898*k ^ 3*s ^ 7 - 49844599600*k ^ 3*s ^ 6 - 1246114990*k ^ 3*s ^ 5 - 29558824*k ^ 3*s ^ 4 - 940960*k ^ 3*s ^ 3 - 23524*k ^ 3*s ^ 2 - 813441864289*k ^ 2*s ^ 7 - 20337110200*k ^ 2*s ^ 6 - 508427755*k ^ 2*s ^ 5 - 12766540*k ^ 2*s ^ 4 - 308080*k ^ 2*s ^ 3 - 7702*k ^ 2*s ^ 2 + 220940618524*k*s ^ 7 + 5523527200*k*s ^ 6 + 138088180*k*s ^ 5 + 3453136*k*s ^ 4 + 86080*k*s ^ 3 + 2152*k*s ^ 2 + 40*k*s + k - 926393013*s ^ 7 - 23159880*s ^ 6 - 578997*s ^ 5 - 14481*s ^ 4 - 360*s ^ 3 - 9*s ^ 2) * hs
  have hcA : ((c : ℤ) : A) = t := by
    have h10 : (10 : A) * ((c : ℤ) : A) = 1 := by
      have := congrArg (Int.cast : ℤ → A) hcm
      push_cast at this
      rw [this, hpp, zero_mul, add_zero]
    linear_combination t * h10 - ((c : ℤ) : A) * ht
  have key := congrArg (aeval vA) (modByMonic_add_div H Φ)
  rw [map_add, map_mul, hev, hΦev, hΦA, zero_mul, add_zero, hr, map_mul, aeval_C, algebraMap_int_eq,
    eq_intCast, Int.cast_pow, Int.cast_natCast, hpp, zero_mul, hcA, hgA, ← hx] at key
  linear_combination -key
set_option maxHeartbeats 8000000 in
theorem b12v_sqA8 (beta : ℕ → ℤ) (p : ℕ) [hpf : Fact p.Prime] (h5 : 5 < p) (h15 : p % 15 = 8)
    (x0 y0 : ℤ) (hxy : (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2) (hv : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
      (p % 15 = 2 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))))
    (th : ℕ → ℤ) (hth0 : th 0 = 0) (hth1 : th 1 = 5) (hrel : ∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n))
    (hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0)
    (A : Type) [CommRing A] (k t x : A) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0) (ht : 10 * t = 1) (hx : x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (hpp : ((p : ℕ) : A) ^ 2 = 0) :
    (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((12 * x0 ^ 2 - 2 * p : ℤ) : A) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7)) := by
  obtain ⟨c, m, hcm⟩ := b12v_inv10 p hpf.out h5
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = 12 * x0 ^ 2 - 2 * p := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨H, hH⟩ : ∃ H : ℤ[X], H = (∑ n ∈ Finset.range p, C (beta n) * ((C c ^ 3 * (875 - 1000 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) + 4625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 + 3250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 - 6750 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 + 4125 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 + 250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 + 625 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7))) ^ n) ^ 2 - C Z * (C c ^ 2 * (4565 + 785 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) - 3480 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 2 - 2250 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 3 + 5600 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 4 - 1805 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 5 + 105 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 6 - 340 * (X ^ 2 + X ^ 4 + X ^ 5 + X ^ 7) ^ 7)) := ⟨_, rfl⟩
  have hev : ∀ (R : Type) [CommRing R] (v : R), aeval v H = (∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) * (((c : ℤ) : R) ^ 2 * (4565 + 785 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) - 3480 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 - 2250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 + 5600 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 - 1805 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 105 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 - 340 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7)) := by
    intro R _ v
    rw [hH]
    simp only [map_sub, map_mul, map_pow, map_add, map_sum, aeval_X, aeval_C, algebraMap_int_eq,
      eq_intCast, map_ofNat, map_intCast]
  have hev' : ∀ (R : Type) [CommRing R] (v : R), (H.map (Int.castRingHom R)).eval v = (∑ n ∈ Finset.range p, ((beta n : ℤ) : R) * ((((c : ℤ) : R) ^ 3 * (875 - 1000 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) + 4625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 + 3250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 - 6750 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 + 4125 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 + 625 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7))) ^ n) ^ 2 - ((Z : ℤ) : R) * (((c : ℤ) : R) ^ 2 * (4565 + 785 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) - 3480 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 2 - 2250 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 3 + 5600 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 4 - 1805 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 5 + 105 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 6 - 340 * (v ^ 2 + v ^ 4 + v ^ 5 + v ^ 7) ^ 7)) := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hev R v
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ[X], Φ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := ⟨_, rfl⟩
  have hΦm : Φ.Monic := by rw [hΦ]; monicity!
  have hΦd : Φ.natDegree = 8 := by rw [hΦ]; compute_degree!
  have hΦ1 : Φ ≠ 1 := by intro h; rw [h, natDegree_one] at hΦd; omega
  have hΦev : ∀ (R : Type) [CommRing R] (v : R), aeval v Φ = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [hΦ]
    simp only [map_sub, map_add, map_pow, aeval_X, map_one]
  have hΦev' : ∀ (R : Type) [CommRing R] (v : R), (Φ.map (Int.castRingHom R)).eval v = v ^ 8 - v ^ 7 + v ^ 5 - v ^ 4 + v ^ 3 - v + 1 := by
    intro R _ v
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact hΦev R v
  have hcoef : ∀ i : ℕ, (p : ℤ) ^ 2 ∣ (H %ₘ Φ).coeff i := by
    have : CharZero (WittVector p (GaloisField p 4)) := b12v_W_charZero p
    obtain ⟨u, hu⟩ := b12v_zeta p (Or.inr h15)
    have hfin : IsOfFinOrder (u : GaloisField p 4) := orderOf_pos_iff.mp (by rw [orderOf_units, hu]; norm_num)
    have hord : orderOf (u : GaloisField p 4) = 15 := by rw [orderOf_units, hu]
    have hζ1 : ∀ n : ℕ, (WittVector.teichmuller p (u : GaloisField p 4)) ^ n = 1 ↔ 15 ∣ n := by
      intro n
      constructor
      · intro h
        have h' := congrArg WittVector.constantCoeff h
        rw [map_pow, map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h'
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h'
      · rintro ⟨j, rfl⟩
        rw [← map_pow, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, map_one]
    have hζu : ∀ a b : ℕ, a % 15 ≠ b % 15 → IsUnit ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a - (WittVector.teichmuller p (u : GaloisField p 4)) ^ b) := by
      intro a b hab
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      rw [← WittVector.constantCoeff_apply, map_sub, map_pow, map_pow, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_ne_zero]
      intro h
      have := hfin.pow_inj_mod.mp h
      rw [hord] at this
      exact hab this
    have hζf : WittVector.frobenius (WittVector.teichmuller p (u : GaloisField p 4)) = (WittVector.teichmuller p (u : GaloisField p 4)) ^ p := by
      rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]
    have hnd := b12v_nd10 p hpf.out h5
    obtain ⟨tW, htW⟩ : ∃ tW : WittVector p (GaloisField p 4), 10 * tW = 1 := by
      have h10 := b12v_W_unit p (κ := GaloisField p 4) 10 hnd
      rw [Nat.cast_ofNat] at h10
      exact h10.exists_right_inv
    have hcQ : ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) = Ideal.Quotient.mk _ tW := by
      have hp2 : ((p : ℕ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ^ 2 = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})), ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      have h10 : (10 : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) * ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) = 1 := by
        have := congrArg (Int.cast : ℤ → WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) hcm
        push_cast at this
        rw [this, hp2, zero_mul, add_zero]
      have ht' := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) htW
      rw [map_mul, map_ofNat, map_one] at ht'
      linear_combination (Ideal.Quotient.mk _ tW) * h10 - ((c : ℤ) : WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) * ht'
    have : Nontrivial (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) := by
      rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff two_ne_zero]
      exact b12v_W_nu p
    have hw : ∀ a ∈ ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ), ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 15 = 1 ∧
        ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 3 ≠ 1 ∧ ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ 5 ≠ 1 := by
      intro a ha
      refine ⟨by rw [← pow_mul, hζ1]; exact Dvd.intro_left a rfl, ?_, ?_⟩
      · rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · rw [← pow_mul, Ne, hζ1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hvan : ∀ a ∈ ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ),
        (H.map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).eval (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) = 0 := by
      intro a ha
      obtain ⟨hw15, hw3, hw5⟩ := hw a ha
      have hwf : WittVector.frobenius ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) = ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a) ^ p := by
        rw [map_pow, hζf, ← pow_mul, ← pow_mul, mul_comm]
      obtain ⟨kW, hkW⟩ : ∃ kW : WittVector p (GaloisField p 4), kW = ((WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 2 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 4 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 5 + (WittVector.teichmuller p (u : GaloisField p 4) ^ a) ^ 7) := ⟨_, rfl⟩
      obtain ⟨zW, hzW⟩ : ∃ zW : WittVector p (GaloisField p 4), zW = tW ^ 3 * (875 - 1000 * kW + 4625 * kW ^ 2 + 3250 * kW ^ 3 - 6750 * kW ^ 4 + 4125 * kW ^ 5 + 250 * kW ^ 6 + 625 * kW ^ 7) := ⟨_, rfl⟩
      have hdv := (b12v_root beta p h5 x0 y0 hxy Z hZ hv th hth0 hth1 hrel hPA _ hw15 hw3 hw5 hwf
        tW htW kW zW hkW hzW).2 h15
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton.mpr hdv)
      rw [hzW, hkW] at h0
      rw [hev', hcQ]
      simpa only [map_sub, map_mul, map_pow, map_add, map_sum, map_intCast, map_ofNat] using h0
    have hl : List.Pairwise (fun a b => IsUnit (a - b)) (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) := by
      rw [List.pairwise_map]
      have hd : ([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).Pairwise (fun a b => a % 15 ≠ b % 15) := by decide
      exact hd.imp fun {a b} hab => by rw [← map_sub]; exact (hζu a b hab).map _
    have hz : ∀ v ∈ (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)), ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).eval v = 0 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      have hsplit := modByMonic_add_div H Φ
      rw [eq_sub_of_add_eq hsplit, Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, hvan a ha, hΦev']
      obtain ⟨hw15, hw3, hw5⟩ := hw a ha
      have hc := congrArg (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) (b12v_cyc _ hw15 hw3 hw5)
      simp only [map_add, map_sub, map_pow, map_one, map_zero] at hc ⊢
      rw [hc, zero_mul, sub_zero]
    have hdeg : ((H %ₘ Φ).map (Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}))).natDegree < List.length (([1, 2, 4, 7, 8, 11, 13, 14] : List ℕ).map fun a => Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2}) ((WittVector.teichmuller p (u : GaloisField p 4)) ^ a)) := by
      have h1 := natDegree_modByMonic_lt H hΦm hΦ1
      have h2 := natDegree_map_le (f := Int.castRingHom (WittVector p (GaloisField p 4) ⧸ Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})) (p := H %ₘ Φ)
      simp only [List.length_map, List.length_cons, List.length_nil]
      omega
    have hzero := b12v_interp _ hl _ hz hdeg
    intro i
    have hci := congrArg (fun f => f.coeff i) hzero
    simp only [coeff_map, coeff_zero, eq_intCast] at hci
    rw [← map_intCast (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (GaloisField p 4)) ^ 2})), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hci
    exact b12v_W_intdvd p 2 _ hci
  obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).mpr hcoef
  obtain ⟨s, hs⟩ : ∃ s : A, 40 * s = 1 := ⟨25 * t ^ 3, by linear_combination (100 * t ^ 2 + 10 * t + 1) * ht⟩
  obtain ⟨vA, hvA⟩ : ∃ v : A, v = s * (-3 + 92 * k + 127 * k ^ 2 - 26 * k ^ 3 - 82 * k ^ 4 + 107 * k ^ 5 + 18 * k ^ 6 + 15 * k ^ 7) := ⟨_, rfl⟩
  have hΦA : vA ^ 8 - vA ^ 7 + vA ^ 5 - vA ^ 4 + vA ^ 3 - vA + 1 = 0 := by
    rw [hvA]; linear_combination (2562890625*k ^ 48*s ^ 8 + 22040859375*k ^ 47*s ^ 8 + 209610281250*k ^ 46*s ^ 8 + 1018513237500*k ^ 45*s ^ 8 + 5137752796875*k ^ 44*s ^ 8 + 15564505752000*k ^ 43*s ^ 8 + 51029238808575*k ^ 42*s ^ 8 + 88890514903440*k ^ 41*s ^ 8 + 213192858000681*k ^ 40*s ^ 8 + 120738372580026*k ^ 39*s ^ 8 + 532562862574008*k ^ 38*s ^ 8 + 28677257012079*k ^ 37*s ^ 8 + 2617867363503087*k ^ 36*s ^ 8 + 1279214195020200*k ^ 35*s ^ 8 + 5467595469784692*k ^ 34*s ^ 8 - 1907477194122504*k ^ 33*s ^ 8 - 718391252690867*k ^ 32*s ^ 8 + 17428616828942899*k ^ 31*s ^ 8 + 23473558388493264*k ^ 30*s ^ 8 + 28358430218460418*k ^ 29*s ^ 8 - 43829299446980266*k ^ 28*s ^ 8 - 76498121613306643*k ^ 27*s ^ 8 + 229361559358499131*k ^ 26*s ^ 8 + 236089791268650860*k ^ 25*s ^ 8 - 418185260504880894*k ^ 24*s ^ 8 - 255936333748574692*k ^ 23*s ^ 8 + 756177995374164339*k ^ 22*s ^ 8 + 375983903162528947*k ^ 21*s ^ 8 - 812186832091579474*k ^ 20*s ^ 8 - 279117635063198642*k ^ 19*s ^ 8 + 871017023331796344*k ^ 18*s ^ 8 + 362162656951697677*k ^ 17*s ^ 8 - 575672797581698299*k ^ 16*s ^ 8 - 234775675118696880*k ^ 15*s ^ 8 + 407410447779598836*k ^ 14*s ^ 8 + 250431395246466928*k ^ 13*s ^ 8 - 128364357503114521*k ^ 12*s ^ 8 - 112514844532344143*k ^ 11*s ^ 8 + 52551841525745984*k ^ 10*s ^ 8 + 72921649080702966*k ^ 9*s ^ 8 + 13670888775143993*k ^ 8*s ^ 8 - 11359779347469976*k ^ 7*s ^ 8 - 4860833680664593*k ^ 6*s ^ 8 + 1001408088036960*k ^ 5*s ^ 8 + 865071218041547*k ^ 4*s ^ 8 + 5431538405116*k ^ 3*s ^ 8 - 86576929267302*k ^ 2*s ^ 8 - 7748985606631*k*s ^ 8 + 7042132382041*s ^ 8) * hk + (170859375*k ^ 49*s ^ 7 + 1435218750*k ^ 48*s ^ 7 + 13698365625*k ^ 47*s ^ 7 + 65222718750*k ^ 46*s ^ 7 + 330109880625*k ^ 45*s ^ 7 + 973372883175*k ^ 44*s ^ 7 + 3217640480145*k ^ 43*s ^ 7 + 5290533842787*k ^ 42*s ^ 7 + 13220957548071*k ^ 41*s ^ 7 + 5308059874131*k ^ 40*s ^ 7 + 34909036510698*k ^ 39*s ^ 7 - 5503526148519*k ^ 38*s ^ 7 + 181004283681900*k ^ 37*s ^ 7 + 50194650505923*k ^ 36*s ^ 7 + 379546968136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 - 214565349332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 + 33403237342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 + 1133267192082446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 + 1468296002739951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 + 1858893438607430*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 - 3288745250546748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 - 4457480019394111*k ^ 28*s ^ 7 + 4490386200*k ^ 28*s ^ 6 + 112259655*k ^ 28*s ^ 5 + 50625*k ^ 28*s ^ 4 + 15865848773773622*k ^ 27*s ^ 7 - 191401210200*k ^ 27*s ^ 6 - 4785030255*k ^ 27*s ^ 5 + 243000*k ^ 27*s ^ 4 + 13522563159132603*k ^ 26*s ^ 7 + 199594334400*k ^ 26*s ^ 6 + 4989858360*k ^ 26*s ^ 5 + 1881900*k ^ 26*s ^ 4 - 27490347200308806*k ^ 25*s ^ 7 - 1028416071080*k ^ 25*s ^ 6 - 25710401777*k ^ 25*s ^ 5 + 4443120*k ^ 25*s ^ 4 - 13245746830903370*k ^ 24*s ^ 7 - 445057597600*k ^ 24*s ^ 6 - 11126439940*k ^ 24*s ^ 5 + 17465166*k ^ 24*s ^ 4 + 47793011627461785*k ^ 23*s ^ 7 - 991365786400*k ^ 23*s ^ 6 - 24784144660*k ^ 23*s ^ 5 + 11569716*k ^ 23*s ^ 4 + 21223346002549020*k ^ 22*s ^ 7 + 838757939400*k ^ 22*s ^ 6 + 20968948485*k ^ 22*s ^ 5 + 44454900*k ^ 22*s ^ 4 - 48356871325706735*k ^ 21*s ^ 7 + 2483369469600*k ^ 21*s ^ 6 + 62084236740*k ^ 21*s ^ 5 - 57596544*k ^ 21*s ^ 4 - 3375*k ^ 21*s ^ 3 - 15325337248188320*k ^ 20*s ^ 7 - 8179217175320*k ^ 20*s ^ 6 - 204480429383*k ^ 20*s ^ 5 + 115414849*k ^ 20*s ^ 4 - 12150*k ^ 20*s ^ 3 + 51078807004449710*k ^ 19*s ^ 7 - 9431652764000*k ^ 19*s ^ 6 - 235791319100*k ^ 19*s ^ 5 + 28028104*k ^ 19*s ^ 4 - 86805*k ^ 19*s ^ 3 + 23056178717495835*k ^ 18*s ^ 7 + 14717781657200*k ^ 18*s ^ 6 + 367944541430*k ^ 18*s ^ 5 + 415106534*k ^ 18*s ^ 4 - 123822*k ^ 18*s ^ 3 - 30391044671205556*k ^ 17*s ^ 7 + 8276619310800*k ^ 17*s ^ 6 + 206915482770*k ^ 17*s ^ 5 + 130948800*k ^ 17*s ^ 4 - 468819*k ^ 17*s ^ 3 - 14395717996311863*k ^ 16*s ^ 7 - 26819837720000*k ^ 16*s ^ 6 - 670495943000*k ^ 16*s ^ 5 - 895374856*k ^ 16*s ^ 4 + 207513*k ^ 16*s ^ 3 + 21572583212575212*k ^ 15*s ^ 7 - 12951406899560*k ^ 15*s ^ 6 - 323785172489*k ^ 15*s ^ 5 + 445220316*k ^ 15*s ^ 4 - 572219*k ^ 15*s ^ 3 + 16545511585855836*k ^ 14*s ^ 7 + 24108634972400*k ^ 14*s ^ 6 + 602715874310*k ^ 14*s ^ 5 + 2192103580*k ^ 14*s ^ 4 + 1068465*k ^ 14*s ^ 3 - 4006952756150583*k ^ 13*s ^ 7 + 6810673861800*k ^ 13*s ^ 6 + 170266846545*k ^ 13*s ^ 5 - 506825940*k ^ 13*s ^ 4 - 3026934*k ^ 13*s ^ 3 - 6101082829738350*k ^ 12*s ^ 7 - 23633129000800*k ^ 12*s ^ 6 - 590828225020*k ^ 12*s ^ 5 - 2085845320*k ^ 12*s ^ 4 - 4146443*k ^ 12*s ^ 3 + 1933968397071861*k ^ 11*s ^ 7 - 9961350290400*k ^ 11*s ^ 6 - 249033757260*k ^ 11*s ^ 5 + 1191452880*k ^ 11*s ^ 4 + 4506711*k ^ 11*s ^ 3 + 4342167980254994*k ^ 10*s ^ 7 + 10267001041720*k ^ 10*s ^ 6 + 256675026043*k ^ 10*s ^ 5 + 2382201550*k ^ 10*s ^ 4 + 2972847*k ^ 10*s ^ 3 + 1793687761953781*k ^ 9*s ^ 7 + 3611019116400*k ^ 9*s ^ 6 + 90275477910*k ^ 9*s ^ 5 - 386497416*k ^ 9*s ^ 4 - 8879395*k ^ 9*s ^ 3 - 30286511470323*k ^ 8*s ^ 7 - 6132775045000*k ^ 8*s ^ 6 - 153319376125*k ^ 8*s ^ 5 - 1171520431*k ^ 8*s ^ 4 - 5348442*k ^ 8*s ^ 3 - 184333027364903*k ^ 7*s ^ 7 - 3911570011000*k ^ 7*s ^ 6 - 97789250275*k ^ 7*s ^ 5 + 391707720*k ^ 7*s ^ 4 + 4439451*k ^ 7*s ^ 3 + 600*k ^ 7*s ^ 2 + 15*k ^ 7*s - 6164646680293*k ^ 6*s ^ 7 - 33155142400*k ^ 6*s ^ 6 - 828878560*k ^ 6*s ^ 5 + 835586284*k ^ 6*s ^ 4 + 1880603*k ^ 6*s ^ 3 + 720*k ^ 6*s ^ 2 + 18*k ^ 6*s + 11830033591685*k ^ 5*s ^ 7 + 273683164520*k ^ 5*s ^ 6 + 6842079113*k ^ 5*s ^ 5 + 196160476*k ^ 5*s ^ 4 - 3818329*k ^ 5*s ^ 3 + 4280*k ^ 5*s ^ 2 + 107*k ^ 5*s - 4974893264061*k ^ 4*s ^ 7 - 122906952000*k ^ 4*s ^ 6 - 3072673800*k ^ 4*s ^ 5 - 96503226*k ^ 4*s ^ 4 - 3251665*k ^ 4*s ^ 3 - 3280*k ^ 4*s ^ 2 - 82*k ^ 4*s - 2176765351102*k ^ 3*s ^ 7 - 54471338800*k ^ 3*s ^ 6 - 1361783470*k ^ 3*s ^ 5 - 32450536*k ^ 3*s ^ 4 - 609274*k ^ 3*s ^ 3 - 1040*k ^ 3*s ^ 2 - 26*k ^ 3*s + 738329688289*k ^ 2*s ^ 7 + 18459305800*k ^ 2*s ^ 6 + 461482645*k ^ 2*s ^ 5 + 11481220*k ^ 2*s ^ 4 + 275947*k ^ 2*s ^ 3 + 5080*k ^ 2*s ^ 2 + 127*k ^ 2*s + 369777909476*k*s ^ 7 + 9244436000*k*s ^ 6 + 231110900*k*s ^ 5 + 5778704*k*s ^ 4 + 144716*k*s ^ 3 + 3680*k*s ^ 2 + 92*k*s - 176053309387*s ^ 7 - 4401332680*s ^ 6 - 110033317*s ^ 5 - 2750839*s ^ 4 - 68773*s ^ 3 - 1720*s ^ 2 - 43*s - 1) * hs
  have hgA : (vA ^ 2 + vA ^ 4 + vA ^ 5 + vA ^ 7) = k := by
    rw [hvA]; linear_combination (6834375000*k ^ 41*s ^ 8 + 50574375000*k ^ 40*s ^ 8 + 449519625000*k ^ 39*s ^ 8 + 1853209125000*k ^ 38*s ^ 8 + 8558569350000*k ^ 37*s ^ 8 + 20502678852000*k ^ 36*s ^ 8 + 60863557528800*k ^ 35*s ^ 8 + 63655206043680*k ^ 34*s ^ 8 + 166581583891560*k ^ 33*s ^ 8 - 46284232605480*k ^ 32*s ^ 8 + 520136000184240*k ^ 31*s ^ 8 + 186925374913680*k ^ 30*s ^ 8 + 2228617107328920*k ^ 29*s ^ 8 + 540346638932040*k ^ 28*s ^ 8 - 489502650874720*k ^ 27*s ^ 8 + 511329161165760*k ^ 26*s ^ 8 + 2876316398995520*k ^ 25*s ^ 8 + 19121834913110480*k ^ 24*s ^ 8 + 3405963244181960*k ^ 23*s ^ 8 - 40979503080371480*k ^ 22*s ^ 8 + 17902600065047040*k ^ 21*s ^ 8 + 89738985184286880*k ^ 20*s ^ 8 - 19652255591333160*k ^ 19*s ^ 8 - 98258580283338920*k ^ 18*s ^ 8 + 46957355269624560*k ^ 17*s ^ 8 + 120793099738863520*k ^ 16*s ^ 8 - 20229139118627360*k ^ 15*s ^ 8 - 81868652387422080*k ^ 14*s ^ 8 + 23720376595533240*k ^ 13*s ^ 8 + 71225723826781480*k ^ 12*s ^ 8 + 10277525288377360*k ^ 11*s ^ 8 - 24258472472131280*k ^ 10*s ^ 8 - 1992356468637080*k ^ 9*s ^ 8 + 15149224735534040*k ^ 8*s ^ 8 + 9411700840129280*k ^ 7*s ^ 8 + 1451428543669760*k ^ 6*s ^ 8 - 271829293294080*k ^ 5*s ^ 8 + 143582017311120*k ^ 4*s ^ 8 + 164657196002840*k ^ 3*s ^ 8 + 23477715507480*k ^ 2*s ^ 8 - 8800569020440*k*s ^ 8 + 37055720520*s ^ 8) * hk + (-170859375*k ^ 49*s ^ 7 - 1435218750*k ^ 48*s ^ 7 - 13698365625*k ^ 47*s ^ 7 - 65222718750*k ^ 46*s ^ 7 - 330109880625*k ^ 45*s ^ 7 - 973372883175*k ^ 44*s ^ 7 - 3217640480145*k ^ 43*s ^ 7 - 5290533842787*k ^ 42*s ^ 7 - 13220957548071*k ^ 41*s ^ 7 - 5308059874131*k ^ 40*s ^ 7 - 34909036510698*k ^ 39*s ^ 7 + 5503526148519*k ^ 38*s ^ 7 - 181004283681900*k ^ 37*s ^ 7 - 50194650505923*k ^ 36*s ^ 7 - 379549398136292*k ^ 35*s ^ 7 - 30375000*k ^ 35*s ^ 6 - 759375*k ^ 35*s ^ 5 + 214550769332092*k ^ 34*s ^ 7 - 182250000*k ^ 34*s ^ 6 - 4556250*k ^ 34*s ^ 5 - 33524899342411*k ^ 33*s ^ 7 - 1520775000*k ^ 33*s ^ 6 - 38019375*k ^ 33*s ^ 5 - 1133658778482446*k ^ 32*s ^ 7 - 4894830000*k ^ 32*s ^ 6 - 122370750*k ^ 32*s ^ 5 - 1469966641779951*k ^ 31*s ^ 7 - 20882988000*k ^ 31*s ^ 6 - 522074700*k ^ 31*s ^ 5 - 1861482648665030*k ^ 30*s ^ 7 - 32365125720*k ^ 30*s ^ 6 - 809128143*k ^ 30*s ^ 5 + 3281173716434748*k ^ 29*s ^ 7 - 94644176400*k ^ 29*s ^ 6 - 2366104410*k ^ 29*s ^ 5 + 4457832770290111*k ^ 28*s ^ 7 + 4328386200*k ^ 28*s ^ 6 + 108209655*k ^ 28*s ^ 5 - 50625*k ^ 28*s ^ 4 - 15881191974589622*k ^ 27*s ^ 7 - 192178810200*k ^ 27*s ^ 6 - 4804470255*k ^ 27*s ^ 5 - 243000*k ^ 27*s ^ 4 - 13506836495580603*k ^ 26*s ^ 7 + 193572254400*k ^ 26*s ^ 6 + 4839306360*k ^ 26*s ^ 5 - 1881900*k ^ 26*s ^ 4 + 27407505195262406*k ^ 25*s ^ 7 - 1042634055080*k ^ 25*s ^ 6 - 26065851377*k ^ 25*s ^ 5 - 4443120*k ^ 25*s ^ 4 + 13207906681847370*k ^ 24*s ^ 7 - 500946128800*k ^ 24*s ^ 6 - 12523653220*k ^ 24*s ^ 5 - 17465166*k ^ 24*s ^ 4 - 47873801814021785*k ^ 23*s ^ 7 - 1028388877600*k ^ 23*s ^ 6 - 25709721940*k ^ 23*s ^ 5 - 11569716*k ^ 23*s ^ 4 - 21161935594597020*k ^ 22*s ^ 7 + 696502259400*k ^ 22*s ^ 6 + 17412556485*k ^ 22*s ^ 5 - 44454900*k ^ 22*s ^ 4 + 48562904600906735*k ^ 21*s ^ 7 + 2667462410400*k ^ 21*s ^ 6 + 66686560260*k ^ 21*s ^ 5 + 57461544*k ^ 21*s ^ 4 + 14656195669490720*k ^ 20*s ^ 7 - 8549322292120*k ^ 20*s ^ 6 - 213733057303*k ^ 20*s ^ 5 - 115900849*k ^ 20*s ^ 4 - 51837149043681710*k ^ 19*s ^ 7 - 9526898216800*k ^ 19*s ^ 6 - 238172455420*k ^ 19*s ^ 5 - 31500304*k ^ 19*s ^ 4 - 21932206805591835*k ^ 18*s ^ 7 + 13381516140400*k ^ 18*s ^ 6 + 334537903510*k ^ 18*s ^ 5 - 420059414*k ^ 18*s ^ 4 + 31035212593029556*k ^ 17*s ^ 7 + 7827578734800*k ^ 17*s ^ 6 + 195689468370*k ^ 17*s ^ 5 - 149701560*k ^ 17*s ^ 4 + 12365270193559863*k ^ 16*s ^ 7 - 23941357348800*k ^ 16*s ^ 6 - 598533933720*k ^ 16*s ^ 5 + 903675376*k ^ 16*s ^ 4 - 22667148845628012*k ^ 15*s ^ 7 - 14412733926760*k ^ 15*s ^ 6 - 360318348169*k ^ 15*s ^ 5 - 468109076*k ^ 15*s ^ 4 - 14894697815903836*k ^ 14*s ^ 7 + 17161709276400*k ^ 14*s ^ 6 + 429042731910*k ^ 14*s ^ 5 - 2149724980*k ^ 14*s ^ 4 - 9000*k ^ 14*s ^ 3 - 225*k ^ 14*s ^ 2 + 4608876138374583*k ^ 13*s ^ 7 + 8237410693800*k ^ 13*s ^ 6 + 205935267345*k ^ 13*s ^ 5 + 384884580*k ^ 13*s ^ 4 - 21600*k ^ 13*s ^ 3 - 540*k ^ 13*s ^ 2 + 4466443934954350*k ^ 12*s ^ 7 - 17232843368800*k ^ 12*s ^ 6 - 430821084220*k ^ 12*s ^ 5 + 1914333200*k ^ 12*s ^ 4 - 141360*k ^ 12*s ^ 3 - 3534*k ^ 12*s ^ 2 - 2871987749583861*k ^ 11*s ^ 7 - 13489133522400*k ^ 11*s ^ 6 - 337228338060*k ^ 11*s ^ 5 - 1013411640*k ^ 11*s ^ 4 - 55680*k ^ 11*s ^ 3 - 1392*k ^ 11*s ^ 2 - 3818909427797394*k ^ 10*s ^ 7 + 2814462769720*k ^ 10*s ^ 6 + 70361569243*k ^ 10*s ^ 5 - 2275634870*k ^ 10*s ^ 4 - 308680*k ^ 10*s ^ 3 - 7717*k ^ 10*s ^ 2 - 1476563196993781*k ^ 9*s ^ 7 + 4317095007600*k ^ 9*s ^ 6 + 107927375190*k ^ 9*s ^ 5 + 54800016*k ^ 9*s ^ 4 + 586960*k ^ 9*s ^ 3 + 14674*k ^ 9*s ^ 2 - 324942469281677*k ^ 8*s ^ 7 - 2747949473800*k ^ 8*s ^ 6 - 68698736845*k ^ 8*s ^ 5 + 943995551*k ^ 8*s ^ 4 - 339680*k ^ 8*s ^ 3 - 8492*k ^ 8*s ^ 2 - 170915760715097*k ^ 7*s ^ 7 - 4969649691000*k ^ 7*s ^ 6 - 124241242275*k ^ 7*s ^ 5 - 269592080*k ^ 7*s ^ 4 - 1386560*k ^ 7*s ^ 3 - 34664*k ^ 7*s ^ 2 - 98569892583707*k ^ 6*s ^ 7 - 2585208339200*k ^ 6*s ^ 6 - 64630208480*k ^ 6*s ^ 5 - 759446964*k ^ 6*s ^ 4 + 22880*k ^ 6*s ^ 3 + 572*k ^ 6*s ^ 2 - 22531841998085*k ^ 5*s ^ 7 - 541228374680*k ^ 5*s ^ 6 - 13530709367*k ^ 5*s ^ 5 - 313159236*k ^ 5*s ^ 4 + 893360*k ^ 5*s ^ 3 + 22334*k ^ 5*s ^ 2 - 2041621167939*k ^ 4*s ^ 7 - 52505908800*k ^ 4*s ^ 6 - 1312647720*k ^ 4*s ^ 5 - 52502574*k ^ 4*s ^ 4 - 473480*k ^ 4*s ^ 3 - 11837*k ^ 4*s ^ 2 - 1995872184898*k ^ 3*s ^ 7 - 49844599600*k ^ 3*s ^ 6 - 1246114990*k ^ 3*s ^ 5 - 29558824*k ^ 3*s ^ 4 - 940960*k ^ 3*s ^ 3 - 23524*k ^ 3*s ^ 2 - 813441864289*k ^ 2*s ^ 7 - 20337110200*k ^ 2*s ^ 6 - 508427755*k ^ 2*s ^ 5 - 12766540*k ^ 2*s ^ 4 - 308080*k ^ 2*s ^ 3 - 7702*k ^ 2*s ^ 2 + 220940618524*k*s ^ 7 + 5523527200*k*s ^ 6 + 138088180*k*s ^ 5 + 3453136*k*s ^ 4 + 86080*k*s ^ 3 + 2152*k*s ^ 2 + 40*k*s + k - 926393013*s ^ 7 - 23159880*s ^ 6 - 578997*s ^ 5 - 14481*s ^ 4 - 360*s ^ 3 - 9*s ^ 2) * hs
  have hcA : ((c : ℤ) : A) = t := by
    have h10 : (10 : A) * ((c : ℤ) : A) = 1 := by
      have := congrArg (Int.cast : ℤ → A) hcm
      push_cast at this
      rw [this, hpp, zero_mul, add_zero]
    linear_combination t * h10 - ((c : ℤ) : A) * ht
  have key := congrArg (aeval vA) (modByMonic_add_div H Φ)
  rw [map_add, map_mul, hev, hΦev, hΦA, zero_mul, add_zero, hr, map_mul, aeval_C, algebraMap_int_eq,
    eq_intCast, Int.cast_pow, Int.cast_natCast, hpp, zero_mul, hcA, hgA, ← hx] at key
  linear_combination -key
theorem b12v_glue (beta : ℕ → ℤ) (h1 : ∀ p : ℕ, p.Prime → 5 < p → jacobiSym (-15) p = 1 → (p % 15 = 2 ∨ p % 15 = 8) →
    ∃ th : ℕ → ℤ, th 0 = 0 ∧ th 1 = 5 ∧ (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) ∧
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : A) * x ^ p * (∑ n ∈ Finset.range p, ((th n : ℤ) : A) * x ^ n) = 0 ∧
      ∀ Z : ℤ, (p % 15 = 2 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) →
        (p % 15 = 8 → (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) ^ 2 = ((Z : ℤ) : A) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7))) →
        (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((Z : ℤ) : A) * σ (1 + y * x)) (hv : ∀ p : ℕ, p.Prime → 5 < p → ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O],
    (∀ a : O, IsUnit a ∨ (p : O) ∣ a) → ¬ IsUnit (p : O) →
    (∀ a : O, a ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ a) →
    ∀ (k t z s F Θ : O) (th : ℕ → ℤ), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → z = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
    F = ∑ n ∈ Finset.range p, ((beta n : ℤ) : O) * z ^ n → Θ = ∑ n ∈ Finset.range p, ((th n : ℤ) : O) * z ^ n →
    th 0 = 0 → th 1 = 5 → (∀ n : ℕ, n + 2 < p → (p : ℤ) ∣ ((n : ℤ) + 2) ^ 2 * th (n + 2) - ((11 * (n : ℤ) ^ 2 + 33 * n + 25) * th (n + 1) + ((n : ℤ) + 1) ^ 2 * th n - 2 * ((n : ℤ) + 2) * beta (n + 2) + (22 * (n : ℤ) + 33) * beta (n + 1) + 2 * ((n : ℤ) + 1) * beta n)) →
    (p % 15 = 2 → s = t ^ 3 * (-125 + 125 * k ^ 2 + 250 * k ^ 3 + 250 * k ^ 4 + 1125 * k ^ 5 + 250 * k ^ 6 + 125 * k ^ 7)) →
    (p % 15 = 8 → s = t ^ 3 * (6125 + 1750 * k - 7875 * k ^ 2 - 5250 * k ^ 3 + 12250 * k ^ 4 - 5125 * k ^ 5 - 875 * k ^ 7)) →
    (p : O) ^ 2 ∣ F * (z ^ p - s) + (p : O) * z ^ p * Θ →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
      (p % 15 = 2 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 3 * (975 - 100 * k - 75 * k ^ 2 - 750 * k ^ 3 - 1750 * k ^ 4 - 4575 * k ^ 5 - 1050 * k ^ 6 - 475 * k ^ 7))) ∧
      (p % 15 = 8 → (p : O) ^ 2 ∣ F ^ 2 - ((12 * x0 ^ 2 - 2 * p : ℤ) : O) * (t ^ 2 * (4565 + 785 * k - 3480 * k ^ 2 - 2250 * k ^ 3 + 5600 * k ^ 4 - 1805 * k ^ 5 + 105 * k ^ 6 - 340 * k ^ 7)))) : ∀ p : ℕ, p.Prime → 5 < p → (p % 15 = 2 ∨ p % 15 = 8) →
    ∀ x0 y0 : ℤ, (p : ℤ) = 3 * x0 ^ 2 + 5 * y0 ^ 2 →
    ∀ (A : Type) [CommRing A] (k t x y : A) (σ : A →+* A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
      10 * t = 1 →
      x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) →
      y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : A) ^ 2 = 0 →
      (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z) →
      (∀ a : A, ∃ b : A, σ a = a ^ p + ((p : ℕ) : A) * b) →
      (1 + y * x) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * x ^ n) * (∑ n ∈ Finset.range p, ((beta n : ℤ) : A) * y ^ n) = ((12 * x0 ^ 2 - 2 * p : ℤ) : A) * σ (1 + y * x) := by
  intro p hp h5 hmod x0 y0 hxy A _ k t x y σ hk ht hx hy hpp hinj hσ
  have := Fact.mk hp
  have hj := OMA.R_oeis_a329478_R1_H3_R1.jac p hp h5 x0 y0 hxy
  obtain ⟨th, hth0, hth1, hrel, hA⟩ := h1 p hp h5 hj hmod
  have hPA : ∀ (B : Type) [CommRing B] (k t x y : B) (σ : B →+* B),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → 10 * t = 1 → x = t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7) → y = t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7) →
      ((p : ℕ) : B) ^ 2 = 0 → (∀ a : B, ∃ b : B, σ a = a ^ p + ((p : ℕ) : B) * b) →
      (∑ n ∈ Finset.range p, ((beta n : ℤ) : B) * x ^ n) * (x ^ p - σ x) + ((p : ℕ) : B) * x ^ p *
        (∑ n ∈ Finset.range p, ((th n : ℤ) : B) * x ^ n) = 0 := by
    intro B _ k t x y σ hk ht hx hy hpp hσ
    exact (hA B k t x y σ hk ht hx hy hpp hσ).1
  refine (hA A k t x y σ hk ht hx hy hpp hσ).2 _ (fun h => ?_) (fun h => ?_)
  · exact b12v_sqA2 beta p h5 h x0 y0 hxy hv th hth0 hth1 hrel hPA A k t x hk ht hx hpp
  · exact b12v_sqA8 beta p h5 h x0 y0 hxy hv th hth0 hth1 hrel hPA A k t x hk ht hx hpp
end OMA.B12ueb3
end
set_option maxHeartbeats 4000000 in
/-- Satz G3e (`p ≡ 8 mod 15`): the isogeny polynomials `A`, `B` from `E_t` to `E_t′`, `k′ = τ₈(k)`. -/
def H3 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x)
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (kp : O) (hkp : 10 * kp = -5 - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7)
    (zp : O) (hzp : zp = t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 +
      4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))
    (tp b2p b4p b6p : O) (htp : tp = -zp) (hb2p : b2p = tp ^ 2 - 6 * tp + 1) (hb4p : b4p = -(tp * (1 - tp)))
    (hb6p : b6p = tp ^ 2)
    (l1 l2 : O) (hl1 : 8 * l1 = -1 + 2 * k + 7 * k ^ 2 - 14 * k ^ 3 + 14 * k ^ 4 - 7 * k ^ 5 - k ^ 7)
    (hl2 : 20 * l2 = 7 - 2 * k + 51 * k ^ 2 - 10 * k ^ 3 - 10 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb),
    ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a329478_R1_H3_R1.H2 :=
  fun h1 h2 h3 h4 => OMA.B12ueb3.b12v_glue beta h1
    (OMA.B12ueb3.b12v_HV_of_E3 beta (OMA.B12e3x.b12x_E3_of_G3 h4 h2 h3))

end OMA.R_oeis_a329478_R1_H3_R1_H2_R1
