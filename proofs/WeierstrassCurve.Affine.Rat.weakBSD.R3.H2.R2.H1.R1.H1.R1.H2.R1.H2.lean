import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Absolute Convergence of Rational Weierstrass L-Series on `Re(s) > 3/2` via Hasse's Theorem

This file proves `H2` of
`WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H2.R1`:
for every Weierstrass curve `W : WeierstrassCurve ℚ` (not necessarily elliptic) and every
`s : ℂ` with `3 / 2 < s.re`, the Dirichlet L-series
`LSeriesSummable (fun n : ℕ => (W.LFunction n : ℂ)) s` converges absolutely.

1. `HasseBound.hasse_sq_le` proves Hasse's theorem `((ℓ : ℤ) + 1 - #E(𝔽_ℓ))² ≤ 4 ℓ` for every
   prime `ℓ ≥ 5` and elliptic curve `E / 𝔽_ℓ` via Manin's elementary function-field height proof.
2. `HalfPlaneConv` deduces `|c_k| ≤ (k + 1) · ℓ^{k/2}` at good primes `ℓ ≥ 5`, trivial bounds at
   `ℓ = 2, 3`, and `|c_k| ≤ 1` at bad-reduction primes, yielding an Euler-product majorant on the
   full half-plane `3 / 2 < s.re`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace HasseBound

section Height

variable {F : Type*} [Field F]

private lemma exists_coprime_rep (u : RatFunc F) :
    ∃ a b : F[X], b ≠ 0 ∧ IsCoprime a b ∧
      u = algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b := by
  classical
  set p := u.num
  set q := u.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero u
  set g := EuclideanDomain.gcd p q
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right p q
  have hg0 : g ≠ 0 := fun h0 => hq0 (by rw [hb]; change g * b = 0; rw [h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hq0 (by rw [hb, h0, mul_zero])
  have hcop : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    have hmul : g * (EuclideanDomain.gcdA p q * a + EuclideanDomain.gcdB p q * b) = g * 1 := by
      calc g * (EuclideanDomain.gcdA p q * a + EuclideanDomain.gcdB p q * b)
          = (g * a) * EuclideanDomain.gcdA p q + (g * b) * EuclideanDomain.gcdB p q := by ring
        _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← ha, ← hb]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg0 hmul
  refine ⟨a, b, hb0, hcop, ?_⟩
  have hrep : u = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    (RatFunc.num_div_denom u).symm
  have ha' : algebraMap F[X] (RatFunc F) p = algebraMap F[X] (RatFunc F) g * algebraMap F[X] (RatFunc F) a := by
    rw [← map_mul, ← ha]
  have hb' : algebraMap F[X] (RatFunc F) q = algebraMap F[X] (RatFunc F) g * algebraMap F[X] (RatFunc F) b := by
    rw [← map_mul, ← hb]
  rw [hrep, ha', hb']
  have hgm : algebraMap F[X] (RatFunc F) g ≠ 0 :=
    fun h0 => hg0 (RatFunc.algebraMap_injective F (h0.trans (map_zero _).symm))
  exact mul_div_mul_left _ _ hgm

private lemma max_natDegree_eq_of_coprime_rep {a₁ b₁ a₂ b₂ : F[X]}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hc₁ : IsCoprime a₁ b₁) (hc₂ : IsCoprime a₂ b₂)
    (heq : algebraMap F[X] (RatFunc F) a₁ / algebraMap F[X] (RatFunc F) b₁ =
      algebraMap F[X] (RatFunc F) a₂ / algebraMap F[X] (RatFunc F) b₂) :
    max a₁.natDegree b₁.natDegree = max a₂.natDegree b₂.natDegree := by
  have hbm₁ : algebraMap F[X] (RatFunc F) b₁ ≠ 0 :=
    fun h => hb₁ (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hbm₂ : algebraMap F[X] (RatFunc F) b₂ ≠ 0 :=
    fun h => hb₂ (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hcross : a₁ * b₂ = a₂ * b₁ := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hbm₁ hbm₂).mp heq
  have hdvd1 : b₁ ∣ b₂ := hc₁.symm.dvd_of_dvd_mul_left ⟨a₂, by rw [hcross, mul_comm]⟩
  have hdvd2 : b₂ ∣ b₁ := hc₂.symm.dvd_of_dvd_mul_left ⟨a₁, by rw [← hcross, mul_comm]⟩
  obtain ⟨c, hc⟩ := hdvd1
  obtain ⟨d, hd⟩ := hdvd2
  have hcd : c * d = 1 := by
    have : b₁ * (c * d) = b₁ * 1 := by
      calc b₁ * (c * d) = (b₁ * c) * d := by ring
        _ = b₂ * d := by rw [← hc]
        _ = b₁ := hd.symm
        _ = b₁ * 1 := (mul_one _).symm
    exact mul_left_cancel₀ hb₁ this
  have hc_unit : IsUnit c := isUnit_iff_exists_inv.mpr ⟨d, hcd⟩
  have hc_ne : c ≠ 0 := hc_unit.ne_zero
  have hc_deg : c.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hc_unit
  have ha2 : a₂ = a₁ * c := by
    have : a₂ * b₁ = (a₁ * c) * b₁ := by
      calc a₂ * b₁ = a₁ * b₂ := hcross.symm
        _ = a₁ * (b₁ * c) := by rw [hc]
        _ = (a₁ * c) * b₁ := by ring
    exact mul_right_cancel₀ hb₁ this
  have hdb : b₂.natDegree = b₁.natDegree := by
    rw [hc, natDegree_mul hb₁ hc_ne, hc_deg, add_zero]
  have hda : a₂.natDegree = a₁.natDegree := by
    by_cases ha1 : a₁ = 0
    · simp [ha2, ha1]
    · rw [ha2, natDegree_mul ha1 hc_ne, hc_deg, add_zero]
  rw [hda, hdb]

private noncomputable def rfHeight (u : RatFunc F) : ℕ :=
  let h := exists_coprime_rep u
  max h.choose.natDegree h.choose_spec.choose.natDegree

private lemma rfHeight_eq_of_coprime {u : RatFunc F} {a b : F[X]}
    (hb : b ≠ 0) (hc : IsCoprime a b)
    (heq : u = algebraMap F[X] (RatFunc F) a / algebraMap F[X] (RatFunc F) b) :
    rfHeight u = max a.natDegree b.natDegree := by
  unfold rfHeight
  have h := exists_coprime_rep u
  exact max_natDegree_eq_of_coprime_rep h.choose_spec.choose_spec.1 hb
    h.choose_spec.choose_spec.2.1 hc (h.choose_spec.choose_spec.2.2.symm.trans heq)

private lemma rfHeight_X_pow (n : ℕ) : rfHeight (RatFunc.X ^ n : RatFunc F) = n := by
  have h1 : (1 : F[X]) ≠ 0 := one_ne_zero
  have hc : IsCoprime (X ^ n : F[X]) 1 := isCoprime_one_right
  have heq : (RatFunc.X ^ n : RatFunc F) =
      algebraMap F[X] (RatFunc F) (X ^ n) / algebraMap F[X] (RatFunc F) 1 := by
    rw [map_one, div_one, map_pow, RatFunc.algebraMap_X]
  rw [rfHeight_eq_of_coprime h1 hc heq, natDegree_X_pow, natDegree_one]
  omega

private lemma height_sum_le_of_vieta {x₃ x₄ : RatFunc F} {P Q R : F[X]}
    (hR : R ≠ 0)
    (hsum : x₃ + x₄ = algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) R)
    (hprod : x₃ * x₄ = algebraMap F[X] (RatFunc F) Q / algebraMap F[X] (RatFunc F) R) :
    rfHeight x₃ + rfHeight x₄ ≤ max P.natDegree (max Q.natDegree R.natDegree) := by
  classical
  obtain ⟨p₃, q₃, hq₃, hc₃, hx₃⟩ := exists_coprime_rep x₃
  obtain ⟨p₄, q₄, hq₄, hc₄, hx₄⟩ := exists_coprime_rep x₄
  rw [rfHeight_eq_of_coprime hq₃ hc₃ hx₃, rfHeight_eq_of_coprime hq₄ hc₄ hx₄]
  set N₁ : F[X] := p₃ * q₄ + p₄ * q₃
  set N₂ : F[X] := p₃ * p₄
  set D : F[X] := q₃ * q₄
  have hD0 : D ≠ 0 := mul_ne_zero hq₃ hq₄
  have hq₃m : algebraMap F[X] (RatFunc F) q₃ ≠ 0 :=
    fun h => hq₃ (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hq₄m : algebraMap F[X] (RatFunc F) q₄ ≠ 0 :=
    fun h => hq₄ (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hRm : algebraMap F[X] (RatFunc F) R ≠ 0 :=
    fun h => hR (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hDm : algebraMap F[X] (RatFunc F) D ≠ 0 :=
    fun h => hD0 (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hcross1 : N₁ * R = P * D := by
    apply RatFunc.algebraMap_injective F
    have h1 : algebraMap F[X] (RatFunc F) N₁ / algebraMap F[X] (RatFunc F) D =
        algebraMap F[X] (RatFunc F) P / algebraMap F[X] (RatFunc F) R := by
      rw [← hsum, hx₃, hx₄, div_add_div _ _ hq₃m hq₄m]
      simp only [N₁, D, map_add, map_mul]
      congr 1; ring
    simpa only [map_mul] using (div_eq_div_iff hDm hRm).mp h1
  have hcross2 : N₂ * R = Q * D := by
    apply RatFunc.algebraMap_injective F
    have h2 : algebraMap F[X] (RatFunc F) N₂ / algebraMap F[X] (RatFunc F) D =
        algebraMap F[X] (RatFunc F) Q / algebraMap F[X] (RatFunc F) R := by
      rw [← hprod, hx₃, hx₄, div_mul_div_comm]
      simp only [N₂, D, map_mul]
    simpa only [map_mul] using (div_eq_div_iff hDm hRm).mp h2
  have hDR : D ∣ R := by
    set g := EuclideanDomain.gcd D R
    obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_left D R
    obtain ⟨R', hR'⟩ := EuclideanDomain.gcd_dvd_right D R
    have hg0 : g ≠ 0 := fun h0 => hD0 (by rw [hD']; change g * D' = 0; rw [h0, zero_mul])
    have hcopDR : IsCoprime D' R' := by
      refine ⟨EuclideanDomain.gcdA D R, EuclideanDomain.gcdB D R, ?_⟩
      have hbez : g = D * EuclideanDomain.gcdA D R + R * EuclideanDomain.gcdB D R :=
        EuclideanDomain.gcd_eq_gcd_ab D R
      have hmul : g * (EuclideanDomain.gcdA D R * D' + EuclideanDomain.gcdB D R * R') = g * 1 := by
        calc g * (EuclideanDomain.gcdA D R * D' + EuclideanDomain.gcdB D R * R')
            = (g * D') * EuclideanDomain.gcdA D R + (g * R') * EuclideanDomain.gcdB D R := by ring
          _ = D * EuclideanDomain.gcdA D R + R * EuclideanDomain.gcdB D R := by rw [← hD', ← hR']
          _ = g := hbez.symm
          _ = g * 1 := (mul_one g).symm
      exact mul_left_cancel₀ hg0 hmul
    have hD'_dvd_N1 : D' ∣ N₁ := by
      have h1 : N₁ * R' = P * D' := mul_left_cancel₀ hg0 (by
        calc g * (N₁ * R') = N₁ * (g * R') := by ring
          _ = N₁ * R := by rw [← hR']
          _ = P * D := hcross1
          _ = P * (g * D') := by rw [hD']
          _ = g * (P * D') := by ring)
      exact hcopDR.dvd_of_dvd_mul_right ⟨P, by rw [h1, mul_comm]⟩
    have hD'_dvd_N2 : D' ∣ N₂ := by
      have h2 : N₂ * R' = Q * D' := mul_left_cancel₀ hg0 (by
        calc g * (N₂ * R') = N₂ * (g * R') := by ring
          _ = N₂ * R := by rw [← hR']
          _ = Q * D := hcross2
          _ = Q * (g * D') := by rw [hD']
          _ = g * (Q * D') := by ring)
      exact hcopDR.dvd_of_dvd_mul_right ⟨Q, by rw [h2, mul_comm]⟩
    have hD'_unit : IsUnit D' := by
      by_contra hnu
      have hD'0 : D' ≠ 0 := fun h0 => hD0 (by rw [hD', h0, mul_zero])
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD'0
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      have hπ_D : π ∣ q₃ * q₄ := dvd_trans hπ_dvd ⟨g, by change D = D' * g; rw [hD']; ring⟩
      have hπ_N1 : π ∣ p₃ * q₄ + p₄ * q₃ := dvd_trans hπ_dvd hD'_dvd_N1
      have hπ_N2 : π ∣ p₃ * p₄ := dvd_trans hπ_dvd hD'_dvd_N2
      rcases hπ_prime.dvd_or_dvd hπ_D with hπ_q3 | hπ_q4
      · have hπ_not_p3 : ¬ π ∣ p₃ := fun hp3 => hπ_irr.not_isUnit (hc₃.isUnit_of_dvd' hp3 hπ_q3)
        have hπ_p4 : π ∣ p₄ := (hπ_prime.dvd_or_dvd hπ_N2).resolve_left hπ_not_p3
        have hπ_p3q4 : π ∣ p₃ * q₄ := by
          have : p₃ * q₄ = (p₃ * q₄ + p₄ * q₃) - p₄ * q₃ := by ring
          rw [this]
          exact dvd_sub hπ_N1 (dvd_mul_of_dvd_right hπ_q3 p₄)
        have hπ_q4' : π ∣ q₄ := (hπ_prime.dvd_or_dvd hπ_p3q4).resolve_left hπ_not_p3
        exact hπ_irr.not_isUnit (hc₄.isUnit_of_dvd' hπ_p4 hπ_q4')
      · have hπ_not_p4 : ¬ π ∣ p₄ := fun hp4 => hπ_irr.not_isUnit (hc₄.isUnit_of_dvd' hp4 hπ_q4)
        have hπ_p3 : π ∣ p₃ := (hπ_prime.dvd_or_dvd hπ_N2).resolve_right hπ_not_p4
        have hπ_p4q3 : π ∣ p₄ * q₃ := by
          have : p₄ * q₃ = (p₃ * q₄ + p₄ * q₃) - p₃ * q₄ := by ring
          rw [this]
          exact dvd_sub hπ_N1 (dvd_mul_of_dvd_right hπ_q4 p₃)
        have hπ_q3' : π ∣ q₃ := (hπ_prime.dvd_or_dvd hπ_p4q3).resolve_left hπ_not_p4
        exact hπ_irr.not_isUnit (hc₃.isUnit_of_dvd' hπ_p3 hπ_q3')
    obtain ⟨u, hu⟩ := hD'_unit
    refine ⟨(u⁻¹ : F[X]ˣ) * R', ?_⟩
    calc R = g * R' := hR'
      _ = g * ((u : F[X]) * (u⁻¹ : F[X]ˣ) * R') := by simp
      _ = (g * D') * ((u⁻¹ : F[X]ˣ) * R') := by rw [← hu]; ring
      _ = D * ((u⁻¹ : F[X]ˣ) * R') := by rw [← hD']
  obtain ⟨c, hc⟩ := hDR
  have hc0 : c ≠ 0 := fun h0 => hR (by rw [hc, h0, mul_zero])
  have hP_eq : P = N₁ * c := mul_right_cancel₀ hD0 (by
    calc P * D = N₁ * R := hcross1.symm
      _ = N₁ * (D * c) := by rw [hc]
      _ = (N₁ * c) * D := by ring)
  have hQ_eq : Q = N₂ * c := mul_right_cancel₀ hD0 (by
    calc Q * D = N₂ * R := hcross2.symm
      _ = N₂ * (D * c) := by rw [hc]
      _ = (N₂ * c) * D := by ring)
  have hN1_le : N₁.natDegree ≤ P.natDegree := by
    by_cases h0 : N₁ = 0
    · simp [h0]
    · rw [hP_eq, natDegree_mul h0 hc0]; omega
  have hN2_le : N₂.natDegree ≤ Q.natDegree := by
    by_cases h0 : N₂ = 0
    · simp [h0]
    · rw [hQ_eq, natDegree_mul h0 hc0]; omega
  have hD_le : D.natDegree ≤ R.natDegree := by
    rw [hc, natDegree_mul hD0 hc0]; omega
  have hdeg : max p₃.natDegree q₃.natDegree + max p₄.natDegree q₄.natDegree ≤
      max N₁.natDegree (max N₂.natDegree D.natDegree) := by
    by_cases hp3 : p₃ = 0
    · have hq3u : IsUnit q₃ := isCoprime_zero_left.mp (hp3 ▸ hc₃)
      have hq3d : q₃.natDegree = 0 := natDegree_eq_zero_of_isUnit hq3u
      rw [hp3, natDegree_zero, hq3d, max_self, zero_add]
      by_cases hp4 : p₄ = 0
      · simp [hp4, D, hq3d, natDegree_mul hq₃ hq₄]
      · have hN1d : N₁.natDegree = p₄.natDegree := by
          simp only [N₁, hp3, zero_mul, zero_add]
          rw [natDegree_mul hp4 hq₃, hq3d, add_zero]
        have hDd : D.natDegree = q₄.natDegree := by
          simp only [D]
          rw [natDegree_mul hq₃ hq₄, hq3d, zero_add]
        omega
    · by_cases hp4 : p₄ = 0
      · have hq4u : IsUnit q₄ := isCoprime_zero_left.mp (hp4 ▸ hc₄)
        have hq4d : q₄.natDegree = 0 := natDegree_eq_zero_of_isUnit hq4u
        rw [hp4, natDegree_zero, hq4d, max_self, add_zero]
        have hN1d : N₁.natDegree = p₃.natDegree := by
          simp only [N₁, hp4, zero_mul, add_zero]
          rw [natDegree_mul hp3 hq₄, hq4d, add_zero]
        have hDd : D.natDegree = q₃.natDegree := by
          simp only [D]
          rw [natDegree_mul hq₃ hq₄, hq4d, add_zero]
        omega
      · have hN2d : N₂.natDegree = p₃.natDegree + p₄.natDegree := natDegree_mul hp3 hp4
        have hDd : D.natDegree = q₃.natDegree + q₄.natDegree := natDegree_mul hq₃ hq₄
        have hd1 : (p₃ * q₄).natDegree = p₃.natDegree + q₄.natDegree := natDegree_mul hp3 hq₄
        have hd2 : (p₄ * q₃).natDegree = p₄.natDegree + q₃.natDegree := natDegree_mul hp4 hq₃
        by_cases h3 : q₃.natDegree ≤ p₃.natDegree
        · by_cases h4 : q₄.natDegree ≤ p₄.natDegree
          · omega
          · have hlt : (p₄ * q₃).natDegree < (p₃ * q₄).natDegree := by omega
            have hN1d : N₁.natDegree = p₃.natDegree + q₄.natDegree := by
              dsimp only [N₁]; rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd1]
            omega
        · by_cases h4 : q₄.natDegree ≤ p₄.natDegree
          · have hlt : (p₃ * q₄).natDegree < (p₄ * q₃).natDegree := by omega
            have hN1d : N₁.natDegree = p₄.natDegree + q₃.natDegree := by
              dsimp only [N₁]; rw [natDegree_add_eq_right_of_natDegree_lt hlt, hd2]
            omega
          · omega
  omega

end Height

private lemma concave_hasse_bound (d : ℤ → ℕ)
    (hstep : ∀ n : ℤ, d (n + 1) + d (n - 1) ≤ 2 * d n + 2)
    (hodd : d 0 % 2 = 1) :
    ((d 0 : ℤ) + 1 - (d (-1) : ℤ)) ^ 2 ≤ 4 * (d 0 : ℤ) := by
  let e : ℤ → ℤ := fun n => (d n : ℤ) - n ^ 2
  have he_step : ∀ n : ℤ, e (n + 1) - e n ≤ e n - e (n - 1) := by
    intro n
    have h : (d (n + 1) : ℤ) + (d (n - 1) : ℤ) ≤ 2 * (d n : ℤ) + 2 := by exact_mod_cast hstep n
    dsimp only [e]
    linarith [show (n + 1) ^ 2 + (n - 1) ^ 2 = 2 * n ^ 2 + 2 by ring]
  set a : ℤ := e 0 - e (-1)
  have hpos_diff : ∀ k : ℕ, e ((k : ℤ) + 1) - e (k : ℤ) ≤ a := by
    intro k
    induction k with
    | zero => simpa [a] using he_step 0
    | succ k ih =>
      have h1 := he_step ((k : ℤ) + 1)
      have h2 : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
      rw [h2] at h1
      push_cast
      linarith
  have hneg_diff : ∀ k : ℕ, a ≤ e (-(k : ℤ)) - e (-(k : ℤ) - 1) := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      have h1 := he_step (-(k : ℤ) - 1)
      have h2 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [h2] at h1
      have h3 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [h3]
      linarith
  have hpos_le : ∀ k : ℕ, e (k : ℤ) ≤ e 0 + (k : ℤ) * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hpos_diff k
      push_cast
      linarith
  have hneg_le : ∀ k : ℕ, e (-(k : ℤ)) ≤ e 0 + (-(k : ℤ)) * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hneg_diff k
      have h3 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by push_cast; ring
      rw [h3]
      linarith
  have hquad : ∀ n : ℤ, 0 ≤ n ^ 2 + a * n + (d 0 : ℤ) := by
    intro n
    have hdn : (0 : ℤ) ≤ (d n : ℤ) := Int.natCast_nonneg _
    have he0 : e 0 = (d 0 : ℤ) := by simp [e]
    have hle : e n ≤ e 0 + n * a := by
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · exact hpos_le k
      · exact hneg_le k
    dsimp only [e] at hle
    linarith
  have ha_eq : a = (d 0 : ℤ) + 1 - (d (-1) : ℤ) := by
    dsimp only [a, e]; ring
  rw [← ha_eq]
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h := hquad (-k)
    nlinarith
  · have h := hquad (-k)
    have hle1 : a ^ 2 ≤ 4 * (d 0 : ℤ) + 1 := by nlinarith
    have hne : a ^ 2 ≠ 4 * (d 0 : ℤ) + 1 := by
      intro heq
      have hmul : k * (k + 1) = (d 0 : ℤ) := by nlinarith
      have heven : Even (k * (k + 1)) := Int.even_mul_succ_self k
      rw [hmul] at heven
      obtain ⟨m, hm⟩ := heven
      omega
    omega

private lemma irreducible_X_sq_sub_cubic {F : Type*} [Field F] {f : F[X]} (hf : f.natDegree = 3) :
    Irreducible (X ^ 2 - C (algebraMap F[X] (RatFunc F) f) : (RatFunc F)[X]) := by
  let P : (RatFunc F)[X] := X ^ 2 - C (algebraMap F[X] (RatFunc F) f)
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num : 2 ≠ 0)
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  change Irreducible P
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hP_deg]) (by rw [hP_deg]; omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro u hu
  rw [mem_roots hP_monic.ne_zero, IsRoot.def] at hu
  simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu
  obtain ⟨a, b, hb, _, hab⟩ := exists_coprime_rep u
  rw [hab, div_pow] at hu
  have hbm : algebraMap F[X] (RatFunc F) b ≠ 0 :=
    fun h => hb (RatFunc.algebraMap_injective F (h.trans (map_zero _).symm))
  have hsq : a ^ 2 = f * b ^ 2 := by
    apply RatFunc.algebraMap_injective F
    rw [map_pow, map_mul, map_pow]
    exact (div_eq_iff (pow_ne_zero 2 hbm)).mp hu
  have hf0 : f ≠ 0 := fun hf0 => by rw [hf0, natDegree_zero] at hf; omega
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hsq
    exact mul_ne_zero hf0 (pow_ne_zero 2 hb) hsq.symm
  have hdeg := congrArg Polynomial.natDegree hsq
  rw [natDegree_pow, natDegree_mul hf0 (pow_ne_zero 2 hb), natDegree_pow, hf] at hdeg
  omega

private lemma prod_X_sub_C_eq_X_pow_sub_X {ℓ : ℕ} [Fact ℓ.Prime] :
    ∏ a : ZMod ℓ, (X - C a : (ZMod ℓ)[X]) = X ^ ℓ - X := by
  have hℓ : ℓ.Prime := Fact.out
  let P : (ZMod ℓ)[X] := ∏ a : ZMod ℓ, (X - C a)
  let Q : (ZMod ℓ)[X] := X ^ ℓ - X
  have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hQ_monic : Q.Monic := by
    dsimp only [Q]
    exact Polynomial.monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hℓ.one_lt)
  have hP_deg : P.natDegree = ℓ := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp [ZMod.card]
  have hQ_deg : Q.natDegree = ℓ := by
    dsimp only [Q]
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow ℓ
    · rw [natDegree_neg, natDegree_X, natDegree_X_pow]; exact hℓ.one_lt
  have hdvd : P ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro a _
      rw [Polynomial.dvd_iff_isRoot, IsRoot.def]
      simp [Q, ZMod.pow_card]
  obtain ⟨c, hc⟩ := hdvd
  have hc_ne : c ≠ 0 := fun h0 => hQ_monic.ne_zero (by rw [hc, h0, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hc
    rw [hQ_deg, natDegree_mul hP_monic.ne_zero hc_ne, hP_deg] at h
    omega
  have hc_lc : c.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hc
    rw [hQ_monic.leadingCoeff, leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at h
    exact h.symm
  have hc0 : c.coeff 0 = 1 := by
    rw [← hc_deg]; exact hc_lc
  have hc_eq : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hc_deg, hc0, map_one]
  change P = Q
  rw [hc, hc_eq, mul_one]

/-- Euler's criterion over `ZMod ℓ` (odd prime `ℓ`). -/
private lemma euler_criterion {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ % 2 = 1)
    {a : ZMod ℓ} (ha : a ≠ 0) :
    a ^ ((ℓ - 1) / 2) = 1 ↔ ∃ y : ZMod ℓ, y ^ 2 = a := by
  set e := (ℓ - 1) / 2
  have hℓ_gt : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have he2 : 2 * e = ℓ - 1 := by omega
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  constructor
  · intro hpow
    let S_sq : Finset (ZMod ℓ) := (Finset.univ.filter (fun y : ZMod ℓ => y ≠ 0)).image (fun y => y ^ 2)
    let S_rt : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => x ^ e = 1)
    have hsub : S_sq ⊆ S_rt := by
      intro x hx
      simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← pow_mul, he2, ZMod.pow_card_sub_one_eq_one hy]
    have hrt_le : S_rt.card ≤ e := by
      let g : (ZMod ℓ)[X] := X ^ e - 1
      have hg_ne : g ≠ 0 := by
        intro h0
        have := congrArg (fun p : (ZMod ℓ)[X] => p.coeff e) h0
        simp only [g, coeff_sub, coeff_X_pow, ↓reduceIte, coeff_one, coeff_zero] at this
        have he0 : e ≠ 0 := by omega
        simp [he0] at this
      have hg_deg : g.natDegree ≤ e := by
        calc g.natDegree ≤ max (X ^ e : (ZMod ℓ)[X]).natDegree (1 : (ZMod ℓ)[X]).natDegree :=
              natDegree_sub_le _ _
          _ ≤ max e 0 := max_le_max (by simp) (by simp)
          _ = e := by omega
      have hsub_roots : S_rt.val ⊆ g.roots := by
        intro x hx
        rw [Finset.mem_val] at hx
        simp only [S_rt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [mem_roots hg_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hx, sub_self]
      calc S_rt.card = S_rt.val.card := rfl
        _ ≤ g.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S_rt.nodup |>.mpr hsub_roots)
        _ ≤ g.natDegree := card_roots' g
        _ ≤ e := hg_deg
    have hsq_eq : 2 * S_sq.card = ℓ - 1 := by
      let nz : Finset (ZMod ℓ) := Finset.univ.filter (fun y : ZMod ℓ => y ≠ 0)
      have hnz_card : nz.card = ℓ - 1 := by
        have : nz = Finset.univ.erase (0 : ZMod ℓ) := by ext y; simp [nz]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hfib : ∀ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 := by
        intro x hx
        simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hpair : nz.filter (fun z => z ^ 2 = y ^ 2) = {y, -y} := by
          ext z
          simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro ⟨_, hz⟩; exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
          · rintro (rfl | rfl)
            · exact ⟨hy, rfl⟩
            · exact ⟨neg_ne_zero.mpr hy, neg_sq y⟩
        rw [hpair, Finset.card_pair]
        intro heq
        have h2y : (2 : ZMod ℓ) * y = 0 := by
          calc (2 : ZMod ℓ) * y = y + y := by ring
            _ = y + -y := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y
        exact (mul_eq_zero.mp h2y).elim h2ne hy
      have hsum := Finset.card_eq_sum_card_fiberwise (f := fun y : ZMod ℓ => y ^ 2)
        (s := nz) (t := S_sq) (fun y hy => Finset.mem_image_of_mem _ hy)
      rw [hnz_card] at hsum
      have hsum2 : ∑ x ∈ S_sq, (nz.filter (fun y => y ^ 2 = x)).card = 2 * S_sq.card := by
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have heq : S_sq = S_rt := Finset.eq_of_subset_of_card_le hsub (by omega)
    have ha_mem : a ∈ S_sq := by rw [heq]; simp [S_rt, hpow]
    simp only [S_sq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
    obtain ⟨y, _, hy⟩ := ha_mem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := fun h0 => ha (by rw [h0, zero_pow (by norm_num)])
    rw [← pow_mul, he2, ZMod.pow_card_sub_one_eq_one hy]

set_option maxHeartbeats 800000 in
private theorem hasse_short_weierstrass {ℓ : ℕ} [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ)
    (A B : ZMod ℓ) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let W : WeierstrassCurve (ZMod ℓ) := ⟨0, 0, 0, A, B⟩
    ((ℓ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (ℓ : ℤ) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hℓ_odd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h3ne : (3 : ZMod ℓ) ≠ 0 := by
    rw [show (3 : ZMod ℓ) = ((3 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h4ne : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  intro W
  let f : (ZMod ℓ)[X] := X ^ 3 + C A * X + C B
  have hf_deg : f.natDegree = 3 := by
    have h1 : (C A * X + C B : (ZMod ℓ)[X]).natDegree ≤ 1 := by
      calc (C A * X + C B).natDegree
          ≤ max (C A * X).natDegree (C B).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by simp)) (by simp)
        _ = 1 := by decide
    have hf_eq : f = X ^ 3 + (C A * X + C B) := by simp only [f]; ring
    rw [hf_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hf_ne : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hf_deg; omega
  have hW_ell : W.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hWΔ : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h16ne : (-16 : ZMod ℓ) ≠ 0 := by
      have : (-16 : ZMod ℓ) = -(2 ^ 4) := by ring
      rw [this, neg_ne_zero]; exact pow_ne_zero 4 h2ne
    rw [hWΔ]; exact mul_ne_zero h16ne hdisc
  let K := RatFunc (ZMod ℓ)
  let P_min : K[X] := X ^ 2 - C (algebraMap (ZMod ℓ)[X] K f)
  have : Fact (Irreducible P_min) := ⟨irreducible_X_sq_sub_cubic hf_deg⟩
  let L := AdjoinRoot P_min
  let ι : K →+* L := AdjoinRoot.of P_min
  let xL : L := ι RatFunc.X
  let yL : L := AdjoinRoot.root P_min
  have hC : ∀ c : ZMod ℓ, ι (algebraMap (ZMod ℓ)[X] K (C c)) = algebraMap (ZMod ℓ) L c :=
    fun _ => rfl
  have h2L : (2 : L) ≠ 0 := by
    have : (2 : L) = algebraMap (ZMod ℓ) L 2 := (map_ofNat (algebraMap (ZMod ℓ) L) 2).symm
    rw [this]; exact (map_ne_zero_iff _ (algebraMap (ZMod ℓ) L).injective).mpr h2ne
  have hyL_sq : yL ^ 2 = xL ^ 3 + algebraMap (ZMod ℓ) L A * xL + algebraMap (ZMod ℓ) L B := by
    have h0 : yL ^ 2 - ι (algebraMap (ZMod ℓ)[X] K f) = 0 := by
      have h1 := AdjoinRoot.eval₂_root P_min
      simpa [P_min, eval₂_sub, eval₂_X_pow, eval₂_C, ι, yL] using h1
    have h2 : yL ^ 2 = ι (algebraMap (ZMod ℓ)[X] K f) := sub_eq_zero.mp h0
    rw [h2]
    simp only [f, map_add, map_pow, map_mul, hC]
    rfl
  let WL : WeierstrassCurve L := W.map (algebraMap (ZMod ℓ) L)
  have hWL_ell : WL.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap (ZMod ℓ) L) (algebraMap (ZMod ℓ) L).injective).mpr
      (W.coe_Δ' ▸ W.Δ'.ne_zero)
  have hWL_a : WL.a₁ = 0 ∧ WL.a₂ = 0 ∧ WL.a₃ = 0 ∧ WL.a₄ = algebraMap (ZMod ℓ) L A ∧
      WL.a₆ = algebraMap (ZMod ℓ) L B := by
    simp [WL, W, WeierstrassCurve.map]
  have hWL_eq_iff : ∀ u v : L, WL.toAffine.Equation u v ↔
      v ^ 2 = u ^ 3 + algebraMap (ZMod ℓ) L A * u + algebraMap (ZMod ℓ) L B := by
    intro u v
    rw [Affine.equation_iff]
    change v ^ 2 + WL.a₁ * u * v + WL.a₃ * v =
      u ^ 3 + WL.a₂ * u ^ 2 + WL.a₄ * u + WL.a₆ ↔ _
    rw [hWL_a.1, hWL_a.2.1, hWL_a.2.2.1, hWL_a.2.2.2.1, hWL_a.2.2.2.2]
    constructor <;> intro h <;> linear_combination h
  have hP_ns : WL.toAffine.Nonsingular xL yL :=
    WL.toAffine.equation_iff_nonsingular.mp ((hWL_eq_iff xL yL).mpr hyL_sq)
  have hQ_eq : (yL ^ ℓ) ^ 2 = (xL ^ ℓ) ^ 3 + algebraMap (ZMod ℓ) L A * xL ^ ℓ +
      algebraMap (ZMod ℓ) L B := by
    have : CharP L ℓ := charP_of_injective_ringHom (algebraMap (ZMod ℓ) L).injective ℓ
    have hpow : (yL ^ 2) ^ ℓ = (xL ^ 3 + algebraMap (ZMod ℓ) L A * xL +
        algebraMap (ZMod ℓ) L B) ^ ℓ := congrArg (· ^ ℓ) hyL_sq
    rw [← pow_mul, mul_comm 2 ℓ, pow_mul] at hpow
    rw [hpow, add_pow_char, add_pow_char, mul_pow, ← pow_mul, mul_comm 3 ℓ, pow_mul]
    have hAp : (algebraMap (ZMod ℓ) L A) ^ ℓ = algebraMap (ZMod ℓ) L A := by
      rw [← map_pow, ZMod.pow_card]
    have hBp : (algebraMap (ZMod ℓ) L B) ^ ℓ = algebraMap (ZMod ℓ) L B := by
      rw [← map_pow, ZMod.pow_card]
    rw [hAp, hBp]
  have hQ_ns : WL.toAffine.Nonsingular (xL ^ ℓ) (yL ^ ℓ) :=
    WL.toAffine.equation_iff_nonsingular.mp ((hWL_eq_iff (xL ^ ℓ) (yL ^ ℓ)).mpr hQ_eq)
  let P_pt : WL.toAffine.Point := Affine.Point.some xL yL hP_ns
  let Q_pt : WL.toAffine.Point := Affine.Point.some (xL ^ ℓ) (yL ^ ℓ) hQ_ns
  let τ : L →+* L := AdjoinRoot.lift ι (-yL) (by
    simp only [P_min, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq]
    have h1 := AdjoinRoot.eval₂_root P_min
    simpa [P_min, eval₂_sub, eval₂_X_pow, eval₂_C, ι, yL] using h1)
  have hτ_of : ∀ u : K, τ (ι u) = ι u := fun u => AdjoinRoot.lift_of _
  have hτ_y : τ yL = -yL := AdjoinRoot.lift_root _
  have hτ_fix : ∀ z : L, τ z = z → ∃ u : K, ι u = z := by
    intro z hz
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    have hP_monic : P_min.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num : 2 ≠ 0)
    have hdeg_P : P_min.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
    let r := p %ₘ P_min
    have hr_mk : AdjoinRoot.mk P_min p = AdjoinRoot.mk P_min r := by
      have hdiv := Polynomial.modByMonic_add_div p P_min
      have := congrArg (AdjoinRoot.mk P_min) hdiv
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] at this
      exact this.symm
    have hr_deg : r.natDegree < 2 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hlt := Polynomial.degree_modByMonic_lt p hP_monic
        rw [degree_eq_natDegree hr0, degree_eq_natDegree hP_monic.ne_zero, hdeg_P] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · rw [coeff_add, coeff_C, coeff_mul_X, coeff_C]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmk_eq : AdjoinRoot.mk P_min p = ι (r.coeff 0) + ι (r.coeff 1) * yL := by
      rw [hr_mk]
      conv_lhs => rw [hr_eq]
      rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
      rfl
    rw [hmk_eq] at hz ⊢
    rw [map_add, map_mul, hτ_of, hτ_of, hτ_y] at hz
    have h2b : (2 : L) * (ι (r.coeff 1) * yL) = 0 := by linear_combination -hz
    have hby0 : ι (r.coeff 1) * yL = 0 := (mul_eq_zero.mp h2b).resolve_left h2L
    exact ⟨r.coeff 0, by rw [hby0, add_zero]⟩
  have hτ_neg : ∀ u v : L, WL.toAffine.negY u v = -v := by
    intro u v
    dsimp only [Affine.negY]
    change -v - WL.a₁ * u - WL.a₃ = -v
    rw [hWL_a.1, hWL_a.2.2.1]; ring
  have hτ_alg : ∀ c : ZMod ℓ, τ (algebraMap (ZMod ℓ) L c) = algebraMap (ZMod ℓ) L c :=
    fun c => hτ_of (algebraMap (ZMod ℓ) K c)
  have hτ_eq : ∀ u v : L, WL.toAffine.Equation u v → WL.toAffine.Equation (τ u) (τ v) := by
    intro u v huv
    rw [hWL_eq_iff] at huv ⊢
    have h := congrArg τ huv
    simp only [map_pow, map_add, map_mul, hτ_alg] at h
    exact h
  let τPt : WL.toAffine.Point → WL.toAffine.Point := fun R => match R with
    | .zero => .zero
    | .some u v h => .some (τ u) (τ v)
        (WL.toAffine.equation_iff_nonsingular.mp (hτ_eq u v h.left))
  have hτPt_add : ∀ R₁ R₂ : WL.toAffine.Point, τPt (R₁ + R₂) = τPt R₁ + τPt R₂ := by
    intro R₁ R₂
    cases R₁ with
    | zero => cases R₂ <;> rfl
    | some x₁ y₁ h₁ =>
      cases R₂ with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = WL.toAffine.negY x₂ y₂
        · rcases hxy with ⟨hx, hy⟩
          rw [Affine.Point.add_of_Y_eq hx hy]
          dsimp only [τPt]
          have hx' : τ x₁ = τ x₂ := congrArg τ hx
          have hy' : τ y₁ = WL.toAffine.negY (τ x₂) (τ y₂) := by
            rw [hy, hτ_neg, hτ_neg, map_neg]
          rw [Affine.Point.add_of_Y_eq hx' hy']
          rfl
        · have hxy' : ¬ (τ x₁ = τ x₂ ∧ τ y₁ = WL.toAffine.negY (τ x₂) (τ y₂)) := by
            rintro ⟨hx', hy'⟩
            have hx : x₁ = x₂ := τ.injective hx'
            rw [hτ_neg, ← map_neg] at hy'
            have hy : y₁ = -y₂ := τ.injective hy'
            exact hxy ⟨hx, by rw [hτ_neg, hy]⟩
          rw [Affine.Point.add_some hxy]
          dsimp only [τPt]
          rw [Affine.Point.add_some hxy', Affine.Point.some.injEq]
          have hslope : τ (WL.toAffine.slope x₁ x₂ y₁ y₂) =
              WL.toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) := by
            by_cases hx : x₁ = x₂
            · subst hx
              have hy : y₁ ≠ WL.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
              have hy' : τ y₁ ≠ WL.toAffine.negY (τ x₁) (τ y₂) := fun h => hxy' ⟨rfl, h⟩
              rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
              change τ ((3 * x₁ ^ 2 + 2 * WL.a₂ * x₁ + WL.a₄ - WL.a₁ * y₁) /
                  (y₁ - WL.toAffine.negY x₁ y₁)) =
                (3 * τ x₁ ^ 2 + 2 * WL.a₂ * τ x₁ + WL.a₄ - WL.a₁ * τ y₁) /
                  (τ y₁ - WL.toAffine.negY (τ x₁) (τ y₁))
              rw [hWL_a.1, hWL_a.2.1, hWL_a.2.2.2.1, hτ_neg, hτ_neg]
              simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat,
                map_zero, hτ_alg]
            · have hx' : τ x₁ ≠ τ x₂ := fun h => hx (τ.injective h)
              rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx', map_div₀, map_sub, map_sub]
          have haddX : τ (WL.toAffine.addX x₁ x₂ (WL.toAffine.slope x₁ x₂ y₁ y₂)) =
              WL.toAffine.addX (τ x₁) (τ x₂) (WL.toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂)) := by
            dsimp only [Affine.addX]
            change τ (WL.toAffine.slope x₁ x₂ y₁ y₂ ^ 2 +
                WL.a₁ * WL.toAffine.slope x₁ x₂ y₁ y₂ - WL.a₂ - x₁ - x₂) =
              WL.toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) ^ 2 +
                WL.a₁ * WL.toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) - WL.a₂ - τ x₁ - τ x₂
            rw [hWL_a.1, hWL_a.2.1]
            simp only [map_sub, map_add, map_mul, map_pow, map_zero, hslope]
          refine ⟨haddX, ?_⟩
          dsimp only [Affine.addY, Affine.negAddY]
          rw [hτ_neg, hτ_neg]
          simp only [map_neg, map_add, map_mul, map_sub, hslope, haddX]
  let τHom : WL.toAffine.Point →+ WL.toAffine.Point :=
    { toFun := τPt, map_zero' := rfl, map_add' := hτPt_add }
  have hτ_P : τHom P_pt = -P_pt := by
    change Affine.Point.some (τ xL) (τ yL) _ = Affine.Point.some xL (WL.toAffine.negY xL yL) _
    rw [Affine.Point.some.injEq]
    exact ⟨hτ_of RatFunc.X, by rw [hτ_y, hτ_neg]⟩
  have hτ_Q : τHom Q_pt = -Q_pt := by
    change Affine.Point.some (τ (xL ^ ℓ)) (τ (yL ^ ℓ)) _ =
      Affine.Point.some (xL ^ ℓ) (WL.toAffine.negY (xL ^ ℓ) (yL ^ ℓ)) _
    rw [Affine.Point.some.injEq]
    refine ⟨by rw [map_pow, hτ_of], ?_⟩
    rw [map_pow, hτ_y, hτ_neg, Odd.neg_pow (Nat.odd_iff.mpr hℓ_odd)]
  have hx_in_K : ∀ (R : WL.toAffine.Point), τHom R = -R →
      ∀ u v h, R = Affine.Point.some u v h → ∃ w : K, ι w = u := by
    intro R hR u v h hEq
    subst hEq
    have h1 : τ u = u := by
      have := hR
      change Affine.Point.some (τ u) (τ v) _ = Affine.Point.some u (WL.toAffine.negY u v) _ at this
      exact ((Affine.Point.some.injEq ..).mp this).1
    exact hτ_fix u h1
  let ptHeight : WL.toAffine.Point → ℕ := fun R => match R with
    | .zero => 0
    | .some u _ _ => if h : ∃ w : K, ι w = u then rfHeight h.choose else 0
  have hptHeight_some : ∀ {u v h} {w : K}, ι w = u →
      ptHeight (Affine.Point.some u v h) = rfHeight w := by
    intro u v h w hw
    dsimp only [ptHeight]
    have hex : ∃ w' : K, ι w' = u := ⟨w, hw⟩
    rw [dif_pos hex]
    congr 1
    exact ι.injective (hex.choose_spec.trans hw.symm)
  have hptHeight_neg : ∀ R : WL.toAffine.Point, ptHeight (-R) = ptHeight R := by
    intro R
    cases R with
    | zero => rfl
    | some u v h => rw [Affine.Point.neg_some]
  have hP_ht : ptHeight P_pt = 1 :=
    (hptHeight_some (v := yL) (h := hP_ns) (w := RatFunc.X) rfl).trans
      (by simpa using rfHeight_X_pow (F := ZMod ℓ) 1)
  -- Duplication bound `ptHeight (P_pt + P_pt) ≤ 4`
  have h2P_le : ptHeight (P_pt + P_pt) ≤ 4 := by
    have hyL_ne : yL ≠ WL.toAffine.negY xL yL := by
      rw [hτ_neg]
      intro h0
      have h2y : (2 : L) * yL = 0 := by linear_combination h0
      have hy0 : yL = 0 := (mul_eq_zero.mp h2y).resolve_left h2L
      have hf0' : ι (algebraMap (ZMod ℓ)[X] K f) = 0 := by
        have h1 := AdjoinRoot.eval₂_root P_min
        simp only [P_min, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h1
        rw [← h1]; change yL ^ 2 = 0; rw [hy0]; ring
      exact hf_ne (RatFunc.algebraMap_injective (ZMod ℓ) (ι.injective (by rw [hf0', map_zero, map_zero])))
    obtain ⟨hns2, hadd2⟩ : ∃ hns2, P_pt + P_pt = Affine.Point.some
        (WL.toAffine.addX xL xL (WL.toAffine.slope xL xL yL yL))
        (WL.toAffine.addY xL xL yL (WL.toAffine.slope xL xL yL yL)) hns2 :=
      ⟨_, Affine.Point.add_some (fun h0 => hyL_ne h0.2)⟩
    rw [hadd2]
    let num2 : (ZMod ℓ)[X] := (X ^ 2 - C A) ^ 2 - C (8 * B) * X
    let den2 : (ZMod ℓ)[X] := C 4 * f
    have hden2_ne : den2 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h4ne) hf_ne
    have hx2_eq : ι (algebraMap (ZMod ℓ)[X] K num2 / algebraMap (ZMod ℓ)[X] K den2) =
        WL.toAffine.addX xL xL (WL.toAffine.slope xL xL yL yL) := by
      rw [Affine.slope_of_Y_ne rfl hyL_ne]
      dsimp only [Affine.addX]
      change _ = ((3 * xL ^ 2 + 2 * WL.a₂ * xL + WL.a₄ - WL.a₁ * yL) /
          (yL - WL.toAffine.negY xL yL)) ^ 2 +
        WL.a₁ * ((3 * xL ^ 2 + 2 * WL.a₂ * xL + WL.a₄ - WL.a₁ * yL) /
          (yL - WL.toAffine.negY xL yL)) - WL.a₂ - xL - xL
      rw [hWL_a.1, hWL_a.2.1, hWL_a.2.2.2.1, hτ_neg]
      have hfL : ι (algebraMap (ZMod ℓ)[X] K f) = yL ^ 2 := by
        rw [hyL_sq]; simp only [f, map_add, map_pow, map_mul, hC]; rfl
      have hX : ι (algebraMap (ZMod ℓ)[X] K X) = xL := by rw [RatFunc.algebraMap_X]
      rw [map_div₀]
      simp only [num2, den2, map_sub, map_pow, map_mul, hC, hfL, hX, map_ofNat]
      have h2y_ne : 2 * yL ≠ 0 := by
        intro h0; apply hyL_ne; rw [hτ_neg]; linear_combination h0
      have h4y2_ne : (4 : L) * yL ^ 2 ≠ 0 := by
        have : (4 : L) * yL ^ 2 = (2 * yL) ^ 2 := by ring
        rw [this]; exact pow_ne_zero 2 h2y_ne
      have hsub_eq : yL - -yL = 2 * yL := by ring
      rw [hsub_eq, div_eq_iff h4y2_ne]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      rw [div_pow]
      have h4y2_eq : (4 : L) * yL ^ 2 = (2 * yL) ^ 2 := by ring
      rw [h4y2_eq]
      have h2y_sq : (2 * yL) ^ 2 ≠ 0 := pow_ne_zero 2 h2y_ne
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ h2y_sq]
      linear_combination 8 * xL * hyL_sq
    rw [hptHeight_some (v := WL.toAffine.addY xL xL yL (WL.toAffine.slope xL xL yL yL)) (h := hns2) hx2_eq]
    obtain ⟨p2, q2, hq2, hc2, hrep2⟩ := exists_coprime_rep
      (algebraMap (ZMod ℓ)[X] K num2 / algebraMap (ZMod ℓ)[X] K den2)
    rw [rfHeight_eq_of_coprime hq2 hc2 hrep2]
    have hq2m : algebraMap (ZMod ℓ)[X] K q2 ≠ 0 :=
      fun h => hq2 (RatFunc.algebraMap_injective _ (h.trans (map_zero _).symm))
    have hd2m : algebraMap (ZMod ℓ)[X] K den2 ≠ 0 :=
      fun h => hden2_ne (RatFunc.algebraMap_injective _ (h.trans (map_zero _).symm))
    have hcr : p2 * den2 = num2 * q2 := by
      apply RatFunc.algebraMap_injective (ZMod ℓ)
      simpa only [map_mul] using (div_eq_div_iff hq2m hd2m).mp hrep2.symm
    have hq2_dvd : q2 ∣ den2 := hc2.symm.dvd_of_dvd_mul_left ⟨num2, by rw [hcr, mul_comm]⟩
    obtain ⟨c, hc⟩ := hq2_dvd
    have hc0 : c ≠ 0 := fun h0 => hden2_ne (by rw [hc, h0, mul_zero])
    have hp2_eq : num2 = p2 * c := mul_right_cancel₀ hq2 (by
      calc num2 * q2 = p2 * den2 := hcr.symm
        _ = p2 * (q2 * c) := by rw [hc]
        _ = (p2 * c) * q2 := by ring)
    have hq2_le : q2.natDegree ≤ den2.natDegree := by
      rw [hc, natDegree_mul hq2 hc0]; omega
    have hp2_le : p2.natDegree ≤ num2.natDegree := by
      by_cases hp0 : p2 = 0
      · simp [hp0]
      · rw [hp2_eq, natDegree_mul hp0 hc0]; omega
    have hden2_deg : den2.natDegree ≤ 3 := by
      calc den2.natDegree ≤ (C (4 : ZMod ℓ)).natDegree + f.natDegree := natDegree_mul_le
        _ = 3 := by rw [natDegree_C, zero_add, hf_deg]
    have hnum2_deg : num2.natDegree ≤ 4 := by
      dsimp only [num2]
      calc ((X ^ 2 - C A) ^ 2 - C (8 * B) * X).natDegree
          ≤ max ((X ^ 2 - C A) ^ 2).natDegree (C (8 * B) * X).natDegree := natDegree_sub_le _ _
        _ ≤ max 4 1 := max_le_max (by
            calc ((X ^ 2 - C A) ^ 2).natDegree ≤ 2 * (X ^ 2 - C A).natDegree := natDegree_pow_le
              _ ≤ 2 * max (X ^ 2 : (ZMod ℓ)[X]).natDegree (C A).natDegree :=
                  Nat.mul_le_mul_left 2 (natDegree_sub_le _ _)
              _ ≤ 4 := by rw [natDegree_X_pow, natDegree_C]; omega)
            (le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X]))
        _ = 4 := by decide
    omega
  -- Sub-parallelogram inequality
  have hpara : ∀ R : WL.toAffine.Point, τHom R = -R →
      ptHeight (R + P_pt) + ptHeight (R - P_pt) ≤ 2 * ptHeight R + 2 := by
    intro R hR
    cases R with
    | zero =>
      change ptHeight (0 + P_pt) + ptHeight (0 - P_pt) ≤ 2 * 0 + 2
      rw [zero_add, zero_sub, hptHeight_neg, hP_ht]
    | some u v h =>
      obtain ⟨w, hw⟩ := hx_in_K _ hR u v h rfl
      by_cases hwx : w = RatFunc.X
      · have hu : u = xL := by rw [← hw, hwx]
        have hv2 : v ^ 2 = yL ^ 2 := by
          have h1 := (hWL_eq_iff u v).mp h.left
          rw [hu, ← hyL_sq] at h1
          exact h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
        · have hRP : Affine.Point.some u v h = P_pt :=
            (Affine.Point.some.injEq ..).mpr ⟨hu, hv⟩
          rw [hRP, sub_self, hP_ht]
          change ptHeight (P_pt + P_pt) + 0 ≤ 2 * 1 + 2
          omega
        · have hRP : Affine.Point.some u v h = -P_pt := by
            rw [Affine.Point.neg_some]
            exact (Affine.Point.some.injEq ..).mpr ⟨hu, by rw [hτ_neg, hv]⟩
          rw [hRP, neg_add_cancel]
          have h2 : ptHeight (-P_pt - P_pt) = ptHeight (P_pt + P_pt) := by
            rw [show -P_pt - P_pt = -(P_pt + P_pt) by abel, hptHeight_neg]
          rw [h2, hptHeight_neg, hP_ht]
          change 0 + ptHeight (P_pt + P_pt) ≤ 2 * 1 + 2
          omega
      · have hu_ne : u ≠ xL := fun h0 => hwx (ι.injective (hw.trans h0))
        obtain ⟨hns_add, hadd⟩ : ∃ hns_add, Affine.Point.some u v h + P_pt = Affine.Point.some
            (WL.toAffine.addX u xL (WL.toAffine.slope u xL v yL))
            (WL.toAffine.addY u xL v (WL.toAffine.slope u xL v yL)) hns_add :=
          ⟨_, Affine.Point.add_some (fun h0 => hu_ne h0.1)⟩
        obtain ⟨hns_sub, hsub⟩ : ∃ hns_sub, Affine.Point.some u v h - P_pt = Affine.Point.some
            (WL.toAffine.addX u xL (WL.toAffine.slope u xL v (-yL)))
            (WL.toAffine.addY u xL v (WL.toAffine.slope u xL v (-yL))) hns_sub := by
          have hPneg : -P_pt = Affine.Point.some xL (-yL) (by
              rw [← hτ_neg xL yL]; exact (WL.toAffine.nonsingular_neg xL yL).mpr hP_ns) := by
            dsimp only [P_pt]; rw [Affine.Point.neg_some, Affine.Point.some.injEq]
            exact ⟨rfl, hτ_neg xL yL⟩
          rw [sub_eq_add_neg, hPneg]
          exact ⟨_, Affine.Point.add_some (fun h0 => hu_ne h0.1)⟩
        have hR_add_τ : τHom (Affine.Point.some u v h + P_pt) = -(Affine.Point.some u v h + P_pt) := by
          rw [map_add, hR, hτ_P]; abel
        have hR_sub_τ : τHom (Affine.Point.some u v h - P_pt) = -(Affine.Point.some u v h - P_pt) := by
          rw [map_sub, hR, hτ_P]; abel
        obtain ⟨w₃, hw₃⟩ := hx_in_K _ hR_add_τ _ _ hns_add hadd
        obtain ⟨w₄, hw₄⟩ := hx_in_K _ hR_sub_τ _ _ hns_sub hsub
        rw [hadd, hsub,
          hptHeight_some (v := WL.toAffine.addY u xL v (WL.toAffine.slope u xL v yL)) (h := hns_add) hw₃,
          hptHeight_some (v := WL.toAffine.addY u xL v (WL.toAffine.slope u xL v (-yL))) (h := hns_sub) hw₄,
          hptHeight_some (v := v) (h := h) hw]
        obtain ⟨a, b, hb, hcab, hw_rep⟩ := exists_coprime_rep w
        rw [rfHeight_eq_of_coprime hb hcab hw_rep]
        let P_v : (ZMod ℓ)[X] := C 2 * (a * X + C A * b) * (a + b * X) + C (4 * B) * b ^ 2
        let Q_v : (ZMod ℓ)[X] := (a * X - C A * b) ^ 2 - C (4 * B) * b * (a + b * X)
        let R_v : (ZMod ℓ)[X] := (a - b * X) ^ 2
        have hRv_ne : R_v ≠ 0 := by
          intro h0
          have ha_eq : a = b * X := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
          apply hwx
          rw [hw_rep, ha_eq, map_mul, RatFunc.algebraMap_X]
          have hbm : algebraMap (ZMod ℓ)[X] K b ≠ 0 :=
            fun h => hb (RatFunc.algebraMap_injective _ (h.trans (map_zero _).symm))
          exact mul_div_cancel_left₀ _ hbm
        have hsum_v : w₃ + w₄ = algebraMap (ZMod ℓ)[X] K P_v / algebraMap (ZMod ℓ)[X] K R_v := by
          apply ι.injective
          rw [map_add, hw₃, hw₄, Affine.slope_of_X_ne hu_ne, Affine.slope_of_X_ne hu_ne]
          dsimp only [Affine.addX]
          change ((v - yL) / (u - xL)) ^ 2 + WL.a₁ * ((v - yL) / (u - xL)) - WL.a₂ - u - xL +
              (((v - -yL) / (u - xL)) ^ 2 + WL.a₁ * ((v - -yL) / (u - xL)) - WL.a₂ - u - xL) = _
          rw [hWL_a.1, hWL_a.2.1]
          have hv_eq : v ^ 2 = u ^ 3 + algebraMap (ZMod ℓ) L A * u + algebraMap (ZMod ℓ) L B :=
            (hWL_eq_iff u v).mp h.left
          have hbm : ι (algebraMap (ZMod ℓ)[X] K b) ≠ 0 :=
            fun h0 => hb (RatFunc.algebraMap_injective _ (ι.injective (by rw [h0, map_zero, map_zero])))
          have hRm : ι (algebraMap (ZMod ℓ)[X] K R_v) ≠ 0 :=
            fun h0 => hRv_ne (RatFunc.algebraMap_injective _ (ι.injective (by rw [h0, map_zero, map_zero])))
          have hu_ab : u = ι (algebraMap (ZMod ℓ)[X] K a) / ι (algebraMap (ZMod ℓ)[X] K b) := by
            rw [← hw, hw_rep, map_div₀]
          have hux_ne : u - xL ≠ 0 := sub_ne_zero.mpr hu_ne
          have hX : ι (algebraMap (ZMod ℓ)[X] K X) = xL := by rw [RatFunc.algebraMap_X]
          rw [map_div₀, eq_div_iff hRm]
          simp only [P_v, R_v, map_add, map_sub, map_mul, map_pow, hC, hX, map_ofNat]
          have hux2 : (u - xL) ^ 2 ≠ 0 := pow_ne_zero 2 hux_ne
          have hmid : (((v - yL) / (u - xL)) ^ 2 + 0 * ((v - yL) / (u - xL)) - 0 - u - xL +
              (((v - -yL) / (u - xL)) ^ 2 + 0 * ((v - -yL) / (u - xL)) - 0 - u - xL)) *
              (u - xL) ^ 2 =
              2 * (u * xL + algebraMap (ZMod ℓ) L A) * (u + xL) +
                4 * algebraMap (ZMod ℓ) L B := by
            simp only [zero_mul, add_zero, sub_zero]
            rw [div_pow, div_pow, add_mul, sub_mul, sub_mul, sub_mul, sub_mul,
              div_mul_cancel₀ _ hux2, div_mul_cancel₀ _ hux2]
            linear_combination 2 * hv_eq + 2 * hyL_sq
          have ha_eq : ι (algebraMap (ZMod ℓ)[X] K a) = u * ι (algebraMap (ZMod ℓ)[X] K b) := by
            rw [hu_ab, div_mul_cancel₀ _ hbm]
          have hux_eq : ι (algebraMap (ZMod ℓ)[X] K a) - ι (algebraMap (ZMod ℓ)[X] K b) * xL =
              ι (algebraMap (ZMod ℓ)[X] K b) * (u - xL) := by
            rw [ha_eq]; ring
          calc _ = (((v - yL) / (u - xL)) ^ 2 + 0 * ((v - yL) / (u - xL)) - 0 - u - xL +
                (((v - -yL) / (u - xL)) ^ 2 + 0 * ((v - -yL) / (u - xL)) - 0 - u - xL)) *
                (u - xL) ^ 2 * ι (algebraMap (ZMod ℓ)[X] K b) ^ 2 := by
                  rw [hux_eq]; ring
            _ = (2 * (u * xL + algebraMap (ZMod ℓ) L A) * (u + xL) +
                  4 * algebraMap (ZMod ℓ) L B) * ι (algebraMap (ZMod ℓ)[X] K b) ^ 2 := by
                  rw [hmid]
            _ = _ := by rw [ha_eq]; ring
        have hprod_v : w₃ * w₄ = algebraMap (ZMod ℓ)[X] K Q_v / algebraMap (ZMod ℓ)[X] K R_v := by
          apply ι.injective
          rw [map_mul, hw₃, hw₄, Affine.slope_of_X_ne hu_ne, Affine.slope_of_X_ne hu_ne]
          dsimp only [Affine.addX]
          change (((v - yL) / (u - xL)) ^ 2 + WL.a₁ * ((v - yL) / (u - xL)) - WL.a₂ - u - xL) *
              (((v - -yL) / (u - xL)) ^ 2 + WL.a₁ * ((v - -yL) / (u - xL)) - WL.a₂ - u - xL) = _
          rw [hWL_a.1, hWL_a.2.1]
          have hv_eq : v ^ 2 = u ^ 3 + algebraMap (ZMod ℓ) L A * u + algebraMap (ZMod ℓ) L B :=
            (hWL_eq_iff u v).mp h.left
          have hbm : ι (algebraMap (ZMod ℓ)[X] K b) ≠ 0 :=
            fun h0 => hb (RatFunc.algebraMap_injective _ (ι.injective (by rw [h0, map_zero, map_zero])))
          have hRm : ι (algebraMap (ZMod ℓ)[X] K R_v) ≠ 0 :=
            fun h0 => hRv_ne (RatFunc.algebraMap_injective _ (ι.injective (by rw [h0, map_zero, map_zero])))
          have hu_ab : u = ι (algebraMap (ZMod ℓ)[X] K a) / ι (algebraMap (ZMod ℓ)[X] K b) := by
            rw [← hw, hw_rep, map_div₀]
          have hux_ne : u - xL ≠ 0 := sub_ne_zero.mpr hu_ne
          have hX : ι (algebraMap (ZMod ℓ)[X] K X) = xL := by rw [RatFunc.algebraMap_X]
          rw [map_div₀, eq_div_iff hRm]
          simp only [Q_v, R_v, map_add, map_sub, map_mul, map_pow, hC, hX, map_ofNat]
          have hux2 : (u - xL) ^ 2 ≠ 0 := pow_ne_zero 2 hux_ne
          have hmid : (((v - yL) / (u - xL)) ^ 2 + 0 * ((v - yL) / (u - xL)) - 0 - u - xL) *
              (((v - -yL) / (u - xL)) ^ 2 + 0 * ((v - -yL) / (u - xL)) - 0 - u - xL) *
              (u - xL) ^ 2 =
              (u * xL - algebraMap (ZMod ℓ) L A) ^ 2 -
                4 * algebraMap (ZMod ℓ) L B * (u + xL) := by
            apply mul_right_cancel₀ hux2
            simp only [zero_mul, add_zero, sub_zero]
            have h1 : (((v - yL) / (u - xL)) ^ 2 - u - xL) * (u - xL) ^ 2 =
                (v - yL) ^ 2 - (u + xL) * (u - xL) ^ 2 := by
              rw [div_pow, sub_mul, sub_mul, div_mul_cancel₀ _ hux2]; ring
            have h2 : (((v - -yL) / (u - xL)) ^ 2 - u - xL) * (u - xL) ^ 2 =
                (v + yL) ^ 2 - (u + xL) * (u - xL) ^ 2 := by
              rw [div_pow, sub_mul, sub_mul, div_mul_cancel₀ _ hux2]; ring
            have hlhs : (((v - yL) / (u - xL)) ^ 2 - u - xL) *
                (((v - -yL) / (u - xL)) ^ 2 - u - xL) * (u - xL) ^ 2 * (u - xL) ^ 2 =
                ((v - yL) ^ 2 - (u + xL) * (u - xL) ^ 2) *
                ((v + yL) ^ 2 - (u + xL) * (u - xL) ^ 2) := by
              calc _ = ((((v - yL) / (u - xL)) ^ 2 - u - xL) * (u - xL) ^ 2) *
                    ((((v - -yL) / (u - xL)) ^ 2 - u - xL) * (u - xL) ^ 2) := by ring
                _ = _ := by rw [h1, h2]
            rw [hlhs]
            have hdif : (v ^ 2 - yL ^ 2) ^ 2 = (u - xL) ^ 2 *
                ((u ^ 2 + u * xL + xL ^ 2 + algebraMap (ZMod ℓ) L A) ^ 2) := by
              have h1' : v ^ 2 - yL ^ 2 = (u - xL) * (u ^ 2 + u * xL + xL ^ 2 + algebraMap (ZMod ℓ) L A) := by
                linear_combination hv_eq - hyL_sq
              rw [h1', mul_pow]
            have hsum_sq : v ^ 2 + yL ^ 2 = u ^ 3 + xL ^ 3 + algebraMap (ZMod ℓ) L A * (u + xL) +
                2 * algebraMap (ZMod ℓ) L B := by
              linear_combination hv_eq + hyL_sq
            linear_combination hdif - 2 * (u + xL) * (u - xL) ^ 2 * hsum_sq
          have ha_eq : ι (algebraMap (ZMod ℓ)[X] K a) = u * ι (algebraMap (ZMod ℓ)[X] K b) := by
            rw [hu_ab, div_mul_cancel₀ _ hbm]
          have hux_eq : ι (algebraMap (ZMod ℓ)[X] K a) - ι (algebraMap (ZMod ℓ)[X] K b) * xL =
              ι (algebraMap (ZMod ℓ)[X] K b) * (u - xL) := by
            rw [ha_eq]; ring
          calc _ = (((v - yL) / (u - xL)) ^ 2 + 0 * ((v - yL) / (u - xL)) - 0 - u - xL) *
                (((v - -yL) / (u - xL)) ^ 2 + 0 * ((v - -yL) / (u - xL)) - 0 - u - xL) *
                (u - xL) ^ 2 * ι (algebraMap (ZMod ℓ)[X] K b) ^ 2 := by
                  rw [hux_eq]; ring
            _ = ((u * xL - algebraMap (ZMod ℓ) L A) ^ 2 -
                  4 * algebraMap (ZMod ℓ) L B * (u + xL)) * ι (algebraMap (ZMod ℓ)[X] K b) ^ 2 := by
                  rw [hmid]
            _ = _ := by rw [ha_eq]; ring
        have hbd := height_sum_le_of_vieta hRv_ne hsum_v hprod_v
        set d := max a.natDegree b.natDegree
        have ha_le : a.natDegree ≤ d := le_max_left _ _
        have hb_le : b.natDegree ≤ d := le_max_right _ _
        have hdeg_ax : (a * X).natDegree ≤ d + 1 :=
          le_trans natDegree_mul_le (by rw [natDegree_X]; omega)
        have hdeg_bx : (b * X).natDegree ≤ d + 1 :=
          le_trans natDegree_mul_le (by rw [natDegree_X]; omega)
        have hdeg_Ab : (C A * b).natDegree ≤ d :=
          le_trans natDegree_mul_le (by rw [natDegree_C]; omega)
        have hdeg_P : P_v.natDegree ≤ 2 * d + 2 := by
          dsimp only [P_v]
          have h1 : (C (2 : ZMod ℓ) * (a * X + C A * b) * (a + b * X)).natDegree ≤ 2 * d + 2 := by
            calc (C (2 : ZMod ℓ) * (a * X + C A * b) * (a + b * X)).natDegree
                ≤ (C (2 : ZMod ℓ) * (a * X + C A * b)).natDegree + (a + b * X).natDegree :=
                  natDegree_mul_le
              _ ≤ ((C (2 : ZMod ℓ)).natDegree + (a * X + C A * b).natDegree) +
                  max a.natDegree (b * X).natDegree :=
                  add_le_add natDegree_mul_le (natDegree_add_le _ _)
              _ ≤ (0 + max (a * X).natDegree (C A * b).natDegree) + (d + 1) := by
                  rw [natDegree_C]
                  have := natDegree_add_le (a * X) (C A * b)
                  omega
              _ ≤ 2 * d + 2 := by omega
          have h2 : (C (4 * B) * b ^ 2).natDegree ≤ 2 * d := by
            calc (C (4 * B) * b ^ 2).natDegree
                ≤ (C (4 * B)).natDegree + (b ^ 2).natDegree := natDegree_mul_le
              _ ≤ 0 + 2 * b.natDegree := by rw [natDegree_C]; exact add_le_add le_rfl natDegree_pow_le
              _ ≤ 2 * d := by omega
          exact le_trans (natDegree_add_le _ _) (by omega)
        have hdeg_Q : Q_v.natDegree ≤ 2 * d + 2 := by
          dsimp only [Q_v]
          have h1 : ((a * X - C A * b) ^ 2).natDegree ≤ 2 * d + 2 := by
            calc ((a * X - C A * b) ^ 2).natDegree
                ≤ 2 * (a * X - C A * b).natDegree := natDegree_pow_le
              _ ≤ 2 * max (a * X).natDegree (C A * b).natDegree :=
                  Nat.mul_le_mul_left 2 (natDegree_sub_le _ _)
              _ ≤ 2 * d + 2 := by omega
          have h2 : (C (4 * B) * b * (a + b * X)).natDegree ≤ 2 * d + 1 := by
            calc (C (4 * B) * b * (a + b * X)).natDegree
                ≤ (C (4 * B) * b).natDegree + (a + b * X).natDegree := natDegree_mul_le
              _ ≤ ((C (4 * B)).natDegree + b.natDegree) + max a.natDegree (b * X).natDegree :=
                  add_le_add natDegree_mul_le (natDegree_add_le _ _)
              _ ≤ 2 * d + 1 := by rw [natDegree_C]; omega
          exact le_trans (natDegree_sub_le _ _) (by omega)
        have hdeg_R : R_v.natDegree ≤ 2 * d + 2 := by
          dsimp only [R_v]
          calc ((a - b * X) ^ 2).natDegree
              ≤ 2 * (a - b * X).natDegree := natDegree_pow_le
            _ ≤ 2 * max a.natDegree (b * X).natDegree := Nat.mul_le_mul_left 2 (natDegree_sub_le _ _)
            _ ≤ 2 * d + 2 := by omega
        omega
  -- Step 6: Compute `ptHeight Q_pt = ℓ` and `ptHeight (Q_pt - P_pt) = Nat.card W.toAffine.Point`.
  have hQ_ht : ptHeight Q_pt = ℓ :=
    (hptHeight_some (v := yL ^ ℓ) (h := hQ_ns) (map_pow ι RatFunc.X ℓ)).trans (rfHeight_X_pow ℓ)
  have hQmP_ht : ptHeight (Q_pt - P_pt) = Nat.card W.toAffine.Point := by
    set e_exp := (ℓ - 1) / 2
    have he2 : 2 * e_exp + 1 = ℓ := by omega
    have he_ne0 : e_exp ≠ 0 := by omega
    -- Partition `ZMod ℓ` into `S0`, `Sp`, `Sm`
    let S0 : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x = 0)
    let Sp : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = 1)
    let Sm : Finset (ZMod ℓ) := Finset.univ.filter (fun x : ZMod ℓ => f.eval x ^ e_exp = -1)
    have hdisj_0p : Disjoint S0 Sp := by
      rw [Finset.disjoint_left]; intro x hx0 hxp
      simp only [S0, Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hxp
      rw [hx0, zero_pow he_ne0] at hxp; exact zero_ne_one hxp
    have hdisj_0m : Disjoint S0 Sm := by
      rw [Finset.disjoint_left]; intro x hx0 hxm
      simp only [S0, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hxm
      rw [hx0, zero_pow he_ne0] at hxm; exact zero_ne_one (neg_eq_zero.mp hxm.symm).symm
    have hdisj_pm : Disjoint Sp Sm := by
      rw [Finset.disjoint_left]; intro x hxp hxm
      simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxm
      exact h2ne (by linear_combination hxm - hxp)
    have hunion : S0 ∪ (Sp ∪ Sm) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, S0, Sp, Sm, Finset.mem_filter, true_and]
      by_cases h0 : f.eval x = 0
      · exact Or.inl h0
      · right
        have hsq : (f.eval x ^ e_exp) ^ 2 = 1 := by
          rw [← pow_mul, show e_exp * 2 = ℓ - 1 by omega, ZMod.pow_card_sub_one_eq_one h0]
        exact sq_eq_one_iff.mp hsq
    have hpart_card : S0.card + Sp.card + Sm.card = ℓ := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_0p, hdisj_0m⟩),
        Finset.card_union_of_disjoint hdisj_pm, Finset.card_univ, ZMod.card] at h1
      omega
    -- Relate `Nat.card W.toAffine.Point` to `1 + 2 * Sp.card + S0.card`
    let Sol : Finset (ZMod ℓ × ZMod ℓ) :=
      Finset.univ.filter (fun p : ZMod ℓ × ZMod ℓ => p.2 ^ 2 = f.eval p.1)
    have hpoint_card : Nat.card W.toAffine.Point = 1 + Sol.card := by
      have heq : W.toAffine.Point ≃ Option {p : ZMod ℓ × ZMod ℓ // p ∈ Sol} :=
        { toFun := fun P => match P with
            | .zero => none
            | .some x y h =>
              some ⟨(x, y), by
                simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and]
                have h1 := (Affine.equation_iff ..).mp h.left
                simp only [f, eval_add, eval_pow, eval_mul, eval_X, eval_C]
                simpa [W] using h1⟩
          invFun := fun o => match o with
            | none => .zero
            | some ⟨(u, v), hu⟩ =>
              .some u v (W.toAffine.equation_iff_nonsingular.mp <| by
                rw [Affine.equation_iff]
                simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and,
                  f, eval_add, eval_pow, eval_mul, eval_X, eval_C] at hu
                simpa [W] using hu)
          left_inv := fun P => by cases P <;> rfl
          right_inv := fun o => by rcases o with _ | ⟨⟨u, v⟩, hu⟩ <;> rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
      omega
    have hSol_card : Sol.card = 2 * Sp.card + S0.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sol)
        (t := (Finset.univ : Finset (ZMod ℓ))) (fun _ _ => Finset.mem_univ _)
      have hfib_eq : ∀ x : ZMod ℓ, (Sol.filter (fun p => p.1 = x)).card =
          (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
        intro x
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [← hp.2]; exact hp.1
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(x, y), by simp [Sol, hy], rfl⟩
      rw [hfib, Finset.sum_congr rfl (fun x _ => hfib_eq x)]
      have hsplit : ∑ x : ZMod ℓ, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
          ∑ x ∈ S0 ∪ (Sp ∪ Sm), (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card := by
        rw [hunion]
      rw [hsplit, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_0p, hdisj_0m⟩),
        Finset.sum_union hdisj_pm]
      have hsum0 : ∑ x ∈ S0, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
          S0.card := by
        have : ∀ x ∈ S0, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 1 := by
          intro x hx
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have : Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x) = {0} := by ext y; simp [hx]
          rw [this, Finset.card_singleton]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      have hsump : ∑ x ∈ Sp, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card =
          2 * Sp.card := by
        have : ∀ x ∈ Sp, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 2 := by
          intro x hx
          simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hfx_ne : f.eval x ≠ 0 := fun h0 => by rw [h0, zero_pow he_ne0] at hx; exact zero_ne_one hx
          obtain ⟨y, hy⟩ := (euler_criterion hℓ_odd hfx_ne).mp hx
          have hy_ne : y ≠ 0 := fun h0 => hfx_ne (by rw [← hy, h0, zero_pow (by norm_num)])
          have hpair : Finset.univ.filter (fun z : ZMod ℓ => z ^ 2 = f.eval x) = {y, -y} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, ← hy]
            exact sq_eq_sq_iff_eq_or_eq_neg
          rw [hpair, Finset.card_pair]
          intro heq
          have h2y : (2 : ZMod ℓ) * y = 0 := by
            calc (2 : ZMod ℓ) * y = y + y := by ring
              _ = y + -y := by conv_rhs => rw [← heq]
              _ = 0 := add_neg_cancel y
          exact (mul_eq_zero.mp h2y).elim h2ne hy_ne
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsumm : ∑ x ∈ Sm, (Finset.univ.filter (fun y : ZMod ℓ => y ^ 2 = f.eval x)).card = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hfx_ne : f.eval x ≠ 0 := fun h0 => by
          rw [h0, zero_pow he_ne0] at hx; exact zero_ne_one (neg_eq_zero.mp hx.symm).symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy
        have h1 := (euler_criterion hℓ_odd hfx_ne).mpr ⟨y, hy⟩
        exact h2ne (by linear_combination hx - h1)
      rw [hsum0, hsump, hsumm]; omega
    -- Compute `x(Q_pt - P_pt) = N / M^2`
    have hxQp_ne : xL ^ ℓ ≠ xL := by
      intro h0
      have h1 : (RatFunc.X ^ ℓ : K) = RatFunc.X := ι.injective (by rw [map_pow]; exact h0)
      have h2 := congrArg rfHeight h1
      rw [rfHeight_X_pow, show rfHeight (RatFunc.X : K) = 1 by simpa using rfHeight_X_pow (F := ZMod ℓ) 1] at h2
      omega
    obtain ⟨hns_QmP, hQmP_eq⟩ : ∃ hns_QmP, Q_pt - P_pt = Affine.Point.some
        (WL.toAffine.addX (xL ^ ℓ) xL (WL.toAffine.slope (xL ^ ℓ) xL (yL ^ ℓ) (-yL)))
        (WL.toAffine.addY (xL ^ ℓ) xL (yL ^ ℓ) (WL.toAffine.slope (xL ^ ℓ) xL (yL ^ ℓ) (-yL))) hns_QmP := by
      have hPneg : -P_pt = Affine.Point.some xL (-yL) (by
          rw [← hτ_neg xL yL]; exact (WL.toAffine.nonsingular_neg xL yL).mpr hP_ns) := by
        dsimp only [P_pt]; rw [Affine.Point.neg_some, Affine.Point.some.injEq]
        exact ⟨rfl, hτ_neg xL yL⟩
      rw [sub_eq_add_neg, hPneg]
      exact ⟨_, Affine.Point.add_some (fun h0 => hxQp_ne h0.1)⟩
    let S : (ZMod ℓ)[X] := f ^ e_exp + 1
    let M : (ZMod ℓ)[X] := X ^ ℓ - X
    let N : (ZMod ℓ)[X] := f * S ^ 2 - (X ^ ℓ + X) * M ^ 2
    have hM_eq : M = ∏ a : ZMod ℓ, (X - C a) := prod_X_sub_C_eq_X_pow_sub_X.symm
    have hM_ne : M ≠ 0 := by
      rw [hM_eq]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a
    have hxQmP : ι (algebraMap (ZMod ℓ)[X] K N / algebraMap (ZMod ℓ)[X] K (M ^ 2)) =
        WL.toAffine.addX (xL ^ ℓ) xL (WL.toAffine.slope (xL ^ ℓ) xL (yL ^ ℓ) (-yL)) := by
      rw [Affine.slope_of_X_ne hxQp_ne]
      dsimp only [Affine.addX]
      change _ = ((yL ^ ℓ - -yL) / (xL ^ ℓ - xL)) ^ 2 +
          WL.a₁ * ((yL ^ ℓ - -yL) / (xL ^ ℓ - xL)) - WL.a₂ - xL ^ ℓ - xL
      rw [hWL_a.1, hWL_a.2.1]
      have hfL : ι (algebraMap (ZMod ℓ)[X] K f) = yL ^ 2 := by
        rw [hyL_sq]; simp only [f, map_add, map_pow, map_mul, hC]; rfl
      have hyLp : yL ^ ℓ = yL * (yL ^ 2) ^ e_exp := by
        rw [← pow_mul, ← pow_succ', show 2 * e_exp + 1 = ℓ by omega]
      have hMm : ι (algebraMap (ZMod ℓ)[X] K M) = xL ^ ℓ - xL := by
        simp only [M, map_sub, map_pow]; rfl
      have hMm_ne : xL ^ ℓ - xL ≠ 0 := sub_ne_zero.mpr hxQp_ne
      have hMm2 : (xL ^ ℓ - xL) ^ 2 ≠ 0 := pow_ne_zero 2 hMm_ne
      rw [map_div₀]
      simp only [N, S, map_sub, map_add, map_mul, map_pow, map_one, hfL, hMm]
      have hX : ι (algebraMap (ZMod ℓ)[X] K X) = xL := by rw [RatFunc.algebraMap_X]
      rw [hX, hyLp, div_eq_iff hMm2]
      simp only [zero_mul, add_zero, sub_zero]
      rw [div_pow, sub_mul, sub_mul, div_mul_cancel₀ _ hMm2]
      ring
    -- Factor `M ^ 2 = G * D_red` with `G ∣ N` and `IsCoprime (N / G) D_red`
    let G : (ZMod ℓ)[X] := (∏ a ∈ S0, (X - C a)) * (∏ a ∈ Sm, (X - C a) ^ 2)
    let D_red : (ZMod ℓ)[X] := (∏ a ∈ Sp, (X - C a) ^ 2) * (∏ a ∈ S0, (X - C a))
    have hGD_eq : G * D_red = M ^ 2 := by
      have hM2 : M ^ 2 = (∏ a ∈ S0, (X - C a) ^ 2) * ((∏ a ∈ Sp, (X - C a) ^ 2) * (∏ a ∈ Sm, (X - C a) ^ 2)) := by
        rw [hM_eq, ← Finset.prod_pow, ← hunion,
          Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj_0p, hdisj_0m⟩),
          Finset.prod_union hdisj_pm]
      have hS0sq : (∏ a ∈ S0, (X - C a)) * (∏ a ∈ S0, (X - C a)) = ∏ a ∈ S0, (X - C a) ^ 2 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => (sq _).symm
      dsimp only [G, D_red]
      rw [hM2, ← hS0sq]; ring
    have hG_ne : G ≠ 0 := fun h0 => pow_ne_zero 2 hM_ne (by rw [← hGD_eq, h0, zero_mul])
    have hDred_ne : D_red ≠ 0 := fun h0 => pow_ne_zero 2 hM_ne (by rw [← hGD_eq, h0, mul_zero])
    -- `f` has no repeated roots (since `4 A^3 + 27 B^2 ≠ 0`)
    have hf_not_sq_dvd : ∀ a : ZMod ℓ, f.eval a = 0 → ¬ (X - C a) ^ 2 ∣ f := by
      intro a ha hsq
      obtain ⟨q, hq⟩ := hsq
      have hderiv := congrArg Polynomial.derivative hq
      have hf'_a : f.derivative.eval a = 3 * a ^ 2 + A := by
        simp [f, derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X]
      have hrhs_a : ((X - C a) ^ 2 * q).derivative.eval a = 0 := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
          mul_one]
        simp
      have h3a : 3 * a ^ 2 + A = 0 := by rw [← hf'_a, hderiv, hrhs_a]
      have hfa : a ^ 3 + A * a + B = 0 := by
        simpa [f, eval_add, eval_pow, eval_mul, eval_X, eval_C] using ha
      have hA : A = -3 * a ^ 2 := by linear_combination h3a
      have hB : B = 2 * a ^ 3 := by linear_combination hfa - a * h3a
      apply hdisc
      rw [hA, hB]; ring
    -- Prove `G ∣ N`
    have hG_dvd_N : G ∣ N := by
      have hcop_G : IsCoprime (∏ a ∈ S0, (X - C a)) (∏ a ∈ Sm, (X - C a) ^ 2) := by
        apply IsCoprime.prod_left; intro a ha
        apply IsCoprime.prod_right; intro b hb
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj_0m ha (h ▸ hb)
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow_right
      apply hcop_G.mul_dvd
      · apply Finset.prod_dvd_of_coprime
        · intro a _ b _ hab
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
        · intro a ha
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hd1 : (X - C a) ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
          have hd2 : (X - C a) ∣ M := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot.def]; simp [M, ZMod.pow_card]
          dsimp only [N]
          exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right (dvd_pow hd2 (by norm_num)) _)
      · apply Finset.prod_dvd_of_coprime
        · intro a _ b _ hab
          exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow_left).pow_right
        · intro a ha
          simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          have hdS : (X - C a) ∣ S := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot.def]
            simp only [S, eval_add, eval_pow, eval_one, ha, neg_add_cancel]
          have hdM : (X - C a) ∣ M := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot.def]; simp [M, ZMod.pow_card]
          dsimp only [N]
          exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdS 2) _)
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdM 2) _)
    obtain ⟨N_red, hN_eq⟩ := hG_dvd_N
    -- Prove `IsCoprime N_red D_red`
    have hcop_ND : IsCoprime N_red D_red := by
      have hnot_dvd : ∀ a ∈ Sp ∪ S0, ¬ (X - C a) ∣ N_red := by
        intro a ha hdvd_Nred
        rcases Finset.mem_union.mp ha with hap | ha0
        · -- `a ∈ Sp`: `(X - C a) ∤ N`, contradicting `(X - C a) ∣ N_red ∣ N`
          have hdvd_N : (X - C a) ∣ N := dvd_trans hdvd_Nred ⟨G, by rw [hN_eq]; ring⟩
          have hNa : N.eval a = 0 := Polynomial.dvd_iff_isRoot.mp hdvd_N
          simp only [Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hap
          have hMa : M.eval a = 0 := by simp [M, ZMod.pow_card]
          have hSa : S.eval a = 2 := by
            simp only [S, eval_add, eval_pow, eval_one, hap]; ring
          have hfa_ne : f.eval a ≠ 0 := fun h0 => by rw [h0, zero_pow he_ne0] at hap; exact zero_ne_one hap
          have hNa' : N.eval a = f.eval a * 4 := by
            simp only [N, eval_sub, eval_mul, eval_pow, hMa, hSa]; ring
          rw [hNa'] at hNa
          exact (mul_eq_zero.mp hNa).elim hfa_ne h4ne
        · -- `a ∈ S0`: `(X - C a) ∣ G` and `(X - C a) ∣ N_red` implies `(X - C a)^2 ∣ N`,
          -- hence `(X - C a)^2 ∣ f * S^2`, hence `(X - C a)^2 ∣ f`, contradiction!
          have hdvd_G : (X - C a) ∣ G :=
            dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ ha0) _
          have hdvd_N2 : (X - C a) ^ 2 ∣ N := by
            rw [hN_eq, sq]; exact mul_dvd_mul hdvd_G hdvd_Nred
          have hdM : (X - C a) ∣ M := by
            rw [Polynomial.dvd_iff_isRoot, IsRoot.def]; simp [M, ZMod.pow_card]
          have hdvd_fS2 : (X - C a) ^ 2 ∣ f * S ^ 2 := by
            have h1 : f * S ^ 2 = N + (X ^ ℓ + X) * M ^ 2 := by dsimp only [N]; ring
            rw [h1]
            exact dvd_add hdvd_N2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdM 2) _)
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at ha0
          have hSa : S.eval a = 1 := by
            simp only [S, eval_add, eval_pow, eval_one, ha0, zero_pow he_ne0, zero_add]
          have hcop_S : IsCoprime ((X - C a) ^ 2) (S ^ 2) := by
            have h1 : IsCoprime (X - C a) S :=
              (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
                (mt Polynomial.dvd_iff_isRoot.mp (by rw [IsRoot.def, hSa]; exact one_ne_zero))
            exact h1.pow_left.pow_right
          exact hf_not_sq_dvd a ha0 (hcop_S.dvd_of_dvd_mul_right hdvd_fS2)
      -- Since `D_red = (∏ a ∈ Sp, (X - C a)^2) * (∏ a ∈ S0, (X - C a))`, coprimality follows!
      dsimp only [D_red]
      apply IsCoprime.mul_right
      · apply IsCoprime.prod_right; intro a ha
        apply IsCoprime.pow_right
        exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
          (hnot_dvd a (Finset.mem_union_left _ ha))).symm
      · apply IsCoprime.prod_right; intro a ha
        exact ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
          (hnot_dvd a (Finset.mem_union_right _ ha))).symm
    -- Compute `N.natDegree = 2 * ℓ + 1`
    have hN_deg : N.natDegree = 2 * ℓ + 1 := by
      have : CharP (ZMod ℓ)[X] ℓ := Polynomial.charP
      have hf_pow_ℓ : f ^ ℓ = X ^ (3 * ℓ) + C A * X ^ ℓ + C B := by
        dsimp only [f]
        rw [add_pow_char, add_pow_char, mul_pow, ← pow_mul, ← C_pow, ← C_pow,
          ZMod.pow_card, ZMod.pow_card]
      have hN_split : N = X ^ (2 * ℓ + 1) +
          (X ^ (ℓ + 2) + C A * X ^ ℓ - X ^ 3 + C B + C 2 * f ^ (e_exp + 1) + f) := by
        have h1 : f * S ^ 2 = f ^ ℓ + C 2 * f ^ (e_exp + 1) + f := by
          dsimp only [S]
          have h2 : f * (f ^ e_exp + 1) ^ 2 = f ^ (2 * e_exp + 1) + C 2 * f ^ (e_exp + 1) + f := by
            have hC2 : (C (2 : ZMod ℓ) : (ZMod ℓ)[X]) = 2 := map_ofNat C 2
            rw [hC2]; ring
          rw [h2, he2]
        have h3 : (X ^ ℓ + X : (ZMod ℓ)[X]) * M ^ 2 =
            X ^ (3 * ℓ) - X ^ (2 * ℓ + 1) - X ^ (ℓ + 2) + X ^ 3 := by
          dsimp only [M]
          have ha : (X ^ ℓ : (ZMod ℓ)[X]) ^ 3 = X ^ (3 * ℓ) := by rw [← pow_mul, mul_comm]
          have hb : (X ^ ℓ : (ZMod ℓ)[X]) ^ 2 * X = X ^ (2 * ℓ + 1) := by
            rw [← pow_mul, mul_comm ℓ 2, ← pow_succ]
          have hc : (X ^ ℓ : (ZMod ℓ)[X]) * X ^ 2 = X ^ (ℓ + 2) := by rw [← pow_add]
          linear_combination -ha + hb + hc
        dsimp only [N]
        rw [h1, hf_pow_ℓ, h3]
        ring
      have htail_lt : (X ^ (ℓ + 2) + C A * X ^ ℓ - X ^ 3 + C B + C 2 * f ^ (e_exp + 1) + f).natDegree <
          (X ^ (2 * ℓ + 1) : (ZMod ℓ)[X]).natDegree := by
        rw [natDegree_X_pow]
        have h1 : (X ^ (ℓ + 2) : (ZMod ℓ)[X]).natDegree ≤ ℓ + 2 := by simp
        have h2 : (C A * X ^ ℓ : (ZMod ℓ)[X]).natDegree ≤ ℓ :=
          le_trans natDegree_mul_le (by simp)
        have h3 : (X ^ 3 : (ZMod ℓ)[X]).natDegree ≤ 3 := by simp
        have h4 : (C B : (ZMod ℓ)[X]).natDegree ≤ 0 := by simp
        have h5 : (C 2 * f ^ (e_exp + 1) : (ZMod ℓ)[X]).natDegree ≤ 3 * (e_exp + 1) := by
          calc (C 2 * f ^ (e_exp + 1)).natDegree
              ≤ (C (2 : ZMod ℓ)).natDegree + (f ^ (e_exp + 1)).natDegree := natDegree_mul_le
            _ ≤ 0 + (e_exp + 1) * f.natDegree := by rw [natDegree_C]; exact add_le_add le_rfl natDegree_pow_le
            _ = 3 * (e_exp + 1) := by rw [hf_deg]; ring
        have h6 := natDegree_add_le (X ^ (ℓ + 2) + C A * X ^ ℓ - X ^ 3 + C B + C 2 * f ^ (e_exp + 1)) f
        have h7 := natDegree_add_le (X ^ (ℓ + 2) + C A * X ^ ℓ - X ^ 3 + C B) (C 2 * f ^ (e_exp + 1))
        have h8 := natDegree_add_le (X ^ (ℓ + 2) + C A * X ^ ℓ - X ^ 3) (C B)
        have h9 := natDegree_sub_le (X ^ (ℓ + 2) + C A * X ^ ℓ) (X ^ 3)
        have h10 := natDegree_add_le (X ^ (ℓ + 2)) (C A * X ^ ℓ)
        omega
      rw [hN_split, natDegree_add_eq_left_of_natDegree_lt htail_lt, natDegree_X_pow]
    -- Compute degrees of `G`, `D_red`, `N_red`
    have hG_deg : G.natDegree = S0.card + 2 * Sm.card := by
      have hG1 : (∏ a ∈ S0, (X - C a)).Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
      have hG2 : (∏ a ∈ Sm, (X - C a) ^ 2).Monic :=
        monic_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow 2)
      dsimp only [G]
      rw [natDegree_mul hG1.ne_zero hG2.ne_zero,
        natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a),
        natDegree_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow 2)]
      simp [natDegree_pow, mul_comm]
    have hDred_deg : D_red.natDegree = 2 * Sp.card + S0.card := by
      have hD1 : (∏ a ∈ Sp, (X - C a) ^ 2).Monic :=
        monic_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow 2)
      have hD2 : (∏ a ∈ S0, (X - C a)).Monic := monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
      dsimp only [D_red]
      rw [natDegree_mul hD1.ne_zero hD2.ne_zero,
        natDegree_prod_of_monic _ _ (fun a _ => (monic_X_sub_C a).pow 2),
        natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
      simp [natDegree_pow, mul_comm]
    have hNred_ne : N_red ≠ 0 := by
      intro h0
      have hN0 : N = 0 := by rw [hN_eq, h0, mul_zero]
      rw [hN0, natDegree_zero] at hN_deg; omega
    have hNred_deg : N_red.natDegree = 2 * Sp.card + S0.card + 1 := by
      have h := congrArg Polynomial.natDegree hN_eq
      rw [hN_deg, natDegree_mul hG_ne hNred_ne, hG_deg] at h
      omega
    -- Final height evaluation
    have hfrac_eq : algebraMap (ZMod ℓ)[X] K N / algebraMap (ZMod ℓ)[X] K (M ^ 2) =
        algebraMap (ZMod ℓ)[X] K N_red / algebraMap (ZMod ℓ)[X] K D_red := by
      have h1 : algebraMap (ZMod ℓ)[X] K N = algebraMap (ZMod ℓ)[X] K G * algebraMap (ZMod ℓ)[X] K N_red := by
        rw [← map_mul, hN_eq]
      have h2 : algebraMap (ZMod ℓ)[X] K (M ^ 2) = algebraMap (ZMod ℓ)[X] K G * algebraMap (ZMod ℓ)[X] K D_red := by
        rw [← map_mul, hGD_eq]
      rw [h1, h2]
      have hGm : algebraMap (ZMod ℓ)[X] K G ≠ 0 :=
        fun h0 => hG_ne (RatFunc.algebraMap_injective _ (h0.trans (map_zero _).symm))
      exact mul_div_mul_left _ _ hGm
    rw [hQmP_eq,
      hptHeight_some (v := WL.toAffine.addY (xL ^ ℓ) xL (yL ^ ℓ) (WL.toAffine.slope (xL ^ ℓ) xL (yL ^ ℓ) (-yL)))
        (h := hns_QmP) hxQmP,
      rfHeight_eq_of_coprime hDred_ne hcop_ND hfrac_eq,
      hNred_deg, hDred_deg, hpoint_card, hSol_card]
    omega
  -- Step 7: Apply `concave_hasse_bound`
  let d : ℤ → ℕ := fun n => ptHeight (Q_pt + n • P_pt)
  have hd0 : d 0 = ℓ := by simp [d, hQ_ht]
  have hdm1 : d (-1) = Nat.card W.toAffine.Point := by
    dsimp only [d]
    rw [neg_one_zsmul, ← sub_eq_add_neg, hQmP_ht]
  have hd_step : ∀ n : ℤ, d (n + 1) + d (n - 1) ≤ 2 * d n + 2 := by
    intro n
    have h1 : Q_pt + (n + 1) • P_pt = (Q_pt + n • P_pt) + P_pt := by
      rw [add_zsmul, one_zsmul, add_assoc]
    have h2 : Q_pt + (n - 1) • P_pt = (Q_pt + n • P_pt) - P_pt := by
      rw [sub_zsmul, one_zsmul, add_sub_assoc]
      abel
    have hτn : τHom (Q_pt + n • P_pt) = -(Q_pt + n • P_pt) := by
      rw [map_add, map_zsmul, hτ_Q, hτ_P, zsmul_neg, neg_add_rev, add_comm]
    dsimp only [d]
    rw [h1, h2]
    exact hpara (Q_pt + n • P_pt) hτn
  have hres := concave_hasse_bound d hd_step (by rw [hd0]; exact hℓ_odd)
  rwa [hd0, hdm1] at hres


private lemma charP_of_card_prime {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : CharP F ℓ := by
  have hadd : addOrderOf (1 : F) ∣ ℓ := hcard ▸ addOrderOf_dvd_card
  have hne1 : addOrderOf (1 : F) ≠ 1 := fun h => by
    have h0 := addOrderOf_nsmul_eq_zero (1 : F)
    rw [h, one_nsmul] at h0
    exact one_ne_zero h0
  have hord : addOrderOf (1 : F) = ℓ := (hℓ.eq_one_or_self_of_dvd _ hadd).resolve_left hne1
  exact ⟨fun n => by rw [← hord, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]⟩

private noncomputable def ringEquivZMod {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hcard : Fintype.card F = ℓ) : ZMod ℓ ≃+* F := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  haveI : CharP F ℓ := charP_of_card_prime hℓ hcard
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  refine RingEquiv.ofBijective (ZMod.castHom (dvd_refl ℓ) F) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨(ZMod.castHom (dvd_refl ℓ) F).injective, by rw [ZMod.card, hcard]⟩

/-- Hasse's theorem for any elliptic Weierstrass curve over a finite field `F` of prime
cardinality `ℓ ≥ 5`: `((ℓ : ℤ) + 1 - Nat.card W.toAffine.Point) ^ 2 ≤ 4 * ℓ`. -/
theorem hasse_sq_le {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) [W.IsElliptic] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ)
    (hcard : Fintype.card F = ℓ) :
    ((ℓ : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) ^ 2 ≤ 4 * (ℓ : ℤ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have h2ne : (2 : ZMod ℓ) ≠ 0 := by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h3ne : (3 : ZMod ℓ) ≠ 0 := by
    rw [show (3 : ZMod ℓ) = ((3 : ℕ) : ZMod ℓ) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h4ne : (4 : ZMod ℓ) ≠ 0 := by
    have : (4 : ZMod ℓ) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2ne h2ne
  let e : ZMod ℓ ≃+* F := ringEquivZMod hℓ hcard
  let W0 : WeierstrassCurve (ZMod ℓ) := W.map e.symm.toRingHom
  have hcard_map : Nat.card W.toAffine.Point = Nat.card W0.toAffine.Point := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e.symm x) (e.symm y) <|
              (W.toAffine.map_nonsingular e.symm.injective x y).mpr h
        invFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (e x) (e y) <| by
              have h1 : (W.toAffine.map e.symm.toRingHom).Nonsingular (e.symm (e x)) (e.symm (e y)) := by
                simpa [W0, WeierstrassCurve.Affine.map] using h
              exact (W.toAffine.map_nonsingular e.symm.injective (e x) (e y)).mp h1
        left_inv := fun P => by cases P <;> simp
        right_inv := fun P => by cases P <;> simp }
  rw [hcard_map]
  have hW0_ell : W0.IsElliptic := by
    have hΔ : W0.Δ = e.symm W.Δ := by simp [W0, WeierstrassCurve.map_Δ]
    exact ⟨by rw [hΔ]; exact IsUnit.map e.symm.toRingHom ⟨W.Δ', W.coe_Δ'⟩⟩
  let c₂ : ZMod ℓ := W0.a₂ + W0.a₁ ^ 2 / 4
  let c₄ : ZMod ℓ := W0.a₄ + W0.a₁ * W0.a₃ / 2
  let c₆ : ZMod ℓ := W0.a₆ + W0.a₃ ^ 2 / 4
  let r : ZMod ℓ := c₂ / 3
  let A : ZMod ℓ := c₄ - 3 * r ^ 2
  let B : ZMod ℓ := c₆ - c₄ * r + 2 * r ^ 3
  let Ws : WeierstrassCurve (ZMod ℓ) := ⟨0, 0, 0, A, B⟩
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have hΔ_eq : W0.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, A, B, r, c₂, c₄, c₆]
      field_simp [h2ne, h3ne, h4ne]
      ring
    intro h0
    have hΔ0 : W0.Δ = 0 := by rw [hΔ_eq, h0, mul_zero]
    exact (W0.coe_Δ' ▸ W0.Δ'.ne_zero) hΔ0
  have hWs_ell : Ws.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hWsΔ : Ws.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [Ws, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have h16ne : (-16 : ZMod ℓ) ≠ 0 := by
      have : (-16 : ZMod ℓ) = -(2 ^ 4) := by ring
      rw [this, neg_ne_zero]; exact pow_ne_zero 4 h2ne
    rw [hWsΔ]; exact mul_ne_zero h16ne hdisc
  have hshort_iff : ∀ x y : ZMod ℓ,
      W0.toAffine.Equation x y ↔
        Ws.toAffine.Equation (x + r) (y + (W0.a₁ * x + W0.a₃) / 2) := by
    intro x y
    rw [Affine.equation_iff, Affine.equation_iff]
    change y ^ 2 + W0.a₁ * x * y + W0.a₃ * y =
        x ^ 3 + W0.a₂ * x ^ 2 + W0.a₄ * x + W0.a₆ ↔
      (y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 + 0 * (x + r) * (y + (W0.a₁ * x + W0.a₃) / 2) +
          0 * (y + (W0.a₁ * x + W0.a₃) / 2) =
        (x + r) ^ 3 + 0 * (x + r) ^ 2 + A * (x + r) + B
    have hid : ((y + (W0.a₁ * x + W0.a₃) / 2) ^ 2 + 0 * (x + r) * (y + (W0.a₁ * x + W0.a₃) / 2) +
          0 * (y + (W0.a₁ * x + W0.a₃) / 2) - ((x + r) ^ 3 + 0 * (x + r) ^ 2 + A * (x + r) + B)) =
        (y ^ 2 + W0.a₁ * x * y + W0.a₃ * y) - (x ^ 3 + W0.a₂ * x ^ 2 + W0.a₄ * x + W0.a₆) := by
      simp only [A, B, r, c₂, c₄, c₆]
      field_simp [h2ne, h3ne, h4ne]
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (b := (x + r) ^ 3 + 0 * (x + r) ^ 2 + A * (x + r) + B), hid]
  have hcard_short : Nat.card W0.toAffine.Point = Nat.card Ws.toAffine.Point := by
    refine Nat.card_congr
      { toFun := fun P => match P with
          | .zero => .zero
          | .some x y h => .some (x + r) (y + (W0.a₁ * x + W0.a₃) / 2)
              (Ws.toAffine.equation_iff_nonsingular.mp ((hshort_iff x y).mp h.left))
        invFun := fun P => match P with
          | .zero => .zero
          | .some u v h => .some (u - r) (v - (W0.a₁ * (u - r) + W0.a₃) / 2)
              (W0.toAffine.equation_iff_nonsingular.mp <| (hshort_iff _ _).mpr <| by
                simpa [sub_add_cancel] using h.left)
        left_inv := fun P => by cases P <;> simp
        right_inv := fun P => by cases P <;> simp }
  rw [hcard_short]
  exact hasse_short_weierstrass hℓ5 A B hdisc

end HasseBound

/- ## Part 2 & 3: Local Euler Factor Bounds and Global `Re(s) > 3/2` Convergence -/

namespace HalfPlaneConv

open scoped Classical
open Filter NumberField IsDedekindDomain

/-- Trivial upper bound: over any finite field `F` of cardinality `q`,
`Nat.card W.toAffine.Point ≤ 2 * q + 1`. -/
private lemma card_weierstrass_point_le_two_mul_add_one {F : Type*} [Field F] [Fintype F]
    (W : WeierstrassCurve F) :
    Nat.card W.toAffine.Point ≤ 2 * Fintype.card F + 1 := by
  classical
  let Sol : Finset (F × F) := Finset.univ.filter (fun p : F × F => W.toAffine.Equation p.1 p.2)
  have hle : Nat.card W.toAffine.Point ≤ Sol.card + 1 := by
    let f : W.toAffine.Point → Option {p : F × F // p ∈ Sol} := fun P => match P with
      | .zero => none
      | .some x y h => some ⟨(x, y), by simp [Sol, h.left]⟩
    have hf : Function.Injective f := by
      intro P₁ P₂ h
      cases P₁ <;> cases P₂ <;> simp [f] at h ⊢
      exact h
    have h1 := Nat.card_le_card_of_injective f hf
    have h2 : Nat.card (Option {p : F × F // p ∈ Sol}) = Sol.card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    exact h2 ▸ h1
  have hSol : Sol.card ≤ 2 * Fintype.card F := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := Sol)
      (t := (Finset.univ : Finset F)) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    have heach : ∀ x : F, (Sol.filter (fun p => p.1 = x)).card ≤ 2 := by
      intro x
      let g : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
      have hg_deg : g.natDegree = 2 := by
        have h1 : (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree ≤ 1 := by
          calc _ ≤ max (C (W.a₁ * x + W.a₃) * X).natDegree (C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)).natDegree :=
                natDegree_sub_le _ _
            _ ≤ max 1 0 := max_le_max (le_trans natDegree_mul_le (by rw [natDegree_C, natDegree_X])) (by rw [natDegree_C])
            _ = 1 := by decide
        have hg_eq : g = X ^ 2 + (C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
          dsimp only [g]; ring
        rw [hg_eq, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
      have hg_ne : g ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hg_deg; omega
      have hcard_eq : (Sol.filter (fun p => p.1 = x)).card =
          (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [← hp.2]; exact hp.1
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨(x, y), by simp [Sol, hy], rfl⟩
      rw [hcard_eq]
      have hsub : (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).val ⊆ g.roots := by
        intro y hy
        rw [Finset.mem_val] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [mem_roots hg_ne, IsRoot.def]
        have heq := (Affine.equation_iff ..).mp hy
        simp only [g, eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_C]
        linear_combination heq
      calc (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).card
          = (Finset.univ.filter (fun y : F => W.toAffine.Equation x y)).val.card := rfl
        _ ≤ g.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _) |>.mpr hsub)
        _ ≤ g.natDegree := card_roots' g
        _ = 2 := hg_deg
    calc ∑ x : F, (Sol.filter (fun p => p.1 = x)).card
        ≤ ∑ _x : F, 2 := Finset.sum_le_sum fun x _ => heach x
      _ = 2 * Fintype.card F := by simp [mul_comm]
  omega

/-- Recurrence for coefficients of `PowerSeries.invOfUnit (1 - C a * X + C q * X ^ 2) 1`. -/
private lemma coeff_inv_quad_recurrence (a q : ℤ) :
    let P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
    PowerSeries.coeff 0 P = 1 ∧
    PowerSeries.coeff 1 P = a ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 2) P = a * PowerSeries.coeff (n + 1) P - q * PowerSeries.coeff n P := by
  intro P
  have hmul : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hcoeff : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k (1 : PowerSeries ℤ) := fun k => congrArg (PowerSeries.coeff k) hmul
  have hexpand : ∀ k : ℕ, PowerSeries.coeff k (((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P) =
      PowerSeries.coeff k P -
        (if k = 0 then 0 else a * PowerSeries.coeff (k - 1) P) +
        (if k < 2 then 0 else q * PowerSeries.coeff (k - 2) P) := by
    intro k
    have hsplit : ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) * P =
        P - PowerSeries.C a * (PowerSeries.X * P) + PowerSeries.C q * (PowerSeries.X ^ 2 * P) := by
      push_cast; ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    congr 1
    · congr 1
      cases k with
      | zero => simp
      | succ k => simp
    · rcases k with _ | _ | k
      · simp
      · simp [sq, mul_assoc]
      · simp [sq, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · have h := hcoeff 0; rw [hexpand 0] at h; simpa using h
  · have h0 := hcoeff 0; rw [hexpand 0] at h0; simp at h0
    have h1 := hcoeff 1; rw [hexpand 1] at h1; simp [h0] at h1
    linarith
  · intro n
    have h := hcoeff (n + 2); rw [hexpand (n + 2)] at h
    have h1 : (n + 2 : ℕ) ≠ 0 := by omega
    have h2 : ¬ (n + 2 < 2) := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega,
      PowerSeries.coeff_one] at h
    -- already simplified by h1
    linarith

/-- Hasse coefficient bound: if `a ^ 2 ≤ 4 * q` (`q : ℕ`), then the `k`-th coefficient of
`1 / (1 - a T + q T^2)` has `|(c_k : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt q) ^ k`. -/
private lemma coeff_inv_quad_hasse_le {a : ℤ} {q : ℕ} (hhasse : a ^ 2 ≤ 4 * (q : ℤ)) (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤
      (k + 1 : ℝ) * (Real.sqrt q) ^ k := by
  set P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
  obtain ⟨hc0, hc1, hrec⟩ := coeff_inv_quad_recurrence a q
  have hD_nn : (0 : ℝ) ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast hhasse
    linarith
  set sD : ℝ := Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2)
  set α : ℂ := ((a : ℝ) / 2 : ℝ) + ((sD / 2 : ℝ) : ℂ) * Complex.I
  set β : ℂ := ((a : ℝ) / 2 : ℝ) - ((sD / 2 : ℝ) : ℂ) * Complex.I
  have hsum_αβ : α + β = (a : ℂ) := by
    dsimp only [α, β]
    push_cast
    ring
  have hprod_αβ : α * β = (q : ℂ) := by
    have hsD2 : sD ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hD_nn
    have hsD2C : (sD : ℂ) ^ 2 = 4 * (q : ℂ) - (a : ℂ) ^ 2 := by exact_mod_cast hsD2
    dsimp only [α, β]
    push_cast
    calc ((a : ℂ) / 2 + (sD : ℂ) / 2 * Complex.I) *
            ((a : ℂ) / 2 - (sD : ℂ) / 2 * Complex.I)
        = ((a : ℂ) ^ 2 - (sD : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
      _ = ((a : ℂ) ^ 2 + (sD : ℂ) ^ 2) / 4 := by rw [Complex.I_sq]; ring
      _ = (q : ℂ) := by rw [hsD2C]; ring
  have hnorm_α : ‖α‖ = Real.sqrt q := by
    have hnsq : Complex.normSq α = (q : ℝ) := by
      have hsD2 : sD ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hD_nn
      have hre : α.re = (a : ℝ) / 2 := by simp [α]
      have him : α.im = sD / 2 := by simp [α]
      rw [Complex.normSq_apply, hre, him]
      nlinarith
    rw [Complex.norm_def, hnsq]
  have hnorm_β : ‖β‖ = Real.sqrt q := by
    have hnsq : Complex.normSq β = (q : ℝ) := by
      have hsD2 : sD ^ 2 = 4 * (q : ℝ) - (a : ℝ) ^ 2 := Real.sq_sqrt hD_nn
      have hre : β.re = (a : ℝ) / 2 := by simp [β]
      have him : β.im = -(sD / 2) := by simp [β]
      rw [Complex.normSq_apply, hre, him]
      nlinarith
    rw [Complex.norm_def, hnsq]
  have hformula : ∀ n : ℕ, ((PowerSeries.coeff n P : ℤ) : ℂ) =
      ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | n
      · have hc0' : PowerSeries.coeff 0 P = 1 := hc0
        rw [hc0']; simp
      · have hc1' : PowerSeries.coeff 1 P = a := hc1
        rw [hc1', Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, pow_one, one_mul, mul_one, Nat.sub_self, Nat.sub_zero]
        rw [← hsum_αβ]; ring
      · have hrec_n : PowerSeries.coeff (n + 2) P =
            a * PowerSeries.coeff (n + 1) P - (q : ℤ) * PowerSeries.coeff n P := hrec n
        rw [hrec_n, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
          ih (n + 1) (by omega), ih n (by omega), ← hsum_αβ, ← hprod_αβ]
        have h1 : (α + β) * ∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 1 - j) =
            (∑ j ∈ Finset.range (n + 2), α ^ (j + 1) * β ^ (n + 1 - j)) +
            (∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 2 - j)) := by
          rw [add_mul, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by ring
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [show n + 2 - j = (n + 1 - j) + 1 by omega, pow_succ]
            ring
        have h2 : α * β * ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) =
            ∑ j ∈ Finset.range (n + 1), α ^ (j + 1) * β ^ (n + 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ, pow_succ]
          ring
        rw [h1, h2, Finset.sum_range_succ (fun j => α ^ (j + 1) * β ^ (n + 1 - j)) (n + 1),
          Finset.sum_range_succ (fun j => α ^ j * β ^ (n + 2 - j)) (n + 2)]
        simp only [Nat.sub_self, pow_zero, mul_one]
        ring
  calc |((PowerSeries.coeff k P : ℤ) : ℝ)|
      = ‖((PowerSeries.coeff k P : ℤ) : ℂ)‖ := (Complex.norm_intCast _).symm
    _ = ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖ := by rw [hformula k]
    _ ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (k + 1), (Real.sqrt q) ^ k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le (by omega)]
    _ = (k + 1 : ℝ) * (Real.sqrt q) ^ k := by simp

/-- Trivial coefficient bound: if `|(a : ℝ)| ≤ q + 1`, then the `k`-th coefficient of
`1 / (1 - a T + q T^2)` has `|(c_k : ℝ)| ≤ (k + 1 : ℝ) * (q : ℝ) ^ k` for `1 ≤ q`. -/
private lemma coeff_inv_quad_trivial_le {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (ha : |(a : ℝ)| ≤ (q : ℝ) + 1) (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤
      (k + 1 : ℝ) * (q : ℝ) ^ k := by
  set P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - C a * X + C (q : ℤ) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1
  obtain ⟨hc0, hc1, hrec⟩ := coeff_inv_quad_recurrence a q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Prove stronger bound `|c_k| ≤ ∑ j ∈ range (k+1), q^j` by strong induction (using `1 / ((1-T)(1-qT))`)
  -- Actually, even simpler: `|c_k| ≤ (k + 1) * q^k`? Wait: check `c_{n+2} = a c_{n+1} - q c_n`:
  -- `|c_{n+2}| ≤ (q+1) * (n+2) q^{n+1} + q * (n+1) q^n` — that's `(n+2) q^{n+2} + (2n+3) q^{n+1}`,
  -- which is `≤ (n+3) q^{n+2}` ONLY for `q ≥ 3`! For `q = 2`, use `|c_k| ≤ (2 * q) ^ k`?
  -- Wait: for `q = 2, 3`, `1 / (1 - a T + q T^2)` has roots `|α|, |β| ≤ q`?
  -- Check `|a| ≤ q + 1`: `a^2 - 4 q ≤ (q + 1)^2 - 4 q = (q - 1)^2`!!
  -- SO THE ROOTS `α, β ∈ ℂ` ALWAYS HAVE `‖α‖ ≤ q` AND `‖β‖ ≤ q`!!
  -- CHECK THAT!!
  -- Case 1: `a^2 ≤ 4 q` => `‖α‖ = ‖β‖ = √q ≤ q`!
  -- Case 2: `4 q < a^2 ≤ (q + 1)^2` => `√(a^2 - 4 q) ≤ q - 1`, so `|α|, |β| ≤ (|a| + (q - 1)) / 2 ≤ ((q+1) + (q-1)) / 2 = q`!!
  by_cases hD : a ^ 2 ≤ 4 * (q : ℤ)
  · have h := coeff_inv_quad_hasse_le hD k
    refine h.trans ?_
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  · push Not at hD
    have hD_pos : (0 : ℝ) ≤ (a : ℝ) ^ 2 - 4 * (q : ℝ) := by
      have : 4 * (q : ℝ) < (a : ℝ) ^ 2 := by exact_mod_cast hD
      linarith
    set sD : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4 * (q : ℝ))
    set α : ℝ := ((a : ℝ) + sD) / 2
    set β : ℝ := ((a : ℝ) - sD) / 2
    have hsD_le : sD ≤ (q : ℝ) - 1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      have ha2 : (a : ℝ) ^ 2 ≤ ((q : ℝ) + 1) ^ 2 := by
        have := sq_abs (a : ℝ)
        nlinarith [abs_nonneg (a : ℝ)]
      nlinarith
    have hsD_nn : 0 ≤ sD := Real.sqrt_nonneg _
    have hα_le : |α| ≤ (q : ℝ) := by
      rw [abs_le]
      have ha_lo : -((q : ℝ) + 1) ≤ (a : ℝ) := (abs_le.mp ha).1
      have ha_hi : (a : ℝ) ≤ (q : ℝ) + 1 := (abs_le.mp ha).2
      constructor <;> dsimp only [α] <;> linarith
    have hβ_le : |β| ≤ (q : ℝ) := by
      rw [abs_le]
      have ha_lo : -((q : ℝ) + 1) ≤ (a : ℝ) := (abs_le.mp ha).1
      have ha_hi : (a : ℝ) ≤ (q : ℝ) + 1 := (abs_le.mp ha).2
      constructor <;> dsimp only [β] <;> linarith
    have hsum_αβ : α + β = (a : ℝ) := by dsimp only [α, β]; ring
    have hprod_αβ : α * β = (q : ℝ) := by
      have hsD2 : sD ^ 2 = (a : ℝ) ^ 2 - 4 * (q : ℝ) := Real.sq_sqrt hD_pos
      dsimp only [α, β]; nlinarith
    have hformula : ∀ n : ℕ, ((PowerSeries.coeff n P : ℤ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rcases n with _ | _ | n
        · have hc0' : PowerSeries.coeff 0 P = 1 := hc0
          rw [hc0']; simp
        · have hc1' : PowerSeries.coeff 1 P = a := hc1
          rw [hc1', Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, pow_one, one_mul, mul_one, Nat.sub_self, Nat.sub_zero]
          rw [← hsum_αβ]; ring
        · have hrec_n : PowerSeries.coeff (n + 2) P =
              a * PowerSeries.coeff (n + 1) P - (q : ℤ) * PowerSeries.coeff n P := hrec n
          rw [hrec_n, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
            ih (n + 1) (by omega), ih n (by omega), ← hsum_αβ, ← hprod_αβ]
          have h1 : (α + β) * ∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 1 - j) =
              (∑ j ∈ Finset.range (n + 2), α ^ (j + 1) * β ^ (n + 1 - j)) +
              (∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 2 - j)) := by
            rw [add_mul, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show n + 2 - j = (n + 1 - j) + 1 by omega, pow_succ]; ring
          have h2 : α * β * ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j) =
              ∑ j ∈ Finset.range (n + 1), α ^ (j + 1) * β ^ (n + 1 - j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ, pow_succ]; ring
          rw [h1, h2, Finset.sum_range_succ (fun j => α ^ (j + 1) * β ^ (n + 1 - j)) (n + 1),
            Finset.sum_range_succ (fun j => α ^ j * β ^ (n + 2 - j)) (n + 2)]
          simp only [Nat.sub_self, pow_zero, mul_one]; ring
    calc |((PowerSeries.coeff k P : ℤ) : ℝ)|
        = |∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)| := by rw [hformula k]
      _ ≤ ∑ j ∈ Finset.range (k + 1), |α ^ j * β ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (q : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [abs_mul, abs_pow, abs_pow]
          calc |α| ^ j * |β| ^ (k - j)
              ≤ (q : ℝ) ^ j * (q : ℝ) ^ (k - j) := by gcongr
            _ = (q : ℝ) ^ k := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      _ = (k + 1 : ℝ) * (q : ℝ) ^ k := by simp

private lemma coeff_inv_one_sub_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 - X : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  set P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 - X : ℤ[X]) : PowerSeries ℤ) 1
  have hmul : ((1 - X : ℤ[X]) : PowerSeries ℤ) * P = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have h1 : ∀ n : ℕ, PowerSeries.coeff n P = 1 := by
    intro n
    induction n with
    | zero =>
      have h := congrArg (PowerSeries.coeff 0) hmul
      have hs : ((1 - X : ℤ[X]) : PowerSeries ℤ) * P = P - PowerSeries.X * P := by push_cast; ring
      rw [hs, map_sub] at h; simpa using h
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n + 1)) hmul
      have hs : ((1 - X : ℤ[X]) : PowerSeries ℤ) * P = P - PowerSeries.X * P := by push_cast; ring
      rw [hs, map_sub] at h
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at h
      linarith
  rw [h1 k]; norm_num

private lemma coeff_inv_one_add_X (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 + X : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  set P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 + X : ℤ[X]) : PowerSeries ℤ) 1
  have hmul : ((1 + X : ℤ[X]) : PowerSeries ℤ) * P = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have h1 : ∀ n : ℕ, PowerSeries.coeff n P = (-1 : ℤ) ^ n := by
    intro n
    induction n with
    | zero =>
      have h := congrArg (PowerSeries.coeff 0) hmul
      have hs : ((1 + X : ℤ[X]) : PowerSeries ℤ) * P = P + PowerSeries.X * P := by push_cast; ring
      rw [hs, map_add] at h; simpa using h
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n + 1)) hmul
      have hs : ((1 + X : ℤ[X]) : PowerSeries ℤ) * P = P + PowerSeries.X * P := by push_cast; ring
      rw [hs, map_add] at h
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte] at h
      have h2 := ih; rw [pow_succ]; linarith
  rw [h1 k]; simp

private lemma coeff_inv_one (k : ℕ) :
    |((PowerSeries.coeff k (PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1) : ℤ) : ℝ)| ≤ 1 := by
  set P : PowerSeries ℤ := PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1
  have hmul : ((1 : ℤ[X]) : PowerSeries ℤ) * P = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hP : P = 1 := by simpa using hmul
  rw [hP, PowerSeries.coeff_one]
  split_ifs <;> norm_num

/-- Elementary finite geometric derivative bound: for `0 ≤ r < 1`,
`∑ k ∈ range N, (k + 1) * r ^ k ≤ 1 / (1 - r) ^ 2`. -/
private lemma sum_range_add_one_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have hid : (1 - r) ^ 2 * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) * r ^ k =
      1 - ((N : ℝ) + 1) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  rw [le_div_iff₀ hpos, mul_comm, hid]
  have htail : (N : ℝ) * r ^ (N + 1) ≤ ((N : ℝ) + 1) * r ^ N := by
    rw [pow_succ]
    have h1 : (N : ℝ) * (r ^ N * r) ≤ (N : ℝ) * (r ^ N * 1) := by
      gcongr
    have h2 : 0 ≤ r ^ N := pow_nonneg hr0 N
    linarith
  linarith

/-- Generalized multiplicative partial-sum bound for any real exponent `σ`. -/
private lemma sum_Icc_mul_div_rpow_le (f g : ArithmeticFunction ℤ) (σ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ σ ≤
      (∑ d ∈ Finset.Icc 1 N, |(f d : ℝ)| / (d : ℝ) ^ σ) *
      (∑ m ∈ Finset.Icc 1 N, |(g m : ℝ)| / (m : ℝ) ^ σ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      |((f * g) n : ℝ)| / (n : ℝ) ^ σ ≤
        ∑ p ∈ n.divisorsAntidiagonal, (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ σ) *
          (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ σ) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Int.cast_sum]
    calc |∑ p ∈ n.divisorsAntidiagonal, ((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ σ
        ≤ (∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)|) / (n : ℝ) ^ σ :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ p ∈ n.divisorsAntidiagonal, |((f p.1 * g p.2 : ℤ) : ℝ)| / (n : ℝ) ^ σ :=
          Finset.sum_div _ _ _
      _ = ∑ p ∈ n.divisorsAntidiagonal,
            (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ σ) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ σ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          rw [Int.cast_mul, abs_mul, ← hmul, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]
  calc ∑ n ∈ Finset.Icc 1 N, |((f * g) n : ℝ)| / (n : ℝ) ^ σ
      ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal,
          (|(f p.1 : ℝ)| / (p.1 : ℝ) ^ σ) * (|(g p.2 : ℝ)| / (p.2 : ℝ) ^ σ) :=
        Finset.sum_le_sum h1
    _ = ∑ x ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ σ) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ σ) := by
        symm
        apply Finset.sum_biUnion
        intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Nat.mem_divisorsAntidiagonal.mp hp1).1.symm.trans
          (Nat.mem_divisorsAntidiagonal.mp hp2).1)
    _ ≤ ∑ x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (|(f x.1 : ℝ)| / (x.1 : ℝ) ^ σ) * (|(g x.2 : ℝ)| / (x.2 : ℝ) ^ σ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rw [Finset.mem_biUnion] at hp
          obtain ⟨n, hn, hpn⟩ := hp
          obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hpn
          have hnle : n ≤ N := (Finset.mem_Icc.mp hn).2
          have hp1_pos : 1 ≤ p.1 :=
            Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, zero_mul]))
          have hp2_pos : 1 ≤ p.2 :=
            Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hmul, h, mul_zero]))
          have hp1_le : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hp2_pos).trans (hmul.le.trans hnle)
          have hp2_le : p.2 ≤ N := (Nat.le_mul_of_pos_left p.2 hp1_pos).trans (hmul.le.trans hnle)
          exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hp1_pos, hp1_le⟩, Finset.mem_Icc.mpr ⟨hp2_pos, hp2_le⟩⟩
        · intro _ _ _; positivity
    _ = (∑ d ∈ Finset.Icc 1 N, |(f d : ℝ)| / (d : ℝ) ^ σ) *
        (∑ m ∈ Finset.Icc 1 N, |(g m : ℝ)| / (m : ℝ) ^ σ) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]

private lemma sum_Icc_finset_prod_div_rpow_le {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (σ : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, |((∏ v ∈ T, g v) n : ℝ)| / (n : ℝ) ^ σ ≤
      ∏ v ∈ T, ∑ m ∈ Finset.Icc 1 N, |(g v m : ℝ)| / (m : ℝ) ^ σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    by_cases hN : 1 ≤ N
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro n _ hn1; simp [hn1]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) h
    · have hN0 : N = 0 := by omega
      subst hN0; simp
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, Finset.prod_insert hv]
    calc ∑ n ∈ Finset.Icc 1 N, |((g v * ∏ w ∈ T, g w) n : ℝ)| / (n : ℝ) ^ σ
        ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ σ) *
          (∑ m ∈ Finset.Icc 1 N, |((∏ w ∈ T, g w) m : ℝ)| / (m : ℝ) ^ σ) :=
          sum_Icc_mul_div_rpow_le (g v) (∏ w ∈ T, g w) σ N
      _ ≤ (∑ d ∈ Finset.Icc 1 N, |(g v d : ℝ)| / (d : ℝ) ^ σ) *
          (∏ w ∈ T, ∑ m ∈ Finset.Icc 1 N, |(g w m : ℝ)| / (m : ℝ) ^ σ) :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)

section ResidueFieldAndPlaces

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residueFieldEquiv (v : HeightOneSpectrum (𝓞 K)) :
    (𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) := by
  let φ : 𝓞 K →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (IsLocalRing.residue (v.adicCompletionIntegers K)).comp
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
  have hmem_max : ∀ y : v.adicCompletionIntegers K,
      y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ↔ Valued.v y.1 < 1 := by
    intro y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have hle : Valued.v y.1 ≤ 1 := y.2
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  have hker : RingHom.ker φ = v.asIdeal := by
    ext a
    simp only [φ, RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hval : Valued.v (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K) =
        v.intValuation a := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      calc Valued.v ((algebraMap (𝓞 K) K a : v.adicCompletion K))
          = v.valuation K (algebraMap (𝓞 K) K a) :=
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K a)
        _ = v.intValuation a := HeightOneSpectrum.valuation_of_algebraMap v a
    rw [hval, HeightOneSpectrum.intValuation_lt_one_iff_mem]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    have hopen : IsOpen {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by
      have h1 : IsOpen {w : v.adicCompletion K | Valued.v w < 1} := by
        simpa using (Valued.isOpen_ball (v.adicCompletion K) 1)
      exact h1.preimage (continuous_id.sub continuous_const)
    have hz_mem : z.1 ∈ {w : v.adicCompletion K | Valued.v (w - z.1) < 1} := by simp
    obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := K) v).exists_mem_open
      hopen ⟨z.1, hz_mem⟩
    have hx_le : v.valuation K x ≤ 1 := by
      have h1 : Valued.v (algebraMap K (v.adicCompletion K) x - z.1) < 1 := hx
      have h2 : Valued.v z.1 ≤ 1 := z.2
      have h3 : Valued.v (x : v.adicCompletion K) ≤ 1 := by
        change Valued.v (algebraMap K (v.adicCompletion K) x) ≤ 1
        calc Valued.v (algebraMap K (v.adicCompletion K) x)
            = Valued.v ((algebraMap K (v.adicCompletion K) x - z.1) + z.1) := by ring_nf
          _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) x - z.1)) (Valued.v z.1) :=
              Valued.v.map_add _ _
          _ ≤ 1 := max_le h1.le h2
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at h3
    have hx_mem : x ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
      exact hx_le
    obtain ⟨⟨a, s⟩, has⟩ :=
      IsLocalization.surj v.asIdeal.primeCompl
        (⟨x, hx_mem⟩ : HeightOneSpectrum.valuationSubringAtPrime K v)
    have hs_not_mem : (s : 𝓞 K) ∉ v.asIdeal := s.2
    have hmax : v.asIdeal.IsMaximal := v.isMaximal
    have hcop : Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal = ⊤ := by
      by_contra hne
      have heq : v.asIdeal = Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := hmax.eq_of_le hne le_sup_right
      have hmem : (s : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal :=
        (le_sup_left : Ideal.span {(s : 𝓞 K)} ≤ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal)
          (Ideal.subset_span (Set.mem_singleton _))
      rw [← heq] at hmem
      exact hs_not_mem hmem
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {(s : 𝓞 K)} ⊔ v.asIdeal := by rw [hcop]; trivial
    rw [Submodule.mem_sup] at h1_mem
    obtain ⟨u, hu, w, hw, huw⟩ := h1_mem
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨a * t, ?_⟩
    apply sub_eq_zero.mp
    dsimp only [φ]
    rw [RingHom.comp_apply, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem_max]
    have hsub_eq : (algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) - z : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K (a * t) - x : K) : v.adicCompletion K) +
        (algebraMap K (v.adicCompletion K) x - z.1) := by
      change (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t))) - z.1 =
        (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (a * t) - x)) +
        (algebraMap K (v.adicCompletion K) x - z.1)
      rw [map_sub]; ring
    change Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) (a * t) : v.adicCompletion K) - z.1) < 1
    rw [hsub_eq]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hx)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have hxs : x * algebraMap (𝓞 K) K (s : 𝓞 K) = algebraMap (𝓞 K) K a := by
      have h := congr_arg Subtype.val has
      simpa [IsScalarTower.algebraMap_apply (𝓞 K) (HeightOneSpectrum.valuationSubringAtPrime K v) K] using h
    have hdiff : algebraMap (𝓞 K) K (a * t) - x = -(x * algebraMap (𝓞 K) K w) := by
      have hw' : (s : 𝓞 K) * t - 1 = -w := by
        have : (s : 𝓞 K) * t + w = 1 := huw
        linear_combination this
      have : algebraMap (𝓞 K) K (a * t) = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) := by
        rw [map_mul, ← hxs, map_mul]; ring
      rw [this]
      calc x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - x
          = x * (algebraMap (𝓞 K) K ((s : 𝓞 K) * t) - 1) := by ring
        _ = x * algebraMap (𝓞 K) K ((s : 𝓞 K) * t - 1) := by rw [map_sub, map_one]
        _ = x * algebraMap (𝓞 K) K (-w) := by rw [hw']
        _ = -(x * algebraMap (𝓞 K) K w) := by rw [map_neg]; ring
    rw [hdiff, Valuation.map_neg, map_mul]
    have hw_lt : v.valuation K (algebraMap (𝓞 K) K w) < 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hw
    calc v.valuation K x * v.valuation K (algebraMap (𝓞 K) K w)
        ≤ 1 * v.valuation K (algebraMap (𝓞 K) K w) := mul_le_mul_of_nonneg_right hx_le zero_le
      _ = v.valuation K (algebraMap (𝓞 K) K w) := one_mul _
      _ < 1 := hw_lt
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

theorem finite_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 K ⧸ v.asIdeal) (residueFieldEquiv v).toEquiv

theorem card_residueField_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [← Nat.card_congr (residueFieldEquiv v).toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

theorem one_lt_absNorm_heightOne (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  rw [hnorm]
  exact one_lt_pow₀ hp.one_lt hn.ne'

theorem finite_heightOne_absNorm_le (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ N} ⊆
      (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal) ⁻¹'
        (⋃ k ∈ Finset.range (N + 1), {I : Ideal (𝓞 K) | Ideal.absNorm I = k}) := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨Ideal.absNorm v.asIdeal, Nat.lt_succ_of_le hv, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage ?_ ((Finset.finite_toSet _).biUnion fun k _ =>
    Ideal.finite_setOfPred_absNorm_eq k)
  intro v₁ _ v₂ _ h
  exact HeightOneSpectrum.ext h

theorem finite_heightOne_dvd_absNorm {p : ℕ} (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal}.Finite := by
  have hsub : {v : HeightOneSpectrum (𝓞 K) | p ∣ Ideal.absNorm v.asIdeal} ⊆
      {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ p ^ Module.finrank ℤ (𝓞 K)} := by
    intro v hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hv' : p ∣ Ideal.absNorm v.asIdeal := hv
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hv'))
    subst hpq
    have hle : Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  exact (finite_heightOne_absNorm_le (K := K) (p ^ Module.finrank ℤ (𝓞 K))).subset hsub

theorem card_heightOne_dvd_absNorm_le {p : ℕ} (hp : p.Prime) :
    (finite_heightOne_dvd_absNorm (K := K) hp).toFinset.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  set S := (finite_heightOne_dvd_absNorm (K := K) hp).toFinset
  have hmem_p : ∀ v ∈ S, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal := by
    intro v hv
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv; rwa [Set.Finite.mem_toFinset] at hv
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨q, f, _, hqmem, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hpq : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (hnorm ▸ hdv))
    subst hpq
    exact (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqmem
  have hprod_le : Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ S, v.asIdeal := by
    have hcop : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → IsCoprime v.asIdeal w.asIdeal := by
      intro v _ w _ hne
      rw [Ideal.isCoprime_iff_sup_eq]
      have : v.asIdeal.IsMaximal := v.isMaximal
      have : w.asIdeal.IsMaximal := w.isMaximal
      exact Ideal.IsMaximal.coprime_of_ne ‹_› ‹_› (fun h => hne (HeightOneSpectrum.ext h))
    have hprod_eq_inf : ∀ (T : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ v ∈ T, ∀ w ∈ T, v ≠ w → IsCoprime v.asIdeal w.asIdeal) →
        (∀ v ∈ T, Ideal.span {(p : 𝓞 K)} ≤ v.asIdeal) →
        Ideal.span {(p : 𝓞 K)} ≤ ∏ v ∈ T, v.asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a T ha ih =>
        intro hcopT hleT
        rw [Finset.prod_insert ha]
        have hcop_a : IsCoprime a.asIdeal (∏ v ∈ T, v.asIdeal) :=
          IsCoprime.prod_right fun v hv =>
            hcopT a (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
              (fun h => ha (h ▸ hv))
        rw [Ideal.mul_eq_inf_of_isCoprime hcop_a]
        exact le_inf (hleT a (Finset.mem_insert_self _ _))
          (ih (fun v hv w hw => hcopT v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw))
              (fun v hv => hleT v (Finset.mem_insert_of_mem hv)))
    exact hprod_eq_inf S hcop hmem_p
  have hdvd : Ideal.absNorm (∏ v ∈ S, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hprod_le
  rw [map_prod, Ideal.absNorm_span_natCast] at hdvd
  have hle_prod : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' fun v hv => ?_
    have hdv : p ∣ Ideal.absNorm v.asIdeal := by
      dsimp [S] at hv; rwa [Set.Finite.mem_toFinset] at hv
    have hpos : 0 < Ideal.absNorm v.asIdeal :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
    exact Nat.le_of_dvd hpos hdv
  have hle_pow : p ^ S.card ≤ p ^ Module.finrank ℤ (𝓞 K) :=
    hle_prod.trans (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow

end ResidueFieldAndPlaces

private lemma finset_prod_eq_one_on_divisors {ι : Type*} (T : Finset ι)
    (g : ι → ArithmeticFunction ℤ) {N : ℕ}
    (hg : ∀ i ∈ T, ∀ m, m ∣ N → g i m = (1 : ArithmeticFunction ℤ) m) :
    ∀ m, m ∣ N → (∏ i ∈ T, g i) m = (1 : ArithmeticFunction ℤ) m := by
  classical
  induction T using Finset.induction_on with
  | empty => intro m _; simp
  | insert a T ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, ← one_mul (1 : ArithmeticFunction ℤ),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have h1 : x.1 ∣ N := dvd_trans ⟨x.2, hx.1.symm⟩ hm
    have h2 : x.2 ∣ N := dvd_trans ⟨x.1, by linarith [hx.1]⟩ hm
    rw [hg a (Finset.mem_insert_self _ _) x.1 h1,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) x.2 h2]



/-- Over `ℚ`, every height-one prime ideal `v` has prime absolute norm. -/
private lemma rat_absNorm_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨ℓ, f, hf_pos, hℓ_mem, hℓ_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hle : Ideal.span {(ℓ : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hℓ_mem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [hnorm, Ideal.absNorm_span_natCast] at hdvd
  have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
  have hf_le : f ≤ 1 := by
    have := (Nat.pow_le_pow_iff_right hℓ_prime.one_lt).mp (Nat.le_of_dvd (pow_pos hℓ_prime.pos _) hdvd)
    omega
  have hf1 : f = 1 := by omega
  rw [hnorm, hf1, pow_one]
  exact hℓ_prime

/-- Uniform bound on `∑ v ∈ S_N, 1 / (absNorm v) ^ α` for any `α > 1` over `ℚ`. -/
private lemma sum_inv_absNorm_rpow_le {α : ℝ} (hα : 1 < α) (N : ℕ) :
    ∑ v ∈ (finite_heightOne_absNorm_le (K := ℚ) N).toFinset,
      (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ α ≤
    ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ α := by
  classical
  set S_N := (finite_heightOne_absNorm_le (K := ℚ) N).toFinset
  have hmaps : ∀ v ∈ S_N, Ideal.absNorm v.asIdeal ∈ Finset.Icc 1 N := by
    intro v hv
    have hv_le : Ideal.absNorm v.asIdeal ≤ N := by
      dsimp [S_N] at hv; rwa [Set.Finite.mem_toFinset] at hv
    exact Finset.mem_Icc.mpr ⟨(one_lt_absNorm_heightOne v).le, hv_le⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun v => (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ α)
  rw [← hfiber]
  have hsumα : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ α) := by
    simpa [one_div] using (Real.summable_nat_rpow_inv.mpr hα)
  have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
  calc ∑ p ∈ Finset.Icc 1 N,
        ∑ v ∈ S_N with Ideal.absNorm v.asIdeal = p,
          (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ α
      ≤ ∑ p ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ α := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : p.Prime
        · have hsub : (S_N.filter fun v => Ideal.absNorm v.asIdeal = p) ⊆
              (finite_heightOne_dvd_absNorm (K := ℚ) hp).toFinset := by
            intro v hv
            rw [Finset.mem_filter] at hv
            rw [Set.Finite.mem_toFinset]; exact hv.2 ▸ dvd_refl p
          have hcard : (S_N.filter fun v => Ideal.absNorm v.asIdeal = p).card ≤ 1 := by
            have := (Finset.card_le_card hsub).trans (card_heightOne_dvd_absNorm_le (K := ℚ) hp)
            omega
          calc ∑ v ∈ S_N with Ideal.absNorm v.asIdeal = p,
                (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ α
              = ((S_N.filter fun v => Ideal.absNorm v.asIdeal = p).card : ℝ) *
                  ((1 : ℝ) / (p : ℝ) ^ α) := by
                have hcongr : ∑ v ∈ S_N with Ideal.absNorm v.asIdeal = p,
                    (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ α =
                    ∑ _v ∈ S_N with Ideal.absNorm _v.asIdeal = p, (1 : ℝ) / (p : ℝ) ^ α :=
                  Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
                rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * ((1 : ℝ) / (p : ℝ) ^ α) := by gcongr; exact_mod_cast hcard
            _ = (1 : ℝ) / (p : ℝ) ^ α := one_mul _
        · have hempty : (S_N.filter fun v => Ideal.absNorm v.asIdeal = p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _ hEq
            exact hp (hEq ▸ rat_absNorm_prime v)
          rw [hempty, Finset.sum_empty]
          positivity
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ α :=
        hsumα.sum_le_tsum (Finset.Icc 1 N) (fun n _ => by positivity)

/-- Local Euler factor bound at any finite place `v` of `ℚ` for `σ > 3 / 2`. -/
private lemma localEulerFactor_rpow_sum_le (W : WeierstrassCurve ℚ)
    {σ : ℝ} (hσ : 3 / 2 < σ) (v : HeightOneSpectrum (𝓞 ℚ)) (N : ℕ) :
    let δ : ℝ := σ - 3 / 2
    let C₀ : ℝ := max 8 ((1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) * (5 : ℝ) ^ (1 + δ))
    ∑ m ∈ Finset.Icc 1 N,
      |(((W.baseChange (v.adicCompletion ℚ)).localEulerFactor
        (v.adicCompletionIntegers ℚ) m : ℤ) : ℝ)| / (m : ℝ) ^ σ ≤
      Real.exp (C₀ / (Ideal.absNorm v.asIdeal : ℝ) ^ (1 + δ)) := by
  intro δ C₀
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set R := v.adicCompletionIntegers ℚ
  set L := v.adicCompletion ℚ
  set WL := W.baseChange L
  set p := Ideal.absNorm v.asIdeal
  have hp_prime : p.Prime := rat_absNorm_prime v
  have hp_gt1 : 1 < p := hp_prime.one_lt
  have hfin : Finite (IsLocalRing.ResidueField R) := finite_residueField_adicCompletionIntegers v
  let : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
  have hcard_eq : Nat.card (IsLocalRing.ResidueField R) = p := card_residueField_adicCompletionIntegers v
  have hfintype_card : Fintype.card (IsLocalRing.ResidueField R) = p := by
    rw [← Nat.card_eq_fintype_card, hcard_eq]
  -- Reindex the sum over `Icc 1 N` to powers `p ^ k` for `k ∈ range (N + 1)`.
  have hsum_pow : ∑ m ∈ Finset.Icc 1 N,
        |(WL.localEulerFactor R m : ℝ)| / (m : ℝ) ^ σ ≤
      ∑ k ∈ Finset.range (N + 1),
        |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k := by
    let g : ℕ → ℝ := fun m => |(WL.localEulerFactor R m : ℝ)| / (m : ℝ) ^ σ
    have hsupp : ∀ m ∈ Finset.Icc 1 N, m ∉ (Finset.range (N + 1)).image (fun k => p ^ k) → g m = 0 := by
      intro m hm hnot
      have hm0 : WL.localEulerFactor R m = 0 := by
        rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply (hcard_eq ▸ hp_gt1)]
        refine Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hnot ?_)
        rw [hcard_eq] at hk
        rw [Finset.mem_image]
        refine ⟨k, Finset.mem_range.mpr ?_, hk⟩
        have hk_le : k < p ^ k := Nat.lt_pow_self hp_gt1
        have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
        omega
      simp [g, hm0]
    calc ∑ m ∈ Finset.Icc 1 N, g m
        ≤ ∑ m ∈ (Finset.range (N + 1)).image (fun k => p ^ k), g m := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
            (fun m => m ∈ (Finset.range (N + 1)).image (fun k => p ^ k))]
          have hzero : ∑ m ∈ (Finset.Icc 1 N).filter
              (fun m => m ∉ (Finset.range (N + 1)).image (fun k => p ^ k)), g m = 0 :=
            Finset.sum_eq_zero fun m hm => hsupp m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
          rw [hzero, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            (fun _ _ _ => by dsimp only [g]; positivity)
      _ = ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.pow_right_injective hp_prime.two_le hab
      _ = ∑ k ∈ Finset.range (N + 1),
            |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [g]
          have hcoef : WL.localEulerFactor R (p ^ k) = PowerSeries.coeff k (WL.localPowerSeries R) := by
            rw [WeierstrassCurve.localEulerFactor, ← hcard_eq,
              ArithmeticFunction.ofPowerSeries_apply_pow (hcard_eq ▸ hp_gt1)]
          rw [hcoef, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_comm (k : ℝ) σ, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  refine hsum_pow.trans ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  -- Case split on `5 ≤ p` vs `p < 5`
  by_cases hp5 : 5 ≤ p
  · -- For `p ≥ 5`, every reduction type gives `|c_k| ≤ (k + 1) * (√p)^k`!
    have hcoeff_bd : ∀ k : ℕ,
        |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
      intro k
      dsimp only [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
      split_ifs with hgood hsplit hmult
      · have hred_ell : ((WL.minimal R).reduction R).IsElliptic :=
          (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := R) (W := WL.minimal R)).mp hgood
        have hhasse : ((p : ℤ) + 1 - (Nat.card ((WL.minimal R).reduction R).toAffine.Point : ℤ)) ^ 2 ≤ 4 * (p : ℤ) :=
          HasseBound.hasse_sq_le ((WL.minimal R).reduction R) hp_prime hp5 hfintype_card
        rw [hcard_eq]
        exact coeff_inv_quad_hasse_le hhasse k
      · calc _ ≤ (1 : ℝ) := coeff_inv_one_sub_X k
          _ ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (Real.sqrt p) ^ k :=
                one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hp_gt1.le))
              nlinarith
      · calc _ ≤ (1 : ℝ) := coeff_inv_one_add_X k
          _ ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (Real.sqrt p) ^ k :=
                one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hp_gt1.le))
              nlinarith
      · calc _ ≤ (1 : ℝ) := coeff_inv_one k
          _ ≤ (k + 1 : ℝ) * (Real.sqrt p) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (Real.sqrt p) ^ k :=
                one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hp_gt1.le))
              nlinarith
    set r : ℝ := (1 : ℝ) / (p : ℝ) ^ (1 + δ)
    have hr0 : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) (by norm_num)]
      have h1 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
      have h2 : (p : ℝ) ^ (1 : ℝ) ≤ (p : ℝ) ^ (1 + δ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_gt1.le) (by linarith)
      rw [Real.rpow_one] at h2
      linarith
    have hratio : Real.sqrt p / (p : ℝ) ^ σ = r := by
      dsimp only [r, δ]
      rw [Real.sqrt_eq_rpow, div_eq_div_iff (Real.rpow_pos_of_pos hp_pos _).ne'
        (Real.rpow_pos_of_pos hp_pos _).ne', one_mul, ← Real.rpow_add hp_pos]
      congr 1; ring
    have hsum1 : ∑ k ∈ Finset.range (N + 1),
          |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k ≤
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k
          ≤ ((k : ℝ) + 1) * (Real.sqrt p) ^ k / ((p : ℝ) ^ σ) ^ k :=
            div_le_div_of_nonneg_right (hcoeff_bd k) (by positivity)
        _ = ((k : ℝ) + 1) * (Real.sqrt p / (p : ℝ) ^ σ) ^ k := by rw [mul_div_assoc, div_pow]
        _ = ((k : ℝ) + 1) * r ^ k := by rw [hratio]
    calc _ ≤ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k := hsum1
      _ ≤ 1 / (1 - r) ^ 2 := sum_range_add_one_mul_pow_le hr0 (by linarith) (N + 1)
      _ ≤ 1 + 8 * r := by
          have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
          rw [div_le_iff₀ hpos]
          nlinarith [sq_nonneg r]
      _ ≤ Real.exp (8 * r) := by linarith [Real.add_one_le_exp (8 * r)]
      _ ≤ Real.exp (C₀ / (p : ℝ) ^ (1 + δ)) := by
          apply Real.exp_le_exp.mpr
          have h8 : (8 : ℝ) ≤ C₀ := le_max_left _ _
          dsimp only [r]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right h8 (Real.rpow_pos_of_pos hp_pos _).le
  · -- For `p < 5` (`p = 2, 3`), trivial bound `|c_k| ≤ (k + 1) * p ^ k` gives `1 / (1 - 2^{-1/2})^2`!
    have hcoeff_bd : ∀ k : ℕ,
        |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := by
      intro k
      dsimp only [WeierstrassCurve.localPowerSeries, WeierstrassCurve.localPolynomial]
      split_ifs with hgood hsplit hmult
      · rw [hcard_eq]
        have hpt := card_weierstrass_point_le_two_mul_add_one ((WL.minimal R).reduction R)
        rw [hfintype_card] at hpt
        have ha : |(((p : ℤ) + 1 - (Nat.card ((WL.minimal R).reduction R).toAffine.Point : ℤ) : ℤ) : ℝ)| ≤ (p : ℝ) + 1 := by
          rw [abs_le]
          have hptR : (Nat.card ((WL.minimal R).reduction R).toAffine.Point : ℝ) ≤ 2 * (p : ℝ) + 1 := by exact_mod_cast hpt
          have hpt0 : (0 : ℝ) ≤ (Nat.card ((WL.minimal R).reduction R).toAffine.Point : ℝ) := Nat.cast_nonneg _
          push_cast
          constructor <;> linarith
        exact coeff_inv_quad_trivial_le hp_gt1.le ha k
      · calc _ ≤ (1 : ℝ) := coeff_inv_one_sub_X k
          _ ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp_gt1.le)
              nlinarith
      · calc _ ≤ (1 : ℝ) := coeff_inv_one_add_X k
          _ ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp_gt1.le)
              nlinarith
      · calc _ ≤ (1 : ℝ) := coeff_inv_one k
          _ ≤ (k + 1 : ℝ) * (p : ℝ) ^ k := by
              have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have h2 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp_gt1.le)
              nlinarith
    set r₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr₀_pos : 0 ≤ r₀ := Real.rpow_nonneg (by norm_num) _
    have hr₀_lt1 : r₀ < 1 := by
      dsimp only [r₀]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hratio_le : (p : ℝ) / (p : ℝ) ^ σ ≤ r₀ := by
      have h1 : (p : ℝ) / (p : ℝ) ^ σ = (p : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      rw [h1]
      have h2 : (p : ℝ) ^ (1 - σ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_gt1.le) (by linarith)
      have h3 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp_prime.two_le) (by norm_num))
      exact h2.trans h3
    have hsum1 : ∑ k ∈ Finset.range (N + 1),
          |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k ≤
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r₀ ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc |((PowerSeries.coeff k (WL.localPowerSeries R) : ℤ) : ℝ)| / ((p : ℝ) ^ σ) ^ k
          ≤ ((k : ℝ) + 1) * (p : ℝ) ^ k / ((p : ℝ) ^ σ) ^ k :=
            div_le_div_of_nonneg_right (hcoeff_bd k) (by positivity)
        _ = ((k : ℝ) + 1) * ((p : ℝ) / (p : ℝ) ^ σ) ^ k := by rw [mul_div_assoc, div_pow]
        _ ≤ ((k : ℝ) + 1) * r₀ ^ k := by gcongr
    calc _ ≤ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r₀ ^ k := hsum1
      _ ≤ 1 / (1 - r₀) ^ 2 := sum_range_add_one_mul_pow_le hr₀_pos hr₀_lt1 (N + 1)
      _ ≤ Real.exp (1 / (1 - r₀) ^ 2) := by linarith [Real.add_one_le_exp (1 / (1 - r₀) ^ 2)]
      _ ≤ Real.exp (C₀ / (p : ℝ) ^ (1 + δ)) := by
          apply Real.exp_le_exp.mpr
          have hC₀ : (1 / (1 - r₀) ^ 2) * (5 : ℝ) ^ (1 + δ) ≤ C₀ := le_max_right _ _
          have hp5' : (p : ℝ) ≤ 5 := by exact_mod_cast (by omega : p ≤ 5)
          have hpow : (p : ℝ) ^ (1 + δ) ≤ (5 : ℝ) ^ (1 + δ) :=
            Real.rpow_le_rpow hp_pos.le hp5' (by linarith)
          rw [le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
          calc (1 / (1 - r₀) ^ 2) * (p : ℝ) ^ (1 + δ)
              ≤ (1 / (1 - r₀) ^ 2) * (5 : ℝ) ^ (1 + δ) := by gcongr
            _ ≤ C₀ := hC₀

/-- Global absolute summability of `W.LFunction` for every `W : WeierstrassCurve ℚ` and `σ > 3 / 2`. -/
theorem summable_LFunction_div_rpow (W : WeierstrassCurve ℚ) {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable (fun n : ℕ => ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ) := by
  classical
  let δ : ℝ := σ - 3 / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let C₀ : ℝ := max 8 ((1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) * (5 : ℝ) ^ (1 + δ))
  let f : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    (W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hf_supp : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ),
      f v m ≠ 0 → ∃ r : ℕ, m = (Ideal.absNorm v.asIdeal) ^ r := by
    intro v m hm
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
      finite_residueField_adicCompletionIntegers v
    have hq_gt1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
      rw [card_residueField_adicCompletionIntegers v]; exact one_lt_absNorm_heightOne v
    by_contra hno; push Not at hno; apply hm
    rw [show f v m = WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
        (W.baseChange (v.adicCompletion ℚ)) m from rfl]
    rw [WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply hq_gt1]
    refine Function.extend_apply' _ _ _ (fun ⟨r, hr⟩ => hno r ?_)
    rw [← card_residueField_adicCompletionIntegers v]; exact hr.symm
  have hone : ∀ (v : HeightOneSpectrum (𝓞 ℚ)), f v 1 = 1 := by
    intro v
    have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
      finite_residueField_adicCompletionIntegers v
    have hq_gt1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
      rw [card_residueField_adicCompletionIntegers v]; exact one_lt_absNorm_heightOne v
    have h1 : (1 : ℕ) = (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ^ 0 :=
      (pow_zero _).symm
    change WeierstrassCurve.localEulerFactor (v.adicCompletionIntegers ℚ)
      (W.baseChange (v.adicCompletion ℚ)) 1 = 1
    rw [h1, WeierstrassCurve.localEulerFactor, ArithmeticFunction.ofPowerSeries_apply_pow hq_gt1]
    simp [WeierstrassCurve.localPowerSeries, PowerSeries.coeff_zero_eq_constantCoeff]
  have hf_tends : ∀ n : ℕ, ∀ᶠ v in cofinite, f v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Eventually.of_forall fun v => by simp
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · exact Eventually.of_forall fun v => by simp [f, hone v]
      · refine Filter.mem_cofinite.mpr ((finite_heightOne_absNorm_le (K := ℚ) n).subset ?_)
        intro v hv
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hv
        rw [ArithmeticFunction.one_apply_ne hn1.ne'] at hv
        obtain ⟨r, hr⟩ := hf_supp v n hv
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
        exact hr ▸ Nat.le_self_pow hr0 _
  have hL_eq_prod : ∀ (N n : ℕ), n ∈ Finset.Icc 1 N →
      W.LFunction n = (∏ v ∈ (finite_heightOne_absNorm_le (K := ℚ) N).toFinset, f v) n := by
    intro N n hn
    set S_N := (finite_heightOne_absNorm_le (K := ℚ) N).toFinset
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo f hf_tends n
    rw [Filter.eventually_atTop] at hev
    obtain ⟨s₀, hs₀⟩ := hev
    set s := s₀ ∪ S_N
    have hs_eq : (∏ v ∈ s, f v) n = W.LFunction n := hs₀ s Finset.subset_union_left
    rw [← hs_eq]
    have hsplit : ∏ v ∈ s, f v = (∏ v ∈ S_N, f v) * (∏ v ∈ s \ S_N, f v) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset Finset.subset_union_right]
    have hrest_one : ∀ v ∈ s \ S_N, ∀ m, m ∣ n → f v m = (1 : ArithmeticFunction ℤ) m := by
      intro v hv m hm
      have hv_gt : N < Ideal.absNorm v.asIdeal := by
        have h1 := (Finset.mem_sdiff.mp hv).2
        dsimp [S_N] at h1; rw [Set.Finite.mem_toFinset] at h1; exact Nat.lt_of_not_ge h1
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa [f] using hone v
      · rw [ArithmeticFunction.one_apply_ne hm1]
        by_contra hne
        obtain ⟨r, hr⟩ := hf_supp v m hne
        have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hm1 hr
        have hm_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hm_le : m ≤ n := Nat.le_of_dvd hm_pos hm
        have hq_le : Ideal.absNorm v.asIdeal ≤ m := hr ▸ Nat.le_self_pow hr0 _
        omega
    rw [hsplit, ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (∏ v ∈ S_N, f v) x.1 * (∏ v ∈ s \ S_N, f v) x.2 =
        (∏ v ∈ S_N, f v) x.1 * (1 : ArithmeticFunction ℤ) x.2 := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      rw [finset_prod_eq_one_on_divisors (s \ S_N) f hrest_one x.2 ⟨x.1, by linarith [hx.1]⟩]
    rw [Finset.sum_congr rfl hterm, ← ArithmeticFunction.mul_apply, mul_one]
  set C : ℝ := Real.exp (C₀ * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + δ))
  refine summable_of_sum_range_le (fun n => by positivity) (c := C) fun M => ?_
  have hsub : ∑ n ∈ Finset.range M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ ≤
      ∑ n ∈ Finset.Icc 1 M, |(W.LFunction n : ℝ)| / (n : ℝ) ^ σ := by
    have hsub_set : Finset.range M ⊆ insert 0 (Finset.Icc 1 M) := by
      intro n hn
      rw [Finset.mem_range] at hn; rw [Finset.mem_insert, Finset.mem_Icc]; omega
    calc ∑ n ∈ Finset.range M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ
        ≤ ∑ n ∈ insert 0 (Finset.Icc 1 M), ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Finset.Icc 1 M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ := by
          rw [Finset.sum_insert (by simp)]
          simp
      _ = ∑ n ∈ Finset.Icc 1 M, |(W.LFunction n : ℝ)| / (n : ℝ) ^ σ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Complex.norm_intCast]
  set S_M := (finite_heightOne_absNorm_le (K := ℚ) M).toFinset
  calc ∑ n ∈ Finset.range M, ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ σ
      ≤ ∑ n ∈ Finset.Icc 1 M, |(W.LFunction n : ℝ)| / (n : ℝ) ^ σ := hsub
    _ = ∑ n ∈ Finset.Icc 1 M, |((∏ v ∈ S_M, f v) n : ℝ)| / (n : ℝ) ^ σ := by
        refine Finset.sum_congr rfl fun n hn => by rw [hL_eq_prod M n hn]
    _ ≤ ∏ v ∈ S_M, ∑ m ∈ Finset.Icc 1 M, |(f v m : ℝ)| / (m : ℝ) ^ σ :=
        sum_Icc_finset_prod_div_rpow_le S_M f σ M
    _ ≤ ∏ v ∈ S_M, Real.exp (C₀ / (Ideal.absNorm v.asIdeal : ℝ) ^ (1 + δ)) :=
        Finset.prod_le_prod (fun v _ => Finset.sum_nonneg fun m _ => by positivity)
          fun v _ => localEulerFactor_rpow_sum_le W hσ v M
    _ = Real.exp (∑ v ∈ S_M, C₀ / (Ideal.absNorm v.asIdeal : ℝ) ^ (1 + δ)) :=
        (Real.exp_sum S_M _).symm
    _ ≤ C := by
        dsimp only [C]
        apply Real.exp_le_exp.mpr
        have hmul : ∑ v ∈ S_M, C₀ / (Ideal.absNorm v.asIdeal : ℝ) ^ (1 + δ) =
            C₀ * ∑ v ∈ S_M, (1 : ℝ) / (Ideal.absNorm v.asIdeal : ℝ) ^ (1 + δ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (sum_inv_absNorm_rpow_le (by linarith) M)
          (le_trans (by norm_num : (0 : ℝ) ≤ 8) (le_max_left _ _))

end HalfPlaneConv

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H1.R1.H1.R1.H2.R1.H2`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro W s hs
  have hsum : Summable (fun n : ℕ => ‖(W.LFunction n : ℂ)‖ / (n : ℝ) ^ s.re) :=
    HalfPlaneConv.summable_LFunction_div_rpow W hs
  apply Summable.of_norm
  refine hsum.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
