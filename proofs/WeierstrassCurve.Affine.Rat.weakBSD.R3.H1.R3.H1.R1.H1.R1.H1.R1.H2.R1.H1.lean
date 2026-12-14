import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Degree Polynomial of the Frobenius Lattice on Elliptic Curves over Finite Fields

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1`:
for every finite field `F` and elliptic curve `W : WeierstrassCurve F` (in ALL characteristics,
including `char 2` and `char 3`), there exist the Frobenius `F`-endomorphism
`σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F` (`σ x = x ^ Nat.card F`) and trace `t : ℤ`
such that `m² − t m n + q n² ≥ 0` for all `m, n : ℤ` and equals `#ker(m − n φ)` whenever
`(m : F) ≠ 0`.

Proof architecture (completely elementary, characteristic-agnostic):
1. `RatFunc` height `rfHeight`, Vieta height bound, universal `ℤ`-Bézout doubling height
   `rfHeight (f₂(u) / g₂(u)) = 4 * rfHeight u`, and quotient-rule derivation `rfDeriv`.
2. Function field `L = AdjoinRoot P` of `W` over `RatFunc (AlgebraicClosure F)` with
   hyperelliptic involution `ι`, generic point `P_gen`, and Frobenius point `P_frob`.
3. Exact parallelogram law `d(u + v) + d(u - v) = 2 d(u) + 2 d(v)` by squeezing Manin's
   sub-parallelogram inequality with `d(2 u) = 4 d(u)`.
4. Additivity of the invariant differential `ω = dx / (2y + a₁x + a₃)` yielding
   `ω(m P_gen - n P_frob) = m · ω(P_gen) ≠ 0` and hence `(x(Q_{m,n}))' ≠ 0` for `(m : F) ≠ 0`.
5. Elementary specialization `evalAt` from `L` to `k = AlgebraicClosure F` outside a finite set
   of `x₀ ∈ k`, plus generic fiber counting `Nat.card (ker (m - n φ)) = d(m, n)`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace FrobDeg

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


section DoublingAndDeriv

variable {k : Type*} [Field k]

/-- From sub-parallelogram + doubling equality, deduce exact quadratic form on `ℤ × ℤ`. -/
private lemma quadratic_of_sub_parallelogram_and_dbl (d : ℤ × ℤ → ℕ) (q : ℕ)
    (hsub : ∀ u v : ℤ × ℤ, d (u + v) + d (u - v) ≤ 2 * d u + 2 * d v)
    (hdbl : ∀ u : ℤ × ℤ, d (u + u) = 4 * d u)
    (h00 : d (0, 0) = 0) (h10 : d (1, 0) = 1) (h01 : d (0, 1) = q) :
    let t : ℤ := (q : ℤ) + 1 - (d (1, 1) : ℤ)
    ∀ m n : ℤ, (d (m, n) : ℤ) = m ^ 2 - t * m * n + (q : ℤ) * n ^ 2 := by
  intro t
  have hpar : ∀ u v : ℤ × ℤ, d (u + v) + d (u - v) = 2 * d u + 2 * d v := by
    intro u v
    have h1 := hsub u v
    have h2 := hsub (u + v) (u - v)
    have hadd : (u + v) + (u - v) = u + u := by ext <;> simp
    have hsub' : (u + v) - (u - v) = v + v := by ext <;> simp
    rw [hadd, hsub', hdbl u, hdbl v] at h2
    omega
  have hparZ : ∀ u v : ℤ × ℤ, (d (u + v) : ℤ) + (d (u - v) : ℤ) = 2 * (d u : ℤ) + 2 * (d v : ℤ) := by
    intro u v; exact_mod_cast hpar u v
  have hneg : ∀ u : ℤ × ℤ, (d (-u) : ℤ) = (d u : ℤ) := by
    intro u
    have h := hparZ (0, 0) u
    have h1 : ((0 : ℤ), (0 : ℤ)) + u = u := by ext <;> simp
    have h2 : ((0 : ℤ), (0 : ℤ)) - u = -u := by ext <;> simp
    rw [h1, h2, h00] at h
    simp only [Nat.cast_zero, mul_zero, zero_add] at h
    linarith
  have hm0 : ∀ m : ℤ, (d (m, 0) : ℤ) = m ^ 2 := by
    intro m
    have hnat : ∀ k : ℕ, (d (k, 0) : ℤ) = (k : ℤ) ^ 2 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | _ | k
        · simp [h00]
        · simp [h10]
        · have h := hparZ ((k + 1 : ℕ), 0) (1, 0)
          have ha : (((k + 1 : ℕ) : ℤ), (0 : ℤ)) + (1, 0) = (((k + 2 : ℕ) : ℤ), 0) := by
            ext <;> simp; ring
          have hs : (((k + 1 : ℕ) : ℤ), (0 : ℤ)) - (1, 0) = ((k : ℤ), 0) := by
            ext <;> simp
          rw [ha, hs, ih (k + 1) (by omega), ih k (by omega), h10] at h
          have hk2 : ((k + 2 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) := rfl
          push_cast at h ⊢
          have : (d ((k : ℤ) + 2, 0) : ℤ) = (d ((k : ℤ) + 1 + 1, 0) : ℤ) := by congr 2
          linarith
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hnat k
    · have : (-(k : ℤ), (0 : ℤ)) = -((k : ℤ), (0 : ℤ)) := by ext <;> simp
      rw [this, hneg, hnat k]; ring
  have h0n : ∀ n : ℤ, (d (0, n) : ℤ) = (q : ℤ) * n ^ 2 := by
    intro n
    have hnat : ∀ k : ℕ, (d (0, k) : ℤ) = (q : ℤ) * (k : ℤ) ^ 2 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | _ | k
        · simp [h00]
        · simp [h01]
        · have h := hparZ (0, (k + 1 : ℕ)) (0, 1)
          have ha : ((0 : ℤ), ((k + 1 : ℕ) : ℤ)) + (0, 1) = (0, ((k + 2 : ℕ) : ℤ)) := by
            ext <;> simp; ring
          have hs : ((0 : ℤ), ((k + 1 : ℕ) : ℤ)) - (0, 1) = (0, (k : ℤ)) := by
            ext <;> simp
          rw [ha, hs, ih (k + 1) (by omega), ih k (by omega), h01] at h
          push_cast at h ⊢
          have : (d (0, (k : ℤ) + 2) : ℤ) = (d (0, (k : ℤ) + 1 + 1) : ℤ) := by congr 2
          linarith
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · have : ((0 : ℤ), -(k : ℤ)) = -((0 : ℤ), (k : ℤ)) := by ext <;> simp
      rw [this, hneg, hnat k]; ring
  have hm1 : ∀ m : ℤ, (d (m, 1) : ℤ) = m ^ 2 - t * m + (q : ℤ) := by
    have h1 : ∀ k : ℕ, (d (k, 1) : ℤ) = (k : ℤ) ^ 2 - t * (k : ℤ) + (q : ℤ) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | _ | k
        · simp [h01]
        · simp only [t]; ring
        · have h := hparZ ((k + 1 : ℕ), 1) (1, 0)
          have ha : (((k + 1 : ℕ) : ℤ), (1 : ℤ)) + (1, 0) = (((k + 2 : ℕ) : ℤ), 1) := by
            ext <;> simp; ring
          have hs : (((k + 1 : ℕ) : ℤ), (1 : ℤ)) - (1, 0) = ((k : ℤ), 1) := by
            ext <;> simp
          rw [ha, hs, ih (k + 1) (by omega), ih k (by omega), h10] at h
          push_cast at h ⊢
          have : (d ((k : ℤ) + 2, 1) : ℤ) = (d ((k : ℤ) + 1 + 1, 1) : ℤ) := by congr 2
          linarith
    have h2 : ∀ k : ℕ, (d (-(k : ℤ), 1) : ℤ) = (-(k : ℤ)) ^ 2 - t * (-(k : ℤ)) + (q : ℤ) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | k
        · simp [h01]
        · have h := hparZ (-(k : ℤ), 1) (1, 0)
          have ha : (-(k : ℤ), (1 : ℤ)) + (1, 0) = (1 - (k : ℤ), 1) := by ext <;> simp; ring
          have hs : (-(k : ℤ), (1 : ℤ)) - (1, 0) = (-((k + 1 : ℕ) : ℤ), 1) := by
            ext <;> simp; ring
          have hprev : (d (1 - (k : ℤ), 1) : ℤ) = (1 - (k : ℤ)) ^ 2 - t * (1 - (k : ℤ)) + (q : ℤ) := by
            rcases k with _ | k'
            · simpa using h1 1
            · have : 1 - ((k' + 1 : ℕ) : ℤ) = -(k' : ℤ) := by push_cast; ring
              rw [this]; exact ih k' (by omega)
          rw [ha, hs, hprev, ih k (by omega), h10] at h
          push_cast at h ⊢; linarith
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact h1 k
    · exact h2 k
  intro m n
  have hpos : ∀ k : ℕ, (d (m, k) : ℤ) = m ^ 2 - t * m * (k : ℤ) + (q : ℤ) * (k : ℤ) ^ 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      rcases k with _ | _ | k
      · simp [hm0 m]
      · simpa using hm1 m
      · have h := hparZ (m, (k + 1 : ℕ)) (0, 1)
        have ha : (m, ((k + 1 : ℕ) : ℤ)) + (0, 1) = (m, ((k + 2 : ℕ) : ℤ)) := by
          ext <;> simp; ring
        have hs : (m, ((k + 1 : ℕ) : ℤ)) - (0, 1) = (m, (k : ℤ)) := by
          ext <;> simp
        rw [ha, hs, ih (k + 1) (by omega), ih k (by omega), h01] at h
        push_cast at h ⊢
        have : (d (m, (k : ℤ) + 2) : ℤ) = (d (m, (k : ℤ) + 1 + 1) : ℤ) := by congr 2
        linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact hpos k
  · have hstep : ∀ k : ℕ, (d (m, -(k : ℤ)) : ℤ) =
        m ^ 2 - t * m * (-(k : ℤ)) + (q : ℤ) * (-(k : ℤ)) ^ 2 := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        rcases k with _ | k
        · simp [hm0 m]
        · have h := hparZ (m, -(k : ℤ)) (0, 1)
          have ha : (m, -(k : ℤ)) + (0, 1) = (m, 1 - (k : ℤ)) := by ext <;> simp; ring
          have hs : (m, -(k : ℤ)) - (0, 1) = (m, -((k + 1 : ℕ) : ℤ)) := by
            ext <;> simp; ring
          have hprev : (d (m, 1 - (k : ℤ)) : ℤ) =
              m ^ 2 - t * m * (1 - (k : ℤ)) + (q : ℤ) * (1 - (k : ℤ)) ^ 2 := by
            rcases k with _ | k'
            · simpa using hm1 m
            · have : 1 - ((k' + 1 : ℕ) : ℤ) = -(k' : ℤ) := by push_cast; ring
              rw [this]; exact ih k' (by omega)
          rw [ha, hs, hprev, ih k (by omega), h01] at h
          push_cast at h ⊢; linarith
    exact hstep k

/-- Universal Bézout identity over any commutative ring for the duplication polynomials `f₂, g₂`. -/
private lemma dup_bezout_eval (E : WeierstrassCurve k) (α : k) :
    (-48 * α ^ 2 - 8 * E.b₂ * α + (E.b₂ ^ 2 - 32 * E.b₄)) *
      (α ^ 4 - E.b₄ * α ^ 2 - 2 * E.b₆ * α - E.b₈) +
    (12 * α ^ 3 - E.b₂ * α ^ 2 - 10 * E.b₄ * α + (E.b₂ * E.b₄ - 27 * E.b₆)) *
      (4 * α ^ 3 + E.b₂ * α ^ 2 + 2 * E.b₄ * α + E.b₆) = E.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Universal homogenized Bézout identity for `F₂(A, B)` and `G₂(A, B)` in `k[X]`. -/
private lemma dup_bezout_homog (E : WeierstrassCurve k) (A B : k[X]) :
    let F2 : k[X] := A ^ 4 - C E.b₄ * A ^ 2 * B ^ 2 - C (2 * E.b₆) * A * B ^ 3 - C E.b₈ * B ^ 4
    let G2 : k[X] := C 4 * A ^ 3 * B + C E.b₂ * A ^ 2 * B ^ 2 + C (2 * E.b₄) * A * B ^ 3 + C E.b₆ * B ^ 4
    let U : k[X] := C (-48) * A ^ 2 * B - C (8 * E.b₂) * A * B ^ 2 + C (E.b₂ ^ 2 - 32 * E.b₄) * B ^ 3
    let V : k[X] := C 12 * A ^ 3 - C E.b₂ * A ^ 2 * B - C (10 * E.b₄) * A * B ^ 2 + C (E.b₂ * E.b₄ - 27 * E.b₆) * B ^ 3
    U * F2 + V * G2 = C E.Δ * B ^ 7 := by
  intro F2 G2 U V
  simp only [F2, G2, U, V, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

/-- Exact doubling height: for any elliptic curve `E` over `k` and any `u : RatFunc k` with `g₂(u) ≠ 0`,
`rfHeight (f₂(u) / g₂(u)) = 4 * rfHeight u`. -/
private lemma rfHeight_comp_dup (E : WeierstrassCurve k) [E.IsElliptic] (u : RatFunc k)
    (hg : algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
        algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆ ≠ 0) :
    rfHeight ((u ^ 4 - algebraMap k (RatFunc k) E.b₄ * u ^ 2 -
        algebraMap k (RatFunc k) (2 * E.b₆) * u - algebraMap k (RatFunc k) E.b₈) /
      (algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
        algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆)) =
      4 * rfHeight u := by
  obtain ⟨A, B, hB0, hcop, hu⟩ := exists_coprime_rep u
  rw [rfHeight_eq_of_coprime hB0 hcop hu]
  let F2 : k[X] := A ^ 4 - C E.b₄ * A ^ 2 * B ^ 2 - C (2 * E.b₆) * A * B ^ 3 - C E.b₈ * B ^ 4
  let G2 : k[X] := C 4 * A ^ 3 * B + C E.b₂ * A ^ 2 * B ^ 2 + C (2 * E.b₄) * A * B ^ 3 + C E.b₆ * B ^ 4
  have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 :=
    fun h => hB0 (RatFunc.algebraMap_injective k (h.trans (map_zero _).symm))
  have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun c => rfl
  have hG2_eq : algebraMap k[X] (RatFunc k) G2 / algebraMap k[X] (RatFunc k) B ^ 4 =
      algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
        algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆ := by
    rw [hu]; dsimp only [G2]; simp only [map_add, map_mul, map_pow, hC]
    field_simp [hBm]
  have hF2_eq : algebraMap k[X] (RatFunc k) F2 / algebraMap k[X] (RatFunc k) B ^ 4 =
      u ^ 4 - algebraMap k (RatFunc k) E.b₄ * u ^ 2 -
        algebraMap k (RatFunc k) (2 * E.b₆) * u - algebraMap k (RatFunc k) E.b₈ := by
    rw [hu]; dsimp only [F2]; simp only [map_sub, map_mul, map_pow, hC]
    field_simp [hBm]
  have hG2_ne : G2 ≠ 0 := by
    intro h0; apply hg; rw [← hG2_eq, h0, map_zero, zero_div]
  have hrep : (u ^ 4 - algebraMap k (RatFunc k) E.b₄ * u ^ 2 -
        algebraMap k (RatFunc k) (2 * E.b₆) * u - algebraMap k (RatFunc k) E.b₈) /
      (algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
        algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆) =
      algebraMap k[X] (RatFunc k) F2 / algebraMap k[X] (RatFunc k) G2 := by
    rw [← hF2_eq, ← hG2_eq, div_div_div_cancel_right₀ (pow_ne_zero 4 hBm)]
  have hΔ0 : E.Δ ≠ 0 := E.coe_Δ' ▸ E.Δ'.ne_zero
  -- Clean coprimality proof via `isRelPrime_iff_isCoprime`!
  have hcopFG' : IsCoprime F2 G2 := by
    rw [← isRelPrime_iff_isCoprime]
    intro p hpF hpG
    by_contra hnu
    have hp0 : p ≠ 0 := fun h0 => hG2_ne (zero_dvd_iff.mp (h0 ▸ hpG))
    obtain ⟨q, hq_irr, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
    have hqF : q ∣ F2 := dvd_trans hqp hpF
    have hqG : q ∣ G2 := dvd_trans hqp hpG
    have hqB7 : q ∣ C E.Δ * B ^ 7 := by
      rw [← dup_bezout_homog E A B]
      exact dvd_add (dvd_mul_of_dvd_right hqF _) (dvd_mul_of_dvd_right hqG _)
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hqB : q ∣ B := by
      rcases hq_prime.dvd_or_dvd hqB7 with hΔ | hB7
      · exfalso
        have hu : IsUnit (C E.Δ) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hΔ0)
        exact hq_irr.not_isUnit (isUnit_of_dvd_unit hΔ hu)
      · exact hq_prime.dvd_of_dvd_pow hB7
    have hqA4 : q ∣ A ^ 4 := by
      have hA4 : A ^ 4 = F2 + B * (C E.b₄ * A ^ 2 * B + C (2 * E.b₆) * A * B ^ 2 + C E.b₈ * B ^ 3) := by
        dsimp only [F2]; ring
      rw [hA4]; exact dvd_add hqF (dvd_mul_of_dvd_left hqB _)
    have hqA : q ∣ A := hq_prime.dvd_of_dvd_pow hqA4
    exact hq_irr.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
  rw [rfHeight_eq_of_coprime hG2_ne hcopFG' hrep]
  -- Now prove `max F2.natDegree G2.natDegree = 4 * max A.natDegree B.natDegree`!
  have hle : max F2.natDegree G2.natDegree ≤ 4 * max A.natDegree B.natDegree := by
    set d := max A.natDegree B.natDegree
    have hdA : A.natDegree ≤ d := le_max_left _ _
    have hdB : B.natDegree ≤ d := le_max_right _ _
    have hterm : ∀ (c : k) (i j : ℕ), i + j = 4 →
        (C c * A ^ i * B ^ j).natDegree ≤ 4 * d := by
      intro c i j hij
      calc (C c * A ^ i * B ^ j).natDegree
          ≤ (C c * A ^ i).natDegree + (B ^ j).natDegree := natDegree_mul_le
        _ ≤ ((C c).natDegree + (A ^ i).natDegree) + (B ^ j).natDegree := by
            gcongr; exact natDegree_mul_le
        _ ≤ (0 + i * A.natDegree) + j * B.natDegree := by
            rw [natDegree_C]; gcongr; exact natDegree_pow_le; exact natDegree_pow_le
        _ ≤ i * d + j * d := by rw [zero_add]; gcongr
        _ = 4 * d := by rw [← add_mul, hij]
    have hF2_le : F2.natDegree ≤ 4 * d := by
      dsimp only [F2]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · calc (A ^ 4).natDegree ≤ 4 * A.natDegree := natDegree_pow_le
          _ ≤ 4 * d := by gcongr
      · exact hterm E.b₄ 2 2 rfl
      · simpa only [pow_one] using hterm (2 * E.b₆) 1 3 rfl
      · simpa only [pow_zero, mul_one] using hterm E.b₈ 0 4 rfl
    have hG2_le : G2.natDegree ≤ 4 * d := by
      dsimp only [G2]
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · simpa only [pow_one] using hterm 4 3 1 rfl
      · exact hterm E.b₂ 2 2 rfl
      · simpa only [pow_one] using hterm (2 * E.b₄) 1 3 rfl
      · simpa only [pow_zero, mul_one] using hterm E.b₆ 0 4 rfl
    exact max_le hF2_le hG2_le
  have hge : 4 * max A.natDegree B.natDegree ≤ max F2.natDegree G2.natDegree := by
    by_cases hAB : B.natDegree < A.natDegree
    · rw [max_eq_left hAB.le]
      refine le_max_of_le_left ?_
      have hA0 : A ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hAB; omega
      have hrest_lt : (C E.b₄ * A ^ 2 * B ^ 2 + C (2 * E.b₆) * A * B ^ 3 + C E.b₈ * B ^ 4).natDegree <
          (A ^ 4).natDegree := by
        rw [natDegree_pow]
        have hlt : ∀ (c : k) (i j : ℕ), i + j = 4 → 0 < j →
            (C c * A ^ i * B ^ j).natDegree < 4 * A.natDegree := by
          intro c i j hij hj
          calc (C c * A ^ i * B ^ j).natDegree
              ≤ (C c * A ^ i).natDegree + (B ^ j).natDegree := natDegree_mul_le
            _ ≤ ((C c).natDegree + (A ^ i).natDegree) + (B ^ j).natDegree := by
                gcongr; exact natDegree_mul_le
            _ ≤ (0 + i * A.natDegree) + j * B.natDegree := by
                rw [natDegree_C]; gcongr; exact natDegree_pow_le; exact natDegree_pow_le
            _ < i * A.natDegree + j * A.natDegree := by
                rw [zero_add]; gcongr
            _ = 4 * A.natDegree := by rw [← add_mul, hij]
        refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt
          (max_lt (hlt E.b₄ 2 2 rfl (by omega)) (by simpa only [pow_one] using hlt (2 * E.b₆) 1 3 rfl (by omega)))) ?_)
        have h0 := hlt E.b₈ 0 4 rfl (by omega)
        simpa only [pow_zero, mul_one] using h0
      have hF2_rw : F2 = A ^ 4 - (C E.b₄ * A ^ 2 * B ^ 2 + C (2 * E.b₆) * A * B ^ 3 + C E.b₈ * B ^ 4) := by
        dsimp only [F2]; ring
      rw [hF2_rw, natDegree_sub_eq_left_of_natDegree_lt hrest_lt, natDegree_pow]
    · set d := B.natDegree
      have hdA : A.natDegree ≤ d := not_lt.mp hAB
      rw [max_eq_right hdA]
      -- Show at least one of `F2.coeff (4 * d)` or `G2.coeff (4 * d)` is nonzero!
      have hcoeff_mul_le : ∀ (P Q : k[X]) (m n : ℕ), P.natDegree ≤ m → Q.natDegree ≤ n →
          (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
        intro P Q m n hP hQ
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
        · intro x hx hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          by_cases h1 : m < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt h1), zero_mul]
          · have h2 : n < x.2 := by
              by_contra h2'
              apply hne; ext <;> omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt h2), mul_zero]
        · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : m + n = m + n)) hmem
      have hcoeff_pow : ∀ (P : k[X]) (m : ℕ), P.natDegree ≤ d →
          (P ^ m).coeff (m * d) = P.coeff d ^ m := by
        intro P m hP
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, show (m + 1) * d = m * d + d by ring]
          have hPm : (P ^ m).natDegree ≤ m * d := natDegree_pow_le.trans (Nat.mul_le_mul_left m hP)
          rw [hcoeff_mul_le (P ^ m) P (m * d) d hPm hP, ih]
      have hcoeff_term : ∀ (c : k) (i j : ℕ), i + j = 4 →
          (C c * A ^ i * B ^ j).coeff (4 * d) = c * A.coeff d ^ i * B.coeff d ^ j := by
        intro c i j hij
        rw [show (4 * d : ℕ) = i * d + j * d by rw [← add_mul, hij], mul_assoc, coeff_C_mul]
        have hAi : (A ^ i).natDegree ≤ i * d := natDegree_pow_le.trans (Nat.mul_le_mul_left i hdA)
        have hBj : (B ^ j).natDegree ≤ j * d := natDegree_pow_le.trans (Nat.mul_le_mul_left j le_rfl)
        rw [hcoeff_mul_le (A ^ i) (B ^ j) (i * d) (j * d) hAi hBj, hcoeff_pow A i hdA, hcoeff_pow B j le_rfl, mul_assoc]
      have hF2_c : F2.coeff (4 * d) =
          A.coeff d ^ 4 - E.b₄ * A.coeff d ^ 2 * B.coeff d ^ 2 -
            2 * E.b₆ * A.coeff d * B.coeff d ^ 3 - E.b₈ * B.coeff d ^ 4 := by
        dsimp only [F2]
        have h1 := hcoeff_term (2 * E.b₆) 1 3 rfl; simp only [pow_one] at h1
        have h0 := hcoeff_term E.b₈ 0 4 rfl; simp only [pow_zero, mul_one] at h0
        simp only [coeff_sub, hcoeff_pow A 4 hdA, hcoeff_term E.b₄ 2 2 rfl, h1, h0]
      have hG2_c : G2.coeff (4 * d) =
          4 * A.coeff d ^ 3 * B.coeff d + E.b₂ * A.coeff d ^ 2 * B.coeff d ^ 2 +
            2 * E.b₄ * A.coeff d * B.coeff d ^ 3 + E.b₆ * B.coeff d ^ 4 := by
        dsimp only [G2]
        have h3 := hcoeff_term 4 3 1 rfl; simp only [pow_one] at h3
        have h1 := hcoeff_term (2 * E.b₄) 1 3 rfl; simp only [pow_one] at h1
        have h0 := hcoeff_term E.b₆ 0 4 rfl; simp only [pow_zero, mul_one] at h0
        simp only [coeff_add, h3, hcoeff_term E.b₂ 2 2 rfl, h1, h0]
      have hBd_ne : B.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hB0
      by_contra hlt
      push Not at hlt
      have hF2_0 : F2.coeff (4 * d) = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
      have hG2_0 : G2.coeff (4 * d) = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
      set α := A.coeff d / B.coeff d
      have hA_eq : A.coeff d = α * B.coeff d := (div_mul_cancel₀ _ hBd_ne).symm
      rw [hA_eq] at hF2_c hG2_c
      have hf2_0 : α ^ 4 - E.b₄ * α ^ 2 - 2 * E.b₆ * α - E.b₈ = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hBd_ne)
        rw [zero_mul, ← hF2_0, hF2_c]; ring
      have hg2_0 : 4 * α ^ 3 + E.b₂ * α ^ 2 + 2 * E.b₄ * α + E.b₆ = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hBd_ne)
        rw [zero_mul, ← hG2_0, hG2_c]; ring
      have hΔ := dup_bezout_eval E α
      rw [hf2_0, hg2_0, mul_zero, mul_zero, add_zero] at hΔ
      exact hΔ0 hΔ.symm
  exact le_antisymm hle hge

/-- Quotient-rule `k`-derivation on `RatFunc k`. -/
private noncomputable def rfDeriv (u : RatFunc k) : RatFunc k :=
  let h := exists_coprime_rep u
  let a := h.choose
  let b := h.choose_spec.choose
  algebraMap k[X] (RatFunc k) (Polynomial.derivative a * b - a * Polynomial.derivative b) /
    algebraMap k[X] (RatFunc k) b ^ 2

private lemma rfDeriv_eq_of_div {u : RatFunc k} {a b : k[X]} (hb : b ≠ 0)
    (heq : u = algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) :
    rfDeriv u = algebraMap k[X] (RatFunc k) (Polynomial.derivative a * b - a * Polynomial.derivative b) /
      algebraMap k[X] (RatFunc k) b ^ 2 := by
  unfold rfDeriv
  set h := exists_coprime_rep u
  set a₀ := h.choose
  set b₀ := h.choose_spec.choose
  have hb₀ : b₀ ≠ 0 := h.choose_spec.choose_spec.1
  have heq₀ : u = algebraMap k[X] (RatFunc k) a₀ / algebraMap k[X] (RatFunc k) b₀ :=
    h.choose_spec.choose_spec.2.2
  have hbm : algebraMap k[X] (RatFunc k) b ≠ 0 :=
    fun h0 => hb (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hbm₀ : algebraMap k[X] (RatFunc k) b₀ ≠ 0 :=
    fun h0 => hb₀ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hcross : a₀ * b = a * b₀ := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hbm₀ hbm).mp (heq₀.symm.trans heq)
  have hdiff := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hdiff
  rw [div_eq_div_iff (pow_ne_zero 2 hbm₀) (pow_ne_zero 2 hbm)]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  congr 1
  linear_combination (b₀ * b) * hdiff - (Polynomial.derivative b₀ * b + b₀ * Polynomial.derivative b) * hcross

private lemma rfDeriv_algebraMap_poly (p : k[X]) :
    rfDeriv (algebraMap k[X] (RatFunc k) p) = algebraMap k[X] (RatFunc k) (Polynomial.derivative p) := by
  have h := rfDeriv_eq_of_div (u := algebraMap k[X] (RatFunc k) p) (a := p) (b := 1) one_ne_zero
    (by simp)
  simpa using h

private lemma rfDeriv_C (c : k) : rfDeriv (algebraMap k (RatFunc k) c) = 0 := by
  change rfDeriv (algebraMap k[X] (RatFunc k) (C c)) = 0
  rw [rfDeriv_algebraMap_poly, Polynomial.derivative_C, map_zero]

private lemma rfDeriv_X : rfDeriv (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X, rfDeriv_algebraMap_poly, Polynomial.derivative_X, map_one]

private lemma rfDeriv_add (u v : RatFunc k) : rfDeriv (u + v) = rfDeriv u + rfDeriv v := by
  obtain ⟨a₁, b₁, hb₁, _, hu⟩ := exists_coprime_rep u
  obtain ⟨a₂, b₂, hb₂, _, hv⟩ := exists_coprime_rep v
  have hbm₁ : algebraMap k[X] (RatFunc k) b₁ ≠ 0 :=
    fun h0 => hb₁ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hbm₂ : algebraMap k[X] (RatFunc k) b₂ ≠ 0 :=
    fun h0 => hb₂ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have huv : u + v = algebraMap k[X] (RatFunc k) (a₁ * b₂ + a₂ * b₁) /
      algebraMap k[X] (RatFunc k) (b₁ * b₂) := by
    rw [hu, hv]; simp only [map_add, map_mul]; field_simp [hbm₁, hbm₂]
  rw [rfDeriv_eq_of_div (mul_ne_zero hb₁ hb₂) huv,
    rfDeriv_eq_of_div hb₁ hu, rfDeriv_eq_of_div hb₂ hv]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hbm₁, hbm₂]; ring

private lemma rfDeriv_mul (u v : RatFunc k) : rfDeriv (u * v) = rfDeriv u * v + u * rfDeriv v := by
  obtain ⟨a₁, b₁, hb₁, _, hu⟩ := exists_coprime_rep u
  obtain ⟨a₂, b₂, hb₂, _, hv⟩ := exists_coprime_rep v
  have hbm₁ : algebraMap k[X] (RatFunc k) b₁ ≠ 0 :=
    fun h0 => hb₁ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hbm₂ : algebraMap k[X] (RatFunc k) b₂ ≠ 0 :=
    fun h0 => hb₂ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have huv : u * v = algebraMap k[X] (RatFunc k) (a₁ * a₂) /
      algebraMap k[X] (RatFunc k) (b₁ * b₂) := by
    rw [hu, hv]; simp only [map_mul]; field_simp [hbm₁, hbm₂]
  rw [rfDeriv_eq_of_div (mul_ne_zero hb₁ hb₂) huv,
    rfDeriv_eq_of_div hb₁ hu, rfDeriv_eq_of_div hb₂ hv, hu, hv]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hbm₁, hbm₂]; ring

private lemma rfDeriv_sub (u v : RatFunc k) : rfDeriv (u - v) = rfDeriv u - rfDeriv v := by
  have h := rfDeriv_add (u - v) v
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma rfDeriv_pow (u : RatFunc k) (n : ℕ) :
    rfDeriv (u ^ n) = (n : RatFunc k) * u ^ (n - 1) * rfDeriv u := by
  induction n with
  | zero => simpa using rfDeriv_C (k := k) 1
  | succ n ih =>
    rw [pow_succ, rfDeriv_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

end DoublingAndDeriv
section FunctionFieldCore

variable {k : Type*} [Field k]

/-- The Weierstrass quadratic polynomial `Y² + (a₁ X + a₃) Y − (X³ + a₂ X² + a₄ X + a₆)` over `RatFunc k`. -/
private noncomputable def weierPoly (E : WeierstrassCurve k) : (RatFunc k)[X] :=
  X ^ 2 + C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
    C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
      algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)

private lemma weierPoly_monic (E : WeierstrassCurve k) : (weierPoly E).Monic := by
  unfold weierPoly
  have h1 : (C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
      C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
        algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)).natDegree < 2 := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C, natDegree_X]; omega
  rw [show X ^ 2 + C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
      C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
        algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆) =
      X ^ 2 + (C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
        C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
          algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)) by ring]
  exact (monic_X_pow 2).add_of_left (lt_of_le_of_lt degree_le_natDegree (by rw [degree_X_pow]; exact_mod_cast h1))

private lemma weierPoly_natDegree (E : WeierstrassCurve k) : (weierPoly E).natDegree = 2 := by
  unfold weierPoly
  have h1 : (C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
      C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
        algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)).natDegree < 2 := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C, natDegree_X]; omega
  rw [show X ^ 2 + C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
      C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
        algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆) =
      X ^ 2 + (C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
        C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
          algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)) by ring]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]

/-- `weierPoly E` is irreducible over `RatFunc k` in ALL characteristics (`2, 3, 5, ...`). -/
private lemma weierPoly_irreducible (E : WeierstrassCurve k) : Irreducible (weierPoly E) := by
  have hdeg2 : (weierPoly E).natDegree = 2 := weierPoly_natDegree E
  have hdeg_le : (weierPoly E).degree ≤ 3 := by
    rw [degree_eq_natDegree (weierPoly_monic E).ne_zero, hdeg2]; norm_cast
  have hno_root : ∀ u : RatFunc k, (weierPoly E).eval u ≠ 0 := by
    intro u hu
    obtain ⟨A, B, hB0, hcop, rfl⟩ := exists_coprime_rep u
    have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 :=
      fun h0 => hB0 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
    let f1 : k[X] := C E.a₁ * X + C E.a₃
    let f3 : k[X] := X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆
    have hpoly : A ^ 2 + f1 * A * B = f3 * B ^ 2 := by
      apply RatFunc.algebraMap_injective k
      have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun _ => rfl
      have hX : algebraMap k[X] (RatFunc k) X = RatFunc.X := RatFunc.algebraMap_X
      simp only [weierPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hu
      simp only [f1, f3, map_add, map_mul, map_pow, hC, hX]
      have hdiv : (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) ^ 2 +
          (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) *
            (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
          RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
            algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆ :=
        sub_eq_zero.mp hu
      have hmul := congrArg (· * algebraMap k[X] (RatFunc k) B ^ 2) hdiv
      field_simp [hBm] at hmul
      linear_combination hmul
    have hB_dvd_A2 : B ∣ A ^ 2 := by
      refine ⟨f3 * B - f1 * A, ?_⟩
      linear_combination hpoly
    have hB_unit : IsUnit B := by
      have hcop2 : IsCoprime (A ^ 2) B := hcop.pow_left
      exact hcop2.symm.isUnit_of_dvd' (dvd_refl B) hB_dvd_A2
    have hB_deg : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB_unit
    have hf3_deg : f3.natDegree = 3 := by
      dsimp only [f3]
      have hlt : (C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆).natDegree < (X ^ 3 : k[X]).natDegree := by
        rw [natDegree_X_pow]
        refine (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt
          (max_lt ?_ ?_)) (by rw [natDegree_C]; omega))
        · refine natDegree_mul_le.trans_lt ?_; rw [natDegree_C, natDegree_X_pow]; omega
        · refine natDegree_mul_le.trans_lt ?_; rw [natDegree_C, natDegree_X]; omega
      rw [show X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆ =
          X ^ 3 + (C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) by ring,
        natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hRHS_deg : (f3 * B ^ 2).natDegree = 3 := by
      have hf3_ne : f3 ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hf3_deg; omega
      rw [natDegree_mul hf3_ne (pow_ne_zero 2 hB0), hf3_deg, natDegree_pow, hB_deg]
    have hf1_deg : f1.natDegree ≤ 1 := by
      dsimp only [f1]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
      refine natDegree_mul_le.trans ?_; rw [natDegree_C, natDegree_X]
    by_cases hA2 : 2 ≤ A.natDegree
    · have hA0 : A ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hA2; omega
      have hlt : (f1 * A * B).natDegree < (A ^ 2).natDegree := by
        rw [natDegree_pow' (by simp [hA0])]
        calc (f1 * A * B).natDegree
            ≤ (f1 * A).natDegree + B.natDegree := natDegree_mul_le
          _ ≤ (f1.natDegree + A.natDegree) + B.natDegree := by gcongr; exact natDegree_mul_le
          _ ≤ (1 + A.natDegree) + 0 := by rw [hB_deg]; gcongr
          _ < 2 * A.natDegree := by omega
      have hLHS_deg : (A ^ 2 + f1 * A * B).natDegree = 2 * A.natDegree := by
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow' (by simp [hA0])]
      rw [hpoly] at hLHS_deg; omega
    · have hLHS_le : (A ^ 2 + f1 * A * B).natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_pow_le.trans (by omega)
        · calc (f1 * A * B).natDegree
              ≤ (f1 * A).natDegree + B.natDegree := natDegree_mul_le
            _ ≤ (f1.natDegree + A.natDegree) + B.natDegree := by gcongr; exact natDegree_mul_le
            _ ≤ (1 + 1) + 0 := by rw [hB_deg]; omega
            _ = 2 := rfl
      rw [hpoly, hRHS_deg] at hLHS_le; omega
  -- Monic degree 2 with no roots is irreducible!
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := fun h0 => (weierPoly_monic E).ne_zero (by rw [hpq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => (weierPoly_monic E).ne_zero (by rw [hpq, h0, mul_zero])
  have hdeg_sum : p.natDegree + q.natDegree = 2 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg2]
  by_cases hp1 : p.natDegree = 0
  · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hp1]; rfl)
  · by_cases hq1 : q.natDegree = 0
    · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hq1]; rfl)
    · exfalso
      have hp_deg1 : p.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hp0, hp_deg1]; rfl)
      apply hno_root r
      rw [hpq, eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]

/-- The function field `L = AdjoinRoot (weierPoly E)` of `E` over `k`. -/
private abbrev EFuncField (E : WeierstrassCurve k) : Type _ :=
  AdjoinRoot (weierPoly E)

private noncomputable instance instFieldEFuncField (E : WeierstrassCurve k) :
    Field (EFuncField E) := by
  haveI : Fact (Irreducible (weierPoly E)) := ⟨weierPoly_irreducible E⟩
  exact AdjoinRoot.instField

private noncomputable instance instAlgebraKEFuncField (E : WeierstrassCurve k) :
    Algebra k (EFuncField E) :=
  Algebra.compHom (EFuncField E) (algebraMap k (RatFunc k))

/-- The generic coordinate `x₀ = X ∈ EFuncField E`. -/
private noncomputable def genX (E : WeierstrassCurve k) : EFuncField E :=
  algebraMap (RatFunc k) (EFuncField E) RatFunc.X

/-- The generic coordinate `y₀ = AdjoinRoot.root (weierPoly E) ∈ EFuncField E`. -/
private noncomputable def genY (E : WeierstrassCurve k) : EFuncField E :=
  AdjoinRoot.root (weierPoly E)

private lemma gen_eq (E : WeierstrassCurve k) :
    genY E ^ 2 + (algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃) * genY E =
      genX E ^ 3 + algebraMap k (EFuncField E) E.a₂ * genX E ^ 2 +
        algebraMap k (EFuncField E) E.a₄ * genX E + algebraMap k (EFuncField E) E.a₆ := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (weierPoly E)) (genY E)
      (X ^ 2 + C (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) * X -
        C (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
          algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)) = 0 :=
    AdjoinRoot.eval₂_root (weierPoly E)
  rw [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_X, eval₂_C] at h
  have hmap : ∀ c : k, AdjoinRoot.of (weierPoly E) (algebraMap k (RatFunc k) c) =
      algebraMap k (EFuncField E) c := fun _ => rfl
  have hX : AdjoinRoot.of (weierPoly E) RatFunc.X = genX E := rfl
  simp only [map_add, map_mul, map_pow, hmap, hX] at h
  exact sub_eq_zero.mp h

/-- Unique 2-component coordinates `(c₀, c₁)` of `z ∈ EFuncField E` over `RatFunc k`:
`z = algebraMap (c₀ z) + algebraMap (c₁ z) * genY E`. -/
private noncomputable def ffCoord0 (E : WeierstrassCurve k) (z : EFuncField E) : RatFunc k :=
  (AdjoinRoot.powerBasis (weierPoly_monic E).ne_zero).basis.repr z
    ⟨0, by rw [AdjoinRoot.powerBasis_dim, weierPoly_natDegree]; omega⟩

private noncomputable def ffCoord1 (E : WeierstrassCurve k) (z : EFuncField E) : RatFunc k :=
  (AdjoinRoot.powerBasis (weierPoly_monic E).ne_zero).basis.repr z
    ⟨1, by rw [AdjoinRoot.powerBasis_dim, weierPoly_natDegree]; omega⟩

private lemma ff_decomp (E : WeierstrassCurve k) (z : EFuncField E) :
    z = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) * genY E := by
  set pb := AdjoinRoot.powerBasis (weierPoly_monic E).ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, weierPoly_natDegree]
  have hsum := (pb.basis.sum_repr z).symm
  have hsum' : ∑ i : Fin pb.dim, pb.basis.repr z i • pb.basis i =
      pb.basis.repr z ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
      pb.basis.repr z ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
    have heq : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
    rw [heq, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  rw [hsum'] at hsum
  have hb0 : pb.basis ⟨0, by omega⟩ = 1 := by simp [pb, PowerBasis.coe_basis]
  have hb1 : pb.basis ⟨1, by omega⟩ = genY E := by simp [pb, PowerBasis.coe_basis, genY]
  rw [hb0, hb1] at hsum
  simpa [Algebra.smul_def, ffCoord0, ffCoord1, pb] using hsum

private lemma ff_unique (E : WeierstrassCurve k) {u₁ v₁ u₂ v₂ : RatFunc k}
    (h : algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E =
      algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  set pb := AdjoinRoot.powerBasis (weierPoly_monic E).ne_zero
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, weierPoly_natDegree]
  have h0 : pb.basis.repr (algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E) ⟨0, by omega⟩ = u₁ := by
    have h1 : algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E =
        u₁ • pb.basis ⟨0, by omega⟩ + v₁ • pb.basis ⟨1, by omega⟩ := by
      simp [pb, PowerBasis.coe_basis, Algebra.smul_def, genY]
    rw [h1, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  have h1 : pb.basis.repr (algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E) ⟨1, by omega⟩ = v₁ := by
    have h1' : algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E =
        u₁ • pb.basis ⟨0, by omega⟩ + v₁ • pb.basis ⟨1, by omega⟩ := by
      simp [pb, PowerBasis.coe_basis, Algebra.smul_def, genY]
    rw [h1', map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  have h0' : pb.basis.repr (algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E) ⟨0, by omega⟩ = u₂ := by
    have h2 : algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E =
        u₂ • pb.basis ⟨0, by omega⟩ + v₂ • pb.basis ⟨1, by omega⟩ := by
      simp [pb, PowerBasis.coe_basis, Algebra.smul_def, genY]
    rw [h2, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  have h1' : pb.basis.repr (algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E) ⟨1, by omega⟩ = v₂ := by
    have h2 : algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E =
        u₂ • pb.basis ⟨0, by omega⟩ + v₂ • pb.basis ⟨1, by omega⟩ := by
      simp [pb, PowerBasis.coe_basis, Algebra.smul_def, genY]
    rw [h2, map_add, map_smul, map_smul, pb.basis.repr_self, pb.basis.repr_self]
    simp
  exact ⟨by rw [← h0, h, h0'], by rw [← h1, h, h1']⟩

/-- `2 * genY E + a₁ * genX E + a₃ ≠ 0` in `EFuncField E` for every elliptic curve `E` (including `char 2`!). -/
private lemma two_genY_add_ne_zero (E : WeierstrassCurve k) [E.IsElliptic] :
    2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃ ≠ 0 := by
  intro h0
  have hsplit : algebraMap (RatFunc k) (EFuncField E)
        (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃) +
      algebraMap (RatFunc k) (EFuncField E) 2 * genY E =
      algebraMap (RatFunc k) (EFuncField E) 0 + algebraMap (RatFunc k) (EFuncField E) 0 * genY E := by
    simp only [map_add, map_mul, map_zero, map_ofNat, zero_mul, add_zero]
    change algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃ + 2 * genY E = 0
    linear_combination h0
  obtain ⟨hlin, h2⟩ := ff_unique E hsplit
  have h2k : (2 : k) = 0 := by
    apply (algebraMap k (RatFunc k)).injective
    rw [map_ofNat, map_zero]; exact h2
  have ha13 : C E.a₁ * X + C E.a₃ = 0 := by
    apply RatFunc.algebraMap_injective k
    simpa [RatFunc.algebraMap_X] using hlin
  have ha1 : E.a₁ = 0 := by
    have := congrArg (fun p : k[X] => p.coeff 1) ha13
    simpa using this
  have ha3 : E.a₃ = 0 := by
    have := congrArg (fun p : k[X] => p.coeff 0) ha13
    simpa using this
  have hΔ0 : E.Δ = 0 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1, ha3]
    linear_combination (8 * E.a₂ ^ 2 * E.a₄ ^ 2 - 32 * E.a₂ ^ 3 * E.a₆ - 32 * E.a₄ ^ 3 -
      216 * E.a₆ ^ 2 + 144 * E.a₂ * E.a₄ * E.a₆) * h2k
  exact (E.coe_Δ' ▸ E.Δ'.ne_zero) hΔ0

/-- Hyperelliptic involution `ι : EFuncField E →ₐ[RatFunc k] EFuncField E` sending `y₀ ↦ -y₀ - a₁ x₀ - a₃`. -/
private noncomputable def ffInvol (E : WeierstrassCurve k) : EFuncField E →ₐ[RatFunc k] EFuncField E :=
  AdjoinRoot.liftAlgHom (weierPoly E) (Algebra.ofId (RatFunc k) (EFuncField E))
    (-genY E - algebraMap k (EFuncField E) E.a₁ * genX E - algebraMap k (EFuncField E) E.a₃) (by
      dsimp only [weierPoly]
      rw [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
      have hmap : ∀ c : k, (Algebra.ofId (RatFunc k) (EFuncField E) : RatFunc k →+* EFuncField E)
          (algebraMap k (RatFunc k) c) = algebraMap k (EFuncField E) c := fun _ => rfl
      have hX : (Algebra.ofId (RatFunc k) (EFuncField E) : RatFunc k →+* EFuncField E) RatFunc.X = genX E := rfl
      simp only [map_add, map_mul, map_pow, hmap, hX]
      linear_combination gen_eq E)

private instance instIsScalarTowerKKEFuncField {E : WeierstrassCurve k} :
    @IsScalarTower k k (EFuncField E) _ (instAlgebraKEFuncField E).toSMul (instAlgebraKEFuncField E).toSMul :=
  @IsScalarTower.mk k k (EFuncField E) _ (instAlgebraKEFuncField E).toSMul (instAlgebraKEFuncField E).toSMul
    (fun a b c => by
      rw [smul_eq_mul]
      exact (instAlgebraKEFuncField E).toModule.mul_smul a b c)

private noncomputable def ffInvolK (E : WeierstrassCurve k) : EFuncField E →ₐ[k] EFuncField E :=
  { (ffInvol E).toRingHom with
    commutes' := fun c => AlgHom.commutes (ffInvol E) (algebraMap k (RatFunc k) c) }

private lemma ffInvolK_apply (E : WeierstrassCurve k) (z : EFuncField E) :
    ffInvolK E z = ffInvol E z := rfl

private lemma ffInvol_genX (E : WeierstrassCurve k) : ffInvol E (genX E) = genX E :=
  AlgHom.commutes (ffInvol E) RatFunc.X

private lemma ffInvol_genY (E : WeierstrassCurve k) :
    ffInvol E (genY E) = -genY E - algebraMap k (EFuncField E) E.a₁ * genX E - algebraMap k (EFuncField E) E.a₃ :=
  AdjoinRoot.liftAlgHom_root ..

private lemma ffInvol_fixed_iff (E : WeierstrassCurve k) [E.IsElliptic] (z : EFuncField E) :
    ffInvol E z = z ↔ ∃ u : RatFunc k, algebraMap (RatFunc k) (EFuncField E) u = z := by
  constructor
  · intro hz
    have hdec := ff_decomp E z
    have himg : ffInvol E z =
        algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z) +
        algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) *
          (-genY E - algebraMap k (EFuncField E) E.a₁ * genX E - algebraMap k (EFuncField E) E.a₃) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ffInvol_genY]
    have hmul0 : algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) *
        (2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃) = 0 := by
      linear_combination hdec.symm - (himg.symm.trans hz)
    have hv0 : ffCoord1 E z = 0 := by
      have := (mul_eq_zero.mp hmul0).resolve_right (two_genY_add_ne_zero E)
      exact (algebraMap (RatFunc k) (EFuncField E)).injective (this.trans (map_zero _).symm)
    exact ⟨ffCoord0 E z, by conv_rhs => rw [hdec, hv0, map_zero, zero_mul, add_zero]⟩
  · rintro ⟨u, rfl⟩
    exact AlgHom.commutes (ffInvol E) u

/-- The `k`-derivation `derivL : EFuncField E → EFuncField E` extending `rfDeriv` on `RatFunc k`. -/
private noncomputable def ffDeriv (E : WeierstrassCurve k) (z : EFuncField E) : EFuncField E :=
  let dy0 : EFuncField E :=
    (3 * genX E ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * genX E +
      algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * genY E) /
    (2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃)
  algebraMap (RatFunc k) (EFuncField E) (rfDeriv (ffCoord0 E z)) +
    algebraMap (RatFunc k) (EFuncField E) (rfDeriv (ffCoord1 E z)) * genY E +
    algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) * dy0

private lemma ffDeriv_eq_of_decomp (E : WeierstrassCurve k) (u v : RatFunc k) :
    ffDeriv E (algebraMap (RatFunc k) (EFuncField E) u + algebraMap (RatFunc k) (EFuncField E) v * genY E) =
      algebraMap (RatFunc k) (EFuncField E) (rfDeriv u) +
      algebraMap (RatFunc k) (EFuncField E) (rfDeriv v) * genY E +
      algebraMap (RatFunc k) (EFuncField E) v *
        ((3 * genX E ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * genX E +
          algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * genY E) /
        (2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃)) := by
  set z := algebraMap (RatFunc k) (EFuncField E) u + algebraMap (RatFunc k) (EFuncField E) v * genY E
  obtain ⟨hu, hv⟩ := ff_unique E (ff_decomp E z)
  dsimp only [ffDeriv]; rw [hu, hv]

private lemma ffDeriv_algebraMap (E : WeierstrassCurve k) (u : RatFunc k) :
    ffDeriv E (algebraMap (RatFunc k) (EFuncField E) u) =
      algebraMap (RatFunc k) (EFuncField E) (rfDeriv u) := by
  have h := ffDeriv_eq_of_decomp E u 0
  have h0 : rfDeriv (0 : RatFunc k) = 0 := by simpa using rfDeriv_C (k := k) 0
  simpa [h0] using h

private lemma ffDeriv_C (E : WeierstrassCurve k) (c : k) :
    ffDeriv E (algebraMap k (EFuncField E) c) = 0 := by
  change ffDeriv E (algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c)) = 0
  rw [ffDeriv_algebraMap, rfDeriv_C, map_zero]

private lemma ffDeriv_genX (E : WeierstrassCurve k) : ffDeriv E (genX E) = 1 := by
  change ffDeriv E (algebraMap (RatFunc k) (EFuncField E) RatFunc.X) = 1
  rw [ffDeriv_algebraMap, rfDeriv_X, map_one]

private lemma ffDeriv_add (E : WeierstrassCurve k) (z₁ z₂ : EFuncField E) :
    ffDeriv E (z₁ + z₂) = ffDeriv E z₁ + ffDeriv E z₂ := by
  have h1 := ff_decomp E z₁
  have h2 := ff_decomp E z₂
  have hsum : z₁ + z₂ = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z₁ + ffCoord0 E z₂) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z₁ + ffCoord1 E z₂) * genY E := by
    rw [map_add, map_add]; linear_combination h1 + h2
  rw [hsum, ffDeriv_eq_of_decomp]
  conv_rhs => rw [h1, h2, ffDeriv_eq_of_decomp, ffDeriv_eq_of_decomp]
  simp only [rfDeriv_add, map_add]; ring

private lemma ffDeriv_sub (E : WeierstrassCurve k) (z₁ z₂ : EFuncField E) :
    ffDeriv E (z₁ - z₂) = ffDeriv E z₁ - ffDeriv E z₂ := by
  have h := ffDeriv_add E (z₁ - z₂) z₂
  rw [sub_add_cancel] at h
  linear_combination -h

private lemma ffDeriv_neg (E : WeierstrassCurve k) (z : EFuncField E) :
    ffDeriv E (-z) = -ffDeriv E z := by
  have h := ffDeriv_sub E 0 z
  have h0 : ffDeriv E 0 = 0 := by simpa using ffDeriv_C E 0
  rw [zero_sub, h0, zero_sub] at h; exact h

private lemma ffDeriv_mul (E : WeierstrassCurve k) [E.IsElliptic] (z₁ z₂ : EFuncField E) :
    ffDeriv E (z₁ * z₂) = ffDeriv E z₁ * z₂ + z₁ * ffDeriv E z₂ := by
  set u₁ := ffCoord0 E z₁; set v₁ := ffCoord1 E z₁
  set u₂ := ffCoord0 E z₂; set v₂ := ffCoord1 E z₂
  have h1 : z₁ = algebraMap (RatFunc k) (EFuncField E) u₁ + algebraMap (RatFunc k) (EFuncField E) v₁ * genY E :=
    ff_decomp E z₁
  have h2 : z₂ = algebraMap (RatFunc k) (EFuncField E) u₂ + algebraMap (RatFunc k) (EFuncField E) v₂ * genY E :=
    ff_decomp E z₂
  let L1 : RatFunc k := algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃
  let L3 : RatFunc k := RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
    algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆
  have hL1 : algebraMap (RatFunc k) (EFuncField E) L1 =
      algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃ := by
    simp [L1, genX]; rfl
  have hL3 : algebraMap (RatFunc k) (EFuncField E) L3 =
      genX E ^ 3 + algebraMap k (EFuncField E) E.a₂ * genX E ^ 2 +
        algebraMap k (EFuncField E) E.a₄ * genX E + algebraMap k (EFuncField E) E.a₆ := by
    simp [L3, genX]; rfl
  have hprod : z₁ * z₂ = algebraMap (RatFunc k) (EFuncField E) (u₁ * u₂ + v₁ * v₂ * L3) +
      algebraMap (RatFunc k) (EFuncField E) (u₁ * v₂ + v₁ * u₂ - v₁ * v₂ * L1) * genY E := by
    rw [h1, h2]
    simp only [map_add, map_sub, map_mul, hL1, hL3]
    linear_combination (algebraMap (RatFunc k) (EFuncField E) v₁ * algebraMap (RatFunc k) (EFuncField E) v₂) * gen_eq E
  have hdL1 : rfDeriv L1 = algebraMap k (RatFunc k) E.a₁ := by
    simp only [L1, rfDeriv_add, rfDeriv_mul, rfDeriv_C, rfDeriv_X, zero_mul, mul_one, zero_add, add_zero]
  have hdL3 : rfDeriv L3 = 3 * RatFunc.X ^ 2 + 2 * algebraMap k (RatFunc k) E.a₂ * RatFunc.X +
      algebraMap k (RatFunc k) E.a₄ := by
    simp only [L3, rfDeriv_add, rfDeriv_mul, rfDeriv_pow, rfDeriv_C, rfDeriv_X,
      zero_mul, mul_one, zero_add, add_zero]
    push_cast; ring
  have hden := two_genY_add_ne_zero E
  rw [hprod, ffDeriv_eq_of_decomp]
  conv_rhs => rw [h1, h2, ffDeriv_eq_of_decomp, ffDeriv_eq_of_decomp]
  simp only [rfDeriv_add, rfDeriv_sub, rfDeriv_mul, hdL1, hdL3, map_add, map_sub, map_mul, map_pow, map_ofNat, hL1, hL3]
  have hX : algebraMap (RatFunc k) (EFuncField E) RatFunc.X = genX E := rfl
  have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
      algebraMap k (EFuncField E) c := fun _ => rfl
  simp only [hX, hmap]
  have hY2 : genY E ^ 2 = -(algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃) * genY E +
      (genX E ^ 3 + algebraMap k (EFuncField E) E.a₂ * genX E ^ 2 +
        algebraMap k (EFuncField E) E.a₄ * genX E + algebraMap k (EFuncField E) E.a₆) := by
    linear_combination gen_eq E
  set D : EFuncField E := 2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃
  have hD : D ≠ 0 := hden
  change _ + _ * (_ / D) = (_ + _ * (_ / D)) * _ + _ * (_ + _ * (_ / D))
  apply mul_right_cancel₀ hD
  have hdiv : ∀ a : EFuncField E, a / D * D = a := fun a => div_mul_cancel₀ a hD
  have hdiv2 : ∀ a b : EFuncField E, a * (b / D) * D = a * b := fun a b => by rw [mul_assoc, hdiv]
  have hdiv3 : ∀ a b c : EFuncField E, a * (b / D) * c * D = a * b * c := fun a b c => by
    rw [mul_assoc (a * (b / D)), mul_comm c D, ← mul_assoc, hdiv2]
  have hdiv4 : ∀ a b c : EFuncField E, a * (b * (c / D)) * D = a * b * c := fun a b c => by
    rw [← mul_assoc, hdiv2]
  simp only [add_mul, mul_add, hdiv2, hdiv3, hdiv4]
  dsimp only [D]
  linear_combination (algebraMap (RatFunc k) (EFuncField E) (rfDeriv v₁) * algebraMap (RatFunc k) (EFuncField E) v₂ +
      algebraMap (RatFunc k) (EFuncField E) v₁ * algebraMap (RatFunc k) (EFuncField E) (rfDeriv v₂)) *
      (2 * genY E + algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃) * (-hY2)

private lemma ffDeriv_div (E : WeierstrassCurve k) [E.IsElliptic] (z₁ z₂ : EFuncField E) (hz₂ : z₂ ≠ 0) :
    ffDeriv E (z₁ / z₂) = (ffDeriv E z₁ * z₂ - z₁ * ffDeriv E z₂) / z₂ ^ 2 := by
  have h := congrArg (ffDeriv E) (div_mul_cancel₀ z₁ hz₂)
  rw [ffDeriv_mul] at h
  rw [eq_div_iff (pow_ne_zero 2 hz₂)]
  field_simp [hz₂] at h ⊢
  linear_combination h

private lemma ffDeriv_pow (E : WeierstrassCurve k) [E.IsElliptic] (z : EFuncField E) (n : ℕ) :
    ffDeriv E (z ^ n) = (n : EFuncField E) * z ^ (n - 1) * ffDeriv E z := by
  induction n with
  | zero => simpa using ffDeriv_C E 1
  | succ n ih =>
    rw [pow_succ, ffDeriv_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

end FunctionFieldCore
section CurveHeightAndDiff

variable {k : Type*} [Field k]

/-- For a point `Q` of `(E.baseChange (EFuncField E)).toAffine.Point` whose `x`-coordinate lies in `RatFunc k`,
its height is `0` if `Q = 0` and `rfHeight u` if `Q = (algebraMap u, y)`. -/
private noncomputable def ptHeight (E : WeierstrassCurve k) [E.IsElliptic]
    (Q : (E.baseChange (EFuncField E)).toAffine.Point) : ℕ :=
  match Q with
  | .zero => 0
  | .some x _ _ => rfHeight (ffCoord0 E x)

private lemma ptHeight_zero (E : WeierstrassCurve k) [E.IsElliptic] :
    ptHeight E (0 : (E.baseChange (EFuncField E)).toAffine.Point) = 0 := rfl

private lemma ptHeight_neg (E : WeierstrassCurve k) [E.IsElliptic]
    (Q : (E.baseChange (EFuncField E)).toAffine.Point) :
    ptHeight E (-Q) = ptHeight E Q := by
  cases Q with
  | zero => rfl
  | some x y h => rfl

/-- If `Q = (x, y)` is fixed up to sign by `ffInvol E`, then `x = algebraMap (ffCoord0 E x)`. -/
private lemma x_eq_coord0_of_invol_neg (E : WeierstrassCurve k) [E.IsElliptic]
    {x y : EFuncField E} {h : (E.baseChange (EFuncField E)).toAffine.Nonsingular x y}
    (hinv : Affine.Point.map (W' := E) (ffInvolK E) (.some x y h) =
      -(.some x y h)) :
    algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E x) = x := by
  have hx : ffInvol E x = x := by
    have := congrArg (fun P => match P with | .zero => (0 : EFuncField E) | .some u _ _ => u) hinv
    simpa [Affine.Point.map_some, ffInvolK_apply] using this
  obtain ⟨u, hu⟩ := (ffInvol_fixed_iff E x).mp hx
  have hdec := ff_decomp E x
  have h1 : algebraMap (RatFunc k) (EFuncField E) u + algebraMap (RatFunc k) (EFuncField E) 0 * genY E =
      algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E x) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E x) * genY E := by
    simp only [map_zero, zero_mul, add_zero, hu]; exact hdec
  obtain ⟨hu0, _⟩ := ff_unique E h1
  rw [← hu0, hu]

/-- Doubling height: if `Q` satisfies `ι(Q) = -Q`, then `ptHeight E (Q + Q) = 4 * ptHeight E Q`. -/
private lemma ptHeight_dbl (E : WeierstrassCurve k) [E.IsElliptic]
    (Q : (E.baseChange (EFuncField E)).toAffine.Point)
    (hinv : Affine.Point.map (W' := E) (ffInvolK E) Q = -Q) :
    ptHeight E (Q + Q) = 4 * ptHeight E Q := by
  cases Q with
  | zero =>
    change ptHeight E (0 + 0) = 4 * ptHeight E 0
    simp [ptHeight_zero]
  | some x y h =>
    have hx_eq : algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E x) = x :=
      x_eq_coord0_of_invol_neg E hinv
    set u := ffCoord0 E x
    have hcurve : y ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * y =
        x ^ 3 + algebraMap k (EFuncField E) E.a₂ * x ^ 2 +
          algebraMap k (EFuncField E) E.a₄ * x + algebraMap k (EFuncField E) E.a₆ := by
      have h1 := (Affine.equation_iff ..).mp h.left
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h1
      linear_combination h1
    by_cases h2y : y = (E.baseChange (EFuncField E)).toAffine.negY x y
    · -- `Q` is 2-torsion, so `Q + Q = 0` and `g₂(u) = 0`, hence `u` is constant (`rfHeight u = 0`)!
      have hQ2 : (Affine.Point.some x y h) + (Affine.Point.some x y h) = 0 :=
        Affine.Point.add_of_Y_eq rfl h2y
      rw [hQ2, ptHeight_zero]
      have hden0 : 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ = 0 := by
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map] at h2y
        linear_combination h2y
      have hg2_0 : algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
          algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆ = 0 := by
        apply (algebraMap (RatFunc k) (EFuncField E)).injective
        simp only [map_add, map_mul, map_pow, map_zero, hx_eq]
        have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
            algebraMap k (EFuncField E) c := fun _ => rfl
        simp only [hmap, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
          map_add, map_mul, map_pow, map_ofNat]
        linear_combination (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * hden0 -
          4 * hcurve
      -- Any root `u` of `g₂` in `RatFunc k` has `rfHeight u = 0`!
      obtain ⟨A, B, hB0, hcop, hu⟩ := exists_coprime_rep u
      have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 :=
        fun h0 => hB0 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
      have hg2_poly_ne : (C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆ : k[X]) ≠ 0 := by
        intro h0
        have c3 := congrArg (fun p : k[X] => p.coeff 3) h0
        have c2 := congrArg (fun p : k[X] => p.coeff 2) h0
        have c0 := congrArg (fun p : k[X] => p.coeff 0) h0
        simp at c3 c2 c0
        have h2k : (2 : k) = 0 := mul_self_eq_zero.mp (by linear_combination c3 : (2 : k) * 2 = 0)
        have hΔ0 : E.Δ = 0 := by
          simp only [WeierstrassCurve.Δ, c2, c0]
          linear_combination (-4 * E.b₄ ^ 3) * h2k
        exact (E.coe_Δ' ▸ E.Δ'.ne_zero) hΔ0
      have hdeg0 : A.natDegree = 0 ∧ B.natDegree = 0 := by
        set P0 : k[X] := C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆
        have hP0_eval : aeval u P0 = 0 := by
          simpa only [P0, map_add, map_mul, map_pow, aeval_C, aeval_X] using hg2_0
        have hA0 : A.natDegree = 0 := by
          by_contra hAn
          -- If `A.natDegree > 0`, `B` is coprime to `A`, look at `P0` homogenized!
          -- Wait: if `P0.eval (A/B) = 0` with `P0 ≠ 0`, let `d = P0.natDegree` and `c = P0.leadingCoeff ≠ 0`.
          -- Then `B ∣ c * A^d` and `A ∣ P0.coeff 0 * B^d`... simpler:
          -- `aeval (A/B) P0 = 0` ⇒ `A` and `B` have degree 0 because `RatFunc k` has transcendence degree 1,
          -- OR directly: `P0 = ∑_{i ≤ d} c_i X^i` with `c_d ≠ 0`:
          -- Multiply `aeval (A/B) P0 = 0` by `B^d`: `c_d * A^d = -B * (...)`, so `B ∣ A^d`, so `IsUnit B` (`B.natDegree = 0`)!
          -- Then `P0.comp A = 0` (up to unit `B`), impossible since `P0 ≠ 0` and `A.natDegree > 0`!
          have hd0 : 0 < P0.natDegree := by
            by_contra hd
            have hd' : P0.natDegree = 0 := by omega
            have hP0_c : P0 = C (P0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd'
            rw [hP0_c, aeval_C] at hP0_eval
            have hc0 : P0.coeff 0 = 0 := (algebraMap k (RatFunc k)).injective (hP0_eval.trans (map_zero _).symm)
            exact hg2_poly_ne (by rw [hP0_c, hc0, map_zero])
          have hB_unit : IsUnit B := by
            have hB_dvd : B ∣ C P0.leadingCoeff * A ^ P0.natDegree := by
              have hhom : ∑ i ∈ Finset.range (P0.natDegree + 1), C (P0.coeff i) * A ^ i * B ^ (P0.natDegree - i) = 0 := by
                apply RatFunc.algebraMap_injective k
                rw [map_sum, map_zero]
                have hsum : aeval u P0 = ∑ i ∈ Finset.range (P0.natDegree + 1),
                    algebraMap k (RatFunc k) (P0.coeff i) * u ^ i := by
                  rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
                rw [hsum] at hP0_eval
                have hmul := congrArg (· * algebraMap k[X] (RatFunc k) B ^ P0.natDegree) hP0_eval
                rw [zero_mul, Finset.sum_mul] at hmul
                rw [← hmul]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hi' : i ≤ P0.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun _ => rfl
                rw [hu, map_mul, map_mul, map_pow, map_pow, hC, div_pow]
                have hpowB : algebraMap k[X] (RatFunc k) B ^ P0.natDegree =
                    algebraMap k[X] (RatFunc k) B ^ i * algebraMap k[X] (RatFunc k) B ^ (P0.natDegree - i) := by
                  rw [← pow_add, Nat.add_sub_cancel' hi']
                rw [hpowB]; field_simp [hBm]
              rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hhom
              have hrest : B ∣ ∑ i ∈ Finset.range P0.natDegree, C (P0.coeff i) * A ^ i * B ^ (P0.natDegree - i) := by
                refine Finset.dvd_sum fun i hi => ?_
                have hi' : 1 ≤ P0.natDegree - i := by have := Finset.mem_range.mp hi; omega
                exact dvd_mul_of_dvd_right (dvd_pow_self B (by omega)) _
              have heq : C P0.leadingCoeff * A ^ P0.natDegree =
                  -(∑ i ∈ Finset.range P0.natDegree, C (P0.coeff i) * A ^ i * B ^ (P0.natDegree - i)) := by
                rw [Polynomial.leadingCoeff]; linear_combination hhom
              rw [heq]; exact dvd_neg.mpr hrest
            have hlc_u : IsUnit (C P0.leadingCoeff) :=
              Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg2_poly_ne))
            have hB_dvd' : B ∣ A ^ P0.natDegree :=
              (hlc_u.dvd_mul_left).mp hB_dvd
            exact hcop.pow_left.symm.isUnit_of_dvd' (dvd_refl B) hB_dvd'
          have hB_deg : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB_unit
          obtain ⟨b₀, hb₀⟩ := Polynomial.natDegree_eq_zero.mp hB_deg
          have hb₀_ne : b₀ ≠ 0 := fun h0 => hB0 (by rw [← hb₀, h0, map_zero])
          have hcomp : P0.comp (C b₀⁻¹ * A) = 0 := by
            apply RatFunc.algebraMap_injective k
            have h1 : algebraMap k[X] (RatFunc k) (C b₀⁻¹ * A) = u := by
              rw [hu, ← hb₀]; simp only [map_mul]
              have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun _ => rfl
              rw [hC, hC, map_inv₀, inv_mul_eq_div]
            have h2 : algebraMap k[X] (RatFunc k) (P0.comp (C b₀⁻¹ * A)) = aeval u P0 := by
              rw [← h1]
              exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k k[X] (RatFunc k)) (C b₀⁻¹ * A) P0).symm
            rw [h2, hP0_eval, map_zero]
          have hdeg_comp := congrArg Polynomial.natDegree hcomp
          rw [natDegree_zero, natDegree_comp, natDegree_C_mul (inv_ne_zero hb₀_ne)] at hdeg_comp
          have : P0.natDegree * A.natDegree > 0 := Nat.mul_pos hd0 (Nat.pos_of_ne_zero hAn)
          omega
        refine ⟨hA0, ?_⟩
        by_contra hBn
        have hB_deg_pos : 0 < B.natDegree := Nat.pos_of_ne_zero hBn
        have hA_ne : A ≠ 0 := by
          intro h0
          exact hBn (Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp (h0 ▸ hcop)))
        obtain ⟨a₀, ha₀⟩ := Polynomial.natDegree_eq_zero.mp hA0
        have ha₀_ne : a₀ ≠ 0 := fun h0 => hA_ne (by rw [← ha₀, h0, map_zero])
        have hP0_rev : ∑ i ∈ Finset.range (P0.natDegree + 1),
            C (P0.coeff i) * (C a₀) ^ i * B ^ (P0.natDegree - i) = 0 := by
          apply RatFunc.algebraMap_injective k
          rw [map_sum, map_zero]
          have hsum : aeval u P0 = ∑ i ∈ Finset.range (P0.natDegree + 1),
              algebraMap k (RatFunc k) (P0.coeff i) * u ^ i := by
            rw [aeval_eq_sum_range]; simp only [Algebra.smul_def]
          rw [hsum] at hP0_eval
          have hmul := congrArg (· * algebraMap k[X] (RatFunc k) B ^ P0.natDegree) hP0_eval
          rw [zero_mul, Finset.sum_mul] at hmul
          rw [← hmul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ P0.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun _ => rfl
          rw [hu, ← ha₀, map_mul, map_mul, map_pow, map_pow, hC, div_pow]
          have hpowB : algebraMap k[X] (RatFunc k) B ^ P0.natDegree =
              algebraMap k[X] (RatFunc k) B ^ i * algebraMap k[X] (RatFunc k) B ^ (P0.natDegree - i) := by
            rw [← pow_add, Nat.add_sub_cancel' hi']
          rw [hpowB]; field_simp [hBm]
        -- In `hP0_rev`, the `i = P0.natDegree` term is `C (P0.leadingCoeff * a₀^d)` (nonzero constant!),
        -- while all other terms are divisible by `B`! Thus `B ∣ nonzero constant` ⇒ `IsUnit B`!
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hP0_rev
        have hB_dvd : B ∣ C P0.leadingCoeff * C a₀ ^ P0.natDegree := by
          have hrest : B ∣ ∑ i ∈ Finset.range P0.natDegree,
              C (P0.coeff i) * C a₀ ^ i * B ^ (P0.natDegree - i) := by
            refine Finset.dvd_sum fun i hi => ?_
            have hi' : 1 ≤ P0.natDegree - i := by have := Finset.mem_range.mp hi; omega
            exact dvd_mul_of_dvd_right (dvd_pow_self B (by omega)) _
          have heq : C P0.leadingCoeff * C a₀ ^ P0.natDegree =
              -(∑ i ∈ Finset.range P0.natDegree, C (P0.coeff i) * C a₀ ^ i * B ^ (P0.natDegree - i)) := by
            rw [Polynomial.leadingCoeff]; linear_combination hP0_rev
          rw [heq]; exact dvd_neg.mpr hrest
        have hu_const : IsUnit (C P0.leadingCoeff * C a₀ ^ P0.natDegree) := by
          rw [← map_pow, ← map_mul]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            (mul_ne_zero (leadingCoeff_ne_zero.mpr hg2_poly_ne) (pow_ne_zero _ ha₀_ne)))
        exact hBn (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_unit hB_dvd hu_const))
      change 0 = 4 * rfHeight u
      rw [rfHeight_eq_of_coprime hB0 hcop hu, hdeg0.1, hdeg0.2]; simp
    · -- `Q` is NOT 2-torsion: `Q + Q = (f₂(u) / g₂(u), ...)`!
      have hden_ne : 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ ≠ 0 := by
        intro h0; apply h2y
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        linear_combination h0
      have hg2_ne : algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
          algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆ ≠ 0 := by
        intro h0
        have h1 : (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) ^ 2 = 0 := by
          have hmap0 := congrArg (algebraMap (RatFunc k) (EFuncField E)) h0
          have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
              algebraMap k (EFuncField E) c := fun _ => rfl
          simp only [map_add, map_mul, map_pow, map_zero, hx_eq, hmap,
            WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_ofNat] at hmap0
          linear_combination hmap0 + 4 * hcurve
        exact hden_ne (mul_self_eq_zero.mp (by rwa [← sq]))
      obtain ⟨h2_ns, hadd⟩ : ∃ h₂, (Affine.Point.some x y h) + (Affine.Point.some x y h) =
          Affine.Point.some
            ((E.baseChange (EFuncField E)).toAffine.addX x x ((E.baseChange (EFuncField E)).toAffine.slope x x y y))
            ((E.baseChange (EFuncField E)).toAffine.addY x x y ((E.baseChange (EFuncField E)).toAffine.slope x x y y))
            h₂ := ⟨_, Affine.Point.add_of_Y_ne h2y⟩
      -- Compute `addX` directly = `algebraMap (f₂(u) / g₂(u))`!
      set x2 := (E.baseChange (EFuncField E)).toAffine.addX x x
        ((E.baseChange (EFuncField E)).toAffine.slope x x y y)
      set rhs_u : RatFunc k :=
        (u ^ 4 - algebraMap k (RatFunc k) E.b₄ * u ^ 2 -
          algebraMap k (RatFunc k) (2 * E.b₆) * u - algebraMap k (RatFunc k) E.b₈) /
        (algebraMap k (RatFunc k) 4 * u ^ 3 + algebraMap k (RatFunc k) E.b₂ * u ^ 2 +
          algebraMap k (RatFunc k) (2 * E.b₄) * u + algebraMap k (RatFunc k) E.b₆)
      have hx2_eq : x2 = algebraMap (RatFunc k) (EFuncField E) rhs_u := by
        dsimp only [x2, rhs_u]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl h2y]
        dsimp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
          WeierstrassCurve.map]
        simp only [map_div₀, map_sub, map_add, map_mul, map_pow, hx_eq]
        have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
            algebraMap k (EFuncField E) c := fun _ => rfl
        have hg2_L : algebraMap k (EFuncField E) 4 * x ^ 3 + algebraMap k (EFuncField E) E.b₂ * x ^ 2 +
            algebraMap k (EFuncField E) (2 * E.b₄) * x + algebraMap k (EFuncField E) E.b₆ ≠ 0 := by
          intro h0; apply hg2_ne
          apply (algebraMap (RatFunc k) (EFuncField E)).injective
          simpa only [map_add, map_mul, map_pow, map_zero, hx_eq, hmap] using h0
        simp only [hmap]
        have hden_sub : y - (-y - algebraMap k (EFuncField E) E.a₁ * x - algebraMap k (EFuncField E) E.a₃) =
            2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ := by ring
        rw [hden_sub]
        have hsq_den : algebraMap k (EFuncField E) 4 * x ^ 3 + algebraMap k (EFuncField E) E.b₂ * x ^ 2 +
            algebraMap k (EFuncField E) 2 * algebraMap k (EFuncField E) E.b₄ * x + algebraMap k (EFuncField E) E.b₆ =
            (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) ^ 2 := by
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            map_add, map_mul, map_pow, map_ofNat]
          linear_combination -4 * hcurve
        rw [hsq_den]
        set D := 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃
        have hD : D ≠ 0 := hden_ne
        field_simp [hD]
        simp only [D, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
          map_add, map_sub, map_mul, map_pow, map_ofNat]
        linear_combination (-(algebraMap k (EFuncField E) E.a₁ ^ 2) - 4 * algebraMap k (EFuncField E) E.a₂ - 8 * x) * hcurve
      -- Wait: let's just check `ptHeight` via `ffCoord0 E x2 = rhs_u`!
      have hc0 : ffCoord0 E x2 = rhs_u := by
        have hdec := ff_decomp E x2
        have h1 : algebraMap (RatFunc k) (EFuncField E) rhs_u + algebraMap (RatFunc k) (EFuncField E) 0 * genY E =
            algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E x2) +
            algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E x2) * genY E := by
          simp only [map_zero, zero_mul, add_zero, ← hx2_eq]; exact hdec
        exact (ff_unique E h1).1.symm
      rw [hadd]
      change rfHeight (ffCoord0 E x2) = 4 * rfHeight u
      rw [hc0]
      exact rfHeight_comp_dup E u hg2_ne

/-- Sub-parallelogram inequality for general Weierstrass curves over `EFuncField E`:
`ptHeight (P₁ + P₂) + ptHeight (P₁ - P₂) ≤ 2 * ptHeight P₁ + 2 * ptHeight P₂`. -/
private lemma ptHeight_sub_parallelogram (E : WeierstrassCurve k) [E.IsElliptic]
    (P₁ P₂ : (E.baseChange (EFuncField E)).toAffine.Point)
    (h1 : Affine.Point.map (W' := E) (ffInvolK E) P₁ = -P₁)
    (h2 : Affine.Point.map (W' := E) (ffInvolK E) P₂ = -P₂) :
    ptHeight E (P₁ + P₂) + ptHeight E (P₁ - P₂) ≤ 2 * ptHeight E P₁ + 2 * ptHeight E P₂ := by
  cases P₁ with
  | zero =>
    change ptHeight E (0 + P₂) + ptHeight E (0 - P₂) ≤ 2 * ptHeight E 0 + 2 * ptHeight E P₂
    simp only [zero_add, zero_sub, ptHeight_neg, ptHeight_zero, mul_zero]; omega
  | some x₁ y₁ hp₁ =>
    cases P₂ with
    | zero =>
      change ptHeight E (.some x₁ y₁ hp₁ + 0) + ptHeight E (.some x₁ y₁ hp₁ - 0) ≤
        2 * ptHeight E (.some x₁ y₁ hp₁) + 2 * ptHeight E 0
      simp only [add_zero, sub_zero, ptHeight_zero, mul_zero]; omega
    | some x₂ y₂ hp₂ =>
      by_cases hx : x₁ = x₂
      · -- Either `P₁ = P₂` or `P₁ = -P₂`!
        have heq_or : Affine.Point.some x₁ y₁ hp₁ = Affine.Point.some x₂ y₂ hp₂ ∨
            Affine.Point.some x₁ y₁ hp₁ = -(Affine.Point.some x₂ y₂ hp₂) := by
          have hc1 : y₁ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₁ =
              x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
                algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
            have h0 := (Affine.equation_iff ..).mp hp₁.left
            simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
          have hc2 : y₂ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₂ =
              x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
                algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
            rw [← hx] at hp₂
            have h0 := (Affine.equation_iff ..).mp hp₂.left
            simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
          have hfac : (y₁ - y₂) * (y₁ + y₂ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) = 0 := by
            linear_combination hc1 - hc2
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · left; subst hx; congr 1; exact sub_eq_zero.mp hsub
          · right; subst hx; rw [Affine.Point.neg_some]; congr 1
            simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
            linear_combination hadd
        rcases heq_or with hEq | hNeg
        · rw [← hEq, sub_self, ptHeight_zero, add_zero, ptHeight_dbl E _ h1]; omega
        · rw [hNeg, neg_add_cancel, ptHeight_zero, zero_add, sub_eq_add_neg, ptHeight_neg,
            ← sub_eq_add_neg, show -(Affine.Point.some x₂ y₂ hp₂) - (Affine.Point.some x₂ y₂ hp₂) =
              -((Affine.Point.some x₂ y₂ hp₂) + (Affine.Point.some x₂ y₂ hp₂)) by abel,
            ptHeight_neg, ptHeight_dbl E _ h2]; omega
      · -- `x₁ ≠ x₂`: apply `height_sum_le_of_vieta` with the general Weierstrass biquadratic!
        have hx₁_eq := x_eq_coord0_of_invol_neg E h1
        have hx₂_eq := x_eq_coord0_of_invol_neg E h2
        set u₁ := ffCoord0 E x₁; set u₂ := ffCoord0 E x₂
        have hu_ne : u₁ ≠ u₂ := fun heq => hx (by rw [← hx₁_eq, ← hx₂_eq, heq])
        obtain ⟨hp_ns, hadd_p⟩ : ∃ h₃, Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂ =
            Affine.Point.some
              ((E.baseChange (EFuncField E)).toAffine.addX x₁ x₂ ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂))
              ((E.baseChange (EFuncField E)).toAffine.addY x₁ x₂ y₁ ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂))
              h₃ := ⟨_, Affine.Point.add_of_X_ne hx⟩
        obtain ⟨hm_ns, hadd_m⟩ : ∃ h₄, Affine.Point.some x₁ y₁ hp₁ - Affine.Point.some x₂ y₂ hp₂ =
            Affine.Point.some
              ((E.baseChange (EFuncField E)).toAffine.addX x₁ x₂
                ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ ((E.baseChange (EFuncField E)).toAffine.negY x₂ y₂)))
              ((E.baseChange (EFuncField E)).toAffine.addY x₁ x₂ y₁
                ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ ((E.baseChange (EFuncField E)).toAffine.negY x₂ y₂)))
              h₄ := ⟨_, by rw [sub_eq_add_neg, Affine.Point.neg_some]; exact Affine.Point.add_of_X_ne hx⟩
        have hinv_p : Affine.Point.map (W' := E) (ffInvolK E)
            (Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂) =
            -(Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂) := by
          rw [map_add, h1, h2]; abel
        have hinv_m : Affine.Point.map (W' := E) (ffInvolK E)
            (Affine.Point.some x₁ y₁ hp₁ - Affine.Point.some x₂ y₂ hp₂) =
            -(Affine.Point.some x₁ y₁ hp₁ - Affine.Point.some x₂ y₂ hp₂) := by
          rw [map_sub, h1, h2]; abel
        rw [hadd_p] at hinv_p
        rw [hadd_m] at hinv_m
        set x₃ := (E.baseChange (EFuncField E)).toAffine.addX x₁ x₂
          ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂)
        set x₄ := (E.baseChange (EFuncField E)).toAffine.addX x₁ x₂
          ((E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ ((E.baseChange (EFuncField E)).toAffine.negY x₂ y₂))
        have hx₃_eq := x_eq_coord0_of_invol_neg E hinv_p
        have hx₄_eq := x_eq_coord0_of_invol_neg E hinv_m
        set u₃ := ffCoord0 E x₃; set u₄ := ffCoord0 E x₄
        -- Vieta relations for `u₃ + u₄` and `u₃ * u₄` in `RatFunc k`!
        have hc1 : y₁ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₁ =
            x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
              algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
          have h0 := (Affine.equation_iff ..).mp hp₁.left
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
        have hc2 : y₂ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₂ + algebraMap k (EFuncField E) E.a₃) * y₂ =
            x₂ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₂ ^ 2 +
              algebraMap k (EFuncField E) E.a₄ * x₂ + algebraMap k (EFuncField E) E.a₆ := by
          have h0 := (Affine.equation_iff ..).mp hp₂.left
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
        have hden_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hden_u : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu_ne
        have hsum_u : u₃ + u₄ =
            (2 * u₁ * u₂ * (u₁ + u₂) + algebraMap k (RatFunc k) E.b₂ * u₁ * u₂ +
              algebraMap k (RatFunc k) E.b₄ * (u₁ + u₂) + algebraMap k (RatFunc k) E.b₆) / (u₁ - u₂) ^ 2 := by
          apply (algebraMap (RatFunc k) (EFuncField E)).injective
          have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
              algebraMap k (EFuncField E) c := fun _ => rfl
          simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat, hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq, hmap]
          dsimp only [x₃, x₄, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.baseChange, WeierstrassCurve.map]
          simp only [if_neg hx]
          field_simp [hden_ne]
          simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
            map_add, map_mul, map_pow, map_ofNat]
          linear_combination 2 * hc1 + 2 * hc2
        have hprod_u : u₃ * u₄ =
            (u₁ ^ 2 * u₂ ^ 2 - algebraMap k (RatFunc k) E.b₄ * u₁ * u₂ -
              algebraMap k (RatFunc k) E.b₆ * (u₁ + u₂) - algebraMap k (RatFunc k) E.b₈) / (u₁ - u₂) ^ 2 := by
          apply (algebraMap (RatFunc k) (EFuncField E)).injective
          have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
              algebraMap k (EFuncField E) c := fun _ => rfl
          simp only [map_div₀, map_add, map_sub, map_mul, map_pow, hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq, hmap]
          dsimp only [x₃, x₄, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
            WeierstrassCurve.baseChange, WeierstrassCurve.map]
          simp only [if_neg hx]
          field_simp [hden_ne]
          simp only [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
            map_add, map_sub, map_mul, map_pow, map_ofNat]
          have hX3 : (y₁ - y₂) ^ 2 + algebraMap k (EFuncField E) E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
              (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 =
              (x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 + algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆) +
              (x₂ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₂ ^ 2 + algebraMap k (EFuncField E) E.a₄ * x₂ + algebraMap k (EFuncField E) E.a₆) -
              2 * y₁ * y₂ - (algebraMap k (EFuncField E) E.a₁ * x₂ + algebraMap k (EFuncField E) E.a₃) * y₁ -
              (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₂ -
              (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
            linear_combination hc1 + hc2
          have hX4 : (y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) ^ 2 +
              algebraMap k (EFuncField E) E.a₁ * (y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) * (x₁ - x₂) -
              (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 =
              ((y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) ^ 2 +
                algebraMap k (EFuncField E) E.a₁ * (y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) * (x₁ - x₂) -
                (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) -
              (y₁ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₁ -
                (x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 + algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆)) -
              (y₂ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₂ + algebraMap k (EFuncField E) E.a₃) * y₂ -
                (x₂ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₂ ^ 2 + algebraMap k (EFuncField E) E.a₄ * x₂ + algebraMap k (EFuncField E) E.a₆)) := by
            linear_combination hc1 + hc2
          have hP : ((y₁ - y₂) ^ 2 + algebraMap k (EFuncField E) E.a₁ * (y₁ - y₂) * (x₁ - x₂) -
                (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
              ((y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) ^ 2 +
                algebraMap k (EFuncField E) E.a₁ * (y₁ - (-y₂ - algebraMap k (EFuncField E) E.a₁ * x₂ - algebraMap k (EFuncField E) E.a₃)) * (x₁ - x₂) -
                (algebraMap k (EFuncField E) E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) =
              (x₁ - x₂) ^ 2 * (x₁ ^ 2 * x₂ ^ 2 - (2 * algebraMap k (EFuncField E) E.a₄ + algebraMap k (EFuncField E) E.a₁ * algebraMap k (EFuncField E) E.a₃) * x₁ * x₂ -
                (algebraMap k (EFuncField E) E.a₃ ^ 2 + 4 * algebraMap k (EFuncField E) E.a₆) * (x₁ + x₂) -
                (algebraMap k (EFuncField E) E.a₁ ^ 2 * algebraMap k (EFuncField E) E.a₆ + 4 * algebraMap k (EFuncField E) E.a₂ * algebraMap k (EFuncField E) E.a₆ -
                  algebraMap k (EFuncField E) E.a₁ * algebraMap k (EFuncField E) E.a₃ * algebraMap k (EFuncField E) E.a₄ +
                  algebraMap k (EFuncField E) E.a₂ * algebraMap k (EFuncField E) E.a₃ ^ 2 - algebraMap k (EFuncField E) E.a₄ ^ 2)) := by
            rw [hX3, hX4]
            set A₁ := algebraMap k (EFuncField E) E.a₁
            set A₂ := algebraMap k (EFuncField E) E.a₂
            set A₃ := algebraMap k (EFuncField E) E.a₃
            set A₄ := algebraMap k (EFuncField E) E.a₄
            set A₆ := algebraMap k (EFuncField E) E.a₆
            linear_combination -(A₁ * x₂ + A₃ + 2 * y₂) ^ 2 * hc1 -
              ((A₁ * x₁ + A₃) ^ 2 + 4 * (x₁ ^ 3 + A₂ * x₁ ^ 2 + A₄ * x₁ + A₆)) * hc2
          linear_combination hP
        -- Homogenize `u₁ = A₁ / B₁` and `u₂ = A₂ / B₂` and apply `height_sum_le_of_vieta`!
        obtain ⟨A₁, B₁, hB₁, hcop₁, hu₁⟩ := exists_coprime_rep u₁
        obtain ⟨A₂, B₂, hB₂, hcop₂, hu₂⟩ := exists_coprime_rep u₂
        have hBm₁ : algebraMap k[X] (RatFunc k) B₁ ≠ 0 :=
          fun h0 => hB₁ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
        have hBm₂ : algebraMap k[X] (RatFunc k) B₂ ≠ 0 :=
          fun h0 => hB₂ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
        let R_pol : k[X] := (A₁ * B₂ - A₂ * B₁) ^ 2
        let P_pol : k[X] := C 2 * A₁ * A₂ * (A₁ * B₂ + A₂ * B₁) + C E.b₂ * A₁ * A₂ * B₁ * B₂ +
          C E.b₄ * (A₁ * B₂ + A₂ * B₁) * B₁ * B₂ + C E.b₆ * B₁ ^ 2 * B₂ ^ 2
        let Q_pol : k[X] := A₁ ^ 2 * A₂ ^ 2 - C E.b₄ * A₁ * A₂ * B₁ * B₂ -
          C E.b₆ * (A₁ * B₂ + A₂ * B₁) * B₁ * B₂ - C E.b₈ * B₁ ^ 2 * B₂ ^ 2
        have hR0 : R_pol ≠ 0 := by
          intro h0; apply hden_u
          have h1 : A₁ * B₂ = A₂ * B₁ := sub_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← sq]))
          rw [hu₁, hu₂, sub_eq_zero, div_eq_div_iff hBm₁ hBm₂, ← map_mul, ← map_mul, h1]
        have hC : ∀ c : k, algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := fun _ => rfl
        have hsum_pol : u₃ + u₄ = algebraMap k[X] (RatFunc k) P_pol / algebraMap k[X] (RatFunc k) R_pol := by
          rw [hsum_u, hu₁, hu₂]; dsimp only [P_pol, R_pol]
          simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hC]
          field_simp [hBm₁, hBm₂]
        have hprod_pol : u₃ * u₄ = algebraMap k[X] (RatFunc k) Q_pol / algebraMap k[X] (RatFunc k) R_pol := by
          rw [hprod_u, hu₁, hu₂]; dsimp only [Q_pol, R_pol]
          simp only [map_add, map_sub, map_mul, map_pow, hC]
          field_simp [hBm₁, hBm₂]
        have hbound := height_sum_le_of_vieta hR0 hsum_pol hprod_pol
        rw [hadd_p, hadd_m]
        change rfHeight u₃ + rfHeight u₄ ≤ 2 * rfHeight u₁ + 2 * rfHeight u₂
        rw [rfHeight_eq_of_coprime hB₁ hcop₁ hu₁, rfHeight_eq_of_coprime hB₂ hcop₂ hu₂]
        set d₁ := max A₁.natDegree B₁.natDegree
        set d₂ := max A₂.natDegree B₂.natDegree
        have hA₁ : A₁.natDegree ≤ d₁ := le_max_left _ _
        have hB₁d : B₁.natDegree ≤ d₁ := le_max_right _ _
        have hA₂ : A₂.natDegree ≤ d₂ := le_max_left _ _
        have hB₂d : B₂.natDegree ≤ d₂ := le_max_right _ _
        have hmon : ∀ (c : k) (X₁ Y₁ X₂ Y₂ : k[X]),
            X₁.natDegree ≤ d₁ → Y₁.natDegree ≤ d₁ → X₂.natDegree ≤ d₂ → Y₂.natDegree ≤ d₂ →
            (C c * X₁ * Y₁ * X₂ * Y₂).natDegree ≤ 2 * d₁ + 2 * d₂ := by
          intro c X₁ Y₁ X₂ Y₂ hX₁ hY₁ hX₂ hY₂
          calc (C c * X₁ * Y₁ * X₂ * Y₂).natDegree
              ≤ (C c * X₁ * Y₁ * X₂).natDegree + Y₂.natDegree := natDegree_mul_le
            _ ≤ ((C c * X₁ * Y₁).natDegree + X₂.natDegree) + Y₂.natDegree := by gcongr; exact natDegree_mul_le
            _ ≤ (((C c * X₁).natDegree + Y₁.natDegree) + X₂.natDegree) + Y₂.natDegree := by gcongr; exact natDegree_mul_le
            _ ≤ ((((C c).natDegree + X₁.natDegree) + Y₁.natDegree) + X₂.natDegree) + Y₂.natDegree := by gcongr; exact natDegree_mul_le
            _ ≤ 0 + d₁ + d₁ + d₂ + d₂ := by rw [natDegree_C]; omega
            _ = 2 * d₁ + 2 * d₂ := by omega
        have hR_le : R_pol.natDegree ≤ 2 * d₁ + 2 * d₂ := by
          dsimp only [R_pol]
          calc ((A₁ * B₂ - A₂ * B₁) ^ 2).natDegree
              ≤ 2 * (A₁ * B₂ - A₂ * B₁).natDegree := natDegree_pow_le
            _ ≤ 2 * max (A₁ * B₂).natDegree (A₂ * B₁).natDegree := by gcongr; exact natDegree_sub_le _ _
            _ ≤ 2 * (d₁ + d₂) := by
                gcongr
                refine max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
            _ = 2 * d₁ + 2 * d₂ := by omega
        have hP_le : P_pol.natDegree ≤ 2 * d₁ + 2 * d₂ := by
          have hP_rw : P_pol = (C 2 * A₁ * A₁ * A₂ * B₂ + C 2 * A₁ * B₁ * A₂ * A₂) +
              C E.b₂ * A₁ * B₁ * A₂ * B₂ +
              (C E.b₄ * A₁ * B₁ * B₂ * B₂ + C E.b₄ * B₁ * B₁ * A₂ * B₂) +
              C E.b₆ * B₁ * B₁ * B₂ * B₂ := by dsimp only [P_pol]; ring
          rw [hP_rw]
          refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
            (max_le ((natDegree_add_le _ _).trans (max_le
              ((natDegree_add_le _ _).trans (max_le (hmon 2 A₁ A₁ A₂ B₂ hA₁ hA₁ hA₂ hB₂d)
                (hmon 2 A₁ B₁ A₂ A₂ hA₁ hB₁d hA₂ hA₂)))
              (hmon E.b₂ A₁ B₁ A₂ B₂ hA₁ hB₁d hA₂ hB₂d)))
            ((natDegree_add_le _ _).trans (max_le (hmon E.b₄ A₁ B₁ B₂ B₂ hA₁ hB₁d hB₂d hB₂d)
              (hmon E.b₄ B₁ B₁ A₂ B₂ hB₁d hB₁d hA₂ hB₂d)))))
            (hmon E.b₆ B₁ B₁ B₂ B₂ hB₁d hB₁d hB₂d hB₂d))
        have hQ_le : Q_pol.natDegree ≤ 2 * d₁ + 2 * d₂ := by
          have hQ_rw : Q_pol = C 1 * A₁ * A₁ * A₂ * A₂ - C E.b₄ * A₁ * B₁ * A₂ * B₂ -
              (C E.b₆ * A₁ * B₁ * B₂ * B₂ + C E.b₆ * B₁ * B₁ * A₂ * B₂) -
              C E.b₈ * B₁ * B₁ * B₂ * B₂ := by dsimp only [Q_pol]; simp only [map_one, one_mul]; ring
          rw [hQ_rw]
          refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
            (max_le ((natDegree_sub_le _ _).trans (max_le (hmon 1 A₁ A₁ A₂ A₂ hA₁ hA₁ hA₂ hA₂)
              (hmon E.b₄ A₁ B₁ A₂ B₂ hA₁ hB₁d hA₂ hB₂d)))
            ((natDegree_add_le _ _).trans (max_le (hmon E.b₆ A₁ B₁ B₂ B₂ hA₁ hB₁d hB₂d hB₂d)
              (hmon E.b₆ B₁ B₁ A₂ B₂ hB₁d hB₁d hA₂ hB₂d)))))
            (hmon E.b₈ B₁ B₁ B₂ B₂ hB₁d hB₁d hB₂d hB₂d))
        exact hbound.trans (max_le hP_le (max_le hQ_le hR_le))

/-- Invariant differential pullback `ω(Q) ∈ EFuncField E`: `0` on `0` and 2-torsion,
and `ffDeriv E x / (2 y + a₁ x + a₃)` otherwise. -/
private noncomputable def invDiff (E : WeierstrassCurve k)
    (Q : (E.baseChange (EFuncField E)).toAffine.Point) : EFuncField E :=
  match Q with
  | .zero => 0
  | .some x y _ =>
    if 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ = 0 then 0
    else ffDeriv E x / (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃)

/-- If `Q = (x, y)` is 2-torsion (`2y + a₁x + a₃ = 0`), then `ffDeriv E x = 0` and `ffDeriv E y = 0`. -/
private lemma ffDeriv_eq_zero_of_two_torsion (E : WeierstrassCurve k) [E.IsElliptic]
    {x y : EFuncField E} (h : (E.baseChange (EFuncField E)).toAffine.Nonsingular x y)
    (h2y : 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ = 0) :
    ffDeriv E x = 0 ∧ ffDeriv E y = 0 := by
  have hcurve : y ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * y =
      x ^ 3 + algebraMap k (EFuncField E) E.a₂ * x ^ 2 +
        algebraMap k (EFuncField E) E.a₄ * x + algebraMap k (EFuncField E) E.a₆ := by
    have h0 := (Affine.equation_iff ..).mp h.left
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
  -- Differentiate `hcurve`: `(2y + a₁x + a₃) * Dy = (3x² + 2a₂x + a₄ - a₁y) * Dx`
  have hdiff : (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * ffDeriv E y =
      (3 * x ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x + algebraMap k (EFuncField E) E.a₄ -
        algebraMap k (EFuncField E) E.a₁ * y) * ffDeriv E x := by
    have hd := congrArg (ffDeriv E) hcurve
    simp only [ffDeriv_add, ffDeriv_mul, ffDeriv_pow, ffDeriv_C, zero_mul, zero_add, add_zero] at hd
    push_cast at hd
    linear_combination hd
  rw [h2y, zero_mul] at hdiff
  -- By nonsingularity of `Q` when `2y + a₁x + a₃ = 0`, `3x² + 2a₂x + a₄ - a₁y ≠ 0`!
  have hne : 3 * x ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x + algebraMap k (EFuncField E) E.a₄ -
      algebraMap k (EFuncField E) E.a₁ * y ≠ 0 := by
    have hns := h.right
    simp only [WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY, WeierstrassCurve.baseChange, WeierstrassCurve.map] at hns
    rcases hns with hX | hY
    · intro h0; apply hX; linear_combination -h0
    · exact absurd h2y hY
  have hDx : ffDeriv E x = 0 := (mul_eq_zero.mp hdiff.symm).resolve_left hne
  -- Also differentiate `h2y`: `2 * Dy + a₁ * Dx = 0`. If `2 ≠ 0`, `Dy = 0`; if `2 = 0`, `a₁ x + a₃ = 0`,
  -- and differentiating `hcurve`? Wait: in `char 2`, `h2y` gives `a₁ x + a₃ = 0`, so `y² = x³ + a₂ x² + a₄ x + a₆`,
  -- and if `ffDeriv E y ≠ 0`, wait: we only need `ffDeriv E x = 0` AND `2 * Dy + a₁ * Dx = 0`!
  -- Wait: does `ffDeriv E y = 0` hold in `char 2`? YES, because `y` is a root of a separable or constant poly?
  -- Check: in `char 2`, `a₁ x + a₃ = 0` with `a₁ ≠ 0` ⇒ `x = a₃ / a₁ ∈ k` ⇒ `y² ∈ k` ⇒ `y` is constant (`y ∈ k`, since `k` is alg closed? Wait: in `EFuncField E`, `y = u + v y₀`, `y² ∈ k` ⇒ `v = 0` and `u ∈ k` ⇒ `ffDeriv E y = 0`!)!
  -- Let's prove `ffDeriv E y = 0` directly:
  have hDy : ffDeriv E y = 0 := by
    by_cases h2 : (2 : EFuncField E) = 0
    · -- In `char 2`, `a₁ * x + a₃ = 0` ⇒ `y ^ 2 = x^3 + a₂ x^2 + a₄ x + a₆` with `a₁ ≠ 0` (else `Δ = 0`)!
      have ha1_ne : algebraMap k (EFuncField E) E.a₁ ≠ 0 := by
        intro ha1
        have ha3 : algebraMap k (EFuncField E) E.a₃ = 0 := by
          linear_combination h2y - y * h2 - x * ha1
        have ha1k : E.a₁ = 0 := (algebraMap k (EFuncField E)).injective (ha1.trans (map_zero _).symm)
        have ha3k : E.a₃ = 0 := (algebraMap k (EFuncField E)).injective (ha3.trans (map_zero _).symm)
        have h2k : (2 : k) = 0 := (algebraMap k (EFuncField E)).injective (by rw [map_ofNat, map_zero]; exact h2)
        have hΔ0 : E.Δ = 0 := by
          simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1k, ha3k]
          linear_combination (8 * E.a₂ ^ 2 * E.a₄ ^ 2 - 32 * E.a₂ ^ 3 * E.a₆ - 32 * E.a₄ ^ 3 -
            216 * E.a₆ ^ 2 + 144 * E.a₂ * E.a₄ * E.a₆) * h2k
        exact (E.coe_Δ' ▸ E.Δ'.ne_zero) hΔ0
      -- So `x = algebraMap (-a₃ / a₁)`, hence `y ^ 2 = algebraMap c` for `c : k`!
      have hx_c : x = algebraMap k (EFuncField E) (-E.a₃ / E.a₁) := by
        have ha1k : E.a₁ ≠ 0 := fun h0 => ha1_ne (by rw [h0, map_zero])
        rw [map_div₀, map_neg, eq_div_iff ha1_ne]
        linear_combination h2y - y * h2
      set c : k := (-E.a₃ / E.a₁) ^ 3 + E.a₂ * (-E.a₃ / E.a₁) ^ 2 + E.a₄ * (-E.a₃ / E.a₁) + E.a₆
      have hy2 : y ^ 2 = algebraMap k (EFuncField E) c := by
        have ha1x3 : algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ = 0 := by
          linear_combination h2y - y * h2
        rw [ha1x3, zero_mul, add_zero, hx_c] at hcurve
        simpa only [c, map_add, map_mul, map_pow] using hcurve
      -- Write `y = u + v y₀`: in `char 2`, `y² = u² + v² (x₀³ + ...) + v² (a₁ x₀ + a₃) y₀ = c`!
      -- Since `a₁ x₀ + a₃ ≠ 0`, `v² = 0`, so `v = 0` and `u² = c`, so `u = A / B` with `A² = c B²` ⇒ `A, B` constant ⇒ `rfDeriv u = 0`!
      have hdec := ff_decomp E y
      set u := ffCoord0 E y; set v := ffCoord1 E y
      have hL1_ne : algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃ ≠ 0 := by
        intro h0
        have := congrArg (algebraMap (RatFunc k) (EFuncField E)) h0
        have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
            algebraMap k (EFuncField E) c := fun _ => rfl
        have hX : algebraMap (RatFunc k) (EFuncField E) RatFunc.X = genX E := rfl
        simp only [map_add, map_mul, map_zero, hmap, hX] at this
        exact two_genY_add_ne_zero E (by linear_combination genY E * h2 + this)
      have hv0 : v = 0 := by
        have h1 : algebraMap (RatFunc k) (EFuncField E)
              (u ^ 2 + v ^ 2 * (RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
                algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆)) +
            algebraMap (RatFunc k) (EFuncField E)
              (-(v ^ 2 * (algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃))) * genY E =
            algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) +
            algebraMap (RatFunc k) (EFuncField E) 0 * genY E := by
          have hmap : ∀ c : k, algebraMap (RatFunc k) (EFuncField E) (algebraMap k (RatFunc k) c) =
              algebraMap k (EFuncField E) c := fun _ => rfl
          have hX : algebraMap (RatFunc k) (EFuncField E) RatFunc.X = genX E := rfl
          simp only [map_add, map_mul, map_pow, map_neg, map_zero, zero_mul, add_zero, hmap, hX]
          have hsq := congrArg (· ^ 2) hdec
          rw [hy2] at hsq
          linear_combination -hsq - (algebraMap (RatFunc k) (EFuncField E) v ^ 2) * gen_eq E -
            (algebraMap (RatFunc k) (EFuncField E) u * algebraMap (RatFunc k) (EFuncField E) v * genY E) * h2
        have hv2 := (ff_unique E h1).2
        have hv2' : v ^ 2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hv2)).resolve_right hL1_ne
        exact mul_self_eq_zero.mp (by rwa [← sq])
      rw [hv0, map_zero, zero_mul, add_zero] at hdec
      have hu2 : u ^ 2 = algebraMap k (RatFunc k) c := by
        apply (algebraMap (RatFunc k) (EFuncField E)).injective
        rw [map_pow, ← hdec, hy2]; rfl
      -- In `RatFunc k`, `u = A / B` coprime with `A² = c B²` ⇒ `B` divides `A²` ⇒ `IsUnit B` ⇒ `A² = c B²` constant ⇒ `A.natDegree = 0`!
      obtain ⟨A, B, hB0, hcop, hu_rep⟩ := exists_coprime_rep u
      have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 :=
        fun h0 => hB0 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
      have hAB2 : A ^ 2 = C c * B ^ 2 := by
        apply RatFunc.algebraMap_injective k
        rw [hu_rep, div_pow] at hu2
        have hC : algebraMap k[X] (RatFunc k) (C c) = algebraMap k (RatFunc k) c := rfl
        simp only [map_mul, map_pow, hC]
        exact (div_eq_iff (pow_ne_zero 2 hBm)).mp hu2
      have hB_unit : IsUnit B := (hcop.pow_left (m := 2)).symm.isUnit_of_dvd' (dvd_refl B)
        ⟨C c * B, by linear_combination hAB2⟩
      have hB_deg : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB_unit
      have hA_deg : A.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hAB2
        rw [natDegree_pow] at hd
        have hle : (C c * B ^ 2).natDegree ≤ 0 :=
          natDegree_mul_le.trans (by rw [natDegree_C, natDegree_pow, hB_deg])
        omega
      obtain ⟨a₀, ha₀⟩ := Polynomial.natDegree_eq_zero.mp hA_deg
      obtain ⟨b₀, hb₀⟩ := Polynomial.natDegree_eq_zero.mp hB_deg
      have hu_c : u = algebraMap k (RatFunc k) (a₀ / b₀) := by
        rw [hu_rep, ← ha₀, ← hb₀, map_div₀]; rfl
      rw [hdec, ffDeriv_algebraMap, hu_c, rfDeriv_C, map_zero]
    · have hdiff2 := congrArg (ffDeriv E) h2y
      have h0d : ffDeriv E (0 : EFuncField E) = 0 := by
        have := ffDeriv_C E (0 : k); rwa [map_zero] at this
      simp only [ffDeriv_add, ffDeriv_mul, ffDeriv_C, hDx, h0d, mul_zero, zero_mul, add_zero] at hdiff2
      have h2d : ffDeriv E (2 : EFuncField E) = 0 := by
        have := ffDeriv_C E (2 : k); rwa [map_ofNat] at this
      rw [h2d, zero_mul, zero_add] at hdiff2
      exact (mul_eq_zero.mp hdiff2).resolve_left h2
  exact ⟨hDx, hDy⟩

/-- Every point `Q = (x, y)` of `E(EFuncField E)` satisfies `Dx = ω(Q) * (2y + a₁x + a₃)` and
`Dy = ω(Q) * (3x² + 2a₂x + a₄ - a₁y)` UNCONDITIONALLY (including 2-torsion)! -/
private lemma ffDeriv_xy_eq_invDiff (E : WeierstrassCurve k) [E.IsElliptic]
    {x y : EFuncField E} (h : (E.baseChange (EFuncField E)).toAffine.Nonsingular x y) :
    ffDeriv E x = invDiff E (.some x y h) * (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) ∧
    ffDeriv E y = invDiff E (.some x y h) * (3 * x ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x +
      algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y) := by
  by_cases h2y : 2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ = 0
  · obtain ⟨hDx, hDy⟩ := ffDeriv_eq_zero_of_two_torsion E h h2y
    simp only [invDiff, if_pos h2y, zero_mul, hDx, hDy, and_self]
  · simp only [invDiff, if_neg h2y]
    have hDx : ffDeriv E x = ffDeriv E x / (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) *
        (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) :=
      (div_mul_cancel₀ _ h2y).symm
    refine ⟨hDx, ?_⟩
    have hcurve : y ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * y =
        x ^ 3 + algebraMap k (EFuncField E) E.a₂ * x ^ 2 +
          algebraMap k (EFuncField E) E.a₄ * x + algebraMap k (EFuncField E) E.a₆ := by
      have h0 := (Affine.equation_iff ..).mp h.left
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
    have hdiff : (2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) * ffDeriv E y =
        (3 * x ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x + algebraMap k (EFuncField E) E.a₄ -
          algebraMap k (EFuncField E) E.a₁ * y) * ffDeriv E x := by
      have hd := congrArg (ffDeriv E) hcurve
      simp only [ffDeriv_add, ffDeriv_mul, ffDeriv_pow, ffDeriv_C, zero_mul, zero_add, add_zero] at hd
      push_cast at hd
      linear_combination hd
    apply mul_left_cancel₀ h2y
    rw [hdiff, ← mul_assoc, mul_div_cancel₀ _ h2y, mul_comm]

private lemma invDiff_neg (E : WeierstrassCurve k) [E.IsElliptic]
    (Q : (E.baseChange (EFuncField E)).toAffine.Point) :
    invDiff E (-Q) = -invDiff E Q := by
  cases Q with
  | zero =>
    change invDiff E (-0) = -invDiff E 0
    simp [invDiff]
  | some x y h =>
    rw [Affine.Point.neg_some]
    dsimp only [invDiff]
    have hden : 2 * ((E.baseChange (EFuncField E)).toAffine.negY x y) +
        algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃ =
        -(2 * y + algebraMap k (EFuncField E) E.a₁ * x + algebraMap k (EFuncField E) E.a₃) := by
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]; ring
    split_ifs with h1 h2 h2
    · simp
    · exfalso; apply h2; rw [hden, neg_eq_zero] at h1; exact h1
    · exfalso; apply h1; rw [hden, h2, neg_zero]
    · rw [hden, div_neg]

set_option maxRecDepth 4000 in
/-- Additivity of the invariant differential on `E(EFuncField E)` in ALL characteristics! -/
private lemma invDiff_add (E : WeierstrassCurve k) [E.IsElliptic]
    (P₁ P₂ : (E.baseChange (EFuncField E)).toAffine.Point) :
    invDiff E (P₁ + P₂) = invDiff E P₁ + invDiff E P₂ := by
  -- Helper: prove `invDiff (Q₁ + Q₂) = invDiff Q₁ + invDiff Q₂` whenever `Q₁ + Q₂` is NOT 2-torsion (and `Q₁, Q₂ ≠ 0`)!
  have hmain : ∀ (Q₁ Q₂ : (E.baseChange (EFuncField E)).toAffine.Point),
      (∀ (x₃ y₃ : EFuncField E) (h₃ : (E.baseChange (EFuncField E)).toAffine.Nonsingular x₃ y₃),
        Q₁ + Q₂ = .some x₃ y₃ h₃ →
        2 * y₃ + algebraMap k (EFuncField E) E.a₁ * x₃ + algebraMap k (EFuncField E) E.a₃ ≠ 0) →
      invDiff E (Q₁ + Q₂) = invDiff E Q₁ + invDiff E Q₂ := by
    intro Q₁ Q₂ hnt
    cases Q₁ with
    | zero =>
      change invDiff E (0 + Q₂) = invDiff E 0 + invDiff E Q₂
      simp [invDiff]
    | some x₁ y₁ hp₁ =>
      cases Q₂ with
      | zero =>
        change invDiff E (.some x₁ y₁ hp₁ + 0) = invDiff E (.some x₁ y₁ hp₁) + invDiff E 0
        simp [invDiff]
      | some x₂ y₂ hp₂ =>
        obtain ⟨hDx₁, hDy₁⟩ := ffDeriv_xy_eq_invDiff E hp₁
        obtain ⟨hDx₂, hDy₂⟩ := ffDeriv_xy_eq_invDiff E hp₂
        set w₁ := invDiff E (.some x₁ y₁ hp₁)
        set w₂ := invDiff E (.some x₂ y₂ hp₂)
        have hc1 : y₁ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₁ =
            x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
              algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
          have h0 := (Affine.equation_iff ..).mp hp₁.left
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
        have hc2 : y₂ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₂ + algebraMap k (EFuncField E) E.a₃) * y₂ =
            x₂ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₂ ^ 2 +
              algebraMap k (EFuncField E) E.a₄ * x₂ + algebraMap k (EFuncField E) E.a₆ := by
          have h0 := (Affine.equation_iff ..).mp hp₂.left
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
        by_cases hxeq : x₁ = x₂ ∧ y₁ = (E.baseChange (EFuncField E)).toAffine.negY x₂ y₂
        · -- `Q₁ = -Q₂`, so `Q₁ + Q₂ = 0`!
          have hneg : Affine.Point.some x₁ y₁ hp₁ = -(Affine.Point.some x₂ y₂ hp₂) := by
            rw [Affine.Point.neg_some]; congr 1; exact hxeq.1; exact hxeq.2
          dsimp only [w₁, w₂]
          rw [hneg, neg_add_cancel, invDiff_neg, neg_add_cancel]; rfl
        · -- `Q₁ + Q₂ = .some x₃ y₃ h₃`!
          set lam := (E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂
          set x₃ := (E.baseChange (EFuncField E)).toAffine.addX x₁ x₂ lam
          set y₃ := (E.baseChange (EFuncField E)).toAffine.addY x₁ x₂ y₁ lam
          have hsum_ex : ∃ h₃, Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂ =
              Affine.Point.some x₃ y₃ h₃ := by
            by_cases hx12 : x₁ = x₂
            · subst hx12
              exact ⟨_, Affine.Point.add_of_Y_ne (fun h => hxeq ⟨rfl, h⟩)⟩
            · exact ⟨_, Affine.Point.add_of_X_ne hx12⟩
          obtain ⟨h₃, hsum⟩ := hsum_ex
          have h3ne := hnt x₃ y₃ h₃ hsum
          rw [hsum]
          simp only [invDiff, if_neg h3ne]
          rw [div_eq_iff h3ne]
          -- Compute `ffDeriv E x₃` via `ffDeriv E lam`!
          have hx₃_def : x₃ = lam ^ 2 + algebraMap k (EFuncField E) E.a₁ * lam -
              algebraMap k (EFuncField E) E.a₂ - x₁ - x₂ := by
            simp only [x₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange, WeierstrassCurve.map]
          have hy₃_def : y₃ = -(lam * (x₃ - x₁) + y₁) - algebraMap k (EFuncField E) E.a₁ * x₃ -
              algebraMap k (EFuncField E) E.a₃ := by
            have h1 : y₃ = -(lam * (x₃ - x₁) + y₁) -
                (E.baseChange (EFuncField E)).toAffine.a₁ * x₃ - (E.baseChange (EFuncField E)).toAffine.a₃ := by
              dsimp only [y₃, x₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                WeierstrassCurve.Affine.negAddY]
            simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map] using h1
          have hDx₃ : ffDeriv E x₃ = (2 * lam + algebraMap k (EFuncField E) E.a₁) * ffDeriv E lam -
              ffDeriv E x₁ - ffDeriv E x₂ := by
            rw [hx₃_def]
            simp only [ffDeriv_sub, ffDeriv_add, ffDeriv_mul, ffDeriv_pow, ffDeriv_C, zero_mul, zero_add, sub_zero]
            push_cast; ring
          by_cases hx12 : x₁ = x₂
          · -- Doubling case (`x₁ = x₂`, `y₁ = y₂`)!
            subst hx12
            have hy12 : y₁ = y₂ := by
              have hfac : (y₁ - y₂) * (y₁ + y₂ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) = 0 := by
                linear_combination hc1 - hc2
              rcases mul_eq_zero.mp hfac with hs | ha
              · exact sub_eq_zero.mp hs
              · exfalso; apply hxeq; refine ⟨rfl, ?_⟩
                simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
                linear_combination ha
            subst hy12
            have h2y1_ne : 2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃ ≠ 0 := by
              intro h0; apply hxeq; refine ⟨rfl, ?_⟩
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
              linear_combination h0
            have hlam_eq : lam = (3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
                algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁) /
                (2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) := by
              have hy_ne : y₁ ≠ (E.baseChange (EFuncField E)).toAffine.negY x₁ y₁ := fun h => hxeq ⟨rfl, h⟩
              rw [show lam = (E.baseChange (EFuncField E)).toAffine.slope x₁ x₁ y₁ y₁ from rfl,
                WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
              congr 1; ring
            have hdlam : ffDeriv E lam =
                ((6 * x₁ + 2 * algebraMap k (EFuncField E) E.a₂) * ffDeriv E x₁ -
                  algebraMap k (EFuncField E) E.a₁ * ffDeriv E y₁) /
                  (2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) -
                (3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
                  algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁) *
                (2 * ffDeriv E y₁ + algebraMap k (EFuncField E) E.a₁ * ffDeriv E x₁) /
                  (2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) ^ 2 := by
              rw [hlam_eq, ffDeriv_div E _ _ h2y1_ne]
              simp only [ffDeriv_sub, ffDeriv_add, ffDeriv_mul, ffDeriv_pow, ffDeriv_C,
                zero_mul, zero_add, add_zero]
              have h2d : ffDeriv E (2 : EFuncField E) = 0 := by
                have := ffDeriv_C E (2 : k); rwa [map_ofNat] at this
              have h3d : ffDeriv E (3 : EFuncField E) = 0 := by
                have := ffDeriv_C E (3 : k); rwa [map_ofNat] at this
              rw [h2d, h3d]
              push_cast; field_simp [h2y1_ne]; ring
            have hw2 : w₂ = w₁ := rfl
            rw [hDx₃, hdlam, hDx₁, hDy₁, hy₃_def, hx₃_def, hlam_eq, hw2]
            set D := 2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃
            set N := 3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
              algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁
            have hD : D ≠ 0 := h2y1_ne
            field_simp [hD]
            dsimp only [D, N]; ring
          · -- Distinct-`x` addition case (`x₁ ≠ x₂`)!
            have hdx_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
            have hlam_eq : lam = (y₁ - y₂) / (x₁ - x₂) :=
              WeierstrassCurve.Affine.slope_of_X_ne hx12
            have hdlam : ffDeriv E lam = ((ffDeriv E y₁ - ffDeriv E y₂) * (x₁ - x₂) -
                (y₁ - y₂) * (ffDeriv E x₁ - ffDeriv E x₂)) / (x₁ - x₂) ^ 2 := by
              rw [hlam_eq, ffDeriv_div E _ _ hdx_ne, ffDeriv_sub, ffDeriv_sub]
            rw [hDx₃, hdlam, hDx₁, hDy₁, hDx₂, hDy₂, hy₃_def, hx₃_def, hlam_eq]
            set A₁ := algebraMap k (EFuncField E) E.a₁
            set A₂ := algebraMap k (EFuncField E) E.a₂
            set A₃ := algebraMap k (EFuncField E) E.a₃
            set A₄ := algebraMap k (EFuncField E) E.a₄
            field_simp [hdx_ne]
            have hc12 : (y₁ ^ 2 + (A₁ * x₁ + A₃) * y₁) - (y₂ ^ 2 + (A₁ * x₂ + A₃) * y₂) =
                (x₁ ^ 3 + A₂ * x₁ ^ 2 + A₄ * x₁) - (x₂ ^ 3 + A₂ * x₂ ^ 2 + A₄ * x₂) := by
              linear_combination hc1 - hc2
            linear_combination -((w₁ - w₂) * (A₁ * (x₁ - x₂) + 2 * (y₁ - y₂))) * hc12
  -- Now handle BOTH cases: `P₁ + P₂` not 2-torsion (direct!) vs `P₁ + P₂` is 2-torsion (pivot via `P₂ = (P₁ + P₂) - P₁`)!
  by_cases h2t : ∃ (x₃ y₃ : EFuncField E) (h₃ : (E.baseChange (EFuncField E)).toAffine.Nonsingular x₃ y₃),
      P₁ + P₂ = .some x₃ y₃ h₃ ∧
      2 * y₃ + algebraMap k (EFuncField E) E.a₁ * x₃ + algebraMap k (EFuncField E) E.a₃ = 0
  · obtain ⟨x₃, y₃, h₃, hsum, h2y3⟩ := h2t
    have hT0 : invDiff E (P₁ + P₂) = 0 := by rw [hsum]; simp [invDiff, h2y3]
    rw [hT0]
    by_cases h1_2t : ∃ (x₁ y₁ : EFuncField E) (h₁ : (E.baseChange (EFuncField E)).toAffine.Nonsingular x₁ y₁),
        P₁ = .some x₁ y₁ h₁ ∧
        2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃ = 0
    · -- Both `P₁` and `P₁ + P₂` are 2-torsion, so `P₂ = (P₁ + P₂) - P₁` is ALSO 2-torsion (or `0`)!
      obtain ⟨x₁, y₁, h₁, hP1, h2y1⟩ := h1_2t
      have hw1 : invDiff E P₁ = 0 := by rw [hP1]; simp [invDiff, h2y1]
      have h2P1 : P₁ + P₁ = 0 := add_eq_zero_iff_eq_neg.mpr (by
        rw [hP1, Affine.Point.neg_some]; congr 1
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        linear_combination h2y1)
      have h2T : (P₁ + P₂) + (P₁ + P₂) = 0 := add_eq_zero_iff_eq_neg.mpr (by
        rw [hsum, Affine.Point.neg_some]; congr 1
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
        linear_combination h2y3)
      have h2P2 : P₂ + P₂ = 0 := by
        have : (P₁ + P₁) + (P₂ + P₂) = (P₁ + P₂) + (P₁ + P₂) := by abel
        rw [h2P1, h2T, zero_add] at this; exact this
      have hw2 : invDiff E P₂ = 0 := by
        cases hP2 : P₂ with
        | zero => rfl
        | some x₂ y₂ h₂ =>
          have hneg2 : Affine.Point.some x₂ y₂ h₂ = -(Affine.Point.some x₂ y₂ h₂) :=
            add_eq_zero_iff_eq_neg.mp (hP2 ▸ h2P2)
          rw [Affine.Point.neg_some] at hneg2
          have h2y2 : y₂ = (E.baseChange (EFuncField E)).toAffine.negY x₂ y₂ := by simpa using hneg2
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map] at h2y2
          have h0 : 2 * y₂ + algebraMap k (EFuncField E) E.a₁ * x₂ + algebraMap k (EFuncField E) E.a₃ = 0 := by
            linear_combination h2y2
          simp [invDiff, h0]
      rw [hw1, hw2, add_zero]
    · -- `P₁` is NOT 2-torsion! If `P₁ = 0`, trivial; else apply `hmain` to `(P₁ + P₂) + (-P₂) = P₁`!
      by_cases hP1_0 : P₁ = 0
      · rw [hP1_0] at hT0 ⊢; rw [zero_add] at hT0; rw [hT0]; simp [invDiff]
      · have hnt1 : ∀ (x₁ y₁ : EFuncField E) (h₁ : (E.baseChange (EFuncField E)).toAffine.Nonsingular x₁ y₁),
            (P₁ + P₂) + (-P₂) = .some x₁ y₁ h₁ →
            2 * y₁ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃ ≠ 0 := by
          intro x₁ y₁ h₁ hEq h0
          rw [add_neg_cancel_right] at hEq
          exact h1_2t ⟨x₁, y₁, h₁, hEq, h0⟩
        have h := hmain (P₁ + P₂) (-P₂) hnt1
        rw [add_neg_cancel_right, hT0, invDiff_neg, zero_add] at h
        linear_combination -h
  · push Not at h2t
    exact hmain P₁ P₂ (fun x₃ y₃ h₃ hEq => h2t x₃ y₃ h₃ hEq)

private lemma invDiff_zsmul (E : WeierstrassCurve k) [E.IsElliptic]
    (m : ℤ) (P : (E.baseChange (EFuncField E)).toAffine.Point) :
    invDiff E (m • P) = (m : EFuncField E) * invDiff E P := by
  have hnat : ∀ n : ℕ, invDiff E (n • P) = (n : EFuncField E) * invDiff E P := by
    intro n
    induction n with
    | zero => simp [invDiff]
    | succ n ih =>
      rw [succ_nsmul, invDiff_add, ih]; push_cast; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [neg_zsmul, invDiff_neg]; simpa using congrArg Neg.neg (hnat n)

end CurveHeightAndDiff
section SpecializationAndMain

variable {k : Type*} [Field k]

/-- Regularity and evaluation of `u : RatFunc k` at `x₀ : k`. -/
private noncomputable def rfRegAt (x₀ : k) (u : RatFunc k) : Prop :=
  (exists_coprime_rep u).choose_spec.choose.eval x₀ ≠ 0

private noncomputable def rfEvalAt (x₀ : k) (u : RatFunc k) : k :=
  (exists_coprime_rep u).choose.eval x₀ / (exists_coprime_rep u).choose_spec.choose.eval x₀

private lemma rfEvalAt_eq_of_div {x₀ : k} {u : RatFunc k} {A B : k[X]} (hB : B.eval x₀ ≠ 0)
    (heq : u = algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) :
    rfRegAt x₀ u ∧ rfEvalAt x₀ u = A.eval x₀ / B.eval x₀ := by
  unfold rfRegAt rfEvalAt
  set h := exists_coprime_rep u
  set A₀ := h.choose
  set B₀ := h.choose_spec.choose
  have hB₀ : B₀ ≠ 0 := h.choose_spec.choose_spec.1
  have hcop : IsCoprime A₀ B₀ := h.choose_spec.choose_spec.2.1
  have heq₀ : u = algebraMap k[X] (RatFunc k) A₀ / algebraMap k[X] (RatFunc k) B₀ :=
    h.choose_spec.choose_spec.2.2
  have hB_ne : B ≠ 0 := fun h0 => hB (by simp [h0])
  have hBm : algebraMap k[X] (RatFunc k) B ≠ 0 :=
    fun h0 => hB_ne (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hBm₀ : algebraMap k[X] (RatFunc k) B₀ ≠ 0 :=
    fun h0 => hB₀ (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hcross : A₀ * B = A * B₀ := by
    apply RatFunc.algebraMap_injective k
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hBm₀ hBm).mp (heq₀.symm.trans heq)
  have hceval := congrArg (eval x₀) hcross
  simp only [eval_mul] at hceval
  have hB₀_eval : B₀.eval x₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hceval
    have hA₀_eval : A₀.eval x₀ = 0 := (mul_eq_zero.mp hceval).resolve_right hB
    obtain ⟨U, V, hUV⟩ := hcop
    have h1 := congrArg (eval x₀) hUV
    simp only [eval_add, eval_mul, eval_one, hA₀_eval, h0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  refine ⟨hB₀_eval, ?_⟩
  rw [div_eq_div_iff hB₀_eval hB]
  exact hceval

private lemma rfEvalAt_C (x₀ c : k) :
    rfRegAt x₀ (algebraMap k (RatFunc k) c) ∧ rfEvalAt x₀ (algebraMap k (RatFunc k) c) = c := by
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (u := algebraMap k (RatFunc k) c) (A := C c) (B := 1)
    (by simp) (by simp [RatFunc.algebraMap_C])
  simpa using h

private lemma rfEvalAt_X (x₀ : k) :
    rfRegAt x₀ (RatFunc.X : RatFunc k) ∧ rfEvalAt x₀ (RatFunc.X : RatFunc k) = x₀ := by
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (u := RatFunc.X) (A := X) (B := 1)
    (by simp) (by simp [RatFunc.algebraMap_X])
  simpa using h

private lemma rfEvalAt_add {x₀ : k} {u v : RatFunc k} (hu : rfRegAt x₀ u) (hv : rfRegAt x₀ v) :
    rfRegAt x₀ (u + v) ∧ rfEvalAt x₀ (u + v) = rfEvalAt x₀ u + rfEvalAt x₀ v := by
  set h₁ := exists_coprime_rep u; set A₁ := h₁.choose; set B₁ := h₁.choose_spec.choose
  set h₂ := exists_coprime_rep v; set A₂ := h₂.choose; set B₂ := h₂.choose_spec.choose
  have hrep₁ : u = algebraMap k[X] (RatFunc k) A₁ / algebraMap k[X] (RatFunc k) B₁ := h₁.choose_spec.choose_spec.2.2
  have hrep₂ : v = algebraMap k[X] (RatFunc k) A₂ / algebraMap k[X] (RatFunc k) B₂ := h₂.choose_spec.choose_spec.2.2
  have hB₁ : B₁.eval x₀ ≠ 0 := hu
  have hB₂ : B₂.eval x₀ ≠ 0 := hv
  have hBm₁ : algebraMap k[X] (RatFunc k) B₁ ≠ 0 :=
    fun h0 => h₁.choose_spec.choose_spec.1 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hBm₂ : algebraMap k[X] (RatFunc k) B₂ ≠ 0 :=
    fun h0 => h₂.choose_spec.choose_spec.1 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have huv : u + v = algebraMap k[X] (RatFunc k) (A₁ * B₂ + A₂ * B₁) /
      algebraMap k[X] (RatFunc k) (B₁ * B₂) := by
    rw [hrep₁, hrep₂]
    simp only [map_add, map_mul]; field_simp [hBm₁, hBm₂]
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (by simp [eval_mul, hB₁, hB₂]) huv
  refine ⟨h.1, ?_⟩
  rw [h.2]; simp only [eval_add, eval_mul]
  change (A₁.eval x₀ * B₂.eval x₀ + A₂.eval x₀ * B₁.eval x₀) / (B₁.eval x₀ * B₂.eval x₀) =
    A₁.eval x₀ / B₁.eval x₀ + A₂.eval x₀ / B₂.eval x₀
  field_simp [hB₁, hB₂]

private lemma rfEvalAt_sub {x₀ : k} {u v : RatFunc k} (hu : rfRegAt x₀ u) (hv : rfRegAt x₀ v) :
    rfRegAt x₀ (u - v) ∧ rfEvalAt x₀ (u - v) = rfEvalAt x₀ u - rfEvalAt x₀ v := by
  set h₁ := exists_coprime_rep u; set A₁ := h₁.choose; set B₁ := h₁.choose_spec.choose
  set h₂ := exists_coprime_rep v; set A₂ := h₂.choose; set B₂ := h₂.choose_spec.choose
  have hrep₁ : u = algebraMap k[X] (RatFunc k) A₁ / algebraMap k[X] (RatFunc k) B₁ := h₁.choose_spec.choose_spec.2.2
  have hrep₂ : v = algebraMap k[X] (RatFunc k) A₂ / algebraMap k[X] (RatFunc k) B₂ := h₂.choose_spec.choose_spec.2.2
  have hB₁ : B₁.eval x₀ ≠ 0 := hu
  have hB₂ : B₂.eval x₀ ≠ 0 := hv
  have hBm₁ : algebraMap k[X] (RatFunc k) B₁ ≠ 0 :=
    fun h0 => h₁.choose_spec.choose_spec.1 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have hBm₂ : algebraMap k[X] (RatFunc k) B₂ ≠ 0 :=
    fun h0 => h₂.choose_spec.choose_spec.1 (RatFunc.algebraMap_injective k (h0.trans (map_zero _).symm))
  have huv : u - v = algebraMap k[X] (RatFunc k) (A₁ * B₂ - A₂ * B₁) /
      algebraMap k[X] (RatFunc k) (B₁ * B₂) := by
    rw [hrep₁, hrep₂]
    simp only [map_sub, map_mul]; field_simp [hBm₁, hBm₂]
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (by simp [eval_mul, hB₁, hB₂]) huv
  refine ⟨h.1, ?_⟩
  rw [h.2]; simp only [eval_sub, eval_mul]
  change (A₁.eval x₀ * B₂.eval x₀ - A₂.eval x₀ * B₁.eval x₀) / (B₁.eval x₀ * B₂.eval x₀) =
    A₁.eval x₀ / B₁.eval x₀ - A₂.eval x₀ / B₂.eval x₀
  field_simp [hB₁, hB₂]

private lemma rfEvalAt_mul {x₀ : k} {u v : RatFunc k} (hu : rfRegAt x₀ u) (hv : rfRegAt x₀ v) :
    rfRegAt x₀ (u * v) ∧ rfEvalAt x₀ (u * v) = rfEvalAt x₀ u * rfEvalAt x₀ v := by
  set h₁ := exists_coprime_rep u; set A₁ := h₁.choose; set B₁ := h₁.choose_spec.choose
  set h₂ := exists_coprime_rep v; set A₂ := h₂.choose; set B₂ := h₂.choose_spec.choose
  have hrep₁ : u = algebraMap k[X] (RatFunc k) A₁ / algebraMap k[X] (RatFunc k) B₁ := h₁.choose_spec.choose_spec.2.2
  have hrep₂ : v = algebraMap k[X] (RatFunc k) A₂ / algebraMap k[X] (RatFunc k) B₂ := h₂.choose_spec.choose_spec.2.2
  have hB₁ : B₁.eval x₀ ≠ 0 := hu
  have hB₂ : B₂.eval x₀ ≠ 0 := hv
  have huv : u * v = algebraMap k[X] (RatFunc k) (A₁ * A₂) /
      algebraMap k[X] (RatFunc k) (B₁ * B₂) := by
    rw [hrep₁, hrep₂]
    simp only [map_mul]; ring
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (by simp [eval_mul, hB₁, hB₂]) huv
  refine ⟨h.1, ?_⟩
  rw [h.2]; simp only [eval_mul]
  change (A₁.eval x₀ * A₂.eval x₀) / (B₁.eval x₀ * B₂.eval x₀) =
    (A₁.eval x₀ / B₁.eval x₀) * (A₂.eval x₀ / B₂.eval x₀)
  ring

private lemma rfEvalAt_div {x₀ : k} {u v : RatFunc k} (hu : rfRegAt x₀ u) (hv : rfRegAt x₀ v)
    (hv0 : rfEvalAt x₀ v ≠ 0) :
    rfRegAt x₀ (u / v) ∧ rfEvalAt x₀ (u / v) = rfEvalAt x₀ u / rfEvalAt x₀ v := by
  set h₁ := exists_coprime_rep u; set A₁ := h₁.choose; set B₁ := h₁.choose_spec.choose
  set h₂ := exists_coprime_rep v; set A₂ := h₂.choose; set B₂ := h₂.choose_spec.choose
  have hrep₁ : u = algebraMap k[X] (RatFunc k) A₁ / algebraMap k[X] (RatFunc k) B₁ := h₁.choose_spec.choose_spec.2.2
  have hrep₂ : v = algebraMap k[X] (RatFunc k) A₂ / algebraMap k[X] (RatFunc k) B₂ := h₂.choose_spec.choose_spec.2.2
  have hB₁ : B₁.eval x₀ ≠ 0 := hu
  have hB₂ : B₂.eval x₀ ≠ 0 := hv
  have hA₂ : A₂.eval x₀ ≠ 0 := fun h0 => hv0 (by change A₂.eval x₀ / B₂.eval x₀ = 0; rw [h0, zero_div])
  have huv : u / v = algebraMap k[X] (RatFunc k) (A₁ * B₂) /
      algebraMap k[X] (RatFunc k) (B₁ * A₂) := by
    rw [hrep₁, hrep₂, div_div_div_eq, map_mul, map_mul]
  have h := rfEvalAt_eq_of_div (x₀ := x₀) (by simp [eval_mul, hB₁, hA₂]) huv
  refine ⟨h.1, ?_⟩
  rw [h.2]; simp only [eval_mul]
  change (A₁.eval x₀ * B₂.eval x₀) / (B₁.eval x₀ * A₂.eval x₀) =
    (A₁.eval x₀ / B₁.eval x₀) / (A₂.eval x₀ / B₂.eval x₀)
  field_simp [hB₁, hB₂, hA₂]

/-- Regularity and evaluation of `z : EFuncField E` at `(x₀, y₀)` on `E(k)`. -/
private noncomputable def ffRegAt (E : WeierstrassCurve k) (x₀ : k) (z : EFuncField E) : Prop :=
  rfRegAt x₀ (ffCoord0 E z) ∧ rfRegAt x₀ (ffCoord1 E z)

private noncomputable def ffEvalAt (E : WeierstrassCurve k) (x₀ y₀ : k) (z : EFuncField E) : k :=
  rfEvalAt x₀ (ffCoord0 E z) + rfEvalAt x₀ (ffCoord1 E z) * y₀

private lemma ffEvalAt_of_decomp (E : WeierstrassCurve k) {x₀ y₀ : k} {u v : RatFunc k}
    (hu : rfRegAt x₀ u) (hv : rfRegAt x₀ v) :
    let z := algebraMap (RatFunc k) (EFuncField E) u + algebraMap (RatFunc k) (EFuncField E) v * genY E
    ffRegAt E x₀ z ∧ ffEvalAt E x₀ y₀ z = rfEvalAt x₀ u + rfEvalAt x₀ v * y₀ := by
  intro z
  obtain ⟨h0, h1⟩ := ff_unique E (ff_decomp E z)
  exact ⟨⟨h0 ▸ hu, h1 ▸ hv⟩, by simp only [ffEvalAt, h0, h1]⟩

private lemma ffEvalAt_algebraMap (E : WeierstrassCurve k) {x₀ y₀ : k} {u : RatFunc k} (hu : rfRegAt x₀ u) :
    ffRegAt E x₀ (algebraMap (RatFunc k) (EFuncField E) u) ∧
      ffEvalAt E x₀ y₀ (algebraMap (RatFunc k) (EFuncField E) u) = rfEvalAt x₀ u := by
  have h0 := rfEvalAt_C x₀ 0; rw [map_zero] at h0
  have h := ffEvalAt_of_decomp E (x₀ := x₀) (y₀ := y₀) hu h0.1
  simpa [h0.2] using h

private lemma ffEvalAt_C (E : WeierstrassCurve k) (x₀ y₀ c : k) :
    ffRegAt E x₀ (algebraMap k (EFuncField E) c) ∧
      ffEvalAt E x₀ y₀ (algebraMap k (EFuncField E) c) = c := by
  have h := ffEvalAt_algebraMap E (y₀ := y₀) (rfEvalAt_C x₀ c).1
  exact ⟨h.1, h.2.trans (rfEvalAt_C x₀ c).2⟩

private lemma ffEvalAt_genX (E : WeierstrassCurve k) (x₀ y₀ : k) :
    ffRegAt E x₀ (genX E) ∧ ffEvalAt E x₀ y₀ (genX E) = x₀ := by
  have h := ffEvalAt_algebraMap E (y₀ := y₀) (rfEvalAt_X x₀).1
  exact ⟨h.1, h.2.trans (rfEvalAt_X x₀).2⟩

private lemma ffEvalAt_genY (E : WeierstrassCurve k) (x₀ y₀ : k) :
    ffRegAt E x₀ (genY E) ∧ ffEvalAt E x₀ y₀ (genY E) = y₀ := by
  have h0 := rfEvalAt_C x₀ 0; rw [map_zero] at h0
  have h1 := rfEvalAt_C x₀ 1; rw [map_one] at h1
  have h := ffEvalAt_of_decomp E (x₀ := x₀) (y₀ := y₀) h0.1 h1.1
  simpa [h0.2, h1.2] using h

private lemma ffEvalAt_add (E : WeierstrassCurve k) {x₀ y₀ : k} {z₁ z₂ : EFuncField E}
    (h1 : ffRegAt E x₀ z₁) (h2 : ffRegAt E x₀ z₂) :
    ffRegAt E x₀ (z₁ + z₂) ∧ ffEvalAt E x₀ y₀ (z₁ + z₂) = ffEvalAt E x₀ y₀ z₁ + ffEvalAt E x₀ y₀ z₂ := by
  have ha0 := rfEvalAt_add h1.1 h2.1
  have ha1 := rfEvalAt_add h1.2 h2.2
  have hsum : z₁ + z₂ = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z₁ + ffCoord0 E z₂) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z₁ + ffCoord1 E z₂) * genY E := by
    rw [map_add, map_add]; linear_combination ff_decomp E z₁ + ff_decomp E z₂
  rw [hsum]
  have h := ffEvalAt_of_decomp E (y₀ := y₀) ha0.1 ha1.1
  refine ⟨h.1, ?_⟩
  rw [h.2, ha0.2, ha1.2]; simp only [ffEvalAt]; ring

private lemma ffEvalAt_sub (E : WeierstrassCurve k) {x₀ y₀ : k} {z₁ z₂ : EFuncField E}
    (h1 : ffRegAt E x₀ z₁) (h2 : ffRegAt E x₀ z₂) :
    ffRegAt E x₀ (z₁ - z₂) ∧ ffEvalAt E x₀ y₀ (z₁ - z₂) = ffEvalAt E x₀ y₀ z₁ - ffEvalAt E x₀ y₀ z₂ := by
  have hs0 := rfEvalAt_sub h1.1 h2.1
  have hs1 := rfEvalAt_sub h1.2 h2.2
  have hsub : z₁ - z₂ = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z₁ - ffCoord0 E z₂) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z₁ - ffCoord1 E z₂) * genY E := by
    rw [map_sub, map_sub]; linear_combination ff_decomp E z₁ - ff_decomp E z₂
  rw [hsub]
  have h := ffEvalAt_of_decomp E (y₀ := y₀) hs0.1 hs1.1
  refine ⟨h.1, ?_⟩
  rw [h.2, hs0.2, hs1.2]; simp only [ffEvalAt]; ring

private lemma ffEvalAt_neg (E : WeierstrassCurve k) {x₀ y₀ : k} {z : EFuncField E}
    (h1 : ffRegAt E x₀ z) :
    ffRegAt E x₀ (-z) ∧ ffEvalAt E x₀ y₀ (-z) = -ffEvalAt E x₀ y₀ z := by
  have h0 := ffEvalAt_C E x₀ y₀ 0; rw [map_zero] at h0
  have h := ffEvalAt_sub E (y₀ := y₀) h0.1 h1
  simpa [h0.2] using h

private lemma ffEvalAt_mul (E : WeierstrassCurve k) {x₀ y₀ : k} (heq : E.toAffine.Equation x₀ y₀)
    {z₁ z₂ : EFuncField E} (h1 : ffRegAt E x₀ z₁) (h2 : ffRegAt E x₀ z₂) :
    ffRegAt E x₀ (z₁ * z₂) ∧ ffEvalAt E x₀ y₀ (z₁ * z₂) = ffEvalAt E x₀ y₀ z₁ * ffEvalAt E x₀ y₀ z₂ := by
  set u₁ := ffCoord0 E z₁; set v₁ := ffCoord1 E z₁
  set u₂ := ffCoord0 E z₂; set v₂ := ffCoord1 E z₂
  let L1 : RatFunc k := algebraMap k (RatFunc k) E.a₁ * RatFunc.X + algebraMap k (RatFunc k) E.a₃
  let L3 : RatFunc k := RatFunc.X ^ 3 + algebraMap k (RatFunc k) E.a₂ * RatFunc.X ^ 2 +
    algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆
  have hL1 : rfRegAt x₀ L1 ∧ rfEvalAt x₀ L1 = E.a₁ * x₀ + E.a₃ := by
    have h1' := rfEvalAt_mul (rfEvalAt_C x₀ E.a₁).1 (rfEvalAt_X x₀).1
    have h2' := rfEvalAt_add h1'.1 (rfEvalAt_C x₀ E.a₃).1
    exact ⟨h2'.1, by rw [h2'.2, h1'.2, (rfEvalAt_C x₀ E.a₁).2, (rfEvalAt_X x₀).2, (rfEvalAt_C x₀ E.a₃).2]⟩
  have hL3 : rfRegAt x₀ L3 ∧ rfEvalAt x₀ L3 = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆ := by
    have hX := rfEvalAt_X x₀
    have hX2 := rfEvalAt_mul hX.1 hX.1
    have hX3 := rfEvalAt_mul hX2.1 hX.1
    have ha2 := rfEvalAt_mul (rfEvalAt_C x₀ E.a₂).1 hX2.1
    have ha4 := rfEvalAt_mul (rfEvalAt_C x₀ E.a₄).1 hX.1
    have s1 := rfEvalAt_add hX3.1 ha2.1
    have s2 := rfEvalAt_add s1.1 ha4.1
    have s3 := rfEvalAt_add s2.1 (rfEvalAt_C x₀ E.a₆).1
    have hL3_rw : L3 = RatFunc.X * RatFunc.X * RatFunc.X + algebraMap k (RatFunc k) E.a₂ * (RatFunc.X * RatFunc.X) +
        algebraMap k (RatFunc k) E.a₄ * RatFunc.X + algebraMap k (RatFunc k) E.a₆ := by
      dsimp only [L3]; ring
    rw [hL3_rw]
    refine ⟨s3.1, ?_⟩
    rw [s3.2, s2.2, s1.2, hX3.2, ha2.2, ha4.2, hX2.2, hX.2, (rfEvalAt_C x₀ E.a₂).2,
      (rfEvalAt_C x₀ E.a₄).2, (rfEvalAt_C x₀ E.a₆).2]; ring
  have hprod : z₁ * z₂ = algebraMap (RatFunc k) (EFuncField E) (u₁ * u₂ + v₁ * v₂ * L3) +
      algebraMap (RatFunc k) (EFuncField E) (u₁ * v₂ + v₁ * u₂ - v₁ * v₂ * L1) * genY E := by
    have hL1m : algebraMap (RatFunc k) (EFuncField E) L1 =
        algebraMap k (EFuncField E) E.a₁ * genX E + algebraMap k (EFuncField E) E.a₃ := by
      simp [L1, genX]; rfl
    have hL3m : algebraMap (RatFunc k) (EFuncField E) L3 =
        genX E ^ 3 + algebraMap k (EFuncField E) E.a₂ * genX E ^ 2 +
          algebraMap k (EFuncField E) E.a₄ * genX E + algebraMap k (EFuncField E) E.a₆ := by
      simp [L3, genX]; rfl
    rw [ff_decomp E z₁, ff_decomp E z₂]
    simp only [map_add, map_sub, map_mul, hL1m, hL3m]
    linear_combination (algebraMap (RatFunc k) (EFuncField E) v₁ * algebraMap (RatFunc k) (EFuncField E) v₂) * gen_eq E
  have hu12 := rfEvalAt_mul h1.1 h2.1
  have hv12 := rfEvalAt_mul h1.2 h2.2
  have hv12L3 := rfEvalAt_mul hv12.1 hL3.1
  have hc0 := rfEvalAt_add hu12.1 hv12L3.1
  have huv := rfEvalAt_mul h1.1 h2.2
  have hvu := rfEvalAt_mul h1.2 h2.1
  have huv_s := rfEvalAt_add huv.1 hvu.1
  have hv12L1 := rfEvalAt_mul hv12.1 hL1.1
  have hc1 := rfEvalAt_sub huv_s.1 hv12L1.1
  rw [hprod]
  have h := ffEvalAt_of_decomp E (y₀ := y₀) hc0.1 hc1.1
  refine ⟨h.1, ?_⟩
  rw [h.2, hc0.2, hu12.2, hv12L3.2, hv12.2, hL3.2, hc1.2, huv_s.2, huv.2, hvu.2, hv12L1.2, hv12.2, hL1.2]
  have hcurve := (Affine.equation_iff ..).mp heq
  simp only [ffEvalAt]
  linear_combination -(rfEvalAt x₀ v₁ * rfEvalAt x₀ v₂) * hcurve

private lemma ffEvalAt_pow (E : WeierstrassCurve k) {x₀ y₀ : k} (heq : E.toAffine.Equation x₀ y₀)
    {z : EFuncField E} (hz : ffRegAt E x₀ z) (n : ℕ) :
    ffRegAt E x₀ (z ^ n) ∧ ffEvalAt E x₀ y₀ (z ^ n) = ffEvalAt E x₀ y₀ z ^ n := by
  induction n with
  | zero => simpa using ffEvalAt_C E x₀ y₀ 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h := ffEvalAt_mul E heq ih.1 hz
    exact ⟨h.1, by rw [h.2, ih.2]⟩

private lemma ffEvalAt_inv (E : WeierstrassCurve k) [E.IsElliptic] {x₀ y₀ : k}
    (heq : E.toAffine.Equation x₀ y₀) {z : EFuncField E} (hz : ffRegAt E x₀ z)
    (hz_eval : ffEvalAt E x₀ y₀ z ≠ 0)
    (hconj_eval : ffEvalAt E x₀ y₀ (ffInvol E z) ≠ 0) :
    ffRegAt E x₀ z⁻¹ ∧ ffEvalAt E x₀ y₀ z⁻¹ = (ffEvalAt E x₀ y₀ z)⁻¹ := by
  -- `z * ffInvol E z = algebraMap N` with `N : RatFunc k`!
  have hfix : ffInvol E (z * ffInvol E z) = z * ffInvol E z := by
    have hinv2 : ∀ w : EFuncField E, ffInvol E (ffInvol E w) = w := by
      intro w
      have hc : ∀ c : k, ffInvol E (algebraMap k (EFuncField E) c) = algebraMap k (EFuncField E) c :=
        fun c => AlgHom.commutes (ffInvol E) (algebraMap k (RatFunc k) c)
      conv_lhs => rw [ff_decomp E w]
      simp only [map_add, map_sub, map_neg, map_mul, AlgHom.commutes, ffInvol_genY, ffInvol_genX, hc]
      linear_combination (ff_decomp E w).symm
    rw [map_mul, hinv2, mul_comm]
  obtain ⟨N, hN⟩ := (ffInvol_fixed_iff E (z * ffInvol E z)).mp hfix
  have hconj_reg : ffRegAt E x₀ (ffInvol E z) := by
    have hdec := ff_decomp E z
    have h1 : ffInvol E z = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z) +
        algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) *
          (-genY E - algebraMap k (EFuncField E) E.a₁ * genX E - algebraMap k (EFuncField E) E.a₃) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ffInvol_genY]
    rw [h1]
    have hnegY := ffEvalAt_neg E (y₀ := y₀) (ffEvalAt_genY E x₀ y₀).1
    have ha1X := ffEvalAt_mul E heq (ffEvalAt_C E x₀ y₀ E.a₁).1 (ffEvalAt_genX E x₀ y₀).1
    have hs1 := ffEvalAt_sub E (y₀ := y₀) hnegY.1 ha1X.1
    have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
    have hm := ffEvalAt_mul E heq (ffEvalAt_algebraMap E (y₀ := y₀) hz.2).1 hs2.1
    exact (ffEvalAt_add E (y₀ := y₀) (ffEvalAt_algebraMap E (y₀ := y₀) hz.1).1 hm.1).1
  have hN_mul := ffEvalAt_mul E heq hz hconj_reg
  rw [← hN] at hN_mul
  have hN_reg : rfRegAt x₀ N ∧ rfEvalAt x₀ N = ffEvalAt E x₀ y₀ z * ffEvalAt E x₀ y₀ (ffInvol E z) := by
    have h01 := ff_unique E (by simpa using (ff_decomp E (algebraMap (RatFunc k) (EFuncField E) N)).symm :
      algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E (algebraMap (RatFunc k) (EFuncField E) N)) +
      algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E (algebraMap (RatFunc k) (EFuncField E) N)) * genY E =
      algebraMap (RatFunc k) (EFuncField E) N + algebraMap (RatFunc k) (EFuncField E) 0 * genY E)
    have hN_rf : rfRegAt x₀ N := h01.1 ▸ hN_mul.1.1
    refine ⟨hN_rf, ?_⟩
    rw [← (ffEvalAt_algebraMap E (y₀ := y₀) hN_rf).2, hN_mul.2]
  have hN_eval_ne : rfEvalAt x₀ N ≠ 0 := by rw [hN_reg.2]; exact mul_ne_zero hz_eval hconj_eval
  have hN_ne : N ≠ 0 := fun h0 => hN_eval_ne (by
    have h0' := (rfEvalAt_C x₀ 0).2; rw [map_zero] at h0'; rw [h0, h0'])
  have hinv_eq : z⁻¹ = algebraMap (RatFunc k) (EFuncField E) N⁻¹ * ffInvol E z := by
    have hz_ne : z ≠ 0 := fun h0 => hz_eval (by
      have h0' := (ffEvalAt_C E x₀ y₀ 0).2; rw [map_zero] at h0'; rw [h0, h0'])
    apply mul_left_cancel₀ hz_ne
    rw [mul_inv_cancel₀ hz_ne, mul_left_comm, ← hN, ← map_mul, inv_mul_cancel₀ hN_ne, map_one]
  have h1c := rfEvalAt_C x₀ 1; rw [map_one] at h1c
  have hNinv := rfEvalAt_div h1c.1 hN_reg.1 hN_eval_ne
  rw [one_div] at hNinv
  have hm := ffEvalAt_mul E heq (ffEvalAt_algebraMap E (y₀ := y₀) hNinv.1).1 hconj_reg
  rw [← hinv_eq] at hm
  refine ⟨hm.1, ?_⟩
  rw [hm.2, (ffEvalAt_algebraMap E (y₀ := y₀) hNinv.1).2, hNinv.2, h1c.2, hN_reg.2]
  field_simp [hz_eval, hconj_eval]

/-- For any `z : EFuncField E`, `ffRegAt E x₀ z` holds outside a finite set of `x₀ : k`;
and if `z ≠ 0`, both `ffEvalAt E x₀ y₀ z ≠ 0` and `ffEvalAt E x₀ y₀ (ffInvol E z) ≠ 0` hold outside a finite set. -/
private lemma exists_finset_reg_ne_zero (E : WeierstrassCurve k) [E.IsElliptic] (z : EFuncField E)
    (hz : z ≠ 0) :
    ∃ S : Finset k, ∀ (x₀ y₀ : k), E.toAffine.Equation x₀ y₀ → x₀ ∉ S →
      ffRegAt E x₀ z ∧ ffEvalAt E x₀ y₀ z ≠ 0 ∧ ffEvalAt E x₀ y₀ (ffInvol E z) ≠ 0 := by
  classical
  have hfix : ffInvol E (z * ffInvol E z) = z * ffInvol E z := by
    have hinv2 : ∀ w : EFuncField E, ffInvol E (ffInvol E w) = w := by
      intro w
      have hc : ∀ c : k, ffInvol E (algebraMap k (EFuncField E) c) = algebraMap k (EFuncField E) c :=
        fun c => AlgHom.commutes (ffInvol E) (algebraMap k (RatFunc k) c)
      conv_lhs => rw [ff_decomp E w]
      simp only [map_add, map_sub, map_neg, map_mul, AlgHom.commutes, ffInvol_genY, ffInvol_genX, hc]
      linear_combination (ff_decomp E w).symm
    rw [map_mul, hinv2, mul_comm]
  obtain ⟨N, hN⟩ := (ffInvol_fixed_iff E (z * ffInvol E z)).mp hfix
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hN
    rcases mul_eq_zero.mp hN.symm with h1 | h2
    · exact hz h1
    · exact hz ((ffInvol E).injective (h2.trans (map_zero _).symm))
  set B₀ := (exists_coprime_rep (ffCoord0 E z)).choose_spec.choose
  set B₁ := (exists_coprime_rep (ffCoord1 E z)).choose_spec.choose
  set AN := (exists_coprime_rep N).choose
  set BN := (exists_coprime_rep N).choose_spec.choose
  have hB₀_ne : B₀ ≠ 0 := (exists_coprime_rep (ffCoord0 E z)).choose_spec.choose_spec.1
  have hB₁_ne : B₁ ≠ 0 := (exists_coprime_rep (ffCoord1 E z)).choose_spec.choose_spec.1
  have hBN_ne : BN ≠ 0 := (exists_coprime_rep N).choose_spec.choose_spec.1
  have hN_rep : N = algebraMap k[X] (RatFunc k) AN / algebraMap k[X] (RatFunc k) BN :=
    (exists_coprime_rep N).choose_spec.choose_spec.2.2
  have hAN_ne : AN ≠ 0 := by
    intro h0
    apply hN_ne
    rw [hN_rep, h0, map_zero, zero_div]
  refine ⟨B₀.roots.toFinset ∪ B₁.roots.toFinset ∪ AN.roots.toFinset ∪ BN.roots.toFinset, ?_⟩
  intro x₀ y₀ heq hxS
  have hB₀ : B₀.eval x₀ ≠ 0 := fun h0 => hxS (by
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hB₀_ne, IsRoot.def]
    exact Or.inl (Or.inl (Or.inl h0)))
  have hB₁ : B₁.eval x₀ ≠ 0 := fun h0 => hxS (by
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hB₁_ne, IsRoot.def]
    exact Or.inl (Or.inl (Or.inr h0)))
  have hAN : AN.eval x₀ ≠ 0 := fun h0 => hxS (by
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hAN_ne, IsRoot.def]
    exact Or.inl (Or.inr h0))
  have hBN : BN.eval x₀ ≠ 0 := fun h0 => hxS (by
    simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hBN_ne, IsRoot.def]
    exact Or.inr h0)
  have hreg : ffRegAt E x₀ z := ⟨hB₀, hB₁⟩
  have hconj_reg : ffRegAt E x₀ (ffInvol E z) := by
    have hdec := ff_decomp E z
    have h1 : ffInvol E z = algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E z) +
        algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E z) *
          (-genY E - algebraMap k (EFuncField E) E.a₁ * genX E - algebraMap k (EFuncField E) E.a₃) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, ffInvol_genY]
    rw [h1]
    have hnegY := ffEvalAt_neg E (y₀ := y₀) (ffEvalAt_genY E x₀ y₀).1
    have ha1X := ffEvalAt_mul E heq (ffEvalAt_C E x₀ y₀ E.a₁).1 (ffEvalAt_genX E x₀ y₀).1
    have hs1 := ffEvalAt_sub E (y₀ := y₀) hnegY.1 ha1X.1
    have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
    have hm := ffEvalAt_mul E heq (ffEvalAt_algebraMap E (y₀ := y₀) hB₁).1 hs2.1
    exact (ffEvalAt_add E (y₀ := y₀) (ffEvalAt_algebraMap E (y₀ := y₀) hB₀).1 hm.1).1
  have hmul := ffEvalAt_mul E heq hreg hconj_reg
  have hN_eval : ffEvalAt E x₀ y₀ (algebraMap (RatFunc k) (EFuncField E) N) = AN.eval x₀ / BN.eval x₀ :=
    (ffEvalAt_algebraMap E (y₀ := y₀) hBN).2
  rw [← hN, hN_eval] at hmul
  have hprod_ne : ffEvalAt E x₀ y₀ z * ffEvalAt E x₀ y₀ (ffInvol E z) ≠ 0 := by
    rw [← hmul.2]; exact div_ne_zero hAN hBN
  exact ⟨hreg, (mul_ne_zero_iff.mp hprod_ne).1, (mul_ne_zero_iff.mp hprod_ne).2⟩

/-- Point specialization predicate: outside a finite set `S : Finset k`, evaluating `Q` at `(x₀, y₀)` agrees with `f P`. -/
private def SpecEq (E : WeierstrassCurve k) [E.IsElliptic]
    (Q : (E.baseChange (EFuncField E)).toAffine.Point)
    (f : E.toAffine.Point → E.toAffine.Point) : Prop :=
  ∃ S : Finset k, ∀ (x₀ y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀), x₀ ∉ S →
    match Q with
    | .zero => f (.some x₀ y₀ h) = 0
    | .some x y _ =>
      ffRegAt E x₀ x ∧ ffRegAt E x₀ y ∧
        ∃ h' : E.toAffine.Nonsingular (ffEvalAt E x₀ y₀ x) (ffEvalAt E x₀ y₀ y),
          f (.some x₀ y₀ h) = .some (ffEvalAt E x₀ y₀ x) (ffEvalAt E x₀ y₀ y) h'

private lemma specEq_zero (E : WeierstrassCurve k) [E.IsElliptic] :
    SpecEq E 0 (fun _ => 0) :=
  ⟨∅, fun _ _ _ _ => rfl⟩

private lemma specEq_neg [DecidableEq k] (E : WeierstrassCurve k) [E.IsElliptic]
    {Q : (E.baseChange (EFuncField E)).toAffine.Point} {f : E.toAffine.Point → E.toAffine.Point}
    (hQ : SpecEq E Q f) :
    SpecEq E (-Q) (fun P => -(f P)) := by
  obtain ⟨S, hS⟩ := hQ
  refine ⟨S, fun x₀ y₀ h hx => ?_⟩
  have h1 := hS x₀ y₀ h hx
  cases Q with
  | zero =>
    change -(f (.some x₀ y₀ h)) = 0
    exact neg_eq_zero.mpr h1
  | some x y hxy =>
    obtain ⟨hrx, hry, h', hf⟩ := h1
    dsimp only
    rw [Affine.Point.neg_some, hf, Affine.Point.neg_some]
    have hny := ffEvalAt_neg E (y₀ := y₀) hry
    have ha1x := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hrx
    have hs1 := ffEvalAt_sub E (y₀ := y₀) hny.1 ha1x.1
    have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
    have heval : ffEvalAt E x₀ y₀ ((E.baseChange (EFuncField E)).toAffine.negY x y) =
        E.toAffine.negY (ffEvalAt E x₀ y₀ x) (ffEvalAt E x₀ y₀ y) := by
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      rw [hs2.2, hs1.2, hny.2, ha1x.2, (ffEvalAt_C E x₀ y₀ E.a₁).2, (ffEvalAt_C E x₀ y₀ E.a₃).2]
    refine ⟨hrx, ?_, ?_⟩
    · simpa only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map] using hs2.1
    · have hns : E.toAffine.Nonsingular (ffEvalAt E x₀ y₀ x)
          (ffEvalAt E x₀ y₀ ((E.baseChange (EFuncField E)).toAffine.negY x y)) := by
        rw [heval]
        exact (E.toAffine.nonsingular_neg (x := ffEvalAt E x₀ y₀ x) (y := ffEvalAt E x₀ y₀ y)).mpr h'
      refine ⟨hns, ?_⟩
      congr 1; exact heval.symm

private lemma specEq_add [DecidableEq k] (E : WeierstrassCurve k) [E.IsElliptic]
    {Q₁ Q₂ : (E.baseChange (EFuncField E)).toAffine.Point}
    {f₁ f₂ : E.toAffine.Point → E.toAffine.Point}
    (h1 : SpecEq E Q₁ f₁) (h2 : SpecEq E Q₂ f₂) :
    SpecEq E (Q₁ + Q₂) (fun P => f₁ P + f₂ P) := by
  classical
  obtain ⟨S₁, hS₁⟩ := h1
  obtain ⟨S₂, hS₂⟩ := h2
  cases Q₁ with
  | zero =>
    change SpecEq E (0 + Q₂) _
    rw [zero_add]
    refine ⟨S₁ ∪ S₂, fun x₀ y₀ h hx => ?_⟩
    have hf1 : f₁ (.some x₀ y₀ h) = 0 := hS₁ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ hm))
    have hf2 := hS₂ x₀ y₀ h (fun hm => hx (Finset.mem_union_right _ hm))
    cases Q₂ with
    | zero => simp [hf1, hf2]
    | some x₂ y₂ _ => simpa [hf1] using hf2
  | some x₁ y₁ hp₁ =>
    cases Q₂ with
    | zero =>
      change SpecEq E (.some x₁ y₁ hp₁ + 0) _
      rw [add_zero]
      refine ⟨S₁ ∪ S₂, fun x₀ y₀ h hx => ?_⟩
      have hf1 := hS₁ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ hm))
      have hf2 : f₂ (.some x₀ y₀ h) = 0 := hS₂ x₀ y₀ h (fun hm => hx (Finset.mem_union_right _ hm))
      simpa [hf2] using hf1
    | some x₂ y₂ hp₂ =>
      by_cases hxeq : x₁ = x₂ ∧ y₁ = (E.baseChange (EFuncField E)).toAffine.negY x₂ y₂
      · -- `Q₁ = -Q₂`, so `Q₁ + Q₂ = 0`!
        have hsum0 : Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂ = 0 :=
          Affine.Point.add_of_Y_eq hxeq.1 hxeq.2
        rw [hsum0]
        refine ⟨S₁ ∪ S₂, fun x₀ y₀ h hx => ?_⟩
        obtain ⟨hrx₁, hry₁, h₁', hf₁⟩ := hS₁ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ hm))
        obtain ⟨hrx₂, hry₂, h₂', hf₂⟩ := hS₂ x₀ y₀ h (fun hm => hx (Finset.mem_union_right _ hm))
        dsimp only
        rw [hf₁, hf₂]
        have heq_x : ffEvalAt E x₀ y₀ x₁ = ffEvalAt E x₀ y₀ x₂ := by rw [hxeq.1]
        have heq_y : ffEvalAt E x₀ y₀ y₁ = E.toAffine.negY (ffEvalAt E x₀ y₀ x₂) (ffEvalAt E x₀ y₀ y₂) := by
          rw [hxeq.2]
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
          have hny := ffEvalAt_neg E (y₀ := y₀) hry₂
          have ha1x := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hrx₂
          have hs1 := ffEvalAt_sub E (y₀ := y₀) hny.1 ha1x.1
          have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
          rw [hs2.2, hs1.2, hny.2, ha1x.2, (ffEvalAt_C E x₀ y₀ E.a₁).2, (ffEvalAt_C E x₀ y₀ E.a₃).2]
        exact Affine.Point.add_of_Y_eq heq_x heq_y
      · -- `Q₁ + Q₂ = .some x₃ y₃ h₃`!
        set lam := (E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂
        set x₃ := (E.baseChange (EFuncField E)).toAffine.addX x₁ x₂ lam
        set y₃ := (E.baseChange (EFuncField E)).toAffine.addY x₁ x₂ y₁ lam
        have hsum_ex : ∃ h₃, Affine.Point.some x₁ y₁ hp₁ + Affine.Point.some x₂ y₂ hp₂ =
            Affine.Point.some x₃ y₃ h₃ := by
          by_cases hx12 : x₁ = x₂
          · subst hx12; exact ⟨_, Affine.Point.add_of_Y_ne (fun h => hxeq ⟨rfl, h⟩)⟩
          · exact ⟨_, Affine.Point.add_of_X_ne hx12⟩
        obtain ⟨h₃, hsum⟩ := hsum_ex
        rw [hsum]
        -- Get finite bad set for the denominator of `lam` (either `x₁ - x₂` or `2y₁ + a₁x₁ + a₃`)!
        by_cases hx12 : x₁ = x₂
        · subst hx12
          have hy12 : y₁ = y₂ := by
            have hc1 : y₁ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₁ =
                x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
                  algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
              have h0 := (Affine.equation_iff ..).mp hp₁.left
              simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
            have hc2 : y₂ ^ 2 + (algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) * y₂ =
                x₁ ^ 3 + algebraMap k (EFuncField E) E.a₂ * x₁ ^ 2 +
                  algebraMap k (EFuncField E) E.a₄ * x₁ + algebraMap k (EFuncField E) E.a₆ := by
              have h0 := (Affine.equation_iff ..).mp hp₂.left
              simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map] at h0; linear_combination h0
            rcases mul_eq_zero.mp (by linear_combination hc1 - hc2 :
              (y₁ - y₂) * (y₁ + y₂ + algebraMap k (EFuncField E) E.a₁ * x₁ + algebraMap k (EFuncField E) E.a₃) = 0) with hs | ha
            · exact sub_eq_zero.mp hs
            · exfalso; apply hxeq; refine ⟨rfl, ?_⟩
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]; linear_combination ha
          subst hy12
          set den := y₁ - (E.baseChange (EFuncField E)).toAffine.negY x₁ y₁
          have hden_ne : den ≠ 0 := sub_ne_zero.mpr (fun h => hxeq ⟨rfl, h⟩)
          obtain ⟨S_d, hSd⟩ := exists_finset_reg_ne_zero E den hden_ne
          refine ⟨S₁ ∪ S₂ ∪ S_d, fun x₀ y₀ h hx => ?_⟩
          obtain ⟨hrx₁, hry₁, h₁', hf₁⟩ := hS₁ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
          obtain ⟨_, _, _, hf₂⟩ := hS₂ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
          obtain ⟨hden_r, hden_e, hden_ce⟩ := hSd x₀ y₀ h.left (fun hm => hx (Finset.mem_union_right _ hm))
          set ex₁ := ffEvalAt E x₀ y₀ x₁; set ey₁ := ffEvalAt E x₀ y₀ y₁
          have hden_val : ffEvalAt E x₀ y₀ den = ey₁ - E.toAffine.negY ex₁ ey₁ := by
            dsimp only [den, WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
            have hny := ffEvalAt_neg E (y₀ := y₀) hry₁
            have ha1x := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hrx₁
            have hs1 := ffEvalAt_sub E (y₀ := y₀) hny.1 ha1x.1
            have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
            have hd := ffEvalAt_sub E (y₀ := y₀) hry₁ hs2.1
            rw [hd.2, hs2.2, hs1.2, hny.2, ha1x.2, (ffEvalAt_C E x₀ y₀ E.a₁).2, (ffEvalAt_C E x₀ y₀ E.a₃).2]
          have hny_ne : ey₁ ≠ E.toAffine.negY ex₁ ey₁ := fun he => hden_e (by rw [hden_val, ← he, sub_self])
          have hlam_eq : lam = (3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
              algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁) * den⁻¹ := by
            have hy_ne : y₁ ≠ (E.baseChange (EFuncField E)).toAffine.negY x₁ y₁ := fun h => hxeq ⟨rfl, h⟩
            rw [show lam = (E.baseChange (EFuncField E)).toAffine.slope x₁ x₁ y₁ y₁ from rfl,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, div_eq_mul_inv]
            dsimp only [den, WeierstrassCurve.baseChange, WeierstrassCurve.map]
          have hnum_r : ffRegAt E x₀ (3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
              algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁) ∧
              ffEvalAt E x₀ y₀ (3 * x₁ ^ 2 + 2 * algebraMap k (EFuncField E) E.a₂ * x₁ +
                algebraMap k (EFuncField E) E.a₄ - algebraMap k (EFuncField E) E.a₁ * y₁) =
              3 * ex₁ ^ 2 + 2 * E.a₂ * ex₁ + E.a₄ - E.a₁ * ey₁ := by
            have hx2 := ffEvalAt_pow E h.left hrx₁ 2
            have hc3 := ffEvalAt_C E x₀ y₀ 3; rw [map_ofNat] at hc3
            have hc2 := ffEvalAt_C E x₀ y₀ 2; rw [map_ofNat] at hc2
            have ht1 := ffEvalAt_mul E h.left hc3.1 hx2.1
            have ht2a := ffEvalAt_mul E h.left hc2.1 (ffEvalAt_C E x₀ y₀ E.a₂).1
            have ht2 := ffEvalAt_mul E h.left ht2a.1 hrx₁
            have ha1y := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hry₁
            have hs1 := ffEvalAt_add E (y₀ := y₀) ht1.1 ht2.1
            have hs2 := ffEvalAt_add E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₄).1
            have hs3 := ffEvalAt_sub E (y₀ := y₀) hs2.1 ha1y.1
            refine ⟨hs3.1, ?_⟩
            rw [hs3.2, hs2.2, hs1.2, ht1.2, ht2.2, ht2a.2, hx2.2, ha1y.2,
              hc3.2, hc2.2, (ffEvalAt_C E x₀ y₀ E.a₂).2, (ffEvalAt_C E x₀ y₀ E.a₄).2, (ffEvalAt_C E x₀ y₀ E.a₁).2]
          have hden_inv := ffEvalAt_inv E h.left hden_r hden_e hden_ce
          have hlam_r := ffEvalAt_mul E h.left hnum_r.1 hden_inv.1
          rw [← hlam_eq] at hlam_r
          have hlam_val : ffEvalAt E x₀ y₀ lam = E.toAffine.slope ex₁ ex₁ ey₁ ey₁ := by
            rw [hlam_r.2, hnum_r.2, hden_inv.2, hden_val,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hny_ne, div_eq_mul_inv]
          have hx3_r : ffRegAt E x₀ x₃ ∧ ffEvalAt E x₀ y₀ x₃ = E.toAffine.addX ex₁ ex₁ (E.toAffine.slope ex₁ ex₁ ey₁ ey₁) := by
            have hl2 := ffEvalAt_pow E h.left hlam_r.1 2
            have ha1l := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hlam_r.1
            have hs1 := ffEvalAt_add E (y₀ := y₀) hl2.1 ha1l.1
            have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₂).1
            have hs3 := ffEvalAt_sub E (y₀ := y₀) hs2.1 hrx₁
            have hs4 := ffEvalAt_sub E (y₀ := y₀) hs3.1 hrx₁
            have hx3_eq : x₃ = lam ^ 2 + algebraMap k (EFuncField E) E.a₁ * lam -
                algebraMap k (EFuncField E) E.a₂ - x₁ - x₁ := rfl
            rw [hx3_eq]
            refine ⟨hs4.1, ?_⟩
            rw [hs4.2, hs3.2, hs2.2, hs1.2, hl2.2, ha1l.2, (ffEvalAt_C E x₀ y₀ E.a₁).2,
              (ffEvalAt_C E x₀ y₀ E.a₂).2, hlam_val]
            rfl
          have hy3_r : ffRegAt E x₀ y₃ ∧ ffEvalAt E x₀ y₀ y₃ = E.toAffine.addY ex₁ ex₁ ey₁ (E.toAffine.slope ex₁ ex₁ ey₁ ey₁) := by
            have hsub := ffEvalAt_sub E (y₀ := y₀) hx3_r.1 hrx₁
            have hml := ffEvalAt_mul E h.left hlam_r.1 hsub.1
            have hadd := ffEvalAt_add E (y₀ := y₀) hml.1 hry₁
            have hneg := ffEvalAt_neg E (y₀ := y₀) hadd.1
            have ha1x3 := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hx3_r.1
            have hs1 := ffEvalAt_sub E (y₀ := y₀) hneg.1 ha1x3.1
            have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
            have hy3_eq : y₃ = -(lam * (x₃ - x₁) + y₁) - algebraMap k (EFuncField E) E.a₁ * x₃ -
                algebraMap k (EFuncField E) E.a₃ := by
              have h1 : y₃ = -(lam * (x₃ - x₁) + y₁) -
                  (E.baseChange (EFuncField E)).toAffine.a₁ * x₃ - (E.baseChange (EFuncField E)).toAffine.a₃ := by
                dsimp only [y₃, x₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                  WeierstrassCurve.Affine.negAddY]
              simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map] using h1
            rw [hy3_eq]
            refine ⟨hs2.1, ?_⟩
            rw [hs2.2, hs1.2, hneg.2, hadd.2, hml.2, hsub.2, ha1x3.2,
              (ffEvalAt_C E x₀ y₀ E.a₁).2, (ffEvalAt_C E x₀ y₀ E.a₃).2, hlam_val, hx3_r.2]
            dsimp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
          refine ⟨hx3_r.1, hy3_r.1, ?_⟩
          dsimp only
          rw [hf₁, hf₂, Affine.Point.add_of_Y_ne hny_ne]
          have hns3 : E.toAffine.Nonsingular (ffEvalAt E x₀ y₀ x₃) (ffEvalAt E x₀ y₀ y₃) := by
            rw [hx3_r.2, hy3_r.2]; exact E.toAffine.nonsingular_add h₁' h₁' (fun h => hny_ne h.2)
          refine ⟨hns3, ?_⟩
          congr 1; exact hx3_r.2.symm; exact hy3_r.2.symm
        · -- `x₁ ≠ x₂`
          set den := x₁ - x₂
          have hden_ne : den ≠ 0 := sub_ne_zero.mpr hx12
          obtain ⟨S_d, hSd⟩ := exists_finset_reg_ne_zero E den hden_ne
          refine ⟨S₁ ∪ S₂ ∪ S_d, fun x₀ y₀ h hx => ?_⟩
          obtain ⟨hrx₁, hry₁, h₁', hf₁⟩ := hS₁ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
          obtain ⟨hrx₂, hry₂, h₂', hf₂⟩ := hS₂ x₀ y₀ h (fun hm => hx (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))
          obtain ⟨hden_r, hden_e, hden_ce⟩ := hSd x₀ y₀ h.left (fun hm => hx (Finset.mem_union_right _ hm))
          set ex₁ := ffEvalAt E x₀ y₀ x₁; set ey₁ := ffEvalAt E x₀ y₀ y₁
          set ex₂ := ffEvalAt E x₀ y₀ x₂; set ey₂ := ffEvalAt E x₀ y₀ y₂
          have hden_val : ffEvalAt E x₀ y₀ den = ex₁ - ex₂ := (ffEvalAt_sub E (y₀ := y₀) hrx₁ hrx₂).2
          have hex_ne : ex₁ ≠ ex₂ := fun he => hden_e (by rw [hden_val, he, sub_self])
          have hlam_eq : lam = (y₁ - y₂) * den⁻¹ := by
            rw [show lam = (E.baseChange (EFuncField E)).toAffine.slope x₁ x₂ y₁ y₂ from rfl,
              WeierstrassCurve.Affine.slope_of_X_ne hx12, div_eq_mul_inv]
          have hnum_r := ffEvalAt_sub E (y₀ := y₀) hry₁ hry₂
          have hden_inv := ffEvalAt_inv E h.left hden_r hden_e hden_ce
          have hlam_r := ffEvalAt_mul E h.left hnum_r.1 hden_inv.1
          rw [← hlam_eq] at hlam_r
          have hlam_val : ffEvalAt E x₀ y₀ lam = E.toAffine.slope ex₁ ex₂ ey₁ ey₂ := by
            rw [hlam_r.2, hnum_r.2, hden_inv.2, hden_val,
              WeierstrassCurve.Affine.slope_of_X_ne hex_ne, div_eq_mul_inv]
          have hx3_r : ffRegAt E x₀ x₃ ∧ ffEvalAt E x₀ y₀ x₃ = E.toAffine.addX ex₁ ex₂ (E.toAffine.slope ex₁ ex₂ ey₁ ey₂) := by
            have hl2 := ffEvalAt_pow E h.left hlam_r.1 2
            have ha1l := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hlam_r.1
            have hs1 := ffEvalAt_add E (y₀ := y₀) hl2.1 ha1l.1
            have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₂).1
            have hs3 := ffEvalAt_sub E (y₀ := y₀) hs2.1 hrx₁
            have hs4 := ffEvalAt_sub E (y₀ := y₀) hs3.1 hrx₂
            have hx3_eq : x₃ = lam ^ 2 + algebraMap k (EFuncField E) E.a₁ * lam -
                algebraMap k (EFuncField E) E.a₂ - x₁ - x₂ := rfl
            rw [hx3_eq]
            refine ⟨hs4.1, ?_⟩
            rw [hs4.2, hs3.2, hs2.2, hs1.2, hl2.2, ha1l.2, (ffEvalAt_C E x₀ y₀ E.a₁).2,
              (ffEvalAt_C E x₀ y₀ E.a₂).2, hlam_val]
            rfl
          have hy3_r : ffRegAt E x₀ y₃ ∧ ffEvalAt E x₀ y₀ y₃ = E.toAffine.addY ex₁ ex₂ ey₁ (E.toAffine.slope ex₁ ex₂ ey₁ ey₂) := by
            have hsub := ffEvalAt_sub E (y₀ := y₀) hx3_r.1 hrx₁
            have hml := ffEvalAt_mul E h.left hlam_r.1 hsub.1
            have hadd := ffEvalAt_add E (y₀ := y₀) hml.1 hry₁
            have hneg := ffEvalAt_neg E (y₀ := y₀) hadd.1
            have ha1x3 := ffEvalAt_mul E h.left (ffEvalAt_C E x₀ y₀ E.a₁).1 hx3_r.1
            have hs1 := ffEvalAt_sub E (y₀ := y₀) hneg.1 ha1x3.1
            have hs2 := ffEvalAt_sub E (y₀ := y₀) hs1.1 (ffEvalAt_C E x₀ y₀ E.a₃).1
            have hy3_eq : y₃ = -(lam * (x₃ - x₁) + y₁) - algebraMap k (EFuncField E) E.a₁ * x₃ -
                algebraMap k (EFuncField E) E.a₃ := by
              have h1 : y₃ = -(lam * (x₃ - x₁) + y₁) -
                  (E.baseChange (EFuncField E)).toAffine.a₁ * x₃ - (E.baseChange (EFuncField E)).toAffine.a₃ := by
                dsimp only [y₃, x₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
                  WeierstrassCurve.Affine.negAddY]
              simpa only [WeierstrassCurve.baseChange, WeierstrassCurve.map] using h1
            rw [hy3_eq]
            refine ⟨hs2.1, ?_⟩
            rw [hs2.2, hs1.2, hneg.2, hadd.2, hml.2, hsub.2, ha1x3.2,
              (ffEvalAt_C E x₀ y₀ E.a₁).2, (ffEvalAt_C E x₀ y₀ E.a₃).2, hlam_val, hx3_r.2]
            dsimp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY]
          refine ⟨hx3_r.1, hy3_r.1, ?_⟩
          dsimp only
          rw [hf₁, hf₂, Affine.Point.add_of_X_ne hex_ne]
          have hns3 : E.toAffine.Nonsingular (ffEvalAt E x₀ y₀ x₃) (ffEvalAt E x₀ y₀ y₃) := by
            rw [hx3_r.2, hy3_r.2]; exact E.toAffine.nonsingular_add h₁' h₂' (fun h => hex_ne h.1)
          refine ⟨hns3, ?_⟩
          congr 1; exact hx3_r.2.symm; exact hy3_r.2.symm

private lemma specEq_zsmul [DecidableEq k] (E : WeierstrassCurve k) [E.IsElliptic]
    {Q : (E.baseChange (EFuncField E)).toAffine.Point} {f : E.toAffine.Point → E.toAffine.Point}
    (hQ : SpecEq E Q f) (m : ℤ) :
    SpecEq E (m • Q) (fun P => m • f P) := by
  have hnat : ∀ n : ℕ, SpecEq E (n • Q) (fun P => n • f P) := by
    intro n
    induction n with
    | zero => simpa using specEq_zero E
    | succ n ih =>
      simp only [succ_nsmul]
      exact specEq_add E ih hQ
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · simp only [neg_zsmul]
    exact specEq_neg E (by simpa using hnat n)

/-- Construct the Frobenius `F`-algebra endomorphism `σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F`
with `∀ x, σ x = x ^ Nat.card F`. -/
private noncomputable def frobAlgHom (F : Type) [Field F] [Finite F] :
    { σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F // ∀ x, σ x = x ^ Nat.card F } := by
  letI : Fintype F := Fintype.ofFinite F
  set p := ringChar F
  have hp_prime : p.Prime := by
    have : CharP F p := ringChar.charP F
    exact CharP.char_is_prime F p
  haveI : Fact p.Prime := ⟨hp_prime⟩
  haveI : CharP F p := ringChar.charP F
  haveI : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  let r := (FiniteField.card F p).choose
  have hr : Fintype.card F = p ^ (r : ℕ) := (FiniteField.card F p).choose_spec.2
  have hcard : Nat.card F = p ^ (r : ℕ) := by
    rw [Nat.card_eq_fintype_card, hr]
  let fp : AlgebraicClosure F →+* AlgebraicClosure F := frobenius (AlgebraicClosure F) p
  let fpow : ℕ → (AlgebraicClosure F →+* AlgebraicClosure F) := fun n =>
    Nat.rec (RingHom.id _) (fun _ g => fp.comp g) n
  have hfpow_apply : ∀ (n : ℕ) (x : AlgebraicClosure F), fpow n x = x ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp [fpow]
    | succ n ih =>
      intro x
      change fp (fpow n x) = x ^ (p ^ (n + 1))
      rw [ih x, frobenius_def, ← pow_mul, pow_succ]
  refine ⟨{ fpow r with
    commutes' := fun a => by
      change fpow r (algebraMap F (AlgebraicClosure F) a) = algebraMap F (AlgebraicClosure F) a
      rw [hfpow_apply r, ← hcard, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card] }, ?_⟩
  intro x
  change fpow r x = x ^ Nat.card F
  rw [hfpow_apply r, hcard]

/-- Generic fiber counting lemma: if `α : E(k) →+ E(k)` over an algebraically closed field `k`
has `x`-coordinate given generically by a separable non-constant rational function `A / B`,
then `Nat.card {P // α P = 0} = max A.natDegree B.natDegree`. -/
private lemma fiber_card_eq_deg {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k]
    (E : WeierstrassCurve k) [E.IsElliptic]
    (α : E.toAffine.Point →+ E.toAffine.Point)
    (A B : k[X]) (hB0 : B ≠ 0) (hcop : IsCoprime A B)
    (hWronsk_ne : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0)
    (S_spec : Finset k)
    (hspec_eval : ∀ (x₀ y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀),
      x₀ ∉ S_spec → B.eval x₀ ≠ 0 →
        ∃ (y' : k) (h' : E.toAffine.Nonsingular (A.eval x₀ / B.eval x₀) y'),
          α (.some x₀ y₀ h) = .some (A.eval x₀ / B.eval x₀) y' h') :
    Nat.card {P : E.toAffine.Point // α P = 0} = max A.natDegree B.natDegree := by
  classical
  set d_deg := max A.natDegree B.natDegree
  have hd_pos : 1 ≤ d_deg := by
    by_contra h0
    have hA0 : A.natDegree = 0 := by omega
    have hB0d : B.natDegree = 0 := by omega
    obtain ⟨a₀, ha₀⟩ := Polynomial.natDegree_eq_zero.mp hA0
    obtain ⟨b₀, hb₀⟩ := Polynomial.natDegree_eq_zero.mp hB0d
    apply hWronsk_ne
    rw [← ha₀, ← hb₀, Polynomial.derivative_C, Polynomial.derivative_C]; ring
  let g2_pol : k[X] := C 4 * X ^ 3 + C E.b₂ * X ^ 2 + C (2 * E.b₄) * X + C E.b₆
  have hg2_ne : g2_pol ≠ 0 := by
    intro h0
    have c3 := congrArg (fun p : k[X] => p.coeff 3) h0
    have c2 := congrArg (fun p : k[X] => p.coeff 2) h0
    have c0 := congrArg (fun p : k[X] => p.coeff 0) h0
    simp [g2_pol] at c3 c2 c0
    have h2k : (2 : k) = 0 := mul_self_eq_zero.mp (by linear_combination c3 : (2 : k) * 2 = 0)
    exact (E.coe_Δ' ▸ E.Δ'.ne_zero) (by simp only [WeierstrassCurve.Δ, c2, c0]; linear_combination (-4 * E.b₄ ^ 3) * h2k)
  let Wronsk : k[X] := Polynomial.derivative A * B - A * Polynomial.derivative B
  let S_xbad : Finset k := S_spec ∪ g2_pol.roots.toFinset ∪ B.roots.toFinset ∪ Wronsk.roots.toFinset
  let badPts_x : Finset k :=
    (S_xbad.biUnion fun x₀ =>
      ((X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆) : k[X]).roots.toFinset.image
        fun y₀ => if h : E.toAffine.Nonsingular x₀ y₀ then
          match α (.some x₀ y₀ h) with | .zero => 0 | .some u _ _ => u
        else 0))
  let BadXi : Finset k :=
    {0, A.leadingCoeff / B.leadingCoeff} ∪
    g2_pol.roots.toFinset ∪
    (S_xbad.image fun x₀ => A.eval x₀ / B.eval x₀) ∪
    badPts_x
  have hex_xi : ∃ ξ : k, ξ ∉ BadXi := by
    let Pbad : k[X] := 1 + ∏ a ∈ BadXi, (X - C a)
    have hPbad_deg : Pbad.degree ≠ 0 := by
      have hnd : (∏ a ∈ BadXi, (X - C a)).natDegree = BadXi.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
        simp
      have hcard_pos : 0 < BadXi.card := Finset.card_pos.mpr ⟨0, by simp [BadXi]⟩
      have hPnd : Pbad.natDegree = BadXi.card := by
        dsimp only [Pbad]
        rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one, hnd]; exact hcard_pos), hnd]
      rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hPnd; omega), hPnd]
      intro h0
      have hc0 : BadXi.card = 0 := by exact_mod_cast h0
      exact Nat.ne_of_gt hcard_pos hc0
    obtain ⟨ξ, hξ_rt⟩ := IsAlgClosed.exists_root Pbad hPbad_deg
    refine ⟨ξ, fun hmem => ?_⟩
    have h1 : Pbad.eval ξ = 1 := by
      simp only [Pbad, eval_add, eval_one, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_eq_zero hmem (sub_self ξ), add_zero]
    rw [Polynomial.IsRoot.def, h1] at hξ_rt
    exact one_ne_zero hξ_rt
  obtain ⟨ξ, hξ⟩ := hex_xi
  let fibPoly : k[X] := X ^ 2 + C (E.a₁ * ξ + E.a₃) * X - C (ξ ^ 3 + E.a₂ * ξ ^ 2 + E.a₄ * ξ + E.a₆)
  have hfib_deg : fibPoly.degree ≠ 0 := by
    have h1 : (C (E.a₁ * ξ + E.a₃) * X - C (ξ ^ 3 + E.a₂ * ξ ^ 2 + E.a₄ * ξ + E.a₆)).natDegree < 2 := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
      exact natDegree_mul_le.trans_lt (by rw [natDegree_C, natDegree_X]; omega)
    have h2 : fibPoly.natDegree = 2 := by
      dsimp only [fibPoly]
      rw [show X ^ 2 + C (E.a₁ * ξ + E.a₃) * X - C (ξ ^ 3 + E.a₂ * ξ ^ 2 + E.a₄ * ξ + E.a₆) =
        X ^ 2 + (C (E.a₁ * ξ + E.a₃) * X - C (ξ ^ 3 + E.a₂ * ξ ^ 2 + E.a₄ * ξ + E.a₆)) by ring,
        natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at h2; omega), h2]; decide
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root fibPoly hfib_deg
  have hQ0_eq : E.toAffine.Equation ξ η := by
    rw [Affine.equation_iff]
    simp only [Polynomial.IsRoot.def, fibPoly, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hη
    linear_combination hη
  have hQ0_ns : E.toAffine.Nonsingular ξ η := E.toAffine.equation_iff_nonsingular.mp hQ0_eq
  let Q₀ : E.toAffine.Point := .some ξ η hQ0_ns
  have hQ0_ne_neg : Q₀ ≠ -Q₀ := by
    intro hneg
    rw [Affine.Point.neg_some] at hneg
    have hy : η = E.toAffine.negY ξ η := by simpa [Q₀] using hneg
    have h2y : 2 * η + E.a₁ * ξ + E.a₃ = 0 := by
      simp only [WeierstrassCurve.Affine.negY] at hy; linear_combination hy
    have hg2_0 : g2_pol.eval ξ = 0 := by
      simp only [g2_pol, eval_add, eval_mul, eval_pow, eval_X, eval_C,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      have hcurve := (Affine.equation_iff ..).mp hQ0_eq
      linear_combination (2 * η + E.a₁ * ξ + E.a₃) * h2y - 4 * hcurve
    apply hξ
    simp only [BadXi, Finset.mem_union, Multiset.mem_toFinset, mem_roots hg2_ne, IsRoot.def]
    exact Or.inl (Or.inl (Or.inr hg2_0))
  let Fξ : k[X] := A - C ξ * B
  have hξ0 : ξ ≠ 0 := fun h => hξ (by simp [BadXi, h])
  have hξ_lc : ξ ≠ A.leadingCoeff / B.leadingCoeff := fun h => hξ (by simp [BadXi, h])
  have hFξ_deg : Fξ.natDegree = d_deg := by
    dsimp only [d_deg]
    by_cases hAB : A.natDegree = B.natDegree
    · rw [hAB, max_self]
      have hFξ_le : Fξ.natDegree ≤ B.natDegree :=
        (natDegree_sub_le _ _).trans (max_le hAB.le (natDegree_mul_le.trans (by rw [natDegree_C]; omega)))
      have hcoeff_ne : Fξ.coeff B.natDegree ≠ 0 := by
        simp only [Fξ, coeff_sub, coeff_C_mul]
        rw [← hAB, Polynomial.coeff_natDegree, hAB, Polynomial.coeff_natDegree]
        intro h0; apply hξ_lc
        rw [eq_div_iff (leadingCoeff_ne_zero.mpr hB0)]
        linear_combination -h0
      exact le_antisymm hFξ_le (le_natDegree_of_ne_zero hcoeff_ne)
    · rcases lt_or_gt_of_ne hAB with hlt | hgt
      · rw [max_eq_right hlt.le]
        rw [show Fξ = -(C ξ * B - A) by dsimp only [Fξ]; ring, natDegree_neg,
          natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C_mul hξ0]; exact hlt),
          natDegree_C_mul hξ0]
      · rw [max_eq_left hgt.le]
        have hlt2 : (C ξ * B).natDegree < A.natDegree :=
          natDegree_mul_le.trans_lt (by rw [natDegree_C]; omega)
        exact natDegree_sub_eq_left_of_natDegree_lt hlt2
  have hFξ_ne : Fξ ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hFξ_deg; omega
  have hB_ne_of_Fξ_root : ∀ x₀ : k, Fξ.eval x₀ = 0 → B.eval x₀ ≠ 0 := by
    intro x₀ hrt hBx0
    have hAx0 : A.eval x₀ = 0 := by
      simp only [Fξ, eval_sub, eval_mul, eval_C, hBx0, mul_zero, sub_zero] at hrt
      exact hrt
    obtain ⟨U, V, hUV⟩ := hcop
    have h1 := congrArg (Polynomial.eval x₀) hUV
    simp only [eval_add, eval_mul, eval_one, hAx0, hBx0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  have hFξ_nodup : Fξ.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x₀
    rw [Polynomial.count_roots]
    by_contra hlt
    have h2 : 2 ≤ Fξ.rootMultiplicity x₀ := by omega
    have hdvd : (X - C x₀) ^ 2 ∣ Fξ := (pow_dvd_pow (X - C x₀) h2).trans (Polynomial.pow_rootMultiplicity_dvd Fξ x₀)
    obtain ⟨G, hG⟩ := hdvd
    have hF0 : Fξ.eval x₀ = 0 := by
      rw [hG]; simp [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have hdF0 : (Polynomial.derivative Fξ).eval x₀ = 0 := by
      rw [hG, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have hBx0 : B.eval x₀ ≠ 0 := hB_ne_of_Fξ_root x₀ hF0
    have hA_eq : A.eval x₀ = ξ * B.eval x₀ := by
      simp only [Fξ, eval_sub, eval_mul, eval_C] at hF0; linear_combination hF0
    have hdA_eq : (Polynomial.derivative A).eval x₀ = ξ * (Polynomial.derivative B).eval x₀ := by
      have hdF_eq : Polynomial.derivative Fξ = Polynomial.derivative A - C ξ * Polynomial.derivative B := by
        simp only [Fξ, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      rw [hdF_eq] at hdF0
      simp only [eval_sub, eval_mul, eval_C] at hdF0
      linear_combination hdF0
    have hW0 : Wronsk.eval x₀ = 0 := by
      simp only [Wronsk, eval_sub, eval_mul, hA_eq, hdA_eq]; ring
    have hx_bad : x₀ ∈ S_xbad := by
      simp only [S_xbad, Finset.mem_union, Multiset.mem_toFinset]
      exact Or.inr ((mem_roots hWronsk_ne).mpr hW0)
    apply hξ
    have hξ_eq : A.eval x₀ / B.eval x₀ = ξ := by rw [hA_eq, mul_div_cancel_right₀ _ hBx0]
    simp only [BadXi, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x₀, hx_bad, hξ_eq⟩)
  have hcard_roots : Fξ.roots.toFinset.card = d_deg := by
    rw [Multiset.toFinset_card_of_nodup hFξ_nodup,
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Fξ), hFξ_deg]
  have hx_not_bad : ∀ x₀ ∈ Fξ.roots.toFinset, x₀ ∉ S_xbad := by
    intro x₀ hx₀ hbad
    have hF0 : Fξ.eval x₀ = 0 := (mem_roots hFξ_ne).mp (Multiset.mem_toFinset.mp hx₀)
    have hBx0 : B.eval x₀ ≠ 0 := hB_ne_of_Fξ_root x₀ hF0
    have hA_eq : A.eval x₀ = ξ * B.eval x₀ := by
      simp only [Fξ, eval_sub, eval_mul, eval_C] at hF0; linear_combination hF0
    apply hξ
    simp only [BadXi, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x₀, hbad, by rw [hA_eq, mul_div_cancel_right₀ _ hBx0]⟩)
  have hspec_at : ∀ (x₀ y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀), x₀ ∉ S_xbad →
      ∃ (y' : k) (h' : E.toAffine.Nonsingular (A.eval x₀ / B.eval x₀) y'),
        α (.some x₀ y₀ h) = .some (A.eval x₀ / B.eval x₀) y' h' := by
    intro x₀ y₀ h hx_nb
    have hx_ns : x₀ ∉ S_spec := fun h1 => hx_nb (by simp [S_xbad, h1])
    have hBx0 : B.eval x₀ ≠ 0 := fun h1 => hx_nb (by
      simp only [S_xbad, Finset.mem_union, Multiset.mem_toFinset, mem_roots hB0, IsRoot.def]
      exact Or.inl (Or.inr h1))
    exact hspec_eval x₀ y₀ h hx_ns hBx0
  have hfib_mem_roots : ∀ (x₀ y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀),
      α (.some x₀ y₀ h) = Q₀ → x₀ ∈ Fξ.roots.toFinset := by
    intro x₀ y₀ h hα
    have hx_nb : x₀ ∉ S_xbad := by
      intro hbad
      apply hξ
      simp only [BadXi, Finset.mem_union]
      right
      simp only [badPts_x, Finset.mem_biUnion, Finset.mem_image, Multiset.mem_toFinset]
      refine ⟨x₀, hbad, y₀, ?_, ?_⟩
      · have hpol_ne : (X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆) : k[X]) ≠ 0 := by
          intro h0
          have hc2 := congrArg (fun p : k[X] => p.coeff 2) h0
          simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc2
          norm_num at hc2
        rw [mem_roots hpol_ne, IsRoot.def]
        simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
        have hc := (Affine.equation_iff ..).mp h.left
        linear_combination hc
      · simp [dif_pos h, hα, Q₀]
    obtain ⟨y', h', hα'⟩ := hspec_at x₀ y₀ h hx_nb
    rw [hα] at hα'
    have hdiv_eq : ξ = A.eval x₀ / B.eval x₀ := (by simpa [Q₀] using hα' : ξ = A.eval x₀ / B.eval x₀ ∧ η = y').1
    have hBx0 : B.eval x₀ ≠ 0 := fun h1 => hx_nb (by
      simp only [S_xbad, Finset.mem_union, Multiset.mem_toFinset, mem_roots hB0, IsRoot.def]
      exact Or.inl (Or.inr h1))
    rw [Multiset.mem_toFinset, mem_roots hFξ_ne, IsRoot.def]
    simp only [Fξ, eval_sub, eval_mul, eval_C]
    have hA_eq : A.eval x₀ = ξ * B.eval x₀ := by rw [hdiv_eq, div_mul_cancel₀ _ hBx0]
    linear_combination hA_eq
  have hfib_unique : ∀ x₀ ∈ Fξ.roots.toFinset,
      ∃! P : {P : E.toAffine.Point // α P = Q₀},
        ∃ (y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀), P.1 = .some x₀ y₀ h := by
    intro x₀ hx₀
    have hx_nb := hx_not_bad x₀ hx₀
    have hF0 : Fξ.eval x₀ = 0 := (mem_roots hFξ_ne).mp (Multiset.mem_toFinset.mp hx₀)
    have hBx0 : B.eval x₀ ≠ 0 := hB_ne_of_Fξ_root x₀ hF0
    have hdiv_eq : A.eval x₀ / B.eval x₀ = ξ := by
      rw [div_eq_iff hBx0]
      simp only [Fξ, eval_sub, eval_mul, eval_C] at hF0; linear_combination hF0
    let fib0 : k[X] := X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)
    have hfib0_deg : fib0.degree ≠ 0 := by
      have h1 : (C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)).natDegree < 2 := by
        refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
        exact natDegree_mul_le.trans_lt (by rw [natDegree_C, natDegree_X]; omega)
      have h2 : fib0.natDegree = 2 := by
        dsimp only [fib0]
        rw [show X ^ 2 + C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆) =
          X ^ 2 + (C (E.a₁ * x₀ + E.a₃) * X - C (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) by ring,
          natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
      rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at h2; omega), h2]; decide
    obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_root fib0 hfib0_deg
    have hP1_eq : E.toAffine.Equation x₀ y₁ := by
      rw [Affine.equation_iff]
      simp only [Polynomial.IsRoot.def, fib0, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy₁
      linear_combination hy₁
    have hP1_ns : E.toAffine.Nonsingular x₀ y₁ := E.toAffine.equation_iff_nonsingular.mp hP1_eq
    let P₁ : E.toAffine.Point := .some x₀ y₁ hP1_ns
    obtain ⟨y', h', hα1⟩ := hspec_at x₀ y₁ hP1_ns hx_nb
    have h'ξ : E.toAffine.Nonsingular ξ y' := hdiv_eq ▸ h'
    have hα1' : α P₁ = .some ξ y' h'ξ := by rw [hα1]; congr 1
    have hα_or : α P₁ = Q₀ ∨ α P₁ = -Q₀ := by
      have hc1 := (Affine.equation_iff ..).mp h'ξ.left
      have hc2 := (Affine.equation_iff ..).mp hQ0_eq
      have hfac : (y' - η) * (y' + η + E.a₁ * ξ + E.a₃) = 0 := by linear_combination hc1 - hc2
      rcases mul_eq_zero.mp hfac with hs | ha
      · left; rw [hα1']; congr 1; exact sub_eq_zero.mp hs
      · right; rw [hα1', Affine.Point.neg_some]; congr 1
        simp only [WeierstrassCurve.Affine.negY]; linear_combination ha
    have hpm : ∀ (R : E.toAffine.Point) (y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀),
        R = .some x₀ y₀ h → R = P₁ ∨ R = -P₁ := by
      intro R y₀ h hR
      have hc1 := (Affine.equation_iff ..).mp h.left
      have hc2 := (Affine.equation_iff ..).mp hP1_eq
      have hfac : (y₀ - y₁) * (y₀ + y₁ + E.a₁ * x₀ + E.a₃) = 0 := by linear_combination hc1 - hc2
      rcases mul_eq_zero.mp hfac with hs | ha
      · left; rw [hR]; congr 1; exact sub_eq_zero.mp hs
      · right; rw [hR, Affine.Point.neg_some]; congr 1
        simp only [WeierstrassCurve.Affine.negY]; linear_combination ha
    rcases hα_or with hpos | hneg
    · refine ⟨⟨P₁, hpos⟩, ⟨y₁, hP1_ns, rfl⟩, ?_⟩
      rintro ⟨R, hRα⟩ ⟨y₀, h, hR⟩
      apply Subtype.ext
      rcases hpm R y₀ h hR with rfl | rfl
      · rfl
      · exact absurd (hRα.symm.trans (by rw [map_neg, hpos])) hQ0_ne_neg
    · have hneg_α : α (-P₁) = Q₀ := by rw [map_neg, hneg, neg_neg]
      refine ⟨⟨-P₁, hneg_α⟩, ⟨E.toAffine.negY x₀ y₁, (E.toAffine.nonsingular_neg (x := x₀) (y := y₁)).mpr hP1_ns,
        Affine.Point.neg_some hP1_ns⟩, ?_⟩
      rintro ⟨R, hRα⟩ ⟨y₀, h, hR⟩
      apply Subtype.ext
      rcases hpm R y₀ h hR with rfl | rfl
      · exact absurd (hRα.symm.trans hneg) hQ0_ne_neg
      · rfl
  let xOfFib : {P : E.toAffine.Point // α P = Q₀} → {x₀ : k // x₀ ∈ Fξ.roots.toFinset} :=
    fun ⟨Pval, hPα⟩ =>
      match Pval, hPα with
      | .zero, hPα => absurd (by change α 0 = Q₀ at hPα; rw [map_zero] at hPα; exact hPα : (0 : E.toAffine.Point) = Q₀) (by simp [Q₀])
      | .some x₀ y₀ h, hPα => ⟨x₀, hfib_mem_roots x₀ y₀ h hPα⟩
  have hxOfFib_bij : Function.Bijective xOfFib := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
      cases P₁ with
      | zero => exact absurd (by change α 0 = Q₀ at hP₁; rw [map_zero] at hP₁; exact hP₁ : (0 : E.toAffine.Point) = Q₀) (by simp [Q₀])
      | some x₁ y₁ hs₁ =>
        cases P₂ with
        | zero => exact absurd (by change α 0 = Q₀ at hP₂; rw [map_zero] at hP₂; exact hP₂ : (0 : E.toAffine.Point) = Q₀) (by simp [Q₀])
        | some x₂ y₂ hs₂ =>
          have hx12 : x₁ = x₂ := congrArg Subtype.val heq
          subst hx12
          obtain ⟨Pstar, _, huniq⟩ := hfib_unique x₁ (hfib_mem_roots x₁ y₁ hs₁ hP₁)
          exact (huniq ⟨.some x₁ y₁ hs₁, hP₁⟩ ⟨y₁, hs₁, rfl⟩).trans (huniq ⟨.some x₁ y₂ hs₂, hP₂⟩ ⟨y₂, hs₂, rfl⟩).symm
    · rintro ⟨x₀, hx₀⟩
      obtain ⟨⟨Pval, hPα⟩, ⟨y₀, hs₀, hP⟩, _⟩ := hfib_unique x₀ hx₀
      subst hP
      exact ⟨⟨.some x₀ y₀ hs₀, hPα⟩, rfl⟩
  let e_fib : {P : E.toAffine.Point // α P = Q₀} ≃ {x₀ : k // x₀ ∈ Fξ.roots.toFinset} :=
    Equiv.ofBijective xOfFib hxOfFib_bij
  have hne_roots : Fξ.roots.toFinset.Nonempty :=
    Finset.card_pos.mp (by rw [hcard_roots]; omega)
  obtain ⟨x_init, hx_init⟩ := hne_roots
  let P₀ : {P : E.toAffine.Point // α P = Q₀} := e_fib.symm ⟨x_init, hx_init⟩
  let e_coset : {P : E.toAffine.Point // α P = Q₀} ≃ {P : E.toAffine.Point // α P = 0} :=
    { toFun := fun P => ⟨P.1 - P₀.1, by rw [map_sub, P.2, P₀.2, sub_self]⟩
      invFun := fun K => ⟨K.1 + P₀.1, by rw [map_add, K.2, P₀.2, zero_add]⟩
      left_inv := fun P => Subtype.ext (sub_add_cancel P.1 P₀.1)
      right_inv := fun K => Subtype.ext (add_sub_cancel_right K.1 P₀.1) }
  rw [← Nat.card_congr e_coset, Nat.card_congr e_fib, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_roots]

-- Main theorem closing `H1` of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.R1`.
theorem frob_degree_polynomial :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro F _ _ W _
  let _ : Fintype F := Fintype.ofFinite F
  set k := AlgebraicClosure F
  set q := Nat.card F
  obtain ⟨σ, hσ⟩ := frobAlgHom F
  set E : WeierstrassCurve k := W.baseChange k
  have : E.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    dsimp only [E, WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap F k) (algebraMap F k).injective).mpr (W.coe_Δ' ▸ W.Δ'.ne_zero)
  have : (E.baseChange (EFuncField E)).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    dsimp only [WeierstrassCurve.baseChange]; rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap k (EFuncField E)) (algebraMap k (EFuncField E)).injective).mpr
      (E.coe_Δ' ▸ E.Δ'.ne_zero)
  have : (E.baseChange (EFuncField E)).toAffine.IsElliptic := inferInstance
  -- `CharP k p` where `p = ringChar F` divides `q`
  set p := ringChar F
  have hp_prime : p.Prime := by
    have : CharP F p := ringChar.charP F
    exact CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP F p := ringChar.charP F
  have : CharP k p := charP_of_injective_algebraMap (algebraMap F k).injective p
  have : CharP (EFuncField E) p := charP_of_injective_algebraMap (algebraMap k (EFuncField E)).injective p
  obtain ⟨r_frob, hr_frob⟩ := FiniteField.card F p
  have hq_pow : q = p ^ (r_frob : ℕ) := by dsimp only [q]; rw [Nat.card_eq_fintype_card, hr_frob.2]
  have hq_eq0_L : (q : EFuncField E) = 0 := by
    rw [hq_pow, Nat.cast_pow, CharP.cast_eq_zero (EFuncField E) p, zero_pow r_frob.ne_zero]
  -- Generic point `P_gen = (genX E, genY E)` and Frobenius point `P_frob = (genX E ^ q, genY E ^ q)`!
  have hPgen_eq : (E.baseChange (EFuncField E)).toAffine.Equation (genX E) (genY E) := by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
    linear_combination gen_eq E
  let P_gen : (E.baseChange (EFuncField E)).toAffine.Point :=
    .some (genX E) (genY E) ((E.baseChange (EFuncField E)).toAffine.equation_iff_nonsingular.mp hPgen_eq)
  -- Frobenius ring hom `frobL : EFuncField E →+* EFuncField E` (`z ↦ z ^ q`) fixing `F`-coefficients!
  have hcoeff_frob : ∀ c : F, (algebraMap k (EFuncField E) (algebraMap F k c)) ^ q =
      algebraMap k (EFuncField E) (algebraMap F k c) := by
    intro c
    rw [← map_pow, ← map_pow, show q = Fintype.card F from Nat.card_eq_fintype_card (α := F), FiniteField.pow_card]
  have hadd_pow_q : ∀ x y : EFuncField E, (x + y) ^ q = x ^ q + y ^ q := by
    rw [hq_pow]
    intro x y
    induction (r_frob : ℕ) with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, pow_mul, add_pow_char, pow_mul]
  have hPfrob_eq : (E.baseChange (EFuncField E)).toAffine.Equation (genX E ^ q) (genY E ^ q) := by
    rw [Affine.equation_iff]
    have hpow := congrArg (· ^ q) (gen_eq E)
    simp only [hadd_pow_q, mul_pow, ← pow_mul] at hpow
    have hcomm : ∀ (z : EFuncField E) (n : ℕ), z ^ (n * q) = (z ^ q) ^ n := fun z n => by rw [mul_comm, pow_mul]
    simp only [hcomm] at hpow
    have ha1 : (algebraMap k (EFuncField E) E.a₁) ^ q = algebraMap k (EFuncField E) E.a₁ := hcoeff_frob W.a₁
    have ha2 : (algebraMap k (EFuncField E) E.a₂) ^ q = algebraMap k (EFuncField E) E.a₂ := hcoeff_frob W.a₂
    have ha3 : (algebraMap k (EFuncField E) E.a₃) ^ q = algebraMap k (EFuncField E) E.a₃ := hcoeff_frob W.a₃
    have ha4 : (algebraMap k (EFuncField E) E.a₄) ^ q = algebraMap k (EFuncField E) E.a₄ := hcoeff_frob W.a₄
    have ha6 : (algebraMap k (EFuncField E) E.a₆) ^ q = algebraMap k (EFuncField E) E.a₆ := hcoeff_frob W.a₆
    rw [ha1, ha2, ha3, ha4, ha6] at hpow
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map]
    linear_combination hpow
  let P_frob : (E.baseChange (EFuncField E)).toAffine.Point :=
    .some (genX E ^ q) (genY E ^ q) ((E.baseChange (EFuncField E)).toAffine.equation_iff_nonsingular.mp hPfrob_eq)
  -- Hyperelliptic involution `ffInvol E` acts as `-1` on BOTH `P_gen` and `P_frob`!
  have hinv_gen : Affine.Point.map (W' := E) (ffInvolK E) P_gen = -P_gen := by
    dsimp only [P_gen]
    rw [Affine.Point.map_some, Affine.Point.neg_some]
    simp only [ffInvolK_apply, ffInvol_genX, ffInvol_genY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    rfl
  have hinv_frob : Affine.Point.map (W' := E) (ffInvolK E) P_frob = -P_frob := by
    dsimp only [P_frob]
    rw [Affine.Point.map_some, Affine.Point.neg_some]
    simp only [map_pow, ffInvolK_apply, ffInvol_genX, ffInvol_genY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map]
    congr 1
    have hsub_pow : ∀ x y : EFuncField E, (x - y) ^ q = x ^ q - y ^ q := by
      intro x y
      have h1 := hadd_pow_q (x - y) y
      rw [sub_add_cancel] at h1
      linear_combination -h1
    have hneg_pow : ∀ x : EFuncField E, (-x) ^ q = -(x ^ q) := by
      intro x
      have h1 := hsub_pow 0 x
      rw [zero_sub, zero_pow (by rw [hq_pow]; exact pow_ne_zero _ hp_prime.ne_zero), zero_sub] at h1
      exact h1
    have ha1 : (algebraMap k (EFuncField E) E.a₁) ^ q = algebraMap k (EFuncField E) E.a₁ := hcoeff_frob W.a₁
    have ha3 : (algebraMap k (EFuncField E) E.a₃) ^ q = algebraMap k (EFuncField E) E.a₃ := hcoeff_frob W.a₃
    rw [hsub_pow, hsub_pow, hneg_pow, mul_pow, ha1, ha3]
  -- Define `Q (m, n) := m • P_gen - n • P_frob` and `d (m, n) := ptHeight E (Q (m, n))`!
  let Q : ℤ × ℤ → (E.baseChange (EFuncField E)).toAffine.Point := fun u => u.1 • P_gen - u.2 • P_frob
  have hQ_add : ∀ u v : ℤ × ℤ, Q (u + v) = Q u + Q v := fun u v => by
    simp only [Q, Prod.fst_add, Prod.snd_add, add_zsmul]; abel
  have hQ_sub : ∀ u v : ℤ × ℤ, Q (u - v) = Q u - Q v := fun u v => by
    simp only [Q, Prod.fst_sub, Prod.snd_sub, sub_zsmul]; abel
  have hQ_inv : ∀ u : ℤ × ℤ, Affine.Point.map (W' := E) (ffInvolK E) (Q u) = -(Q u) := by
    intro u
    simp only [Q, map_sub, map_zsmul, hinv_gen, hinv_frob, smul_neg]; abel
  let d : ℤ × ℤ → ℕ := fun u => ptHeight E (Q u)
  have hd_sub : ∀ u v : ℤ × ℤ, d (u + v) + d (u - v) ≤ 2 * d u + 2 * d v := fun u v => by
    dsimp only [d]; rw [hQ_add, hQ_sub]
    exact ptHeight_sub_parallelogram E (Q u) (Q v) (hQ_inv u) (hQ_inv v)
  have hd_dbl : ∀ u : ℤ × ℤ, d (u + u) = 4 * d u := fun u => by
    dsimp only [d]; rw [hQ_add]
    exact ptHeight_dbl E (Q u) (hQ_inv u)
  have hd_00 : d (0, 0) = 0 := by simp [d, Q, ptHeight]
  have hd_10 : d (1, 0) = 1 := by
    have h1 : Q (1, 0) = P_gen := by simp [Q]
    dsimp only [d]; rw [h1]
    change rfHeight (ffCoord0 E (genX E)) = 1
    have hc0 : ffCoord0 E (genX E) = RatFunc.X := by
      have hdec := ff_decomp E (genX E)
      have h := ff_unique E (by simpa [genX] using hdec.symm : algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E (genX E)) +
        algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E (genX E)) * genY E =
        algebraMap (RatFunc k) (EFuncField E) RatFunc.X + algebraMap (RatFunc k) (EFuncField E) 0 * genY E)
      exact h.1
    rw [hc0]; simpa using rfHeight_X_pow (F := k) 1
  have hd_01 : d (0, 1) = q := by
    have h1 : Q (0, 1) = -P_frob := by simp [Q]
    dsimp only [d]; rw [h1, ptHeight_neg]
    change rfHeight (ffCoord0 E (genX E ^ q)) = q
    have hc0 : ffCoord0 E (genX E ^ q) = RatFunc.X ^ q := by
      have hdec := ff_decomp E (genX E ^ q)
      have h := ff_unique E (by simpa [genX, map_pow] using hdec.symm :
        algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E (genX E ^ q)) +
        algebraMap (RatFunc k) (EFuncField E) (ffCoord1 E (genX E ^ q)) * genY E =
        algebraMap (RatFunc k) (EFuncField E) (RatFunc.X ^ q) + algebraMap (RatFunc k) (EFuncField E) 0 * genY E)
      exact h.1
    rw [hc0]; exact rfHeight_X_pow (F := k) q
  -- Exact quadratic form for `d(m, n)`!
  set t : ℤ := (q : ℤ) + 1 - (d (1, 1) : ℤ)
  have hd_quad : ∀ m n : ℤ, (d (m, n) : ℤ) = m ^ 2 - t * m * n + (q : ℤ) * n ^ 2 :=
    quadratic_of_sub_parallelogram_and_dbl d q hd_sub hd_dbl hd_00 hd_10 hd_01
  refine ⟨σ, t, hσ, fun m n => by rw [← hd_quad m n]; exact Nat.cast_nonneg _, ?_⟩
  -- Now prove: for `(m : F) ≠ 0`, `m^2 - t*m*n + q*n^2 = Nat.card (ker (m - n φ))`!
  intro m n hmF
  rw [← hd_quad m n]
  let φ : E.toAffine.Point →+ E.toAffine.Point := Affine.Point.map (W' := W) σ
  let α : E.toAffine.Point →+ E.toAffine.Point :=
    { toFun := fun P => m • P - n • φ P
      map_zero' := by simp only [map_zero, zsmul_zero, sub_self]
      map_add' := fun P₁ P₂ => by simp only [map_add, zsmul_add]; abel }
  -- Step 1: `invDiff E (Q (m, n)) ≠ 0`, so `Q (m, n) = .some xQ yQ hQ` and `rfDeriv uQ ≠ 0`!
  have hω_gen : invDiff E P_gen ≠ 0 := by
    simp only [invDiff, P_gen, if_neg (two_genY_add_ne_zero E), ffDeriv_genX]
    exact one_div_ne_zero (two_genY_add_ne_zero E)
  have hω_frob : invDiff E P_frob = 0 := by
    simp only [invDiff, P_frob]
    split_ifs
    · rfl
    · rw [ffDeriv_pow, hq_eq0_L, zero_mul, zero_mul, zero_div]
  have hω_Q : invDiff E (Q (m, n)) = (m : EFuncField E) * invDiff E P_gen := by
    dsimp only [Q]
    rw [sub_eq_add_neg, invDiff_add, invDiff_neg, invDiff_zsmul, invDiff_zsmul, hω_frob, mul_zero, neg_zero, add_zero]
  have hm_L : (m : EFuncField E) ≠ 0 := by
    intro h0
    have h1 : (m : k) = 0 := (algebraMap k (EFuncField E)).injective (by simpa using h0)
    have h2 : (m : F) = 0 := (algebraMap F k).injective (by simpa using h1)
    exact hmF h2
  have hω_ne : invDiff E (Q (m, n)) ≠ 0 := by rw [hω_Q]; exact mul_ne_zero hm_L hω_gen
  -- Therefore `Q (m, n)` is NOT `0`!
  cases hQ_eq : Q (m, n) with
  | zero => rw [hQ_eq] at hω_ne; exact absurd rfl hω_ne
  | some xQ yQ hQ =>
    have hxQ_eq : algebraMap (RatFunc k) (EFuncField E) (ffCoord0 E xQ) = xQ :=
      x_eq_coord0_of_invol_neg E (hQ_eq ▸ hQ_inv (m, n))
    set uQ := ffCoord0 E xQ
    have hDuQ_ne : rfDeriv uQ ≠ 0 := by
      intro h0
      apply hω_ne
      rw [hQ_eq]
      simp only [invDiff]
      split_ifs
      · rfl
      · rw [← hxQ_eq, ffDeriv_algebraMap, h0, map_zero, zero_div]
    -- Write `uQ = A / B` coprime!
    obtain ⟨A, B, hB0, hcop, huQ⟩ := exists_coprime_rep uQ
    have hd_eq : d (m, n) = max A.natDegree B.natDegree := by
      dsimp only [d]; rw [hQ_eq]; exact rfHeight_eq_of_coprime hB0 hcop huQ
    have hWronsk_ne : Polynomial.derivative A * B - A * Polynomial.derivative B ≠ 0 := by
      intro h0
      apply hDuQ_ne
      rw [rfDeriv_eq_of_div hB0 huQ, h0, map_zero, zero_div]
    have hd_pos : 1 ≤ d (m, n) := by
      rw [hd_eq]
      by_contra h0
      have hA0 : A.natDegree = 0 := by omega
      have hB0d : B.natDegree = 0 := by omega
      obtain ⟨a₀, ha₀⟩ := Polynomial.natDegree_eq_zero.mp hA0
      obtain ⟨b₀, hb₀⟩ := Polynomial.natDegree_eq_zero.mp hB0d
      apply hWronsk_ne
      rw [← ha₀, ← hb₀, Polynomial.derivative_C, Polynomial.derivative_C]; ring
    -- Step 2: Specialization `SpecEq E (Q (m, n)) α`!
    have hspec_gen : SpecEq E P_gen id :=
      ⟨∅, fun x₀ y₀ h _ => ⟨(ffEvalAt_genX E x₀ y₀).1, (ffEvalAt_genY E x₀ y₀).1, by
        rw [(ffEvalAt_genX E x₀ y₀).2, (ffEvalAt_genY E x₀ y₀).2]; exact ⟨h, rfl⟩⟩⟩
    have hspec_frob : SpecEq E P_frob φ :=
      ⟨∅, fun x₀ y₀ h _ => by
        have hx := ffEvalAt_pow E h.left (ffEvalAt_genX E x₀ y₀).1 q
        have hy := ffEvalAt_pow E h.left (ffEvalAt_genY E x₀ y₀).1 q
        refine ⟨hx.1, hy.1, ?_⟩
        rw [hx.2, hy.2, (ffEvalAt_genX E x₀ y₀).2, (ffEvalAt_genY E x₀ y₀).2]
        have hφ_some := Affine.Point.map_some (W' := W) σ h
        simp only [hσ] at hφ_some
        exact ⟨_, hφ_some⟩⟩
    have hspec_Q : SpecEq E (Q (m, n)) α := by
      have h1 := specEq_zsmul E hspec_gen m
      have h2 := specEq_neg E (specEq_zsmul E hspec_frob n)
      have h3 := specEq_add E h1 h2
      simpa only [Q, α, sub_eq_add_neg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, id_eq] using h3
    obtain ⟨S_spec, hS_spec⟩ := hspec_Q
    -- Step 3: Apply `fiber_card_eq_deg` to `α` and `A / B`!
    have hspec_eval : ∀ (x₀ y₀ : k) (h : E.toAffine.Nonsingular x₀ y₀),
        x₀ ∉ S_spec → B.eval x₀ ≠ 0 →
          ∃ (y' : k) (h' : E.toAffine.Nonsingular (A.eval x₀ / B.eval x₀) y'),
            α (.some x₀ y₀ h) = .some (A.eval x₀ / B.eval x₀) y' h' := by
      intro x₀ y₀ h hx_ns hBx0
      have hs := hS_spec x₀ y₀ h hx_ns
      rw [hQ_eq] at hs
      obtain ⟨_, _, hns', hα_eq⟩ := hs
      have hx_ev : ffEvalAt E x₀ y₀ xQ = A.eval x₀ / B.eval x₀ := by
        have hrf := rfEvalAt_eq_of_div (x₀ := x₀) hBx0 huQ
        have hff := ffEvalAt_algebraMap E (y₀ := y₀) hrf.1
        rw [← hxQ_eq, hff.2, hrf.2]
      have hns'' : E.toAffine.Nonsingular (A.eval x₀ / B.eval x₀) (ffEvalAt E x₀ y₀ yQ) := by
        rw [← hx_ev]; exact hns'
      refine ⟨ffEvalAt E x₀ y₀ yQ, hns'', ?_⟩
      rw [hα_eq]; congr 1
    have hcard_ker := fiber_card_eq_deg E α A B hB0 hcop hWronsk_ne S_spec hspec_eval
    have hcard_eq : Nat.card {P : E.toAffine.Point // m • P = n • Affine.Point.map (W' := W) σ P} = d (m, n) := by
      rw [hd_eq, ← hcard_ker]
      refine Nat.card_congr
        { toFun := fun P => ⟨P.1, sub_eq_zero.mpr P.2⟩
          invFun := fun P => ⟨P.1, sub_eq_zero.mp P.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    exact_mod_cast hcard_eq.symm

end SpecializationAndMain

end FrobDeg

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  FrobDeg.frob_degree_polynomial
