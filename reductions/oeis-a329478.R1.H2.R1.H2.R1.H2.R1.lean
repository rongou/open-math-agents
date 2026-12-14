import OMAReductions.R_oeis_a329478_R1_H2_R1_H2_R1

-- Reduction oeis-a329478.R1.H2.R1.H2.R1.H2.R1 of step oeis-a329478.R1.H2.R1.H2.R1.H2
-- Credit: @MK-Henry

/-!
# The global part (Satz G): the isogeny polynomials `A`, `B` from the CM curve over `O`

Notation: `P₈(k) = 0`, `5 gt = …` (so `gt² - gt + 4 = 0`), `t = -z`. Legendre model `y² = X³ + a X² + b X`
(`F = X³ + a X² + b X`), twisted curve `W_F : y² = x³ + a F x² + b F² x` over `K(X)`, `P0 = (F X, F²)`,
`P1 = φ P0 = (F N/Den, F² Wp/(gt Den²))`, `φ` the endomorphism of degree 4 with multiplier `gt`. The curve data
`a, b, c, t, N, Den` are explicit (`N`, `Den` as integer coefficient matrices in `k` and `X`; `Wp = N′ Den - N Den′`).

The hypotheses are the four polynomial identities over `ℤ[k]/(P₈)` (with `2, 3, 5` inverted) that the argument needs
about these data; each is proved by certificates:
* `H1`: `F Wp² = gt² Den (N³ + a N² Den + b N Den²)` (`φ P0` is a point), `U N + V Den = 1`, leading terms of
  `N`, `Den`, `Wp`, and `b`, `a² - 4b` are units.
* `H2`: the height certificates `Np · (…) = Zp · gt² Den² (N - X Den)²` for `P0 ± P1` (heights `≤ 6`, `≤ 4`).
* `H3`, `H4`: at the 5-torsion points `ρ = -c` and `ρ = t - c` of the specialised curve: tangent and chord
  (`2ρ`, `3ρ = -2ρ`), the values `N(ρ) = x(2ρ) Den(ρ)`, `Wp(ρ) = -g(2ρ) gt Den(ρ)²` and the needed units.

Proof of `main` (b12g_core, b12g_satzG3; development lean-a329478/b12/glob): `O ⊂ K = Frac O`, residue field
`κ = O/(p)`; lattice `Q(v) = v.1 P0 + v.2 P1` with heights `v.1² + v.1 v.2 + 4 v.2²` over `K` and `κ`
(parallelogram law); reduction modulo `p` (local ring of `O[X]` at `ker(map red)`); `R = x(Q(m0, n0))` has height
`p`, multiplier `la` (differential) and `deg num R = deg denom R + 1` (leading terms at infinity); Wronskian modulo
`p` gives the shape `A ≡ a_p Xᵖ`, `B ≡ B(0)`; specialisation at the 5-torsion points (local ring of `K[X]` at
`X - ρ`); Tate shift `X ↦ X - c`.
-/

namespace OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1

open Polynomial

universe u

/-- The curve data I: `φ P0` lies on the twisted curve (D1), `N`, `Den` coprime (D2), leading terms, units. -/
def H1 : Prop := ∀ (O : Type) [CommRing O] (k gt a b : O) (N Den Wp : O[X]),
    k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
    IsUnit (30 : O) →
    5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 →
    2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 →
    2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 →
    (2 ^ 12 * 5 : O[X]) * N = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    (2 ^ 4 * 5 : O[X]) * Den = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    Wp = derivative N * Den - N * derivative Den →
    (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2) ∧ (∃ U V : O[X], U * N + V * Den = 1) ∧
      N.natDegree ≤ 4 ∧ N.coeff 4 * gt ^ 2 = 1 ∧ Den.natDegree ≤ 3 ∧ Den.coeff 3 = 1 ∧ Wp.natDegree ≤ 6 ∧
      IsUnit b ∧ IsUnit (a ^ 2 - 4 * b)

/-- The curve data II: the height certificates for `P0 + P1` and `P0 - P1` (D6±). -/
def H2 : Prop := ∀ (O : Type) [CommRing O] (k gt a b : O) (N Den Wp : O[X]),
    k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
    IsUnit (30 : O) →
    5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 →
    2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 →
    2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 →
    (2 ^ 12 * 5 : O[X]) * N = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    (2 ^ 4 * 5 : O[X]) * Den = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    Wp = derivative N * Den - N * derivative Den →
    ∀ F M S : O[X], F = X ^ 3 + C a * X ^ 2 + C b * X → M = N - X * Den → S = C (gt ^ 2) * Den ^ 2 * M ^ 2 →
      ∃ Zp Np Zm Nm : O[X], Np * (F * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) = Zp * S ∧
        Nm * (F * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * S - C (gt ^ 2) * N * Den * M ^ 2) = Zm * S ∧
        Zp.natDegree ≤ 6 ∧ Np.natDegree ≤ 5 ∧ Np.coeff 5 = 1 ∧ Zm.natDegree ≤ 4 ∧ Nm.natDegree ≤ 3 ∧ Nm.coeff 3 = 1

/-- The curve data III: tangent and chord at the 5-torsion point `ρ = -c` (`2ρ = t - c`), `φ` there. -/
def H3 : Prop := ∀ (O : Type) [CommRing O] (k gt a b c t : O) (N Den Wp : O[X]),
    k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
    IsUnit (30 : O) →
    5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 →
    2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 →
    2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 →
    2 ^ 2 * c = -(1) + 2 * k - k ^ 2 →
    2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7 →
    (2 ^ 12 * 5 : O[X]) * N = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    (2 ^ 4 * 5 : O[X]) * Den = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    Wp = derivative N * Den - N * derivative Den →
    ∀ r s f : O, r = -c → s = t - c → f = r ^ 3 + a * r ^ 2 + b * r →
      ∃ l2 l3 g : O, IsUnit f ∧ IsUnit (Den.eval r) ∧ IsUnit (s - r) ∧ 2 * f * l2 = 3 * r ^ 2 + 2 * a * r + b ∧
        s = f * l2 ^ 2 - a - 2 * r ∧ g = -(l2 * (s - r) + 1) ∧ l3 * (s - r) = g - 1 ∧ s = f * l3 ^ 2 - a - r - s ∧
        N.eval r = s * Den.eval r ∧ Wp.eval r = -g * gt * Den.eval r ^ 2

/-- The curve data IV: tangent and chord at the 5-torsion point `ρ = t - c` (`2ρ = -c`), `φ` there. -/
def H4 : Prop := ∀ (O : Type) [CommRing O] (k gt a b c t : O) (N Den Wp : O[X]),
    k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 →
    IsUnit (30 : O) →
    5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 →
    2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 →
    2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 →
    2 ^ 2 * c = -(1) + 2 * k - k ^ 2 →
    2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7 →
    (2 ^ 12 * 5 : O[X]) * N = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    (2 ^ 4 * 5 : O[X]) * Den = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 →
    Wp = derivative N * Den - N * derivative Den →
    ∀ r s f : O, r = t - c → s = -c → f = r ^ 3 + a * r ^ 2 + b * r →
      ∃ l2 l3 g : O, IsUnit f ∧ IsUnit (Den.eval r) ∧ IsUnit (s - r) ∧ 2 * f * l2 = 3 * r ^ 2 + 2 * a * r + b ∧
        s = f * l2 ^ 2 - a - 2 * r ∧ g = -(l2 * (s - r) + 1) ∧ l3 * (s - r) = g - 1 ∧ s = f * l3 ^ 2 - a - r - s ∧
        N.eval r = s * Den.eval r ∧ Wp.eval r = -g * gt * Den.eval r ^ 2

/-! from t5/PC_G2.lean -/
section
open Finset
theorem b12gG2_step (S : ℤ × ℤ → Prop)
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w))
    (a b c d : ℤ) (h1 : S (a, b)) (h2 : S (c, d)) (n1 : ¬ (a = 0 ∧ b = 0)) (n2 : ¬ (c = 0 ∧ d = 0))
    (n3 : ¬ (a + c = 0 ∧ b + d = 0)) (n4 : ¬ (a = c ∧ b = d)) (n5 : ¬ (a = -c ∧ b = -d))
    (n6 : ¬ (a + c = -a ∧ b + d = -b)) (n7 : ¬ (a + c = -c ∧ b + d = -d)) :
    S (a + c, b + d) := by
  have := hstep (a, b) (c, d) h1 h2
  simp only [ne_eq, Prod.ext_iff, Prod.mk_add_mk, Prod.neg_mk, Prod.fst_zero, Prod.snd_zero] at this
  exact this (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
theorem b12g_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have st := b12gG2_step S hstep
  have h0m : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using st 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using st 1 0 0 (-1) h10 h0m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hm11 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    simpa using st 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have h02 : S (0, 2) := by
    simpa using st 1 1 (-1) 1 h11 hm11 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  have hnat : ∀ k : ℕ, S ((k : ℤ), 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact h0
      | 1, _ => simpa using h10
      | 2, _ => simpa using h20
      | j + 3, ih =>
        have := st ((j + 2 : ℕ) : ℤ) 0 1 0 (ih (j + 2) (by omega)) h10 (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  have hrow0 : ∀ m : ℤ, S (m, 0) := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hnat k
    · simpa using hneg _ (hnat k)
  have hrow1 : ∀ m : ℤ, S (m, 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm; exact h01
    · simpa using st m 0 0 1 (hrow0 m) h01 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
  have hpos : ∀ k : ℕ, ∀ m : ℤ, S (m, (k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => simpa using hrow1
    | succ j ih =>
      intro m
      by_cases hm : m = 0 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := hm
        simpa [show ((0 : ℕ) : ℤ) + 1 + 1 = 2 by norm_num] using h02
      · have := st m ((j : ℤ) + 1) 0 1 (ih m) h01 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
  intro v
  obtain ⟨m, n⟩ := v
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have := hneg _ (hpos (-n - 1).toNat (-m))
    have e : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this
  · subst hn; exact hrow0 m
  · have := hpos (n - 1).toNat m
    have e : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
    rw [e] at this
    simpa using this
end

/-! from t5/PC_G3.lean -/
section
open Finset
theorem b12gG3_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2
theorem b12gG3_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12gG3_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (x g : RatFunc K) :
    W.Equation (F * x) (F ^ 2 * g) ↔
      F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only
  constructor
  · intro h
    have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
        algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
  · intro h
    linear_combination F ^ 3 * h
theorem b12g_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  subst hF
  exact b12gG3_Fne a b
theorem b12g_tw_eq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG3_Fne a b
  obtain ⟨h, -⟩ := hP
  exact (b12gG3_eqn a b F hF0 W hW x g).mp h.1
theorem b12g_tw_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG3_Fne a b
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, b12gG3_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp
end

/-! from t5/PC_G6.lean -/
section
open Finset
theorem b12gG6_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
theorem b12gG6_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2
theorem b12gG6_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12gG6_tweq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  obtain ⟨h, -⟩ := hP
  have h1 := h.1
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  dsimp only at h1
  have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
theorem b12gG6_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine b12gG6_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring
theorem b12gG6_twunique {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (P : W.Point) (x g x' g' : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h)
    (hP' : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x') (F ^ 2 * g') h) :
    x = x' ∧ g = g' := by
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩
theorem b12gG6_const {K : Type*} [Field K] (a b : K) (x : RatFunc K)
    (hcub : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x = 0) :
    ∃ c : K, x = algebraMap K (RatFunc K) c := by
  have hd0 : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero x)
  have hN : algebraMap K[X] (RatFunc K) (RatFunc.num x) =
      x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) :=
    (div_eq_iff hd0).mp (RatFunc.num_div_denom x)
  have hP : RatFunc.num x ^ 3 + C a * RatFunc.num x ^ 2 * RatFunc.denom x +
      C b * RatFunc.num x * RatFunc.denom x ^ 2 = 0 := by
    apply RatFunc.algebraMap_injective K
    simp only [map_add, map_mul, map_pow, map_zero, b12gG6_amC]
    rw [hN]
    linear_combination (algebraMap K[X] (RatFunc K) (RatFunc.denom x)) ^ 3 * hcub
  have hdvd : RatFunc.denom x ∣ RatFunc.num x ^ 3 :=
    ⟨-(C a * RatFunc.num x ^ 2 + C b * RatFunc.num x * RatFunc.denom x), by linear_combination hP⟩
  have hu : IsUnit (RatFunc.denom x) :=
    ((RatFunc.isCoprime_num_denom x).pow_left (m := 3)).isUnit_of_dvd' hdvd dvd_rfl
  have hd1 : RatFunc.denom x = 1 := (RatFunc.monic_denom x).eq_one_of_isUnit hu
  rw [hd1] at hP hN
  rw [map_one, mul_one] at hN
  have key : ∃ c : K, RatFunc.num x = C c := by
    by_cases hn : RatFunc.num x = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    by_cases hna : RatFunc.num x + C a = 0
    · exact ⟨-a, by rw [eq_neg_of_add_eq_zero_left hna, map_neg]⟩
    have h2 : RatFunc.num x * (RatFunc.num x * (RatFunc.num x + C a) + C b) = 0 := by
      linear_combination hP
    have q := (mul_eq_zero.mp h2).resolve_left hn
    have hm : RatFunc.num x * (RatFunc.num x + C a) = -C b := by linear_combination q
    have hdeg := congrArg natDegree hm
    rw [natDegree_mul hn hna, natDegree_neg, natDegree_C] at hdeg
    exact ⟨_, eq_C_of_natDegree_eq_zero (by omega)⟩
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rw [← hN, hc, b12gG6_amC]⟩
theorem b12gG6_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine b12gG6_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
theorem b12gG6_chord_sumprod {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 x4 g4 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h)) (hx : x1 ≠ x2)
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h)) (hP4 : (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * (x4)) (F ^ 2 * (g4)) h)) :
    (x1 - x2) ^ 2 * (x3 + x4) = 2 * ((x1 * x2 + algebraMap K (RatFunc K) b) * (x1 + x2) +
        2 * algebraMap K (RatFunc K) a * x1 * x2) ∧
      (x1 - x2) ^ 2 * (x3 * x4) = (x1 * x2 - algebraMap K (RatFunc K) b) ^ 2 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  have e1 := b12gG6_tweq a b F hF0 W hW P1 x1 g1 hP1
  have e2 := b12gG6_tweq a b F hF0 W hW P2 x2 g2 hP2
  have hd : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hd' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  have hS := b12gG6_chord a b F hF W hW P1 P2 x1 g1 x2 g2 ((g2 - g1) / (x2 - x1)) _ _ hP1 hP2 hx
    (div_mul_cancel₀ _ hd) rfl rfl
  have hD := b12gG6_chord a b F hF W hW P1 (-P2) x1 g1 x2 (-g2) ((-g2 - g1) / (x2 - x1)) _ _ hP1
    (b12gG6_twneg a b F W hW P2 x2 g2 hP2) hx (div_mul_cancel₀ _ hd) rfl rfl
  rw [← sub_eq_add_neg] at hD
  have u3 := (b12gG6_twunique F hF0 W (P1 + P2) x3 g3 _ _ hP3 hS).1
  have u4 := (b12gG6_twunique F hF0 W (P1 - P2) x4 g4 _ _ hP4 hD).1
  have k3 : (x1 - x2) ^ 2 * x3 = F * (g2 - g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u3]
    field_simp
    ring
  have k4 : (x1 - x2) ^ 2 * x4 = F * (g2 + g1) ^ 2 -
      (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2 := by
    rw [u4]
    field_simp
    ring
  constructor
  · linear_combination k3 + k4 + 2 * e1 + 2 * e2
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd')
    linear_combination ((x1 - x2) ^ 2 * x4) * k3 +
      (F * (g2 - g1) ^ 2 - (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * k4 +
      (-(F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e1 +
      ((F * g2 ^ 2 - F * g1 ^ 2 +
        (x2 ^ 3 + algebraMap K (RatFunc K) a * x2 ^ 2 + algebraMap K (RatFunc K) b * x2) -
        (x1 ^ 3 + algebraMap K (RatFunc K) a * x1 ^ 2 + algebraMap K (RatFunc K) b * x1)) -
        2 * (algebraMap K (RatFunc K) a + x1 + x2) * (x1 - x2) ^ 2) * e2
theorem b12gG6_dbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (g = 0 → P + P = 0 ∧ ∃ c : K, x = algebraMap K (RatFunc K) c) ∧
    (g ≠ 0 → x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 ∧
      ∃ g' : RatFunc K, (∃ h, P + P = WeierstrassCurve.Affine.Point.some (F * ((x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x)))) (F ^ 2 * (g')) h)) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  have he := b12gG6_tweq a b F hF0 W hW P x g hP
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = algebraMap K (RatFunc K) b * F ^ 2 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · subst hg
    refine ⟨WeierstrassCurve.Affine.Point.add_self_of_Y_eq ?_, ?_⟩
    · simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
      ring
    · refine b12gG6_const a b x ?_
      rw [← he]
      ring
  · have hc : x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x ≠ 0 := by
      rw [← he]
      exact mul_ne_zero hF0 (pow_ne_zero 2 hg)
    refine ⟨hc, ?_⟩
    have h2' : (2 : RatFunc K) ≠ 0 := by
      have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h2
      rwa [map_ofNat] at this
    have h4 : (4 : RatFunc K) ≠ 0 := by
      rw [show (4 : RatFunc K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2' h2'
    have hy : F ^ 2 * g ≠ W.negY (F * x) (F ^ 2 * g) := by
      intro e
      simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
      have e' : (2 * F ^ 2) * g = 0 := by linear_combination e
      rcases mul_eq_zero.mp e' with e'' | e''
      · exact mul_ne_zero h2' (pow_ne_zero 2 hF0) e''
      · exact hg e''
    have hden : F ^ 2 * g - W.negY (F * x) (F ^ 2 * g) ≠ 0 := sub_ne_zero.mpr hy
    have hsl : W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g) =
        (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) / (2 * g) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_div_iff hden (mul_ne_zero h2' hg)]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
      ring
    have hl2 : ((3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) /
        (2 * g)) ^ 2 * (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
          algebraMap K (RatFunc K) b * x)) =
        F * (3 * x ^ 2 + 2 * algebraMap K (RatFunc K) a * x + algebraMap K (RatFunc K) b) ^ 2 := by
      rw [← he, div_pow]
      field_simp
      ring
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine ⟨W.addY (F * x) (F * x) (F ^ 2 * g) (W.slope (F * x) (F * x) (F ^ 2 * g) (F ^ 2 * g)) /
      F ^ 2, b12gG6_of _ _ rfl ?_ ?_⟩
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2, zero_mul, add_zero, mul_div_assoc',
        eq_div_iff (mul_ne_zero h4 hc)]
      linear_combination hl2
    · field_simp
theorem b12gG6_numden {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = A.natDegree ∧
    (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree = B.natDegree := by
  set x := algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B with hxdef
  have hx : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr rfl
  have hc := RatFunc.isCoprime_num_denom x
  have h1 : x.num ∣ A := hc.dvd_of_dvd_mul_right ⟨B, by rw [← hx]⟩
  have h2 : A ∣ x.num := hAB.dvd_of_dvd_mul_right ⟨x.denom, by rw [hx]⟩
  have h3 : x.denom ∣ B := hc.symm.dvd_of_dvd_mul_left ⟨A, by rw [hx, mul_comm]⟩
  have h4 : B ∣ x.denom := hAB.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← hx, mul_comm]⟩
  exact ⟨natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h3 h4))⟩
theorem b12gG6_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  obtain ⟨h1, h2⟩ := b12gG6_numden A B hB hAB
  rw [h1, h2]
theorem b12gG6_le_mul {K : Type*} [Field K] (h T : K[X]) (hh : h ≠ 0) :
    T.natDegree ≤ (h * T).natDegree := by
  by_cases hT : T = 0
  · simp [hT]
  · rw [natDegree_mul hh hT]; omega
theorem b12gG6_cert {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) : ∃ e e' e'' : K[X],
      e * (A1 * A2) + e' * (B1 * B2) + e'' * (A1 * B2 + A2 * B1) = 1 := by
  obtain ⟨u, v, hu⟩ := h1
  obtain ⟨u', v', hu'⟩ := h2
  refine ⟨u * u' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1)))
      + B1 * B2 * (2 * u * u' * v * v' - (u * v') ^ 2 - (v * u') ^ 2),
    v * v' * ((u * u' * (A1 * A2) + v * v' * (B1 * B2)) + 2 * (u * v' * (A1 * B2) + v * u' * (A2 * B1))),
    (u * v') ^ 2 * (A1 * B2) + (v * u') ^ 2 * (A2 * B1), ?_⟩
  linear_combination ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * (u' * A2 + v' * B2) * hu
    + ((u * A1 + v * B1) * (u' * A2 + v' * B2) + 1) * hu'
theorem b12gG6_unit_deg {K : Type*} [Field K] (B : K[X]) (h : IsCoprime 0 B) : B.natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
theorem b12gG6_degkey {K : Type*} [Field K] (A1 B1 A2 B2 : K[X]) (h1 : IsCoprime A1 B1)
    (h2 : IsCoprime A2 B2) (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) :
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * A2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (B1 * B2).natDegree ∨
    max A1.natDegree B1.natDegree + max A2.natDegree B2.natDegree ≤ (A1 * B2 + A2 * B1).natDegree := by
  by_cases hA1 : A1 = 0
  · subst hA1
    have hb1 := b12gG6_unit_deg B1 h1
    simp only [zero_mul, zero_add]
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
    · right; right
      by_cases hA2 : A2 = 0
      · subst hA2; simp only [natDegree_zero] at c2 ⊢; omega
      · rw [natDegree_mul hA2 hB1]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  by_cases hA2 : A2 = 0
  · subst hA2
    have hb2 := b12gG6_unit_deg B2 h2
    simp only [zero_mul, mul_zero, add_zero]
    rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1
    · right; right
      rw [natDegree_mul hA1 hB2]; simp only [natDegree_zero]; omega
    · right; left
      rw [natDegree_mul hB1 hB2]; simp only [natDegree_zero]; omega
  rcases le_or_gt B1.natDegree A1.natDegree with c1 | c1 <;>
    rcases le_or_gt B2.natDegree A2.natDegree with c2 | c2
  · left; rw [natDegree_mul hA1 hA2]; omega
  · right; right
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_mul hA1 hB2]
    · omega
    · rw [natDegree_mul hA2 hB1]; omega
  · right; right
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> rw [natDegree_mul hA2 hB1]
    · omega
    · rw [natDegree_mul hA1 hB2]; omega
  · right; left; rw [natDegree_mul hB1 hB2]; omega
theorem b12gG6_pair {K : Type*} [Field K] (z1 z2 : RatFunc K) (W0 W1 W2 : K[X]) (hW0 : W0 ≠ 0)
    (h1 : algebraMap K[X] (RatFunc K) W0 * (z1 + z2) = algebraMap K[X] (RatFunc K) W1)
    (h2 : algebraMap K[X] (RatFunc K) W0 * (z1 * z2) = algebraMap K[X] (RatFunc K) W2) (d : ℕ)
    (hd0 : W0.natDegree ≤ d) (hd1 : W1.natDegree ≤ d) (hd2 : W2.natDegree ≤ d) :
    (max (RatFunc.num (z1)).natDegree (RatFunc.denom (z1)).natDegree) + (max (RatFunc.num (z2)).natDegree (RatFunc.denom (z2)).natDegree) ≤ d := by
  set A1 := RatFunc.num z1
  set B1 := RatFunc.denom z1
  set A2 := RatFunc.num z2
  set B2 := RatFunc.denom z2
  have hB1 : B1 ≠ 0 := RatFunc.denom_ne_zero z1
  have hB2 : B2 ≠ 0 := RatFunc.denom_ne_zero z2
  have hc1 : IsCoprime A1 B1 := RatFunc.isCoprime_num_denom z1
  have hc2 : IsCoprime A2 B2 := RatFunc.isCoprime_num_denom z2
  have e1 : z1 = algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1 :=
    (RatFunc.num_div_denom z1).symm
  have e2 : z2 = algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2 :=
    (RatFunc.num_div_denom z2).symm
  have hb1 : algebraMap K[X] (RatFunc K) B1 ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hb2 : algebraMap K[X] (RatFunc K) B2 ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have k1 : W0 * (A1 * B2 + A2 * B1) = W1 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h1
    simp only [map_mul, map_add]
    rw [← h1]; field_simp
  have k2 : W0 * (A1 * A2) = W2 * (B1 * B2) := by
    apply RatFunc.algebraMap_injective K
    rw [e1, e2] at h2
    simp only [map_mul]
    rw [← h2]; field_simp
  obtain ⟨e, e', e'', he⟩ := b12gG6_cert A1 B1 A2 B2 hc1 hc2
  set h := e' * W0 + e * W2 + e'' * W1 with hh
  have hQ : B1 * B2 ≠ 0 := mul_ne_zero hB1 hB2
  have hW0' : W0 = B1 * B2 * h := by
    linear_combination (-W0) * he + e * k2 + e'' * k1
  have hh0 : h ≠ 0 := by rintro hz; rw [hz, mul_zero] at hW0'; exact hW0 hW0'
  have hW2' : W2 = h * (A1 * A2) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k2 + (A1 * A2) * hW0'
  have hW1' : W1 = h * (A1 * B2 + A2 * B1) := by
    apply mul_left_cancel₀ hQ
    linear_combination (-1 : K[X]) * k1 + (A1 * B2 + A2 * B1) * hW0'
  rcases b12gG6_degkey A1 B1 A2 B2 hc1 hc2 hB1 hB2 with k | k | k
  · have := b12gG6_le_mul h (A1 * A2) hh0; rw [← hW2'] at this; omega
  · have := b12gG6_le_mul h (B1 * B2) hh0; rw [show h * (B1 * B2) = B1 * B2 * h by ring, ← hW0'] at this; omega
  · have := b12gG6_le_mul h (A1 * B2 + A2 * B1) hh0; rw [← hW1'] at this; omega
theorem b12gG6_hm {K : Type*} [Field K] (p q : K[X]) (m n : ℕ) (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n ∧ (p * q).coeff (m + n) = p.coeff m * q.coeff n :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp hq), coeff_mul_add_eq_of_natDegree_le hp hq⟩
theorem b12gG6_Cm {K : Type*} [Field K] (c : K) (p : K[X]) (m : ℕ) (hp : p.natDegree ≤ m) :
    (C c * p).natDegree ≤ m ∧ (C c * p).coeff m = c * p.coeff m :=
  ⟨(natDegree_C_mul_le c p).trans hp, coeff_C_mul p⟩
theorem b12gG6_alg {K : Type*} [Field K] (a b α β : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0)
    (hab : a ^ 2 - 4 * b ≠ 0) (hne : ¬(α = 0 ∧ β = 0))
    (e1 : (α * α - b * (β * β)) * (α * α - b * (β * β)) = 0)
    (e2 : 4 * α * β * (α * α + a * α * β + b * (β * β)) = 0) : False := by
  have f1 : α * α - b * (β * β) = 0 := mul_self_eq_zero.mp e1
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun h => hne ⟨hα, h⟩
    rw [hα] at f1
    have : b * (β * β) = 0 := by linear_combination -f1
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  by_cases hβ : β = 0
  · rw [hβ] at f1
    exact hα (mul_self_eq_zero.mp (by linear_combination f1))
  have f2 : α * α + a * α * β + b * (β * β) = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h4
        · exact absurd h hα
      · exact absurd h hβ
    · exact h
  have f3 : β * (a * α + 2 * b * β) = 0 := by linear_combination f2 - f1
  have f4 : a * α + 2 * b * β = 0 := by
    rcases mul_eq_zero.mp f3 with h | h
    · exact absurd h hβ
    · exact h
  have f5 : (b * (β * β)) * (a ^ 2 - 4 * b) = 0 := by
    linear_combination (-a ^ 2) * f1 + (a * α - 2 * b * β) * f4
  rcases mul_eq_zero.mp f5 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact hb h
    · exact hβ (mul_self_eq_zero.mp h)
  · exact hab h
theorem b12gG6_cop {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    IsCoprime ((A ^ 2 - C b * B ^ 2) ^ 2) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hC4 : IsUnit (C (4 : K)) := isUnit_C.mpr (Ne.isUnit h4)
  have hCb : IsUnit (C b) := isUnit_C.mpr (Ne.isUnit hb)
  have hCd : IsUnit (C (b * (4 * b - a ^ 2))) := by
    refine isUnit_C.mpr (Ne.isUnit (mul_ne_zero hb ?_))
    intro h; apply hab; linear_combination -h
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hC4.ne_zero hA) hB) hc
  apply isCoprime_of_prime_dvd (fun h => hF2 h.2)
  intro z hz hz1 hz2
  have hE : z ∣ A ^ 2 - C b * B ^ 2 := hz.dvd_of_dvd_pow hz1
  have noB : ¬ z ∣ B := by
    intro hzB
    have : z ∣ A ^ 2 := by
      have := dvd_add hE (dvd_mul_of_dvd_right (dvd_pow hzB two_ne_zero) (C b))
      rwa [sub_add_cancel] at this
    exact hz.not_isUnit (hAB.isUnit_of_dvd' (hz.dvd_of_dvd_pow this) hzB)
  have noA : ¬ z ∣ A := by
    intro hzA
    have : z ∣ C b * B ^ 2 := by
      have := dvd_sub (dvd_pow hzA two_ne_zero) hE
      rwa [sub_sub_cancel] at this
    exact noB (hz.dvd_of_dvd_pow ((hCb.dvd_mul_left).mp this))
  rcases hz.dvd_or_dvd hz2 with h | h
  · rcases hz.dvd_or_dvd h with h | h
    · rcases hz.dvd_or_dvd h with h | h
      · exact hz.not_isUnit (isUnit_of_dvd_unit h hC4)
      · exact noA h
    · exact noB h
  · have hd : z ∣ B * (C a * A + 2 * C b * B) := by
      have := dvd_sub h hE
      rwa [show A ^ 2 + C a * A * B + C b * B ^ 2 - (A ^ 2 - C b * B ^ 2) =
        B * (C a * A + 2 * C b * B) by ring] at this
    rcases hz.dvd_or_dvd hd with h' | h'
    · exact noB h'
    · have := dvd_sub (dvd_mul_of_dvd_right hE (C a ^ 2)) (dvd_mul_of_dvd_right h' (C a * A - 2 * C b * B))
      rw [show C a ^ 2 * (A ^ 2 - C b * B ^ 2) - (C a * A - 2 * C b * B) * (C a * A + 2 * C b * B) =
        C (b * (4 * b - a ^ 2)) * B ^ 2 by
          simp only [map_mul, map_sub, map_pow, map_ofNat]; ring] at this
      exact noB (hz.dvd_of_dvd_pow ((hCd.dvd_mul_left).mp this))
theorem b12gG6_dbl_deg {K : Type*} [Field K] (a b : K) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) (hA : A ≠ 0)
    (hc : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) / algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)))).natDegree) =
      4 * max A.natDegree B.natDegree := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hF2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by rwa [Ne, C_eq_zero]) hA) hB) hc
  rw [b12gG6_ht_coprime _ _ hF2 (b12gG6_cop a b h2 hb hab A B hB hAB hA hc)]
  set d := max A.natDegree B.natDegree with hd
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  set α := A.coeff d
  set β := B.coeff d
  have hne : ¬(α = 0 ∧ β = 0) := by
    rintro ⟨h1, h1'⟩
    rcases le_total B.natDegree A.natDegree with c | c
    · have : d = A.natDegree := by omega
      have h1 : A.coeff d = 0 := h1
      rw [this] at h1; exact hA (leadingCoeff_eq_zero.mp h1)
    · have : d = B.natDegree := by omega
      have h1' : B.coeff d = 0 := h1'
      rw [this] at h1'; exact hB (leadingCoeff_eq_zero.mp h1')
  obtain ⟨dAA, cAA⟩ := b12gG6_hm A A d d hAd hAd
  obtain ⟨dBB, cBB⟩ := b12gG6_hm B B d d hBd hBd
  obtain ⟨dbBB, cbBB⟩ := b12gG6_Cm b (B * B) (d + d) dBB
  obtain ⟨daA, caA⟩ := b12gG6_Cm a A d hAd
  obtain ⟨daAB, caAB⟩ := b12gG6_hm (C a * A) B d d daA hBd
  obtain ⟨d4A, c4A⟩ := b12gG6_Cm 4 A d hAd
  obtain ⟨d4AB, c4AB⟩ := b12gG6_hm (C 4 * A) B d d d4A hBd
  have dE : (A * A - C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_sub_le _ _).trans (max_le dAA dbBB)
  have cE : (A * A - C b * (B * B)).coeff (d + d) = α * α - b * (β * β) := by
    rw [coeff_sub, cAA, cbBB, cBB]
  have dG : (A * A + C a * A * B + C b * (B * B)).natDegree ≤ d + d :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le dAA daAB)) dbBB)
  have cG : (A * A + C a * A * B + C b * (B * B)).coeff (d + d) = α * α + a * α * β + b * (β * β) := by
    rw [coeff_add, coeff_add, cAA, caAB, caA, cbBB, cBB]
  obtain ⟨dF1, cF1⟩ := b12gG6_hm _ _ _ _ dE dE
  obtain ⟨dF2, cF2⟩ := b12gG6_hm _ _ _ _ d4AB dG
  rw [cE] at cF1
  rw [cG, c4AB, c4A] at cF2
  have e1 : (A ^ 2 - C b * B ^ 2) ^ 2 = (A * A - C b * (B * B)) * (A * A - C b * (B * B)) := by ring
  have e2 : C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) =
      C 4 * A * B * (A * A + C a * A * B + C b * (B * B)) := by ring
  have e4 : 4 * d = d + d + (d + d) := by omega
  rw [e1, e2, e4]
  apply le_antisymm (max_le dF1 dF2)
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have z1 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have z2 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  rw [cF1] at z1
  rw [cF2] at z2
  exact b12gG6_alg a b α β h2 hb hab hne z1 (by linear_combination z2)
theorem b12gG6_tw_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, b12gG6_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp
theorem b12gG6_tw_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl
theorem b12gG6_Dtw {K : Type*} [Field K] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    Dp P = max (RatFunc.num x).natDegree (RatFunc.denom x).natDegree := by
  obtain ⟨h, rfl⟩ := hP
  rw [hDps, mul_div_cancel_left₀ x hF0]
theorem b12gG6_Dneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (-P) = Dp P := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  by_cases hP : P = 0
  · rw [hP, neg_zero]
  obtain ⟨x, g, hxg⟩ := b12gG6_tw_exists a b F hF W hW P hP
  rw [b12gG6_Dtw F hF0 W Dp hDps _ x (-g) (b12gG6_twneg a b F W hW P x g hxg),
    b12gG6_Dtw F hF0 W Dp hDps _ x g hxg]
theorem b12gG6_Dconst {K : Type*} [Field K] (c : K) :
    max (RatFunc.num (algebraMap K (RatFunc K) c)).natDegree
      (RatFunc.denom (algebraMap K (RatFunc K) c)).natDegree = 0 := by
  have e : algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one, b12gG6_amC]
  rw [e, b12gG6_ht_coprime _ _ one_ne_zero isCoprime_one_right]
  simp
theorem b12gG6_Ddbl {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) : Dp (P + P) = 4 * Dp P := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  by_cases hP : P = 0
  · rw [hP, add_zero, hDp0]
  obtain ⟨x, g, hxg⟩ := b12gG6_tw_exists a b F hF W hW P hP
  rw [b12gG6_Dtw F hF0 W Dp hDps P x g hxg]
  obtain ⟨hz, hnz⟩ := b12gG6_dbl a b F hF W hW h2 P x g hxg
  by_cases hg : g = 0
  · obtain ⟨h00, c, hc⟩ := hz hg
    rw [h00, hDp0, hc, b12gG6_Dconst]
  obtain ⟨hcx, g', hP2⟩ := hnz hg
  rw [b12gG6_Dtw F hF0 W Dp hDps _ _ g' hP2]
  have hB : RatFunc.denom x ≠ 0 := RatFunc.denom_ne_zero x
  have hAB : IsCoprime (RatFunc.num x) (RatFunc.denom x) := RatFunc.isCoprime_num_denom x
  have hβ : algebraMap K[X] (RatFunc K) (RatFunc.denom x) ≠ 0 := RatFunc.algebraMap_ne_zero hB
  have hx : x * algebraMap K[X] (RatFunc K) (RatFunc.denom x) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x) :=
    (eq_div_iff hβ).mp (RatFunc.num_div_denom x).symm
  set A := RatFunc.num x with hAdef
  set B := RatFunc.denom x with hBdef
  have hcB : (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) *
      algebraMap K[X] (RatFunc K) B ^ 3 = algebraMap K[X] (RatFunc K) A *
      (algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a * algebraMap K[X] (RatFunc K) A *
        algebraMap K[X] (RatFunc K) B + algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2) := by
    rw [← hx]; ring
  have hA : A ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A = 0 := by rw [h0, map_zero]
    rw [h1, zero_mul] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have hq : A ^ 2 + C a * A * B + C b * B ^ 2 ≠ 0 := by
    intro h0
    have h1 : algebraMap K[X] (RatFunc K) A ^ 2 + algebraMap K (RatFunc K) a *
        algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) B +
        algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) B ^ 2 = 0 := by
      have := congrArg (algebraMap K[X] (RatFunc K)) h0
      simpa only [map_add, map_mul, map_pow, map_zero, b12gG6_amC] using this
    rw [h1, mul_zero] at hcB
    exact hcx ((mul_eq_zero.mp hcB).resolve_right (pow_ne_zero 3 hβ))
  have h4K : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4 : (4 : RatFunc K) ≠ 0 := by
    have := (map_ne_zero (algebraMap K (RatFunc K))).mpr h4K
    rwa [map_ofNat] at this
  have hDn : algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hA) hB) hq)
    rwa [Ne, C_eq_zero]
  have ex : (x ^ 2 - algebraMap K (RatFunc K) b) ^ 2 / (4 * (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
      algebraMap K (RatFunc K) b * x)) = algebraMap K[X] (RatFunc K) ((A ^ 2 - C b * B ^ 2) ^ 2) /
      algebraMap K[X] (RatFunc K) (C 4 * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2)) := by
    rw [div_eq_div_iff (mul_ne_zero h4 hcx) hDn]
    simp only [map_add, map_mul, map_pow, map_sub, b12gG6_amC, map_ofNat]
    rw [← hx]; ring
  rw [ex, b12gG6_dbl_deg a b h2 hb hab A B hB hAB hA hq]
theorem b12gG6_le {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P Q : W.Point) : Dp (P + Q) + Dp (P - Q) ≤ 2 * Dp P + 2 * Dp Q := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gG6_Fne a b
  have hneg := b12gG6_Dneg a b F hF W hW Dp hDps
  have hdbl := b12gG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  by_cases hP : P = 0
  · rw [hP, zero_add, zero_sub, hneg]; omega
  by_cases hQ : Q = 0
  · rw [hQ, add_zero, sub_zero]; omega
  by_cases hPQ : P = Q
  · rw [hPQ, sub_self, hDp0, hdbl]; omega
  by_cases hPQ' : P = -Q
  · rw [hPQ', neg_add_cancel, hDp0, show -Q - Q = -(Q + Q) by abel]
    simp only [hneg, hdbl]; omega
  obtain ⟨x1, g1, h1⟩ := b12gG6_tw_exists a b F hF W hW P hP
  obtain ⟨x2, g2, h2'⟩ := b12gG6_tw_exists a b F hF W hW Q hQ
  have hx : x1 ≠ x2 := by
    rintro rfl
    rcases b12gG6_tw_xeq a b F hF W hW P Q x1 g1 g2 h1 h2' with e | e
    · exact hPQ e
    · exact hPQ' e
  have hS : P + Q ≠ 0 := fun e => hPQ' (eq_neg_of_add_eq_zero_left e)
  have hD : P - Q ≠ 0 := fun e => hPQ (sub_eq_zero.mp e)
  obtain ⟨x3, g3, h3⟩ := b12gG6_tw_exists a b F hF W hW _ hS
  obtain ⟨x4, g4, h4⟩ := b12gG6_tw_exists a b F hF W hW _ hD
  obtain ⟨r1, r2⟩ := b12gG6_chord_sumprod a b F hF W hW P Q x1 g1 x2 g2 x3 g3 x4 g4 h1 h2' hx h3 h4
  rw [b12gG6_Dtw F hF0 W Dp hDps _ _ _ h1, b12gG6_Dtw F hF0 W Dp hDps _ _ _ h2',
    b12gG6_Dtw F hF0 W Dp hDps _ _ _ h3, b12gG6_Dtw F hF0 W Dp hDps _ _ _ h4]
  have hB1 : RatFunc.denom x1 ≠ 0 := RatFunc.denom_ne_zero x1
  have hB2 : RatFunc.denom x2 ≠ 0 := RatFunc.denom_ne_zero x2
  have hβ1 : algebraMap K[X] (RatFunc K) (RatFunc.denom x1) ≠ 0 := RatFunc.algebraMap_ne_zero hB1
  have hβ2 : algebraMap K[X] (RatFunc K) (RatFunc.denom x2) ≠ 0 := RatFunc.algebraMap_ne_zero hB2
  have hx1 : x1 * algebraMap K[X] (RatFunc K) (RatFunc.denom x1) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x1) :=
    (eq_div_iff hβ1).mp (RatFunc.num_div_denom x1).symm
  have hx2 : x2 * algebraMap K[X] (RatFunc K) (RatFunc.denom x2) =
      algebraMap K[X] (RatFunc K) (RatFunc.num x2) :=
    (eq_div_iff hβ2).mp (RatFunc.num_div_denom x2).symm
  set A1 := RatFunc.num x1 with hA1def
  set B1 := RatFunc.denom x1 with hB1def
  set A2 := RatFunc.num x2 with hA2def
  set B2 := RatFunc.denom x2 with hB2def
  set d1 := max A1.natDegree B1.natDegree with hd1
  set d2 := max A2.natDegree B2.natDegree with hd2
  have dA1 : A1.natDegree ≤ d1 := le_max_left _ _
  have dB1 : B1.natDegree ≤ d1 := le_max_right _ _
  have dA2 : A2.natDegree ≤ d2 := le_max_left _ _
  have dB2 : B2.natDegree ≤ d2 := le_max_right _ _
  have du : (A1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dB2
  have dv : (A2 * B1).natDegree ≤ d1 + d2 := by
    have := natDegree_mul_le_of_le dA2 dB1; omega
  have dw : (A1 * A2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dA1 dA2
  have dt : (B1 * B2).natDegree ≤ d1 + d2 := natDegree_mul_le_of_le dB1 dB2
  have dW0 : ((A1 * B2 - A2 * B1) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le du dv)
    rw [max_self] at this; exact this
  have dW2 : ((A1 * A2 - C b * (B1 * B2)) ^ 2).natDegree ≤ 2 * (d1 + d2) := by
    have := natDegree_pow_le_of_le 2 (natDegree_sub_le_of_le dw ((natDegree_C_mul_le b _).trans dt))
    rw [max_self] at this; exact this
  have dW1 : (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
      C (2 * a) * (A1 * A2) * (B1 * B2))).natDegree ≤ 2 * (d1 + d2) := by
    refine (natDegree_C_mul_le _ _).trans ?_
    have e1 : (A1 * A2 + C b * (B1 * B2)).natDegree ≤ d1 + d2 :=
      natDegree_add_le_of_degree_le dw ((natDegree_C_mul_le b _).trans dt)
    have e2 : (A1 * B2 + A2 * B1).natDegree ≤ d1 + d2 := natDegree_add_le_of_degree_le du dv
    have e3 := natDegree_mul_le_of_le e1 e2
    have e4 : (C (2 * a) * (A1 * A2) * (B1 * B2)).natDegree ≤ d1 + d2 + (d1 + d2) :=
      natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans dw) dt
    have := natDegree_add_le_of_degree_le e3 e4
    omega
  have hW0 : (A1 * B2 - A2 * B1) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (sub_ne_zero.mpr fun e => hx ?_)
    have e' := congrArg (algebraMap K[X] (RatFunc K)) e
    simp only [map_mul] at e'
    rw [← hx1, ← hx2] at e'
    have : (x1 - x2) * (algebraMap K[X] (RatFunc K) B1 * algebraMap K[X] (RatFunc K) B2) = 0 := by
      linear_combination e'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_ne_zero hβ1 hβ2))
  have k1 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 + x4) =
      algebraMap K[X] (RatFunc K) (C 2 * ((A1 * A2 + C b * (B1 * B2)) * (A1 * B2 + A2 * B1) +
        C (2 * a) * (A1 * A2) * (B1 * B2))) := by
    simp only [map_add, map_mul, map_pow, map_sub, b12gG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r1
  have k2 : algebraMap K[X] (RatFunc K) ((A1 * B2 - A2 * B1) ^ 2) * (x3 * x4) =
      algebraMap K[X] (RatFunc K) ((A1 * A2 - C b * (B1 * B2)) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, b12gG6_amC, map_ofNat]
    rw [← hx1, ← hx2]
    linear_combination (algebraMap K[X] (RatFunc K) B1 ^ 2 * algebraMap K[X] (RatFunc K) B2 ^ 2) * r2
  have := b12gG6_pair x3 x4 _ _ _ hW0 k1 k2 (2 * (d1 + d2)) dW0 dW1 dW2
  omega
theorem b12g_parallelogram {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree)) :
    ∀ P Q : W.Point, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q := by
  intro P Q
  have hdbl := b12gG6_Ddbl a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hle := b12gG6_le a b F hF W hW h2 hb hab Dp hDp0 hDps
  have k1 := hle P Q
  have k2 := hle (P + Q) (P - Q)
  rw [show P + Q + (P - Q) = P + P by abel, show P + Q - (P - Q) = Q + Q by abel, hdbl, hdbl] at k2
  omega
end

/-! from t5/PC_G9.lean -/
section
open Finset
theorem b12gG9_rep {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    (algebraMap K[X] (RatFunc K) (derivative (RatFunc.num z)) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)
      - algebraMap K[X] (RatFunc K) (RatFunc.num z) * algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)))
      / algebraMap K[X] (RatFunc K) (RatFunc.denom z) ^ 2
    = (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 := by
  have hm : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  have hBi : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  have hmi : algebraMap K[X] (RatFunc K) (RatFunc.denom z) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hm
  have hG : A * RatFunc.denom z = RatFunc.num z * B := by
    apply RatFunc.algebraMap_injective K
    have h1 : algebraMap K[X] (RatFunc K) (RatFunc.num z) / algebraMap K[X] (RatFunc K) (RatFunc.denom z)
        = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B := by
      rw [RatFunc.num_div_denom, hz]
    rw [map_mul, map_mul]
    rw [div_eq_div_iff hmi hBi] at h1
    linear_combination -h1
  have hE := congrArg derivative hG
  simp only [derivative_mul] at hE
  have hG' := congrArg (algebraMap K[X] (RatFunc K)) hG
  have hE' := congrArg (algebraMap K[X] (RatFunc K)) hE
  simp only [map_mul, map_add] at hG' hE'
  rw [div_eq_div_iff (pow_ne_zero 2 hmi) (pow_ne_zero 2 hBi)]
  linear_combination (-(algebraMap K[X] (RatFunc K) B * algebraMap K[X] (RatFunc K) (RatFunc.denom z))) * hE'
    + (algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)) * algebraMap K[X] (RatFunc K) B
      + algebraMap K[X] (RatFunc K) (derivative B) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)) * hG'
theorem b12g_deriv_exists {K : Type*} [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), ∀ A : K[X],
      d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A) := by
  classical
  have hne : ∀ B : K[X], B ≠ 0 → algebraMap K[X] (RatFunc K) B ≠ 0 := fun B hB =>
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  let D : RatFunc K → RatFunc K := fun z =>
    (algebraMap K[X] (RatFunc K) (derivative (RatFunc.num z)) * algebraMap K[X] (RatFunc K) (RatFunc.denom z)
      - algebraMap K[X] (RatFunc K) (RatFunc.num z) * algebraMap K[X] (RatFunc K) (derivative (RatFunc.denom z)))
      / algebraMap K[X] (RatFunc K) (RatFunc.denom z) ^ 2
  have hrep : ∀ (A B : K[X]), B ≠ 0 →
      D (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) =
      (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 :=
    fun A B hB => b12gG9_rep _ A B hB rfl
  have hall : ∀ z : RatFunc K, ∃ A B : K[X], B ≠ 0 ∧
      z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B :=
    fun z => ⟨_, _, RatFunc.denom_ne_zero z, (RatFunc.num_div_denom z).symm⟩
  have hadd : ∀ z w : RatFunc K, D (z + w) = D z + D w := by
    intro z w
    obtain ⟨A1, B1, hB1, rfl⟩ := hall z
    obtain ⟨A2, B2, hB2, rfl⟩ := hall w
    have h1 := hne B1 hB1
    have h2 := hne B2 hB2
    have e : algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1
        + algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2
        = algebraMap K[X] (RatFunc K) (A1 * B2 + A2 * B1) / algebraMap K[X] (RatFunc K) (B1 * B2) := by
      simp only [map_add, map_mul]
      field_simp
    rw [e, hrep _ _ (mul_ne_zero hB1 hB2), hrep _ _ hB1, hrep _ _ hB2]
    simp only [map_add, map_mul, derivative_mul]
    field_simp
    ring
  have hmul : ∀ z w : RatFunc K, D (z * w) = z * D w + w * D z := by
    intro z w
    obtain ⟨A1, B1, hB1, rfl⟩ := hall z
    obtain ⟨A2, B2, hB2, rfl⟩ := hall w
    have h1 := hne B1 hB1
    have h2 := hne B2 hB2
    have e : algebraMap K[X] (RatFunc K) A1 / algebraMap K[X] (RatFunc K) B1
        * (algebraMap K[X] (RatFunc K) A2 / algebraMap K[X] (RatFunc K) B2)
        = algebraMap K[X] (RatFunc K) (A1 * A2) / algebraMap K[X] (RatFunc K) (B1 * B2) := by
      simp only [map_mul]
      field_simp
    rw [e, hrep _ _ (mul_ne_zero hB1 hB2), hrep _ _ hB1, hrep _ _ hB2]
    simp only [map_add, map_mul, derivative_mul]
    field_simp
    ring
  have hC : ∀ c : K, D (algebraMap K (RatFunc K) c) = 0 := by
    intro c
    have e : algebraMap K (RatFunc K) c
        = algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) 1 := by
      rw [map_one, div_one, IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
    rw [e, hrep _ _ one_ne_zero]
    simp
  have hsmul : ∀ (c : K) (z : RatFunc K), D (c • z) = c • D z := by
    intro c z
    rw [Algebra.smul_def, Algebra.smul_def, hmul, hC, mul_zero, add_zero]
  refine ⟨Derivation.mk' { toFun := D, map_add' := hadd, map_smul' := hsmul }
    (fun z w => by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; exact hmul z w), ?_⟩
  intro A
  have e : algebraMap K[X] (RatFunc K) A = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) 1 := by
    rw [map_one, div_one]
  show D (algebraMap K[X] (RatFunc K) A) = _
  rw [e, hrep _ _ one_ne_zero]
  simp
theorem b12g_dgl_poly {K : Type*} [Field K] (a b π : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A))
    (z g : RatFunc K) (hdz : d z = algebraMap K (RatFunc K) π * g)
    (heq : F * g ^ 2 = z ^ 3 + algebraMap K (RatFunc K) a * z ^ 2 + algebraMap K (RatFunc K) b * z)
    (A B : K[X]) (hB : B ≠ 0) (hz : z = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B)) :
    (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) =
        C (π ^ 2) * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) := by
  have hB' : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB
  have hCa : ∀ c : K, algebraMap K[X] (RatFunc K) (C c) = algebraMap K (RatFunc K) c := by
    intro c
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
  have hdz2 : d z = (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B))
      / algebraMap K[X] (RatFunc K) B ^ 2 := by
    rw [hz, Derivation.leibniz_div, hd, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have hE1 : algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B)
      = algebraMap K (RatFunc K) π * g * algebraMap K[X] (RatFunc K) B ^ 2 := by
    have h := hdz2.symm.trans hdz
    rwa [div_eq_iff (pow_ne_zero 2 hB')] at h
  have heq' : F * g ^ 2 * algebraMap K[X] (RatFunc K) B ^ 3 = algebraMap K[X] (RatFunc K) A ^ 3
      + algebraMap K (RatFunc K) a * algebraMap K[X] (RatFunc K) A ^ 2 * algebraMap K[X] (RatFunc K) B
      + algebraMap K (RatFunc K) b * algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) B ^ 2 := by
    rw [heq, hz]
    field_simp
  apply RatFunc.algebraMap_injective K
  rw [map_mul, map_mul, map_mul, map_mul, ← hF]
  simp only [map_pow, map_sub, map_mul, map_add, hCa]
  linear_combination F * (algebraMap K[X] (RatFunc K) (derivative A) * algebraMap K[X] (RatFunc K) B
      - algebraMap K[X] (RatFunc K) A * algebraMap K[X] (RatFunc K) (derivative B)
      + algebraMap K (RatFunc K) π * g * algebraMap K[X] (RatFunc K) B ^ 2) * hE1
    + algebraMap K (RatFunc K) π ^ 2 * algebraMap K[X] (RatFunc K) B * heq'
end

/-! from PG_A1.lean -/
section
theorem b12gA1_lin (f : ℤ → ℤ) (hf : ∀ k, f (k + 1) + f (k - 1) = 2 * f k) (h0 : f 0 = 0)
    (h1 : f 1 = 0) : ∀ k, f k = 0 := by
  have key : ∀ k : ℤ, f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := hf ((i : ℤ) + 1)
      simp only [add_sub_cancel_right] at this
      linarith [ih.1, ih.2]
    | pred i ih =>
      have := hf (-(i : ℤ))
      refine ⟨by linarith [ih.1, ih.2], ?_⟩
      simpa using ih.1
  exact fun k => (key k).1
theorem b12g_lattice (q : ℤ → ℤ → ℤ)
    (hq : ∀ m n m' n' : ℤ, q (m + m') (n + n') + q (m - m') (n - n') = 2 * q m n + 2 * q m' n')
    (h10 : q 1 0 = 1) (h01 : q 0 1 = 4) (h11 : q 1 1 ≤ 6) (h1m : q 1 (-1) ≤ 4) :
    ∀ m n : ℤ, q m n = m ^ 2 + m * n + 4 * n ^ 2 := by
  have h00 : q 0 0 = 0 := by have := hq 0 0 0 0; simp at this; linarith
  have hsum := hq 1 0 0 1
  simp only [add_zero, zero_add, sub_zero, zero_sub] at hsum
  have e11 : q 1 1 = 6 := by linarith
  have hm : ∀ n : ℤ, ∀ m : ℤ, (fun k => q k n - (k ^ 2 + k * n + 4 * n ^ 2)) (m + 1) +
      (fun k => q k n - (k ^ 2 + k * n + 4 * n ^ 2)) (m - 1) =
      2 * (fun k => q k n - (k ^ 2 + k * n + 4 * n ^ 2)) m := by
    intro n m
    have := hq m n 1 0
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h10
  have r0 := b12gA1_lin (fun k => q k 0 - (k ^ 2 + k * 0 + 4 * (0:ℤ) ^ 2)) (hm 0)
    (by norm_num [h00]) (by norm_num [h10])
  have r1 := b12gA1_lin (fun k => q k 1 - (k ^ 2 + k * 1 + 4 * (1:ℤ) ^ 2)) (hm 1)
    (by norm_num [h01]) (by norm_num [e11])
  intro m n
  have hn : ∀ k : ℤ, (fun k => q m k - (m ^ 2 + m * k + 4 * k ^ 2)) (k + 1) +
      (fun k => q m k - (m ^ 2 + m * k + 4 * k ^ 2)) (k - 1) =
      2 * (fun k => q m k - (m ^ 2 + m * k + 4 * k ^ 2)) k := by
    intro k
    have := hq m k 0 1
    simp only [add_zero, sub_zero] at this
    simp only
    linear_combination this + 2 * h01
  have r := b12gA1_lin (fun k => q m k - (m ^ 2 + m * k + 4 * k ^ 2)) hn
    (by simpa using r0 m) (by simpa using r1 m) n
  beta_reduce at r
  linarith
theorem b12gA1_st (S : ℤ × ℤ → Prop)
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → ((v.1 - 2 * v.2) % 5 = 1 ∨ (v.1 - 2 * v.2) % 5 = 4) →
      ((w.1 - 2 * w.2) % 5 = 2 ∨ (w.1 - 2 * w.2) % 5 = 3) → S (v + w))
    (a b c d m n : ℤ) (h1 : S (a, b)) (h2 : S (c, d))
    (hj : (((a - 2 * b) % 5 = 1 ∨ (a - 2 * b) % 5 = 4) ∧ ((c - 2 * d) % 5 = 2 ∨ (c - 2 * d) % 5 = 3)) ∨
      (((c - 2 * d) % 5 = 1 ∨ (c - 2 * d) % 5 = 4) ∧ ((a - 2 * b) % 5 = 2 ∨ (a - 2 * b) % 5 = 3)))
    (hm : a + c = m) (hn : b + d = n) : S (m, n) := by
  subst hm hn
  rcases hj with ⟨ha, hc⟩ | ⟨hc, ha⟩
  · have := hstep (a, b) (c, d) h1 h2 ha hc
    rw [Prod.mk_add_mk] at this
    exact this
  · have := hstep (c, d) (a, b) h2 h1 hc ha
    rw [Prod.mk_add_mk, add_comm c a, add_comm d b] at this
    exact this
theorem b12g_chain5 (S : ℤ × ℤ → Prop) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → ((v.1 - 2 * v.2) % 5 = 1 ∨ (v.1 - 2 * v.2) % 5 = 4) →
      ((w.1 - 2 * w.2) % 5 = 2 ∨ (w.1 - 2 * w.2) % 5 = 3) → S (v + w)) :
    ∀ v : ℤ × ℤ, (v.1 - 2 * v.2) % 5 ≠ 0 → S v := by
  have st := b12gA1_st S hstep
  have hm10 : S (-1, 0) := by simpa using hneg _ h10
  have h0m1 : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := st 1 0 0 1 1 1 h10 h01 (by omega) (by omega) (by omega)
  have h1m1 : S (1, -1) := st 1 0 0 (-1) 1 (-1) h10 h0m1 (by omega) (by omega) (by omega)
  have hm11 : S (-1, 1) := by simpa using hneg _ h1m1
  have main : ∀ N : ℕ, ∀ m n : ℤ, m ^ 2 + n ^ 2 ≤ (N : ℤ) → (m - 2 * n) % 5 ≠ 0 → S (m, n) := by
    intro N
    induction N with
    | zero =>
      intro m n hN hj
      have hm2 : m ^ 2 = 0 := le_antisymm (by push_cast at hN; nlinarith [sq_nonneg n]) (sq_nonneg m)
      have hn2 : n ^ 2 = 0 := le_antisymm (by push_cast at hN; nlinarith [sq_nonneg m]) (sq_nonneg n)
      have hm0 : m = 0 := (pow_eq_zero_iff two_ne_zero).mp hm2
      have hn0 : n = 0 := (pow_eq_zero_iff two_ne_zero).mp hn2
      subst hm0 hn0
      exact (hj (by norm_num)).elim
    | succ N ih =>
      have key : ∀ m n : ℤ, m ^ 2 + n ^ 2 ≤ (N : ℤ) + 1 →
          ((m - 2 * n) % 5 = 1 ∨ (m - 2 * n) % 5 = 2) → S (m, n) := by
        intro m n hN hc
        rcases hc with hc | hc
        · by_cases c1 : m ≤ -1
          · have hu := ih (m + 1) n (by nlinarith) (by omega)
            exact st (-1) 0 (m + 1) n m n hm10 hu (by omega) (by ring) (by ring)
          by_cases c2 : n ≤ -1
          · have hu := ih m (n + 1) (by nlinarith) (by omega)
            exact st 0 (-1) m (n + 1) m n h0m1 hu (by omega) (by ring) (by ring)
          by_cases c3 : 2 ≤ n - m
          · have hu := ih (m + 1) (n - 1) (by nlinarith) (by omega)
            exact st (-1) 1 (m + 1) (n - 1) m n hm11 hu (by omega) (by ring) (by ring)
          by_cases c4 : 2 ≤ m + n
          · have hu := ih (m - 1) (n - 1) (by nlinarith) (by omega)
            exact st 1 1 (m - 1) (n - 1) m n h11 hu (by omega) (by ring) (by ring)
          obtain ⟨hm | hm, hn | hn⟩ : (m = 0 ∨ m = 1) ∧ (n = 0 ∨ n = 1) := by
            clear hc hN
            omega
          all_goals subst hm hn
          all_goals first | exact h10 | (exfalso; omega)
        · by_cases c1 : 1 ≤ n
          · have hu := ih m (n - 1) (by nlinarith) (by omega)
            exact st 0 1 m (n - 1) m n h01 hu (by omega) (by ring) (by ring)
          by_cases c2 : m ≤ -1
          · have hu := ih (m + 1) n (by nlinarith) (by omega)
            exact st (-1) 0 (m + 1) n m n hm10 hu (by omega) (by ring) (by ring)
          by_cases c3 : 2 ≤ m - n
          · have hu := ih (m - 1) (n + 1) (by nlinarith) (by omega)
            exact st 1 (-1) (m - 1) (n + 1) m n h1m1 hu (by omega) (by ring) (by ring)
          by_cases c4 : 2 ≤ m + n
          · have hu := ih (m - 1) (n - 1) (by nlinarith) (by omega)
            exact st 1 1 (m - 1) (n - 1) m n h11 hu (by omega) (by ring) (by ring)
          obtain ⟨hm | hm, hn | hn⟩ : (m = 0 ∨ m = 1) ∧ (n = 0 ∨ n = -1) := by
            clear hc hN
            omega
          all_goals subst hm hn
          all_goals first | exact h0m1 | (exfalso; omega)
      intro m n hN hj
      push_cast at hN
      rcases (show ((m - 2 * n) % 5 = 1 ∨ (m - 2 * n) % 5 = 2) ∨
          ((m - 2 * n) % 5 = 3 ∨ (m - 2 * n) % 5 = 4) by omega) with hc | hc
      · exact key m n hN hc
      · have h' := key (-m) (-n) (by nlinarith) (by omega)
        simpa using hneg _ h'
  intro v hv
  exact main (v.1 ^ 2 + v.2 ^ 2).toNat v.1 v.2 (Int.self_le_toNat _) hv
theorem b12gA1_ne5 {G : Type*} [AddCommGroup G] (P : G) (hP : P ≠ 0) (h5 : (5 : ℤ) • P = 0)
    (k : ℤ) (hk : k % 5 ≠ 0) : k • P ≠ 0 := by
  intro h
  obtain ⟨s, t, hst⟩ : ∃ s t : ℤ, s * k = 1 + 5 * t := by
    rcases (show k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with h1 | h1 | h1 | h1
    · exact ⟨1, (k - 1) / 5, by omega⟩
    · exact ⟨3, (3 * k - 1) / 5, by omega⟩
    · exact ⟨2, (2 * k - 1) / 5, by omega⟩
    · exact ⟨4, (4 * k - 1) / 5, by omega⟩
  apply hP
  calc P = (s * k - t * 5) • P := by rw [show s * k - t * 5 = 1 by linarith, one_smul]
    _ = s • (k • P) - t • ((5 : ℤ) • P) := by rw [sub_smul, smul_smul, smul_smul]
    _ = 0 := by rw [h, h5, smul_zero, smul_zero, sub_zero]
theorem b12g_ord5 {G : Type*} [AddCommGroup G] (P : G) (hP : P ≠ 0) (h5 : (5 : ℤ) • P = 0)
    (m n : ℤ) (hm : m % 5 = 1 ∨ m % 5 = 4) (hn : n % 5 = 2 ∨ n % 5 = 3) :
    m • P ≠ 0 ∧ n • P ≠ 0 ∧ m • P ≠ n • P ∧ m • P ≠ -(n • P) := by
  have ne := b12gA1_ne5 P hP h5
  refine ⟨ne m (by omega), ne n (by omega), ?_, ?_⟩
  · intro e
    apply ne (m - n) (by omega)
    rw [sub_smul, e, sub_self]
  · intro e
    apply ne (m + n) (by omega)
    rw [add_smul, e, neg_add_cancel]
end

/-! from PG_A2.lean -/
section
theorem b12gA2_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  rw [hF]
  refine (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr ?_
  intro h
  have h3 := congrArg (fun p : K[X] => p.coeff 3) h
  simp [coeff_X_pow] at h3
theorem b12gA2_eq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (x g : RatFunc K) (h : W.Nonsingular (F * x) (F ^ 2 * g)) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
  subst hW
  simp only at he
  apply mul_left_cancel₀ (pow_ne_zero 3 hF0)
  linear_combination he
theorem b12gA2_unique {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  obtain ⟨h, rfl⟩ := hP
  obtain ⟨h', e⟩ := hP'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact ⟨mul_left_cancel₀ hF0 e.1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e.2⟩
theorem b12gA2_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (-g)) h) := by
  obtain ⟨h, rfl⟩ := hP
  have e : W.negY (F * x) (F ^ 2 * g) = F ^ 2 * (-g) := by
    subst hW
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have h' : W.Nonsingular (F * x) (F ^ 2 * (-g)) := by
    rw [← e]
    exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr h
  refine ⟨h', ?_⟩
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨trivial, e⟩
theorem b12gA2_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl
theorem b12gA2_two {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (0)) h)) : P + P = 0 := by
  obtain ⟨h, rfl⟩ := hP
  apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
  subst hW
  simp only [WeierstrassCurve.Affine.negY]
  ring
theorem b12gA2_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    have e1 : F * (u / F) = u := by field_simp
    have e2 : F ^ 2 * (v / F ^ 2) = v := by field_simp
    refine ⟨u / F, v / F ^ 2, by rw [e1, e2]; exact h, ?_⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨e1.symm, e2.symm⟩
theorem b12gA2_dmul {K : Type*} [Field K] (d : Derivation K (RatFunc K) (RatFunc K)) (u v : RatFunc K) :
    d (u * v) = u * d v + v * d u := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
theorem b12gA2_lagrange {K : Type*} [Field K] (F a b lam ν x1 x2 x3 : RatFunc K) (d : Derivation K (RatFunc K) (RatFunc K))
    (h12 : x1 ≠ x2) (h13 : x3 ≠ x1) (h23 : x3 ≠ x2)
    (hg1 : lam * x1 + ν ≠ 0) (hg2 : lam * x2 + ν ≠ 0) (hg3 : lam * x3 + ν ≠ 0)
    (hx3 : x3 = F * lam ^ 2 - a - x1 - x2)
    (hα : b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0)
    (D1 : d F * ((lam * x1 + ν) * (lam * x1 + ν)) + F * (2 * (lam * x1 + ν) * (d lam * x1 + lam * d x1 + d ν))
      = (3 * x1 ^ 2 + 2 * a * x1 + b) * d x1)
    (D2 : d F * ((lam * x2 + ν) * (lam * x2 + ν)) + F * (2 * (lam * x2 + ν) * (d lam * x2 + lam * d x2 + d ν))
      = (3 * x2 ^ 2 + 2 * a * x2 + b) * d x2)
    (D3 : d F * ((lam * x3 + ν) * (lam * x3 + ν)) + F * (2 * (lam * x3 + ν) * (d lam * x3 + lam * d x3 + d ν))
      = (3 * x3 ^ 2 + 2 * a * x3 + b) * d x3) :
    d x1 / (lam * x1 + ν) + d x2 / (lam * x2 + ν) + d x3 / (lam * x3 + ν) = 0 := by
  have s12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr h12
  have s13 : x1 - x3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h13)
  have s23 : x2 - x3 ≠ 0 := sub_ne_zero.mpr (Ne.symm h23)
  have K1 : (x1 - x2) * (x1 - x3) * d x1 = (lam * x1 + ν) * (d F * (lam * x1 + ν) + 2 * F * (d lam * x1 + d ν)) := by
    linear_combination -D1 - d x1 * (2 * x1 * hx3 + hα)
  have K2 : (x2 - x1) * (x2 - x3) * d x2 = (lam * x2 + ν) * (d F * (lam * x2 + ν) + 2 * F * (d lam * x2 + d ν)) := by
    linear_combination -D2 - d x2 * (2 * x2 * hx3 + hα)
  have K3 : (x3 - x1) * (x3 - x2) * d x3 = (lam * x3 + ν) * (d F * (lam * x3 + ν) + 2 * F * (d lam * x3 + d ν)) := by
    linear_combination -D3 - d x3 * (2 * x3 * hx3 + hα)
  have q1 : d x1 / (lam * x1 + ν) = (d F * (lam * x1 + ν) + 2 * F * (d lam * x1 + d ν)) / ((x1 - x2) * (x1 - x3)) := by
    rw [div_eq_div_iff hg1 (mul_ne_zero s12 s13)]
    linear_combination K1
  have q2 : d x2 / (lam * x2 + ν) = (d F * (lam * x2 + ν) + 2 * F * (d lam * x2 + d ν)) / ((x2 - x1) * (x2 - x3)) := by
    rw [div_eq_div_iff hg2 (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h12)) s23)]
    linear_combination K2
  have q3 : d x3 / (lam * x3 + ν) = (d F * (lam * x3 + ν) + 2 * F * (d lam * x3 + d ν)) / ((x3 - x1) * (x3 - x2)) := by
    rw [div_eq_div_iff hg3 (mul_ne_zero (sub_ne_zero.mpr h13) (sub_ne_zero.mpr h23))]
    linear_combination K3
  rw [q1, q2, q3]
  have s21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  have s31 : x3 - x1 ≠ 0 := sub_ne_zero.mpr h13
  have s32 : x3 - x2 ≠ 0 := sub_ne_zero.mpr h23
  field_simp
  ring
theorem b12gA2_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have hs : ∀ m n m' n' : ℤ, S (m, n) → S (m', n') → ¬(m = 0 ∧ n = 0) → ¬(m' = 0 ∧ n' = 0) →
      ¬(m + m' = 0 ∧ n + n' = 0) → ¬(m = m' ∧ n = n') → ¬(m = -m' ∧ n = -n') →
      ¬(m' = 0 ∧ n' = 0 ∧ True) → ¬(m + m' = -m ∧ n + n' = -n) → ¬(m = 0 ∧ n = 0 ∧ True) →
      ¬(m + m' = -m' ∧ n + n' = -n') → S (m + m', n + n') := by
    intro m n m' n' hv hw c1 c2 c3 c4 c5 c6 c7 c8 c9
    have := hstep (m, n) (m', n') hv hw
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
    simpa only [Prod.mk_add_mk] using this
  have hm10 : S (-1, 0) := by simpa using hneg _ h10
  have hm01 : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using hs 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using hs 1 0 0 (-1) h10 hm01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hm1 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    have := hs 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have h02 : S (0, 2) := by
    have := hs 1 1 (-1) 1 h11 hm1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have hm20 : S (-2, 0) := by simpa using hneg _ h20
  have hm02 : S (0, -2) := by simpa using hneg _ h02
  have main : ∀ N : ℕ, ∀ m n : ℤ, m.natAbs + n.natAbs = N → S (m, n) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m n hN
      rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        exact h0
      · rcases (show (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) by omega)
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h10
        · exact hm10
        · exact h01
        · exact hm01
      · by_cases e20 : m = 2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := e20; exact h20
        by_cases em20 : m = -2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := em20; exact hm20
        by_cases e02 : m = 0 ∧ n = 2
        · obtain ⟨rfl, rfl⟩ := e02; exact h02
        by_cases em02 : m = 0 ∧ n = -2
        · obtain ⟨rfl, rfl⟩ := em02; exact hm02
        rcases (show 0 < m ∨ m < 0 ∨ (m = 0 ∧ 0 < n) ∨ (m = 0 ∧ n < 0) by omega) with hm | hm | hm | hm
        · have hw := ih (N - 1) (by omega) (m - 1) n (by omega)
          have := hs (m - 1) n 1 0 hw h10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) (m + 1) n (by omega)
          have := hs (m + 1) n (-1) 0 hw hm10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n - 1) (by omega)
          have := hs m (n - 1) 0 1 hw h01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n + 1) (by omega)
          have := hs m (n + 1) 0 (-1) hw hm01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
  intro v
  exact main _ v.1 v.2 rfl
theorem b12gA2_omega_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (d : Derivation K (RatFunc K) (RatFunc K)) (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h))
    (h12 : x1 ≠ x2) (h13 : x3 ≠ x1) (h23 : x3 ≠ x2) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    d x3 / g3 = d x1 / g1 + d x2 / g2 := by
  have hF0 : F ≠ 0 := b12gA2_F_ne a b F hF
  have E1 := b12gA2_eq a b F hF0 W hW x1 g1 hP1.1
  have E2 := b12gA2_eq a b F hF0 W hW x2 g2 hP2.1
  have E3 := b12gA2_eq a b F hF0 W hW x3 g3 hP3.1
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun h => h12 (mul_left_cancel₀ hF0 h)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx] at hP3
  obtain ⟨h3, e⟩ := hP3
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  rw [WeierstrassCurve.Affine.slope_of_X_ne hFx] at e
  have s12 : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  obtain ⟨lam, hl⟩ : ∃ lam, lam = (g2 - g1) / (x2 - x1) := ⟨_, rfl⟩
  have hlam : lam * (x2 - x1) = g2 - g1 := by rw [hl]; field_simp
  have hsl : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    have : F * x1 - F * x2 ≠ 0 := sub_ne_zero.mpr hFx
    rw [div_eq_iff this]
    linear_combination F ^ 2 * hlam
  rw [hsl] at e
  subst hW
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY] at e
  obtain ⟨e1, e2⟩ := e
  have hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2 := by
    apply mul_left_cancel₀ hF0
    linear_combination -e1
  have hg3' : g3 = -(lam * (x3 - x1) + g1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hF0)
    linear_combination -e2 - F * lam * e1
  obtain ⟨ν, hν⟩ : ∃ ν, ν = g1 - lam * x1 := ⟨_, rfl⟩
  have q1 : lam * x1 + ν = g1 := by rw [hν]; ring
  have q2 : lam * x2 + ν = g2 := by rw [hν]; linear_combination hlam
  have q3 : lam * x3 + ν = -g3 := by rw [hν, hg3']; ring
  have C1 : F * ((lam * x1 + ν) * (lam * x1 + ν)) = x1 * x1 * x1 + algebraMap K (RatFunc K) a * (x1 * x1)
      + algebraMap K (RatFunc K) b * x1 := by rw [q1]; linear_combination E1
  have C2 : F * ((lam * x2 + ν) * (lam * x2 + ν)) = x2 * x2 * x2 + algebraMap K (RatFunc K) a * (x2 * x2)
      + algebraMap K (RatFunc K) b * x2 := by rw [q2]; linear_combination E2
  have C3 : F * ((lam * x3 + ν) * (lam * x3 + ν)) = x3 * x3 * x3 + algebraMap K (RatFunc K) a * (x3 * x3)
      + algebraMap K (RatFunc K) b * x3 := by rw [q3]; linear_combination E3
  have hαm : (algebraMap K (RatFunc K) b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3)) * (x1 - x2) = 0 := by
    linear_combination -C1 + C2 - (x1 ^ 2 - x2 ^ 2) * hx3
  have hα : algebraMap K (RatFunc K) b - 2 * F * lam * ν - (x1 * x2 + x1 * x3 + x2 * x3) = 0 := by
    rcases mul_eq_zero.mp hαm with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) h12
  have D1 : d F * ((lam * x1 + ν) * (lam * x1 + ν)) + F * (2 * (lam * x1 + ν) * (d lam * x1 + lam * d x1 + d ν))
      = (3 * x1 ^ 2 + 2 * algebraMap K (RatFunc K) a * x1 + algebraMap K (RatFunc K) b) * d x1 := by
    have h := congrArg d C1
    simp only [b12gA2_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D2 : d F * ((lam * x2 + ν) * (lam * x2 + ν)) + F * (2 * (lam * x2 + ν) * (d lam * x2 + lam * d x2 + d ν))
      = (3 * x2 ^ 2 + 2 * algebraMap K (RatFunc K) a * x2 + algebraMap K (RatFunc K) b) * d x2 := by
    have h := congrArg d C2
    simp only [b12gA2_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D3 : d F * ((lam * x3 + ν) * (lam * x3 + ν)) + F * (2 * (lam * x3 + ν) * (d lam * x3 + lam * d x3 + d ν))
      = (3 * x3 ^ 2 + 2 * algebraMap K (RatFunc K) a * x3 + algebraMap K (RatFunc K) b) * d x3 := by
    have h := congrArg d C3
    simp only [b12gA2_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have L := b12gA2_lagrange F (algebraMap K (RatFunc K) a) (algebraMap K (RatFunc K) b) lam ν x1 x2 x3 d
    h12 h13 h23 (by rw [q1]; exact hg1) (by rw [q2]; exact hg2) (by rw [q3]; exact neg_ne_zero.mpr hg3)
    hx3 hα D1 D2 D3
  rw [q1, q2, q3, div_neg] at L
  linear_combination -L
theorem b12g_dgl_base {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (N Den Wp : K[X]) (hDen : Den ≠ 0)
    (hW : Wp = derivative N * Den - N * derivative Den)
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) (A)) = algebraMap K[X] (RatFunc K) (derivative A)) :
    d (algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)) = algebraMap K (RatFunc K) (γ) * (algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (γ) * algebraMap K[X] (RatFunc K) (Den) ^ 2)) := by
  have hDi : algebraMap K[X] (RatFunc K) Den ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hDen
  have hγi : algebraMap K (RatFunc K) γ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hγ
  rw [Derivation.leibniz_div, hd, hd, hW]
  simp only [smul_eq_mul, map_sub, map_mul]
  field_simp
theorem b12g_dx_chain {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (γ : K)
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) (A)) = algebraMap K[X] (RatFunc K) (derivative A))
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h)) (x1 g1 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h))
    (hbase : d x1 = algebraMap K (RatFunc K) (γ) * g1)
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w)
    (hQht : ∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + v.1 * v.2 + 4 * v.2 ^ 2) :
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * γ) * g := by
  have hF0 : F ≠ 0 := b12gA2_F_ne a b F hF
  have hQadd : ∀ v w : ℤ × ℤ, (v + w).1 • P0 + (v + w).2 • P1 = (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
  have hQneg : ∀ v : ℤ × ℤ, (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
    intro v
    simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul]
    abel
  have hQ0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • P0 + v.2 • P1 ≠ 0 := by
    intro v hv h
    apply hv
    apply hQinj v 0
    rw [h]
    simp
  have hgne : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) → g ≠ 0 := by
    intro v hv x g h hg
    subst hg
    have hz := b12gA2_two a b F W hW _ x h
    apply hv
    have e : v + v = 0 := hQinj (v + v) 0 (by rw [hQadd, hz]; simp)
    ext
    · have := congrArg Prod.fst e
      simp only [Prod.fst_add, Prod.fst_zero] at this
      simp only [Prod.fst_zero]
      omega
    · have := congrArg Prod.snd e
      simp only [Prod.snd_add, Prod.snd_zero] at this
      simp only [Prod.snd_zero]
      omega
  have hS : ∀ v : ℤ × ℤ, ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * γ) * g := by
    refine b12gA2_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * γ) * g) ?_ ?_ ?_ ?_ ?_
    · intro x g h
      exfalso
      obtain ⟨h', e⟩ := h
      have e' : (0 : W.Point) = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h' := by
        rw [← e]; simp
      cases e'
    · intro x g h
      have h' : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨rfl, rfl⟩ := b12gA2_unique F hF0 W P0 _ _ x g hP0 h'
      rw [hd]
      simp
    · intro x g h
      have h' : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨ex, eg⟩ := b12gA2_unique F hF0 W P1 _ _ x g hP1 h'
      rw [← ex, ← eg, hbase]
      simp
    · intro v hv x g h
      have h' := b12gA2_neg a b F W hW _ x g h
      rw [hQneg, neg_neg] at h'
      rw [hv x (-g) h']
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_add, map_mul, map_neg]
      ring
    · intro v w hv hw hv0 hw0 hvw0 hvw hvnw c1 c2 c3 c4 x3 g3 h3
      obtain ⟨y1, k1, hy1⟩ := b12gA2_exists F hF0 W _ (hQ0 v hv0)
      obtain ⟨y2, k2, hy2⟩ := b12gA2_exists F hF0 W _ (hQ0 w hw0)
      have hk1 := hgne v hv0 y1 k1 hy1
      have hk2 := hgne w hw0 y2 k2 hy2
      have hg3 := hgne (v + w) hvw0 x3 g3 h3
      have h3' : (∃ h, (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) =
          WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
        rw [← hQadd]; exact h3
      have h12 : y1 ≠ y2 := by
        intro e
        subst e
        rcases b12gA2_xeq F W _ _ y1 k1 k2 hy1 hy2 with e | e
        · exact hvw (hQinj v w e)
        · exact hvnw (hQinj v (-w) (by rw [e, hQneg]))
      have h13 : x3 ≠ y1 := by
        intro e
        subst e
        rcases b12gA2_xeq F W _ _ x3 g3 k1 h3 hy1 with e | e
        · exact c1 (hQinj (v + w) v e)
        · exact c2 (hQinj (v + w) (-v) (by rw [e, hQneg]))
      have h23 : x3 ≠ y2 := by
        intro e
        subst e
        rcases b12gA2_xeq F W _ _ x3 g3 k2 h3 hy2 with e | e
        · exact c3 (hQinj (v + w) w e)
        · exact c4 (hQinj (v + w) (-w) (by rw [e, hQneg]))
      have om := b12gA2_omega_chord a b F hF W hW d _ _ y1 k1 y2 k2 x3 g3 hy1 hy2 h3' h12 h13 h23 hk1 hk2 hg3
      rw [hv y1 k1 hy1, hw y2 k2 hy2, mul_div_cancel_right₀ _ hk1, mul_div_cancel_right₀ _ hk2,
        div_eq_iff hg3] at om
      rw [om]
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add, map_mul]
      ring
  intro v _ x g hQ
  exact hS v x g hQ
theorem b12g_inf_base {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (N Den Wp : K[X]) (hDen : Den ≠ 0)
    (hNd : N.natDegree = 4) (hDd : Den.natDegree = 3) (hlc : N.leadingCoeff * γ ^ 2 = Den.leadingCoeff)
    (hDlc : Den.leadingCoeff = 1) (hWd : Wp.natDegree = 6) (hWlc : Wp.leadingCoeff * γ ^ 2 = 1) :
    (∃ A B : K[X], B ≠ 0 ∧ (algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)) = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree + 1 ∧ A.leadingCoeff * γ ^ 2 = B.leadingCoeff) ∧
    (∃ A B : K[X], B ≠ 0 ∧ (algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (γ) * algebraMap K[X] (RatFunc K) (Den) ^ 2)) = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree ∧ A.leadingCoeff * γ ^ 3 = B.leadingCoeff) := by
  have hCa : algebraMap K[X] (RatFunc K) (C γ) = algebraMap K (RatFunc K) γ := by
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  refine ⟨⟨N, Den, hDen, rfl, by omega, hlc⟩, ⟨Wp, C γ * Den ^ 2, ?_, ?_, ?_, ?_⟩⟩
  · exact mul_ne_zero (C_ne_zero.mpr hγ) (pow_ne_zero 2 hDen)
  · rw [map_mul, map_pow, hCa]
  · rw [natDegree_C_mul hγ, natDegree_pow]
    omega
  · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hDlc, one_pow, mul_one]
    linear_combination γ * hWlc
end

/-! from PG_A3.lean -/
section
theorem b12gA3_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  rw [hF]
  refine (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr ?_
  intro h
  have h3 := congrArg (fun p : K[X] => p.coeff 3) h
  simp [coeff_X_pow] at h3
theorem b12gA3_unique {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  obtain ⟨h, rfl⟩ := hP
  obtain ⟨h', e⟩ := hP'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact ⟨mul_left_cancel₀ hF0 e.1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e.2⟩
theorem b12gA3_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (-g)) h) := by
  obtain ⟨h, rfl⟩ := hP
  have e : W.negY (F * x) (F ^ 2 * g) = F ^ 2 * (-g) := by
    subst hW
    simp only [WeierstrassCurve.Affine.negY]
    ring
  have h' : W.Nonsingular (F * x) (F ^ 2 * (-g)) := by
    rw [← e]
    exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr h
  refine ⟨h', ?_⟩
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨trivial, e⟩
theorem b12gA3_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl
theorem b12gA3_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    have e1 : F * (u / F) = u := by field_simp
    have e2 : F ^ 2 * (v / F ^ 2) = v := by field_simp
    refine ⟨u / F, v / F ^ 2, by rw [e1, e2]; exact h, ?_⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨e1.symm, e2.symm⟩
theorem b12gA3_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have hs : ∀ m n m' n' : ℤ, S (m, n) → S (m', n') → ¬(m = 0 ∧ n = 0) → ¬(m' = 0 ∧ n' = 0) →
      ¬(m + m' = 0 ∧ n + n' = 0) → ¬(m = m' ∧ n = n') → ¬(m = -m' ∧ n = -n') →
      ¬(m' = 0 ∧ n' = 0 ∧ True) → ¬(m + m' = -m ∧ n + n' = -n) → ¬(m = 0 ∧ n = 0 ∧ True) →
      ¬(m + m' = -m' ∧ n + n' = -n') → S (m + m', n + n') := by
    intro m n m' n' hv hw c1 c2 c3 c4 c5 c6 c7 c8 c9
    have := hstep (m, n) (m', n') hv hw
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk] at h; omega)
      (by intro h; simp only [Prod.ext_iff, Prod.mk_add_mk, Prod.fst_neg, Prod.snd_neg] at h; omega)
    simpa only [Prod.mk_add_mk] using this
  have hm10 : S (-1, 0) := by simpa using hneg _ h10
  have hm01 : S (0, -1) := by simpa using hneg _ h01
  have h11 : S (1, 1) := by
    simpa using hs 1 0 0 1 h10 h01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have h1m : S (1, -1) := by
    simpa using hs 1 0 0 (-1) h10 hm01 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hm1 : S (-1, 1) := by simpa using hneg _ h1m
  have h20 : S (2, 0) := by
    have := hs 1 1 1 (-1) h11 h1m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have h02 : S (0, 2) := by
    have := hs 1 1 (-1) 1 h11 hm1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    norm_num at this
    exact this
  have hm20 : S (-2, 0) := by simpa using hneg _ h20
  have hm02 : S (0, -2) := by simpa using hneg _ h02
  have main : ∀ N : ℕ, ∀ m n : ℤ, m.natAbs + n.natAbs = N → S (m, n) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro m n hN
      rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
      · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
        exact h0
      · rcases (show (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 0 ∧ n = -1) by omega)
          with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h10
        · exact hm10
        · exact h01
        · exact hm01
      · by_cases e20 : m = 2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := e20; exact h20
        by_cases em20 : m = -2 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := em20; exact hm20
        by_cases e02 : m = 0 ∧ n = 2
        · obtain ⟨rfl, rfl⟩ := e02; exact h02
        by_cases em02 : m = 0 ∧ n = -2
        · obtain ⟨rfl, rfl⟩ := em02; exact hm02
        rcases (show 0 < m ∨ m < 0 ∨ (m = 0 ∧ 0 < n) ∨ (m = 0 ∧ n < 0) by omega) with hm | hm | hm | hm
        · have hw := ih (N - 1) (by omega) (m - 1) n (by omega)
          have := hs (m - 1) n 1 0 hw h10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) (m + 1) n (by omega)
          have := hs (m + 1) n (-1) 0 hw hm10 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n - 1) (by omega)
          have := hs m (n - 1) 0 1 hw h01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
        · have hw := ih (N - 1) (by omega) m (n + 1) (by omega)
          have := hs m (n + 1) 0 (-1) hw hm01 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          simpa using this
  intro v
  exact main _ v.1 v.2 rfl
theorem b12gA3_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12gA3_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : ∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * x1) (F ^ 2 * g1) h)
    (hP2 : ∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * g2) h)
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    ∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * x3) (F ^ 2 * g3) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine b12gA3_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
theorem b12gA3_vle {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {a b : ℤ}
    (h : RatFunc.inftyValuation K (z) ≤ WithZero.exp a) (hab : a ≤ b) : RatFunc.inftyValuation K (z) ≤ WithZero.exp b :=
  h.trans (WithZero.exp_le_exp.mpr hab)
theorem b12gA3_vmul {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z w : RatFunc K} {a b c : ℤ}
    (hz : RatFunc.inftyValuation K (z) ≤ WithZero.exp a) (hw : RatFunc.inftyValuation K (w) ≤ WithZero.exp b) (h : a + b = c) :
    RatFunc.inftyValuation K (z * w) ≤ WithZero.exp c := by
  rw [map_mul, ← h, WithZero.exp_add]
  exact mul_le_mul' hz hw
theorem b12gA3_vCeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) (hc : c ≠ 0) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c) = WithZero.exp 0 := by
  rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C (F := K) hc, WithZero.exp_zero]
theorem b12gA3_vC {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c) ≤ WithZero.exp 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, map_zero]
    exact zero_le
  · exact le_of_eq (b12gA3_vCeq c hc)
theorem b12gA3_vT {K : Type*} [Field K] [DecidableEq (RatFunc K)] (k : ℤ) :
    RatFunc.inftyValuation K ((RatFunc.X : RatFunc K) ^ k) ≤ WithZero.exp k :=
  le_of_eq (RatFunc.inftyValuation.X_zpow (F := K) k)
theorem b12gA3_vcT {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) (k : ℤ) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) ≤ WithZero.exp k :=
  b12gA3_vmul (b12gA3_vC c) (b12gA3_vT k) (zero_add k)
theorem b12gA3_apx_congr {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (e : c = c') : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  rw [← e]
  exact h
theorem b12gA3_apx_small {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z) ≤ WithZero.exp (k - 1)) : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (0) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  rw [map_zero, zero_mul, sub_zero]
  exact h
theorem b12gA3_apx_le {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) : RatFunc.inftyValuation K (z) ≤ WithZero.exp k := by
  have e : z = (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) + algebraMap K (RatFunc K) c * RatFunc.X ^ k := by
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_add_le (b12gA3_vle h (by omega)) (b12gA3_vcT c k)
theorem b12gA3_apx_v {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c ≠ 0) : RatFunc.inftyValuation K (z) = WithZero.exp k := by
  have e : z = (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) + algebraMap K (RatFunc K) c * RatFunc.X ^ k := by
    ring
  have hv : RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) = WithZero.exp k := by
    rw [map_mul, b12gA3_vCeq c hc, RatFunc.inftyValuation.X_zpow (F := K) k, ← WithZero.exp_add, zero_add]
  have hlt : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) < RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) := by
    rw [hv]
    exact lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr (by omega))
  rw [e, (RatFunc.inftyValuation K).map_add_eq_of_lt_right hlt, hv]
theorem b12gA3_apx_add {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K} {k : ℤ}
    (h1 : RatFunc.inftyValuation K (z1 - algebraMap K (RatFunc K) (c1) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (h2 : RatFunc.inftyValuation K (z2 - algebraMap K (RatFunc K) (c2) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c1 + c2 = c) : RatFunc.inftyValuation K (z1 + z2 - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : z1 + z2 - algebraMap K (RatFunc K) c * RatFunc.X ^ k =
      (z1 - algebraMap K (RatFunc K) c1 * RatFunc.X ^ k) + (z2 - algebraMap K (RatFunc K) c2 * RatFunc.X ^ k) := by
    rw [← hc, map_add]
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_add_le h1 h2
theorem b12gA3_apx_sub {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K} {k : ℤ}
    (h1 : RatFunc.inftyValuation K (z1 - algebraMap K (RatFunc K) (c1) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (h2 : RatFunc.inftyValuation K (z2 - algebraMap K (RatFunc K) (c2) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c1 - c2 = c) : RatFunc.inftyValuation K (z1 - z2 - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : z1 - z2 - algebraMap K (RatFunc K) c * RatFunc.X ^ k =
      (z1 - algebraMap K (RatFunc K) c1 * RatFunc.X ^ k) - (z2 - algebraMap K (RatFunc K) c2 * RatFunc.X ^ k) := by
    rw [← hc, map_sub]
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_sub_le h1 h2
theorem b12gA3_apx_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : -c = c') : RatFunc.inftyValuation K (-z - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : -z - algebraMap K (RatFunc K) c' * RatFunc.X ^ k =
      -(z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) := by
    rw [← hc, map_neg]
    ring
  rw [e, Valuation.map_neg]
  exact h
theorem b12gA3_apx_mul {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K}
    {k1 k2 k : ℤ} (h1 : RatFunc.inftyValuation K (z1 - algebraMap K (RatFunc K) (c1) * RatFunc.X ^ (k1 : ℤ)) ≤ WithZero.exp ((k1 : ℤ) - 1)) (h2 : RatFunc.inftyValuation K (z2 - algebraMap K (RatFunc K) (c2) * RatFunc.X ^ (k2 : ℤ)) ≤ WithZero.exp ((k2 : ℤ) - 1)) (hc : c1 * c2 = c) (hk : k1 + k2 = k) :
    RatFunc.inftyValuation K (z1 * z2 - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have hT : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have e : z1 * z2 - algebraMap K (RatFunc K) c * RatFunc.X ^ k =
      (z1 - algebraMap K (RatFunc K) c1 * RatFunc.X ^ k1) * z2 +
        (algebraMap K (RatFunc K) c1 * RatFunc.X ^ k1) * (z2 - algebraMap K (RatFunc K) c2 * RatFunc.X ^ k2) := by
    rw [← hc, ← hk, zpow_add₀ hT, map_mul]
    ring
  rw [e]
  refine (RatFunc.inftyValuation K).map_add_le ?_ ?_
  · exact b12gA3_vmul h1 (b12gA3_apx_le h2) (by omega)
  · exact b12gA3_vmul (b12gA3_vcT c1 k1) h2 (by omega)
theorem b12gA3_apx_inv {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K}
    {k k' : ℤ} (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc0 : c ≠ 0) (hc : c * c' = 1) (hk : k + k' = 0) :
    RatFunc.inftyValuation K (z⁻¹ - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k' : ℤ)) ≤ WithZero.exp ((k' : ℤ) - 1) := by
  have hT : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hv := b12gA3_apx_v h hc0
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hcc : algebraMap K (RatFunc K) c * algebraMap K (RatFunc K) c' = 1 := by
    rw [← map_mul, hc, map_one]
  have hTT : (RatFunc.X : RatFunc K) ^ k * RatFunc.X ^ k' = 1 := by
    rw [← zpow_add₀ hT, hk, zpow_zero]
  have e : z⁻¹ - algebraMap K (RatFunc K) c' * RatFunc.X ^ k' =
      -(z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) * z⁻¹ * (algebraMap K (RatFunc K) c' * RatFunc.X ^ k') := by
    linear_combination (algebraMap K (RatFunc K) c' * RatFunc.X ^ k') * hzz
      - z⁻¹ * ((RatFunc.X : RatFunc K) ^ k * RatFunc.X ^ k') * hcc - z⁻¹ * hTT
  have hn : RatFunc.inftyValuation K (-(z - algebraMap K (RatFunc K) c * RatFunc.X ^ k)) ≤ WithZero.exp (k - 1) := by
    rw [Valuation.map_neg]
    exact h
  have hzi : RatFunc.inftyValuation K (z⁻¹) ≤ WithZero.exp (-k) :=
    le_of_eq (by rw [map_inv₀, hv, WithZero.exp_neg])
  rw [e]
  exact b12gA3_vmul (b12gA3_vmul hn hzi rfl) (b12gA3_vcT c' k') (by omega)
theorem b12gA3_apx_one {K : Type*} [Field K] [DecidableEq (RatFunc K)] :
    RatFunc.inftyValuation K ((1 : RatFunc K) - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
  rw [zpow_zero, mul_one, map_one, sub_self, map_zero]
  exact zero_le
theorem b12gA3_apx_X {K : Type*} [Field K] [DecidableEq (RatFunc K)] :
    RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) X - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := by
  rw [RatFunc.algebraMap_X, zpow_one, map_one, one_mul, sub_self, map_zero]
  exact zero_le
theorem b12gA3_vpoly {K : Type*} [Field K] [DecidableEq (RatFunc K)] (q : K[X]) (n : ℤ)
    (hq : q = 0 ∨ (q.natDegree : ℤ) ≤ n) : RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) q) ≤ WithZero.exp n := by
  rcases eq_or_ne q 0 with rfl | h0
  · rw [map_zero, map_zero]
    exact zero_le
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial (F := K) h0]
    exact WithZero.exp_le_exp.mpr (hq.resolve_left h0)
theorem b12gA3_apx_poly {K : Type*} [Field K] [DecidableEq (RatFunc K)] (p : K[X]) :
    RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) p - algebraMap K (RatFunc K) (p.leadingCoeff) * RatFunc.X ^ ((p.natDegree : ℤ) : ℤ)) ≤ WithZero.exp (((p.natDegree : ℤ) : ℤ) - 1) := by
  have e0 := p.eraseLead_add_C_mul_X_pow
  have e1 : algebraMap K[X] (RatFunc K) p = algebraMap K[X] (RatFunc K) p.eraseLead +
      algebraMap K (RatFunc K) p.leadingCoeff * RatFunc.X ^ (p.natDegree : ℤ) := by
    conv_lhs => rw [← e0]
    rw [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, zpow_natCast,
      RatFunc.algebraMap_eq_C]
  rw [e1, add_sub_cancel_right]
  apply b12gA3_vpoly
  rcases p.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
  · right
    omega
  · left
    exact h
theorem b12gA3_apx_pair {K : Type*} [Field K] [DecidableEq (RatFunc K)] (A B : K[X]) (hB : B ≠ 0) (k : ℤ)
    (hk : (A.natDegree : ℤ) - B.natDegree = k) (c : K) (hc : A.leadingCoeff * (B.leadingCoeff)⁻¹ = c) :
    RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  rw [div_eq_mul_inv]
  exact b12gA3_apx_mul (b12gA3_apx_poly A)
    (b12gA3_apx_inv (b12gA3_apx_poly B) hBl (mul_inv_cancel₀ hBl) (add_neg_cancel _)) hc (by omega)
theorem b12gA3_apx_F {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : RatFunc.inftyValuation K (F - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1) := by
  have e : F - algebraMap K (RatFunc K) 1 * RatFunc.X ^ (3 : ℤ) =
      algebraMap K (RatFunc K) a * RatFunc.X ^ (2 : ℤ) + algebraMap K (RatFunc K) b * RatFunc.X ^ (1 : ℤ) := by
    rw [hF]
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_one,
      zpow_ofNat, zpow_one, RatFunc.algebraMap_eq_C]
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_add_le (b12gA3_vle (b12gA3_vcT a 2) (by norm_num))
    (b12gA3_vle (b12gA3_vcT b 1) (by norm_num))
theorem b12gA3_step {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a : K) (F : RatFunc K)
    (hF : RatFunc.inftyValuation K (F - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1)) (x1 g1 x2 g2 lam x3 g3 : RatFunc K) (u1 u2 u3 : K)
    (h12 : u1 - u2 ≠ 0) (hs : u1 + u2 ≠ 0) (hu3 : u3 * (u1 + u2) = u1 * u2)
    (hx1 : RatFunc.inftyValuation K (x1 - algebraMap K (RatFunc K) (u1 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1)) (hg1 : RatFunc.inftyValuation K (g1 - algebraMap K (RatFunc K) (u1 ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1))
    (hx2 : RatFunc.inftyValuation K (x2 - algebraMap K (RatFunc K) (u2 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1)) (hg2 : RatFunc.inftyValuation K (g2 - algebraMap K (RatFunc K) (u2 ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2)
    (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    RatFunc.inftyValuation K (x3 - algebraMap K (RatFunc K) (u3 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) ∧ RatFunc.inftyValuation K (g3 - algebraMap K (RatFunc K) (u3 ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
  have hD0 : u2 ^ 2 - u1 ^ 2 ≠ 0 := by
    have e : u2 ^ 2 - u1 ^ 2 = -((u1 - u2) * (u1 + u2)) := by ring
    rw [e]
    exact neg_ne_zero.mpr (mul_ne_zero h12 hs)
  have hd : RatFunc.inftyValuation K (x2 - x1 - algebraMap K (RatFunc K) (u2 ^ 2 - u1 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12gA3_apx_sub hx2 hx1 rfl
  have he : RatFunc.inftyValuation K (g2 - g1 - algebraMap K (RatFunc K) (u2 ^ 3 - u1 ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := b12gA3_apx_sub hg2 hg1 rfl
  have hdi : RatFunc.inftyValuation K ((x2 - x1)⁻¹ - algebraMap K (RatFunc K) ((u2 ^ 2 - u1 ^ 2)⁻¹) * RatFunc.X ^ (-1 : ℤ)) ≤ WithZero.exp ((-1 : ℤ) - 1) :=
    b12gA3_apx_inv hd hD0 (mul_inv_cancel₀ hD0) (by norm_num)
  have hsub : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hlam' : lam = (g2 - g1) * (x2 - x1)⁻¹ := by
    rw [← hlam, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
  obtain ⟨c, hc⟩ : ∃ c : K, (u2 ^ 3 - u1 ^ 3) * (u2 ^ 2 - u1 ^ 2)⁻¹ = c := ⟨_, rfl⟩
  have hl : RatFunc.inftyValuation K (lam - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (-1 : ℤ)) ≤ WithZero.exp ((-1 : ℤ) - 1) := by
    rw [hlam']
    exact b12gA3_apx_mul he hdi hc (by norm_num)
  have hcD : c * (u2 ^ 2 - u1 ^ 2) = u2 ^ 3 - u1 ^ 3 := by
    rw [← hc, mul_assoc, inv_mul_cancel₀ hD0, mul_one]
  have hl2 : RatFunc.inftyValuation K (lam ^ 2 - algebraMap K (RatFunc K) (c ^ 2) * RatFunc.X ^ (-2 : ℤ)) ≤ WithZero.exp ((-2 : ℤ) - 1) := by
    rw [sq, sq]
    exact b12gA3_apx_mul hl hl rfl (by norm_num)
  have hFl : RatFunc.inftyValuation K (F * lam ^ 2 - algebraMap K (RatFunc K) (c ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12gA3_apx_mul hF hl2 (one_mul _) (by norm_num)
  have ha : RatFunc.inftyValuation K (algebraMap K (RatFunc K) a - algebraMap K (RatFunc K) (0) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12gA3_apx_small (b12gA3_vle (b12gA3_vC a) (by norm_num))
  have hx3' : RatFunc.inftyValuation K (x3 - algebraMap K (RatFunc K) (c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := by
    rw [hx3]
    exact b12gA3_apx_sub (b12gA3_apx_sub (b12gA3_apx_sub hFl ha rfl) hx1 rfl) hx2 rfl
  have id1 : c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2 = u3 ^ 2 := by
    have key : (c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2 - u3 ^ 2) * ((u2 ^ 2 - u1 ^ 2) ^ 2 * (u1 + u2) ^ 2) = 0 := by
      linear_combination (c * (u2 ^ 2 - u1 ^ 2) + (u2 ^ 3 - u1 ^ 3)) * (u1 + u2) ^ 2 * hcD
        - (u3 * (u1 + u2) + u1 * u2) * (u2 ^ 2 - u1 ^ 2) ^ 2 * hu3
    have hne : (u2 ^ 2 - u1 ^ 2) ^ 2 * (u1 + u2) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD0) (pow_ne_zero 2 hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)
  have hX3 : RatFunc.inftyValuation K (x3 - algebraMap K (RatFunc K) (u3 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12gA3_apx_congr hx3' id1
  refine ⟨hX3, ?_⟩
  have h31 : RatFunc.inftyValuation K (x3 - x1 - algebraMap K (RatFunc K) (u3 ^ 2 - u1 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12gA3_apx_sub hX3 hx1 rfl
  have hp : RatFunc.inftyValuation K (lam * (x3 - x1) - algebraMap K (RatFunc K) (c * (u3 ^ 2 - u1 ^ 2)) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := b12gA3_apx_mul hl h31 rfl (by norm_num)
  have hg3' : RatFunc.inftyValuation K (g3 - algebraMap K (RatFunc K) (-(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3)) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
    rw [hg3]
    exact b12gA3_apx_neg (b12gA3_apx_add hp hg1 rfl) rfl
  have id2 : -(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3) = u3 ^ 3 := by
    have key : (-(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3) - u3 ^ 3) * ((u2 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3) = 0 := by
      linear_combination (-(u3 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3) * hcD
        + (-(u2 ^ 3 - u1 ^ 3) * (u1 + u2) * (u3 * (u1 + u2) + u1 * u2)
          - (u2 ^ 2 - u1 ^ 2) * ((u3 * (u1 + u2)) ^ 2 + u3 * (u1 + u2) * (u1 * u2) + (u1 * u2) ^ 2)) * hu3
    have hne : (u2 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3 ≠ 0 := mul_ne_zero hD0 (pow_ne_zero 3 hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)
  exact b12gA3_apx_congr hg3' id2
theorem b12gA3_lam_ne {K : Type*} [Field K] [CharZero K] (γ : K) (hγ : γ ^ 2 - γ + 4 = 0) (m n : ℤ)
    (h : (m : K) + (n : K) * γ = 0) : m = 0 ∧ n = 0 := by
  have h1 : ((m ^ 2 + m * n + 4 * n ^ 2 : ℤ) : K) = 0 := by
    push_cast
    linear_combination ((m : K) + (n : K) * (1 - γ)) * h + (n : K) ^ 2 * hγ
  have h2 : m ^ 2 + m * n + 4 * n ^ 2 = 0 := by exact_mod_cast h1
  have h3 : n ^ 2 = 0 := by nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
  have hn : n = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  subst hn
  have h4 : m ^ 2 = 0 := by linear_combination h2
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp h4, rfl⟩
theorem b12g_inf_chain {K : Type*} [Field K] [CharZero K] [DecidableEq (RatFunc K)] (a b : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (γ : K) (hγ : γ ^ 2 - γ + 4 = 0) (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) (A)) = algebraMap K[X] (RatFunc K) (derivative A))
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h)) (x1 g1 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h))
    (hx1 : ∃ A B : K[X], B ≠ 0 ∧ x1 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree + 1 ∧ A.leadingCoeff * γ ^ 2 = B.leadingCoeff)
    (hg1 : ∃ A B : K[X], B ≠ 0 ∧ g1 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree ∧ A.leadingCoeff * γ ^ 3 = B.leadingCoeff)
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w)
    (hQht : ∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + v.1 * v.2 + 4 * v.2 ^ 2)
    (hdx : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) + (v.2 : K) * γ) * g) :
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (RatFunc.num x).natDegree = (RatFunc.denom x).natDegree + 1 := by
  have hF0 : F ≠ 0 := b12gA3_F_ne a b F hF
  have hFa := b12gA3_apx_F a b F hF
  have hlam := b12gA3_lam_ne γ hγ
  have hQadd : ∀ v w : ℤ × ℤ, (v + w).1 • P0 + (v + w).2 • P1 = (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
  have hQneg : ∀ v : ℤ × ℤ, (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
    intro v
    simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul]
    abel
  have hQ0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • P0 + v.2 • P1 ≠ 0 := by
    intro v hv h
    apply hv
    apply hQinj v 0
    rw [h]
    simp
  have hL0 : ∀ v : ℤ × ℤ, v ≠ 0 → (v.1 : K) + (v.2 : K) * γ ≠ 0 :=
    fun v hv h => hv (Prod.ext (hlam _ _ h).1 (hlam _ _ h).2)
  have hS : ∀ v : ℤ × ℤ, ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      RatFunc.inftyValuation K (x - algebraMap K (RatFunc K) (((v.1 : K) + (v.2 : K) * γ)⁻¹ ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) ∧ RatFunc.inftyValuation K (g - algebraMap K (RatFunc K) (((v.1 : K) + (v.2 : K) * γ)⁻¹ ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
    refine b12gA3_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      RatFunc.inftyValuation K (x - algebraMap K (RatFunc K) (((v.1 : K) + (v.2 : K) * γ)⁻¹ ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) ∧ RatFunc.inftyValuation K (g - algebraMap K (RatFunc K) (((v.1 : K) + (v.2 : K) * γ)⁻¹ ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1)) ?_ ?_ ?_ ?_ ?_
    · intro x g h
      exfalso
      obtain ⟨h', e⟩ := h
      have e' : (0 : W.Point) = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h' := by
        rw [← e]; simp
      cases e'
    · intro x g h
      have h' : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨rfl, rfl⟩ := b12gA3_unique F hF0 W P0 _ _ x g hP0 h'
      exact ⟨b12gA3_apx_congr b12gA3_apx_X (by simp), b12gA3_apx_congr b12gA3_apx_one (by simp)⟩
    · intro x g h
      have h' : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨ex, eg⟩ := b12gA3_unique F hF0 W P1 _ _ x g hP1 h'
      rw [← ex, ← eg]
      have e01 : (((0, 1) : ℤ × ℤ).1 : K) + (((0, 1) : ℤ × ℤ).2 : K) * γ = γ := by simp
      rw [e01]
      obtain ⟨A, B, hB, hAB, hdeg, hlc⟩ := hx1
      obtain ⟨A', B', hB', hAB', hdeg', hlc'⟩ := hg1
      have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
      have hBl' : B'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB'
      refine ⟨?_, ?_⟩
      · have hAl : A.leadingCoeff ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hlc
          exact hBl hlc.symm
        rw [hAB]
        refine b12gA3_apx_pair A B hB 1 (by omega) _ ?_
        rw [← hlc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hAl, one_mul, inv_pow]
      · have hAl' : A'.leadingCoeff ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hlc'
          exact hBl' hlc'.symm
        rw [hAB']
        refine b12gA3_apx_pair A' B' hB' 0 (by omega) _ ?_
        rw [← hlc', mul_inv, ← mul_assoc, mul_inv_cancel₀ hAl', one_mul, inv_pow]
    · intro v hv x g h
      have h' := b12gA3_neg a b F W hW _ x g h
      rw [hQneg, neg_neg] at h'
      obtain ⟨hx, hg⟩ := hv x (-g) h'
      have eL : (((-v).1 : ℤ) : K) + (((-v).2 : ℤ) : K) * γ = -((v.1 : K) + (v.2 : K) * γ) := by
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
        ring
      rw [eL]
      have hg' := b12gA3_apx_neg hg rfl
      rw [neg_neg] at hg'
      exact ⟨b12gA3_apx_congr hx (by rw [inv_neg]; ring), b12gA3_apx_congr hg' (by rw [inv_neg]; ring)⟩
    · intro v w hv hw hv0 hw0 hvw0 hvw hvnw c1 c2 c3 c4 x3 g3 h3
      obtain ⟨xa, ga, hxa⟩ := b12gA3_exists F hF0 W _ (hQ0 v hv0)
      obtain ⟨xb, gb, hxb⟩ := b12gA3_exists F hF0 W _ (hQ0 w hw0)
      have h3' : (∃ h, (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) =
          WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
        rw [← hQadd]; exact h3
      have hab' : xa ≠ xb := by
        intro e
        subst e
        rcases b12gA3_xeq F W _ _ xa ga gb hxa hxb with e | e
        · exact hvw (hQinj v w e)
        · exact hvnw (hQinj v (-w) (by rw [e, hQneg]))
      have hsub : xb - xa ≠ 0 := sub_ne_zero.mpr (Ne.symm hab')
      have hl : (gb - ga) / (xb - xa) * (xb - xa) = gb - ga := div_mul_cancel₀ _ hsub
      have hch := b12gA3_chord a b F hF0 W hW _ _ xa ga xb gb ((gb - ga) / (xb - xa)) _ _ hxa hxb hab' hl
        rfl rfl
      obtain ⟨ex, eg⟩ := b12gA3_unique F hF0 W _ x3 g3 _ _ h3' hch
      have eg' : g3 = -((gb - ga) / (xb - xa) * (x3 - xa) + ga) := by rw [eg, ex]
      obtain ⟨hxa1, hga1⟩ := hv xa ga hxa
      obtain ⟨hxb1, hgb1⟩ := hw xb gb hxb
      have eL : (((v + w).1 : ℤ) : K) + (((v + w).2 : ℤ) : K) * γ =
          ((v.1 : K) + (v.2 : K) * γ) + ((w.1 : K) + (w.2 : K) * γ) := by
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring
      rw [eL]
      have hLv := hL0 v hv0
      have hLw := hL0 w hw0
      have hsum : ((v.1 : K) + (v.2 : K) * γ) + ((w.1 : K) + (w.2 : K) * γ) ≠ 0 := by
        rw [← eL]
        exact hL0 (v + w) hvw0
      have hdiff : ((v.1 : K) + (v.2 : K) * γ) - ((w.1 : K) + (w.2 : K) * γ) ≠ 0 := by
        intro h
        have h' := hlam (v.1 - w.1) (v.2 - w.2) (by push_cast; linear_combination h)
        exact hvw (Prod.ext (by omega) (by omega))
      generalize ((v.1 : K) + (v.2 : K) * γ) = Lv at hxa1 hga1 hLv hsum hdiff ⊢
      generalize ((w.1 : K) + (w.2 : K) * γ) = Lw at hxb1 hgb1 hLw hsum hdiff ⊢
      have h12 : Lv⁻¹ - Lw⁻¹ ≠ 0 := by
        intro h
        apply hdiff
        rw [inv_inj.mp (sub_eq_zero.mp h), sub_self]
      have hs : Lv⁻¹ + Lw⁻¹ ≠ 0 := by
        rw [inv_add_inv hLv hLw]
        exact div_ne_zero hsum (mul_ne_zero hLv hLw)
      have hu3 : (Lv + Lw)⁻¹ * (Lv⁻¹ + Lw⁻¹) = Lv⁻¹ * Lw⁻¹ := by
        rw [inv_add_inv hLv hLw, ← mul_div_assoc, inv_mul_cancel₀ hsum, one_div, mul_inv]
      exact b12gA3_step a F hFa xa ga xb gb _ x3 g3 _ _ _ h12 hs hu3 hxa1 hga1 hxb1 hgb1 hab' hl ex eg'
  intro v hv x g hQ
  obtain ⟨hx, -⟩ := hS v x g hQ
  have hc : ((v.1 : K) + (v.2 : K) * γ)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hL0 v hv))
  have hval := b12gA3_apx_v hx hc
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := K) hx0, WithZero.exp_inj,
    RatFunc.intDegree] at hval
  omega
end

/-! from PG_B1.lean -/
section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12gB1_DW_aux {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N Den Wp : Polynomial R) (h_N : (2 ^ 12 * 5 : Polynomial R) * N = 178560 - 344875 * C k + 1480385 * C k ^ 2 + 139565 * C k ^ 3 - 1157970 * C k ^ 4 + 809715 * C k ^ 5 + 78145 * C k ^ 6 + 125195 * C k ^ 7 + 113328 * X - 407392 * C k * X + 1499152 * C k ^ 2 * X - 2056320 * C k ^ 3 * X + 1318480 * C k ^ 4 * X - 364896 * C k ^ 5 * X + 93424 * C k ^ 6 * X - 49344 * C k ^ 7 * X - 78112 * X ^ 2 + 88192 * C k * X ^ 2 - 474816 * C k ^ 2 * X ^ 2 - 795520 * C k ^ 3 * X ^ 2 + 1222880 * C k ^ 4 * X ^ 2 - 664576 * C k ^ 5 * X ^ 2 - 20224 * C k ^ 6 * X ^ 2 - 100608 * C k ^ 7 * X ^ 2 - 13824 * X ^ 3 + 9472 * C k * X ^ 3 - 122112 * C k ^ 2 * X ^ 3 - 48640 * C k ^ 3 * X ^ 3 + 143360 * C k ^ 4 * X ^ 3 - 93952 * C k ^ 5 * X ^ 3 - 7424 * C k ^ 6 * X ^ 3 - 14336 * C k ^ 7 * X ^ 3 - 4352 * X ^ 4 - 5888 * C k * X ^ 4 - 6656 * C k ^ 2 * X ^ 4 + 3840 * C k ^ 3 * X ^ 4 + 3840 * C k ^ 4 * X ^ 4 - 5376 * C k ^ 5 * X ^ 4 - 1024 * C k ^ 6 * X ^ 4 - 768 * C k ^ 7 * X ^ 4)
    (h_Den : (2 ^ 4 * 5 : Polynomial R) * Den = -(85 * X) + 260 * C k * X - 960 * C k ^ 2 * X + 1040 * C k ^ 3 * X - 535 * C k ^ 4 * X + 90 * C k ^ 5 * X - 60 * C k ^ 6 * X + 10 * C k ^ 7 * X - 12 * X ^ 2 + 72 * C k * X ^ 2 + 68 * C k ^ 2 * X ^ 2 - 600 * C k ^ 3 * X ^ 2 + 600 * C k ^ 4 * X ^ 2 - 236 * C k ^ 5 * X ^ 2 + 16 * C k ^ 6 * X ^ 2 - 36 * C k ^ 7 * X ^ 2 + 80 * X ^ 3)
    (h_Wp : (2 ^ 16 * 5 : Polynomial R) * Wp = 4361185 - 45318260 * C k + 145181930 * C k ^ 2 - 414143425 * C k ^ 3 + 370589325 * C k ^ 4 - 150306070 * C k ^ 5 + 9996120 * C k ^ 6 - 22099685 * C k ^ 7 + 31736000 * X - 36469280 * C k * X + 189795680 * C k ^ 2 * X + 305598800 * C k ^ 3 * X - 473560000 * C k ^ 4 * X + 257960000 * C k ^ 5 * X + 8364960 * C k ^ 6 * X + 39383440 * C k ^ 7 * X + 55633920 * X ^ 2 - 136248720 * C k * X ^ 2 + 546448560 * C k ^ 2 * X ^ 2 - 282902800 * C k ^ 3 * X ^ 2 - 47663200 * C k ^ 4 * X ^ 2 + 117503760 * C k ^ 5 * X ^ 2 + 31653040 * C k ^ 6 * X ^ 2 + 19310480 * C k ^ 7 * X ^ 2 + 2117888 * X ^ 4 - 1983488 * C k * X ^ 4 + 11298304 * C k ^ 2 * X ^ 4 + 25000960 * C k ^ 3 * X ^ 4 - 35905280 * C k ^ 4 * X ^ 4 + 19021824 * C k ^ 5 * X ^ 4 + 464896 * C k ^ 6 * X ^ 4 + 2885632 * C k ^ 7 * X ^ 4 + 122880 * X ^ 5 - 299008 * C k * X ^ 5 + 462848 * C k ^ 2 * X ^ 5 + 942080 * C k ^ 3 * X ^ 5 - 1310720 * C k ^ 4 * X ^ 5 + 634880 * C k ^ 5 * X ^ 5 + 4096 * C k ^ 6 * X ^ 5 + 98304 * C k ^ 7 * X ^ 5 - 69632 * X ^ 6 - 94208 * C k * X ^ 6 - 106496 * C k ^ 2 * X ^ 6 + 61440 * C k ^ 3 * X ^ 6 + 61440 * C k ^ 4 * X ^ 6 - 86016 * C k ^ 5 * X ^ 6 - 16384 * C k ^ 6 * X ^ 6 - 12288 * C k ^ 7 * X ^ 6) :
    Wp = Polynomial.derivative N * Den - N * Polynomial.derivative Den := by
  have hu2 : IsUnit (2 : Polynomial R) := by
    have h := h2.map (Polynomial.C (R := R))
    rwa [map_ofNat] at h
  have hu3 : IsUnit (3 : Polynomial R) := by
    have h := h3.map (Polynomial.C (R := R))
    rwa [map_ofNat] at h
  have hu5 : IsUnit (5 : Polynomial R) := by
    have h := h5.map (Polynomial.C (R := R))
    rwa [map_ofNat] at h
  have hkk := congrArg Polynomial.C hk
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hkk
  have hdN : (2 ^ 12 * 5 : Polynomial R) * Polynomial.derivative N = 113328 - 407392 * C k + 1499152 * C k ^ 2 - 2056320 * C k ^ 3 + 1318480 * C k ^ 4 - 364896 * C k ^ 5 + 93424 * C k ^ 6 - 49344 * C k ^ 7 - 156224 * X + 176384 * C k * X - 949632 * C k ^ 2 * X - 1591040 * C k ^ 3 * X + 2445760 * C k ^ 4 * X - 1329152 * C k ^ 5 * X - 40448 * C k ^ 6 * X - 201216 * C k ^ 7 * X - 41472 * X ^ 2 + 28416 * C k * X ^ 2 - 366336 * C k ^ 2 * X ^ 2 - 145920 * C k ^ 3 * X ^ 2 + 430080 * C k ^ 4 * X ^ 2 - 281856 * C k ^ 5 * X ^ 2 - 22272 * C k ^ 6 * X ^ 2 - 43008 * C k ^ 7 * X ^ 2 - 17408 * X ^ 3 - 23552 * C k * X ^ 3 - 26624 * C k ^ 2 * X ^ 3 + 15360 * C k ^ 3 * X ^ 3 + 15360 * C k ^ 4 * X ^ 3 - 21504 * C k ^ 5 * X ^ 3 - 4096 * C k ^ 6 * X ^ 3 - 3072 * C k ^ 7 * X ^ 3 := by
    have h := congrArg Polynomial.derivative h_N
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have hdDen : (2 ^ 4 * 5 : Polynomial R) * Polynomial.derivative Den = -(85) + 260 * C k - 960 * C k ^ 2 + 1040 * C k ^ 3 - 535 * C k ^ 4 + 90 * C k ^ 5 - 60 * C k ^ 6 + 10 * C k ^ 7 - 24 * X + 144 * C k * X + 136 * C k ^ 2 * X - 1200 * C k ^ 3 * X + 1200 * C k ^ 4 * X - 472 * C k ^ 5 * X + 32 * C k ^ 6 * X - 72 * C k ^ 7 * X + 240 * X ^ 2 := by
    have h := congrArg Polynomial.derivative h_Den
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have key : ((2 ^ 48 * 3 ^ 0 * 5 ^ 5) : Polynomial R) * ((Wp) - (Polynomial.derivative N * Den - N * Polynomial.derivative Den)) = 0 := by
    linear_combination (42949672960000 * ((-(Den)) * 1 * (1))) * hdN + (536870912000 * ((20480 * N) * 1 * (1))) * hdDen + (26214400 * ((-(1740800) + 5324800 * C k - 19660800 * C k ^ 2 + 21299200 * C k ^ 3 - 10956800 * C k ^ 4 + 1843200 * C k ^ 5 - 1228800 * C k ^ 6 + 204800 * C k ^ 7 - 491520 * X + 2949120 * C k * X + 2785280 * C k ^ 2 * X - 24576000 * C k ^ 3 * X + 24576000 * C k ^ 4 * X - 9666560 * C k ^ 5 * X + 655360 * C k ^ 6 * X - 1474560 * C k ^ 7 * X + 4915200 * X ^ 2) * 1 * (1))) * h_N + (327680 * ((-(185676595200) + 667471052800 * C k - 2456210636800 * C k ^ 2 + 3369074688000 * C k ^ 3 - 2160197632000 * C k ^ 4 + 597845606400 * C k ^ 5 - 153065881600 * C k ^ 6 + 80845209600 * C k ^ 7 + 255957401600 * X - 288987545600 * C k * X + 1555877068800 * C k ^ 2 * X + 2606759936000 * C k ^ 3 * X - 4007133184000 * C k ^ 4 * X + 2177682636800 * C k ^ 5 * X + 66270003200 * C k ^ 6 * X + 329672294400 * C k ^ 7 * X + 67947724800 * X ^ 2 - 46556774400 * C k * X ^ 2 + 600204902400 * C k ^ 2 * X ^ 2 + 239075328000 * C k ^ 3 * X ^ 2 - 704643072000 * C k ^ 4 * X ^ 2 + 461792870400 * C k ^ 5 * X ^ 2 + 36490444800 * C k ^ 6 * X ^ 2 + 70464307200 * C k ^ 7 * X ^ 2 + 28521267200 * X ^ 3 + 38587596800 * C k * X ^ 3 + 43620761600 * C k ^ 2 * X ^ 3 - 25165824000 * C k ^ 3 * X ^ 3 - 25165824000 * C k ^ 4 * X ^ 3 + 35232153600 * C k ^ 5 * X ^ 3 + 6710886400 * C k ^ 6 * X ^ 3 + 5033164800 * C k ^ 7 * X ^ 3) * 1 * (1))) * h_Den + (1 * ((2684354560000) * 1 * (1))) * h_Wp + (3558554887782400000 - 77429133541376000000 * C k + 79655832492441600000 * C k ^ 2 - 37239715266560000000 * C k ^ 3 + 7459579730329600000 * C k ^ 4 - 4285410993766400000 * C k ^ 5 + 672135538278400000 * C k ^ 6 + 82889948235038720000 * X + 3241519192473600000 * C k * X - 100208458963353600000 * C k ^ 2 * X + 89638952469790720000 * C k ^ 3 * X - 31775478020833280000 * C k ^ 4 * X + 3969537623982080000 * C k ^ 5 * X - 4839375875604480000 * C k ^ 6 * X + 168053772415664128000 * X ^ 2 - 220189710406909952000 * C k * X ^ 2 + 165536389004263424000 * C k ^ 2 * X ^ 2 - 72079481191268352000 * C k ^ 3 * X ^ 2 + 18283400901165056000 * C k ^ 4 * X ^ 2 - 6855558078398464000 * C k ^ 5 * X ^ 2 + 1493823985287168000 * C k ^ 6 * X ^ 2 + 8473111481548800000 * X ^ 3 - 21797818020659200000 * C k * X ^ 3 + 19627656945336320000 * C k ^ 2 * X ^ 3 - 8884053952430080000 * C k ^ 3 * X ^ 3 + 1836184418385920000 * C k ^ 4 * X ^ 3 - 997806802206720000 * C k ^ 5 * X ^ 3 + 153931627888640000 * C k ^ 6 * X ^ 3 + 1645419150966784000 * X ^ 4 + 1720598258515968000 * C k * X ^ 4 - 5684612554555392000 * C k ^ 2 * X ^ 4 + 4804178618613760000 * C k ^ 3 * X ^ 4 - 1803199069552640000 * C k ^ 4 * X ^ 4 + 186642098814976000 * C k ^ 5 * X ^ 4 - 264707424387072000 * C k ^ 6 * X ^ 4 + 273778395316224000 * X ^ 5 - 268280837177344000 * C k * X ^ 5 - 255086697644032000 * C k ^ 2 * X ^ 5 + 425510999949312000 * C k ^ 3 * X ^ 5 - 180319906955264000 * C k ^ 4 * X ^ 5 + 3298534883328000 * C k ^ 5 * X ^ 5 - 29686813949952000 * C k ^ 6 * X ^ 5) * hkk
  exact sub_eq_zero.mp ((((hu2.pow 48).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12g_DW {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N Den Wp : Polynomial R) (h_N : (2 ^ 12 * 5 : Polynomial R) * N = 178560 - 344875 * C k + 1480385 * C k ^ 2 + 139565 * C k ^ 3 - 1157970 * C k ^ 4 + 809715 * C k ^ 5 + 78145 * C k ^ 6 + 125195 * C k ^ 7 + 113328 * X - 407392 * C k * X + 1499152 * C k ^ 2 * X - 2056320 * C k ^ 3 * X + 1318480 * C k ^ 4 * X - 364896 * C k ^ 5 * X + 93424 * C k ^ 6 * X - 49344 * C k ^ 7 * X - 78112 * X ^ 2 + 88192 * C k * X ^ 2 - 474816 * C k ^ 2 * X ^ 2 - 795520 * C k ^ 3 * X ^ 2 + 1222880 * C k ^ 4 * X ^ 2 - 664576 * C k ^ 5 * X ^ 2 - 20224 * C k ^ 6 * X ^ 2 - 100608 * C k ^ 7 * X ^ 2 - 13824 * X ^ 3 + 9472 * C k * X ^ 3 - 122112 * C k ^ 2 * X ^ 3 - 48640 * C k ^ 3 * X ^ 3 + 143360 * C k ^ 4 * X ^ 3 - 93952 * C k ^ 5 * X ^ 3 - 7424 * C k ^ 6 * X ^ 3 - 14336 * C k ^ 7 * X ^ 3 - 4352 * X ^ 4 - 5888 * C k * X ^ 4 - 6656 * C k ^ 2 * X ^ 4 + 3840 * C k ^ 3 * X ^ 4 + 3840 * C k ^ 4 * X ^ 4 - 5376 * C k ^ 5 * X ^ 4 - 1024 * C k ^ 6 * X ^ 4 - 768 * C k ^ 7 * X ^ 4)
    (h_Den : (2 ^ 4 * 5 : Polynomial R) * Den = -(85 * X) + 260 * C k * X - 960 * C k ^ 2 * X + 1040 * C k ^ 3 * X - 535 * C k ^ 4 * X + 90 * C k ^ 5 * X - 60 * C k ^ 6 * X + 10 * C k ^ 7 * X - 12 * X ^ 2 + 72 * C k * X ^ 2 + 68 * C k ^ 2 * X ^ 2 - 600 * C k ^ 3 * X ^ 2 + 600 * C k ^ 4 * X ^ 2 - 236 * C k ^ 5 * X ^ 2 + 16 * C k ^ 6 * X ^ 2 - 36 * C k ^ 7 * X ^ 2 + 80 * X ^ 3)
    (h_Wp : (2 ^ 16 * 5 : Polynomial R) * Wp = 4361185 - 45318260 * C k + 145181930 * C k ^ 2 - 414143425 * C k ^ 3 + 370589325 * C k ^ 4 - 150306070 * C k ^ 5 + 9996120 * C k ^ 6 - 22099685 * C k ^ 7 + 31736000 * X - 36469280 * C k * X + 189795680 * C k ^ 2 * X + 305598800 * C k ^ 3 * X - 473560000 * C k ^ 4 * X + 257960000 * C k ^ 5 * X + 8364960 * C k ^ 6 * X + 39383440 * C k ^ 7 * X + 55633920 * X ^ 2 - 136248720 * C k * X ^ 2 + 546448560 * C k ^ 2 * X ^ 2 - 282902800 * C k ^ 3 * X ^ 2 - 47663200 * C k ^ 4 * X ^ 2 + 117503760 * C k ^ 5 * X ^ 2 + 31653040 * C k ^ 6 * X ^ 2 + 19310480 * C k ^ 7 * X ^ 2 + 2117888 * X ^ 4 - 1983488 * C k * X ^ 4 + 11298304 * C k ^ 2 * X ^ 4 + 25000960 * C k ^ 3 * X ^ 4 - 35905280 * C k ^ 4 * X ^ 4 + 19021824 * C k ^ 5 * X ^ 4 + 464896 * C k ^ 6 * X ^ 4 + 2885632 * C k ^ 7 * X ^ 4 + 122880 * X ^ 5 - 299008 * C k * X ^ 5 + 462848 * C k ^ 2 * X ^ 5 + 942080 * C k ^ 3 * X ^ 5 - 1310720 * C k ^ 4 * X ^ 5 + 634880 * C k ^ 5 * X ^ 5 + 4096 * C k ^ 6 * X ^ 5 + 98304 * C k ^ 7 * X ^ 5 - 69632 * X ^ 6 - 94208 * C k * X ^ 6 - 106496 * C k ^ 2 * X ^ 6 + 61440 * C k ^ 3 * X ^ 6 + 61440 * C k ^ 4 * X ^ 6 - 86016 * C k ^ 5 * X ^ 6 - 16384 * C k ^ 6 * X ^ 6 - 12288 * C k ^ 7 * X ^ 6) :
    Wp = Polynomial.derivative N * Den - N * Polynomial.derivative Den := by
  exact b12gB1_DW_aux k hk h2 h3 h5 N Den Wp h_N h_Den h_Wp
end

/-! from PG_B2.lean -/
section
theorem b12gB2_htle {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree ≤ max A.natDegree B.natDegree := by
  have h : RatFunc.num z * B = A * RatFunc.denom z := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
  have hc := RatFunc.isCoprime_num_denom z
  have hd : RatFunc.denom z ∣ B := by
    have : RatFunc.denom z ∣ RatFunc.num z * B := ⟨A, by rw [h]; ring⟩
    exact hc.symm.dvd_of_dvd_mul_left this
  have hdB : (RatFunc.denom z).natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hd hB
  by_cases hA : A = 0
  · have : z = 0 := by rw [hz, hA]; simp
    subst this
    simp
  · have hn : RatFunc.num z ∣ A := by
      have : RatFunc.num z ∣ A * RatFunc.denom z := ⟨B, by rw [← h]⟩
      exact hc.dvd_of_dvd_mul_right this
    have := Polynomial.natDegree_le_of_dvd hn hA
    omega
theorem b12gB2_hteq {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hAB : IsCoprime A B)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree = max A.natDegree B.natDegree := by
  apply le_antisymm (b12gB2_htle z A B hB hz)
  have h : RatFunc.num z * B = A * RatFunc.denom z := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
  by_cases hA : A = 0
  · subst hA
    have hu : IsUnit B := isCoprime_zero_left.mp hAB
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp [this]
  · have hz0 : z ≠ 0 := by
      rw [hz]
      exact div_ne_zero ((RatFunc.algebraMap_ne_zero hA)) (RatFunc.algebraMap_ne_zero hB)
    have hn0 : RatFunc.num z ≠ 0 := RatFunc.num_ne_zero hz0
    have h1 : A ∣ RatFunc.num z := by
      have : A ∣ RatFunc.num z * B := ⟨RatFunc.denom z, h⟩
      exact hAB.dvd_of_dvd_mul_right this
    have h2 : B ∣ RatFunc.denom z := by
      have : B ∣ A * RatFunc.denom z := ⟨RatFunc.num z, by rw [← h]; ring⟩
      exact hAB.symm.dvd_of_dvd_mul_left this
    have := Polynomial.natDegree_le_of_dvd h1 hn0
    have := Polynomial.natDegree_le_of_dvd h2 (RatFunc.denom_ne_zero z)
    omega
theorem b12gB2_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
theorem b12gB2_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2
theorem b12gB2_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12gB2_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (x g : RatFunc K) :
    W.Equation (F * x) (F ^ 2 * g) ↔
      F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  subst hW
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp only
  constructor
  · intro h
    have h3 : F ^ 3 * (F * g ^ 2 - (x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 +
        algebraMap K (RatFunc K) b * x)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hF0))
  · intro h
    linear_combination F ^ 3 * h
theorem b12gB2_Delta {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) : W.Δ ≠ 0 := by
  have e : W.Δ = algebraMap K (RatFunc K) (16 * b ^ 2 * (a ^ 2 - 4 * b)) * F ^ 6 := by
    subst hW
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_mul, map_pow, map_sub, map_ofNat]
    ring
  rw [e]
  refine mul_ne_zero ?_ (pow_ne_zero _ hF0)
  refine (map_ne_zero (algebraMap K (RatFunc K))).mpr ?_
  refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hb)) hab
  have h16 : (16 : K) = 2 ^ 4 := by norm_num
  rw [h16]
  exact pow_ne_zero _ h2
theorem b12gB2_twmk {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (x g : RatFunc K)
    (hxg : F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gB2_Fne a b
  have hE := (b12gB2_eqn a b F hF0 W hW x g).mpr hxg
  have hN := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (b12gB2_Delta a b F hF0 W hW h2 hb hab)).mp hE
  exact ⟨_, hN, rfl⟩
theorem b12gB2_twneg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (P : W.Point) (x g : RatFunc K)
    (hP : ∃ h, P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h) :
    ∃ h, -P = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * (-g)) h := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine b12gB2_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring
theorem b12gB2_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gB2_Fne a b
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = algebraMap K (RatFunc K) a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  have hFx : F * x1 ≠ F * x2 := fun e => hx (mul_left_cancel₀ hF0 e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
  have hdiv : (F ^ 2 * g1 - F ^ 2 * g2) / (F * x1 - F * x2) = F * lam := by
    rw [div_eq_iff (sub_ne_zero.mpr hFx)]
    linear_combination F ^ 2 * hlam
  refine b12gB2_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
theorem b12gB2_alg {L : Type*} [Field L] (F A4 x n d w κ U V : L) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (hE : n - x * d ≠ 0) (hV : V ≠ 0)
    (h : V * (F * (w - κ * d ^ 2) ^ 2 - (A4 + x) * κ ^ 2 * d ^ 2 * (n - x * d) ^ 2 -
      κ ^ 2 * n * d * (n - x * d) ^ 2) = U * (κ ^ 2 * d ^ 2 * (n - x * d) ^ 2)) :
    (w - κ * d ^ 2) / (κ * d * (n - x * d)) * (n / d - x) = w / (κ * d ^ 2) - 1 ∧
    U / V = F * ((w - κ * d ^ 2) / (κ * d * (n - x * d))) ^ 2 - A4 - x - n / d := by
  obtain ⟨E, rfl⟩ : ∃ E, n = E + x * d := ⟨n - x * d, by ring⟩
  have e0 : E + x * d - x * d = E := by ring
  rw [e0] at hE h ⊢
  constructor
  · field_simp
    ring
  · rw [div_eq_iff hV]
    have hDen : κ ^ 2 * d ^ 2 * E ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ hd)) (pow_ne_zero _ hE)
    have key : F * ((w - κ * d ^ 2) / (κ * d * E)) ^ 2 - A4 - x - (E + x * d) / d =
        (F * (w - κ * d ^ 2) ^ 2 - (A4 + x) * κ ^ 2 * d ^ 2 * E ^ 2 -
          κ ^ 2 * (E + x * d) * d * E ^ 2) / (κ ^ 2 * d ^ 2 * E ^ 2) := by
      rw [eq_div_iff hDen]
      field_simp
      ring
    rw [key, div_mul_eq_mul_div, eq_div_iff hDen]
    linear_combination (-1 : L) * h
theorem b12gB2_sum {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b κ : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (N D Wd Z V : K[X]) (hD : D ≠ 0) (hκ : κ ≠ 0) (hNX : N - X * D ≠ 0) (hV : V ≠ 0) (n0 : ℕ)
    (hZd : Z.natDegree ≤ n0) (hVd : V.natDegree ≤ n0)
    (hid : V * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wd - C κ * D ^ 2) ^ 2 -
        (C a + X) * C (κ ^ 2) * D ^ 2 * (N - X * D) ^ 2 -
        C (κ ^ 2) * N * D * (N - X * D) ^ 2) =
      Z * (C (κ ^ 2) * D ^ 2 * (N - X * D) ^ 2))
    (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h))
    (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D)) (F ^ 2 * (algebraMap K[X] (RatFunc K) Wd / (algebraMap K (RatFunc K) κ * algebraMap K[X] (RatFunc K) D ^ 2))) h)) :
    Dp (P0 + P) ≤ n0 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gB2_Fne a b
  have hd : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hVr : algebraMap K[X] (RatFunc K) V ≠ 0 := RatFunc.algebraMap_ne_zero hV
  have hκr : algebraMap K (RatFunc K) κ ≠ 0 := (_root_.map_ne_zero _).mpr hκ
  have hnx : algebraMap K[X] (RatFunc K) N - algebraMap K[X] (RatFunc K) X *
      algebraMap K[X] (RatFunc K) D ≠ 0 := by
    have := RatFunc.algebraMap_ne_zero hNX
    simpa only [map_sub, map_mul] using this
  have h := congrArg (algebraMap K[X] (RatFunc K)) hid
  simp only [map_mul, map_sub, map_pow] at h
  rw [← hF] at h
  simp only [map_add, b12gB2_amC, map_pow] at h
  have hx : algebraMap K[X] (RatFunc K) X ≠
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D := by
    intro e
    apply hnx
    rw [e, div_mul_cancel₀ _ hd, sub_self]
  obtain ⟨hlam, hx3⟩ := b12gB2_alg F (algebraMap K (RatFunc K) a) (algebraMap K[X] (RatFunc K) X)
    (algebraMap K[X] (RatFunc K) N) (algebraMap K[X] (RatFunc K) D) (algebraMap K[X] (RatFunc K) Wd)
    (algebraMap K (RatFunc K) κ) (algebraMap K[X] (RatFunc K) Z) (algebraMap K[X] (RatFunc K) V)
    hd hκr hnx hVr (by linear_combination h)
  obtain ⟨hh, hsum⟩ := b12gB2_chord a b F hF W hW P0 P _ 1 _ _ _ _ _ hP0 hP hx hlam hx3 rfl
  rw [hsum, hDps, mul_div_cancel_left₀ _ hF0]
  exact le_trans (b12gB2_htle _ Z V hV rfl) (max_le hZd hVd)
theorem b12gB2_ptalg {L : Type*} [Field L] (F A B n d w κ : L) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (h : F * w ^ 2 - κ ^ 2 * d * (n ^ 3 + A * n ^ 2 * d + B * n * d ^ 2) = 0) :
    F * (w / (κ * d ^ 2)) ^ 2 = (n / d) ^ 3 + A * (n / d) ^ 2 + B * (n / d) := by
  have key : F * (w / (κ * d ^ 2)) ^ 2 - ((n / d) ^ 3 + A * (n / d) ^ 2 + B * (n / d)) =
      (F * w ^ 2 - κ ^ 2 * d * (n ^ 3 + A * n ^ 2 * d + B * n * d ^ 2)) / (κ ^ 2 * d ^ 4) := by
    field_simp
  rw [h, zero_div] at key
  exact sub_eq_zero.mp key
set_option maxHeartbeats 2000000 in
theorem b12gB2_mapD1 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E) (a b gt : R) (N Den Wp : R[X])
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2)) :
    (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (Wp.map φ) ^ 2 = C ((φ gt) ^ 2) * (Den.map φ) * ((N.map φ) ^ 3 + C (φ a) * (N.map φ) ^ 2 * (Den.map φ) + C (φ b) * (N.map φ) * (Den.map φ) ^ 2) := by
  have h := congrArg (Polynomial.map φ) hD1
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] at h
  rw [map_pow φ gt 2] at h
  exact h
set_option maxHeartbeats 2000000 in
theorem b12gB2_mapD6 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E) (a b gt : R) (N Den W Z NN : R[X])
    (h6 : NN * ((X ^ 3 + C a * X ^ 2 + C b * X) * (W - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Z * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2)) :
    (NN.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * ((W.map φ) - C (φ gt) * (Den.map φ) ^ 2) ^ 2 - (C (φ a) + X) * C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2 - C ((φ gt) ^ 2) * (N.map φ) * (Den.map φ) * ((N.map φ) - X * (Den.map φ)) ^ 2) = (Z.map φ) * (C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2) := by
  have h := congrArg (Polynomial.map φ) h6
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] at h
  rw [map_pow φ gt 2] at h
  exact h
theorem b12g_eval_transfer {O : Type*} [CommRing O] {K : Type*} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) (AL BL : O[X]) (A0 B0 : K[X]) (hx : AL.map φ * B0 = A0 * BL.map φ)
    (ρ x : O) (hB : B0.eval (φ ρ) ≠ 0) (hA : A0.eval (φ ρ) = φ x * B0.eval (φ ρ)) :
    AL.eval ρ = x * BL.eval ρ := by
  have h1 := congrArg (Polynomial.eval (φ ρ)) hx
  simp only [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
  rw [hA] at h1
  apply hφ
  rw [map_mul]
  have h3 : (φ (AL.eval ρ) - φ x * φ (BL.eval ρ)) * B0.eval (φ ρ) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hB)
theorem b12g_spec_map {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b gt ρ x2 g2 lam2 lam3 : R) (N Den Wp : R[X])
    (hT1 : 2 * (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam2 = 3 * ρ ^ 2 + 2 * a * ρ + b)
    (hT2 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam2 ^ 2 - a - 2 * ρ)
    (hT3 : g2 = -(lam2 * (x2 - ρ) + 1))
    (hT5 : lam3 * (x2 - ρ) = g2 - 1)
    (hT6 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam3 ^ 2 - a - ρ - x2)
    (hT7 : Polynomial.eval ρ N = x2 * Polynomial.eval ρ Den)
    (hT8 : Polynomial.eval ρ Wp = -g2 * gt * Polynomial.eval ρ Den ^ 2)
    (hFu : IsUnit (ρ ^ 3 + a * ρ ^ 2 + b * ρ)) (hDu : IsUnit (Polynomial.eval ρ Den))
    (hxu : IsUnit (x2 - ρ)) :
    2 * (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ lam2 = 3 * φ ρ ^ 2 + 2 * φ a * φ ρ + φ b ∧
    φ x2 = (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ lam2 ^ 2 - φ a - 2 * φ ρ ∧
    φ g2 = -(φ lam2 * (φ x2 - φ ρ) + 1) ∧
    φ lam3 * (φ x2 - φ ρ) = φ g2 - 1 ∧
    φ x2 = (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ lam3 ^ 2 - φ a - φ ρ - φ x2 ∧
    Polynomial.eval (φ ρ) (N.map φ) = φ x2 * Polynomial.eval (φ ρ) (Den.map φ) ∧
    Polynomial.eval (φ ρ) (Wp.map φ) = (-(φ g2)) * φ gt * Polynomial.eval (φ ρ) (Den.map φ) ^ 2 ∧
    φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ ≠ 0 ∧ Polynomial.eval (φ ρ) (Den.map φ) ≠ 0 ∧
    φ x2 - φ ρ ≠ 0 := by
  have hev : ∀ P : R[X], Polynomial.eval (φ ρ) (P.map φ) = φ (Polynomial.eval ρ P) := fun P => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg φ hT1
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
  · have h := congrArg φ hT2
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
  · have h := congrArg φ hT3
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
  · have h := congrArg φ hT5
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
  · have h := congrArg φ hT6
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
  · rw [hev, hev, hT7, map_mul]
  · rw [hev, hev, hT8, map_mul, map_mul, map_neg, map_pow]
  · have h := (hFu.map φ).ne_zero
    simp only [map_add, map_mul, map_pow] at h
    exact h
  · rw [hev]
    exact (hDu.map φ).ne_zero
  · have h := (hxu.map φ).ne_zero
    rwa [map_sub] at h
theorem b12g_points {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b γ : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (N Den Wp : K[X])
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (γ ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2)) (hDen : Den ≠ 0) (hγ : γ ≠ 0) :
    ∃ P0 P1 : W.Point, (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h) ∧ (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (γ) * algebraMap K[X] (RatFunc K) (Den) ^ 2)))) h) := by
  have hdr : algebraMap K[X] (RatFunc K) Den ≠ 0 := RatFunc.algebraMap_ne_zero hDen
  have hκr : algebraMap K (RatFunc K) γ ≠ 0 := (_root_.map_ne_zero _).mpr hγ
  obtain ⟨P0, hP0⟩ := b12gB2_twmk a b F hF W hW h2 hb hab (algebraMap K[X] (RatFunc K) X) 1
    (by rw [hF]; simp only [map_add, map_mul, map_pow, b12gB2_amC]; ring)
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hD1
  rw [map_mul, ← hF] at h1
  simp only [map_add, map_mul, map_pow, b12gB2_amC] at h1
  obtain ⟨P1, hP1⟩ := b12gB2_twmk a b F hF W hW h2 hb hab
    (algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) Den)
    (algebraMap K[X] (RatFunc K) Wp / (algebraMap K (RatFunc K) γ * algebraMap K[X] (RatFunc K) Den ^ 2))
    (b12gB2_ptalg _ _ _ _ _ _ _ hdr hκr (by linear_combination h1))
  exact ⟨P0, P1, hP0, hP1⟩
theorem b12g_P_heights {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (N Den : K[X]) (hcop : IsCoprime N Den) (hNd : N.natDegree = 4) (hDd : Den.natDegree = 3)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (g0 g1 : RatFunc K) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (g0)) h))
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)))) (F ^ 2 * (g1)) h)) :
    Dp P0 = 1 ∧ Dp P1 = 4 := by
  have hF0 : F ≠ 0 := by rw [hF]; exact b12gB2_Fne a b
  obtain ⟨h0, rfl⟩ := hP0
  obtain ⟨h1, rfl⟩ := hP1
  rw [hDps, hDps, mul_div_cancel_left₀ _ hF0, mul_div_cancel_left₀ _ hF0]
  have hD0 : Den ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hDd
    exact absurd hDd (by norm_num)
  constructor
  · rw [b12gB2_hteq _ X 1 one_ne_zero isCoprime_one_right (by rw [map_one, div_one])]
    simp
  · rw [b12gB2_hteq _ N Den hD0 hcop rfl, hNd, hDd]
    norm_num
theorem b12g_P0P1_height {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b γ : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (N Den Wp Zp Np Zm Nm : K[X]) (hγ : γ ≠ 0) (hDen : Den ≠ 0) (hM : N - X * Den ≠ 0)
    (hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wp - C γ * Den ^ 2) ^ 2 - (C a + X) * C (γ ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (γ ^ 2) * N * Den * (N - X * Den) ^ 2) = Zp * (C (γ ^ 2) * Den ^ 2 * (N - X * Den) ^ 2)) (hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * ((-Wp) - C γ * Den ^ 2) ^ 2 - (C a + X) * C (γ ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (γ ^ 2) * N * Den * (N - X * Den) ^ 2) = Zm * (C (γ ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hZp : Zp.natDegree ≤ 6) (hNp : Np.natDegree ≤ 6) (hNp0 : Np ≠ 0)
    (hZm : Zm.natDegree ≤ 4) (hNm : Nm.natDegree ≤ 4) (hNm0 : Nm ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h)) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (γ) * algebraMap K[X] (RatFunc K) (Den) ^ 2)))) h))
    (h0 : Dp P0 = 1) (h1 : Dp P1 = 4) :
    Dp (P0 + P1) ≤ 6 ∧ Dp (P0 - P1) ≤ 4 := by
  obtain ⟨hh0, e0⟩ := hP0
  obtain ⟨hh1, e1⟩ := hP1
  constructor
  · exact b12gB2_sum a b γ F hF W hW N Den Wp Zp Np hDen hγ hM hNp0 6 hZp hNp hD6p Dp hDps
      P0 P1 ⟨hh0, e0⟩ ⟨hh1, e1⟩
  · rw [sub_eq_add_neg]
    obtain ⟨hn, en⟩ := b12gB2_twneg a b F W hW P1 _ _ ⟨hh1, e1⟩
    refine b12gB2_sum a b γ F hF W hW N Den (-Wp) Zm Nm hDen hγ hM hNm0 4 hZm hNm hD6m Dp hDps
      P0 (-P1) ⟨hh0, e0⟩ (b12gB2_of _ hn en rfl ?_)
    rw [map_neg]
    ring
set_option maxHeartbeats 4000000 in
theorem b12gB2_dataF_aux {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b gt : R) (N Den Wp U V Zp Np Zm Nm : R[X])
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hbu : IsUnit b) (habu : IsUnit (a ^ 2 - 4 * b))
    (hgam : gt ^ 2 - gt + 4 = 0)
    (hW : Wp = derivative N * Den - N * derivative Den)
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2))
    (hD2 : U * N + V * Den = 1)
    (hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zp * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zm * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hlead : (N.natDegree ≤ 4 ∧ N.coeff 4 * gt ^ 2 = 1 ∧ Den.natDegree ≤ 3 ∧ Den.coeff 3 = 1 ∧ Wp.natDegree ≤ 6 ∧ Zp.natDegree ≤ 6 ∧ Np.natDegree ≤ 5 ∧ Np.coeff 5 = 1 ∧ Zm.natDegree ≤ 4 ∧ Nm.natDegree ≤ 3 ∧ Nm.coeff 3 = 1)) :
    (2 : E) ≠ 0 ∧ φ b ≠ 0 ∧ φ a ^ 2 - 4 * φ b ≠ 0 ∧ φ gt ≠ 0 ∧ φ gt ^ 2 - φ gt + 4 = 0 ∧
    Wp.map φ = derivative (N.map φ) * Den.map φ - N.map φ * derivative (Den.map φ) ∧
    (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (Wp.map φ) ^ 2 = C ((φ gt) ^ 2) * (Den.map φ) * ((N.map φ) ^ 3 + C (φ a) * (N.map φ) ^ 2 * (Den.map φ) + C (φ b) * (N.map φ) * (Den.map φ) ^ 2) ∧
    IsCoprime (N.map φ) (Den.map φ) ∧ (N.map φ).natDegree = 4 ∧ (Den.map φ).natDegree = 3 ∧
    Den.map φ ≠ 0 ∧ (N.map φ).leadingCoeff * φ gt ^ 2 = (Den.map φ).leadingCoeff ∧
    (Den.map φ).leadingCoeff = 1 ∧ (Wp.map φ).natDegree = 6 ∧ (Wp.map φ).leadingCoeff * φ gt ^ 2 = 1 ∧
    N.map φ - X * Den.map φ ≠ 0 ∧
    (Np.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * ((Wp.map φ) - C (φ gt) * (Den.map φ) ^ 2) ^ 2 - (C (φ a) + X) * C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2 - C ((φ gt) ^ 2) * (N.map φ) * (Den.map φ) * ((N.map φ) - X * (Den.map φ)) ^ 2) = (Zp.map φ) * (C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2) ∧
    (Nm.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * ((-(Wp.map φ)) - C (φ gt) * (Den.map φ) ^ 2) ^ 2 - (C (φ a) + X) * C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2 - C ((φ gt) ^ 2) * (N.map φ) * (Den.map φ) * ((N.map φ) - X * (Den.map φ)) ^ 2) = (Zm.map φ) * (C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2) ∧
    (Zp.map φ).natDegree ≤ 6 ∧ (Np.map φ).natDegree ≤ 6 ∧ Np.map φ ≠ 0 ∧
    (Zm.map φ).natDegree ≤ 4 ∧ (Nm.map φ).natDegree ≤ 4 ∧ Nm.map φ ≠ 0 := by
  obtain ⟨hN4, hNc, hD3, hDc, hW6, hZp6, hNp5, hNpc, hZm4, hNm3, hNmc⟩ := hlead
  have hu : ∀ r : R, IsUnit r → φ r ≠ 0 := fun r hr => (hr.map φ).ne_zero
  have h2E : (2 : E) ≠ 0 := by
    have h := hu 2 h2
    rwa [map_ofNat] at h
  have h3E : (3 : E) ≠ 0 := by
    have h := hu 3 h3
    rwa [map_ofNat] at h
  have hgtu : IsUnit gt := IsUnit.of_mul_eq_one (N.coeff 4 * gt) (by linear_combination hNc)
  have hn4u : IsUnit (N.coeff 4) := IsUnit.of_mul_eq_one (gt ^ 2) hNc
  have hgt : φ gt ≠ 0 := hu _ hgtu
  have hgamE : φ gt ^ 2 - φ gt + 4 = 0 := by
    have h := congrArg φ hgam
    simp only [map_add, map_sub, map_pow, map_ofNat, map_zero] at h
    exact h
  have hNcE : φ (N.coeff 4) * φ gt ^ 2 = 1 := by rw [← map_pow, ← map_mul, hNc, map_one]
  have hDcE : (Den.map φ).coeff 3 = 1 := by rw [coeff_map, hDc, map_one]
  have hNdeg : (N.map φ).natDegree = 4 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hN4) (by rw [coeff_map]; exact hu _ hn4u)
  have hDdeg : (Den.map φ).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hD3) (by rw [hDcE]; exact one_ne_zero)
  have hDlc : (Den.map φ).leadingCoeff = 1 := by rw [leadingCoeff, hDdeg, hDcE]
  have hNlc : (N.map φ).leadingCoeff = φ (N.coeff 4) := by rw [leadingCoeff, hNdeg, coeff_map]
  have hD0 : Den.map φ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hDdeg
    exact absurd hDdeg (by norm_num)
  have hdN3 : (derivative N).natDegree ≤ 3 := (natDegree_derivative_le N).trans (by omega)
  have hdD2 : (derivative Den).natDegree ≤ 2 := (natDegree_derivative_le Den).trans (by omega)
  have hWc : Wp.coeff 6 = N.coeff 4 * Den.coeff 3 := by
    have c1 : (derivative N * Den).coeff (3 + 3) = (derivative N).coeff 3 * Den.coeff 3 :=
      coeff_mul_add_eq_of_natDegree_le hdN3 hD3
    have c2 : (N * derivative Den).coeff (4 + 2) = N.coeff 4 * (derivative Den).coeff 2 :=
      coeff_mul_add_eq_of_natDegree_le hN4 hdD2
    rw [coeff_derivative] at c1 c2
    norm_num at c1 c2
    rw [hW, coeff_sub]
    linear_combination c1 - c2
  have hWdeg : (Wp.map φ).natDegree = 6 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hW6)
      (by rw [coeff_map, hWc, hDc, mul_one]; exact hu _ hn4u)
  have hx4 : (X * Den.map φ).coeff 4 = 1 := by rw [← hDcE]; exact coeff_X_mul _ _
  refine ⟨h2E, hu b hbu, ?_, hgt, hgamE, ?_, ?_, ?_, hNdeg, hDdeg, hD0, ?_, hDlc, hWdeg, ?_, ?_, ?_, ?_,
    natDegree_map_le.trans hZp6, natDegree_map_le.trans (hNp5.trans (by norm_num)), ?_,
    natDegree_map_le.trans hZm4, natDegree_map_le.trans (hNm3.trans (by norm_num)), ?_⟩
  · have h := hu _ habu
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h
    exact h
  · simp only [hW, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
  · exact b12gB2_mapD1 φ a b gt N Den Wp hD1
  · exact ⟨U.map φ, V.map φ, by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hD2, Polynomial.map_one]⟩
  · rw [hNlc, hDlc, hNcE]
  · rw [leadingCoeff, hWdeg, coeff_map, hWc, hDc, mul_one, hNcE]
  · intro h
    have hc := congrArg (fun p => Polynomial.coeff p 4) h
    simp only [coeff_sub, coeff_map, hx4, coeff_zero] at hc
    have hg2 : φ gt ^ 2 = 1 := by linear_combination hNcE - φ gt ^ 2 * hc
    have hg : φ gt = 5 := by linear_combination hg2 - hgamE
    have h24 : (24 : E) = 0 := by linear_combination -((φ gt + 5) * hg) + hg2
    have h24' : (24 : E) = 2 ^ 3 * 3 := by norm_num
    exact mul_ne_zero (pow_ne_zero 3 h2E) h3E (by rw [← h24']; exact h24)
  · exact b12gB2_mapD6 φ a b gt N Den Wp Zp Np hD6p
  · have h := b12gB2_mapD6 φ a b gt N Den (-Wp) Zm Nm hD6m
    rw [Polynomial.map_neg] at h
    exact h
  · intro h
    have hc := congrArg (fun p => Polynomial.coeff p 5) h
    simp only [coeff_map, hNpc, map_one, coeff_zero] at hc
    exact one_ne_zero hc
  · intro h
    have hc := congrArg (fun p => Polynomial.coeff p 3) h
    simp only [coeff_map, hNmc, map_one, coeff_zero] at hc
    exact one_ne_zero hc
theorem b12g_dataF {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b gt : R) (N Den Wp U V Zp Np Zm Nm : R[X])
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hbu : IsUnit b) (habu : IsUnit (a ^ 2 - 4 * b))
    (hgam : gt ^ 2 - gt + 4 = 0)
    (hW : Wp = derivative N * Den - N * derivative Den)
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2))
    (hD2 : U * N + V * Den = 1)
    (hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zp * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zm * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hlead : (N.natDegree ≤ 4 ∧ N.coeff 4 * gt ^ 2 = 1 ∧ Den.natDegree ≤ 3 ∧ Den.coeff 3 = 1 ∧ Wp.natDegree ≤ 6 ∧ Zp.natDegree ≤ 6 ∧ Np.natDegree ≤ 5 ∧ Np.coeff 5 = 1 ∧ Zm.natDegree ≤ 4 ∧ Nm.natDegree ≤ 3 ∧ Nm.coeff 3 = 1)) :
    (2 : E) ≠ 0 ∧ φ b ≠ 0 ∧ φ a ^ 2 - 4 * φ b ≠ 0 ∧ φ gt ≠ 0 ∧ φ gt ^ 2 - φ gt + 4 = 0 ∧
    Wp.map φ = derivative (N.map φ) * Den.map φ - N.map φ * derivative (Den.map φ) ∧
    (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (Wp.map φ) ^ 2 = C ((φ gt) ^ 2) * (Den.map φ) * ((N.map φ) ^ 3 + C (φ a) * (N.map φ) ^ 2 * (Den.map φ) + C (φ b) * (N.map φ) * (Den.map φ) ^ 2) ∧
    IsCoprime (N.map φ) (Den.map φ) ∧ (N.map φ).natDegree = 4 ∧ (Den.map φ).natDegree = 3 ∧
    Den.map φ ≠ 0 ∧ (N.map φ).leadingCoeff * φ gt ^ 2 = (Den.map φ).leadingCoeff ∧
    (Den.map φ).leadingCoeff = 1 ∧ (Wp.map φ).natDegree = 6 ∧ (Wp.map φ).leadingCoeff * φ gt ^ 2 = 1 ∧
    N.map φ - X * Den.map φ ≠ 0 ∧
    (Np.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * ((Wp.map φ) - C (φ gt) * (Den.map φ) ^ 2) ^ 2 - (C (φ a) + X) * C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2 - C ((φ gt) ^ 2) * (N.map φ) * (Den.map φ) * ((N.map φ) - X * (Den.map φ)) ^ 2) = (Zp.map φ) * (C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2) ∧
    (Nm.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * ((-(Wp.map φ)) - C (φ gt) * (Den.map φ) ^ 2) ^ 2 - (C (φ a) + X) * C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2 - C ((φ gt) ^ 2) * (N.map φ) * (Den.map φ) * ((N.map φ) - X * (Den.map φ)) ^ 2) = (Zm.map φ) * (C ((φ gt) ^ 2) * (Den.map φ) ^ 2 * ((N.map φ) - X * (Den.map φ)) ^ 2) ∧
    (Zp.map φ).natDegree ≤ 6 ∧ (Np.map φ).natDegree ≤ 6 ∧ Np.map φ ≠ 0 ∧
    (Zm.map φ).natDegree ≤ 4 ∧ (Nm.map φ).natDegree ≤ 4 ∧ Nm.map φ ≠ 0 := by
  exact b12gB2_dataF_aux φ a b gt N Den Wp U V Zp Np Zm Nm h2 h3 hbu habu hgam hW hD1 hD2 hD6p hD6m hlead
end

/-! from PG_C1.lean -/
section
theorem b12gC1_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩
theorem b12gC1_ht_le {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) ≤
      max A.natDegree B.natDegree := by
  have h1 : (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ A.natDegree := by
    by_cases hA : A = 0
    · subst hA; simp
    · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd A hB) hA
  have h2 : (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd ((RatFunc.denom_dvd hB).mpr ⟨A, rfl⟩) hB
  exact max_le_max h1 h2
theorem b12gC1_cubic_ne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this
theorem b12gC1_algC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
theorem b12gC1_mapf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X : R[X]).map f = X ^ 3 + C (f a) * X ^ 2 + C (f b) * X := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
theorem b12gC1_unit {O : Type*} [CommRing O] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) : IsUnit (q : O) := by
  rcases hloc (q : O) with h | h
  · exact h
  · exfalso
    apply hnu
    have hc : IsCoprime (q : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hp).mpr hqp)
    have hc' := hc.map (Int.castRingHom O)
    simp only [map_natCast] at hc'
    exact hc'.isUnit_of_dvd' h dvd_rfl
theorem b12gC1_clear {O : Type*} [CommRing O] [IsDomain O] {K : Type*} [Field K] (φ : O →+* K)
    (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) :
    ∀ A : K[X], ∃ d : O, d ≠ 0 ∧ C (φ d) * A ∈ Polynomial.lifts φ := by
  intro A
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨d1, h1, l1⟩ := hP
    obtain ⟨d2, h2, l2⟩ := hQ
    refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
    have e : C (φ (d1 * d2)) * (P + Q) = C (φ d2) * (C (φ d1) * P) + C (φ d1) * (C (φ d2) * Q) := by
      rw [map_mul φ, C_mul]; ring
    rw [e]
    exact add_mem (mul_mem (Polynomial.C_mem_lifts _ _) l1) (mul_mem (Polynomial.C_mem_lifts _ _) l2)
  | monomial n x =>
    obtain ⟨a, b, hb, hab⟩ := hfrac x
    refine ⟨b, hb, ?_⟩
    rw [Polynomial.C_mul_monomial, mul_comm, hab]
    exact (Polynomial.mem_lifts _).mpr ⟨monomial n a, by rw [Polynomial.map_monomial]⟩
theorem b12gC1_mapne {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
    (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A : O[X]) (i : ℕ) (hi : ¬ (p : O) ∣ A.coeff i) :
    A.map red ≠ 0 := by
  intro h0
  apply hi
  have := congrArg (fun R => R.coeff i) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  exact (hker _).mp this
theorem b12gC1_desc {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
    (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) :
    ∀ (n : ℕ) (A B : O[X]), (∃ i, ¬ (p : O) ^ (n + 1) ∣ A.coeff i ∨ ¬ (p : O) ^ (n + 1) ∣ B.coeff i) →
      ∃ (k : ℕ) (A2 B2 : O[X]), A = C ((p : O) ^ k) * A2 ∧ B = C ((p : O) ^ k) * B2 ∧
        (A2.map red ≠ 0 ∨ B2.map red ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro A B hi
    obtain ⟨i, hi⟩ := hi
    refine ⟨0, A, B, by simp, by simp, ?_⟩
    rcases hi with h | h
    · rw [zero_add, pow_one] at h
      exact Or.inl (b12gC1_mapne red p hker A i h)
    · rw [zero_add, pow_one] at h
      exact Or.inr (b12gC1_mapne red p hker B i h)
  | succ m ih =>
    intro A B hi
    by_cases hall : (∀ i, (p : O) ∣ A.coeff i) ∧ (∀ i, (p : O) ∣ B.coeff i)
    · obtain ⟨A', hA'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hall.1
      obtain ⟨B', hB'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hall.2
      obtain ⟨i, hi⟩ := hi
      have hi' : ∃ i, ¬ (p : O) ^ (m + 1) ∣ A'.coeff i ∨ ¬ (p : O) ^ (m + 1) ∣ B'.coeff i := by
        refine ⟨i, ?_⟩
        rcases hi with h | h
        · left
          intro hd
          apply h
          rw [hA', Polynomial.coeff_C_mul, pow_succ' (p : O) (m + 1)]
          exact mul_dvd_mul_left _ hd
        · right
          intro hd
          apply h
          rw [hB', Polynomial.coeff_C_mul, pow_succ' (p : O) (m + 1)]
          exact mul_dvd_mul_left _ hd
      obtain ⟨k, A2, B2, h1, h2, h3⟩ := ih A' B' hi'
      refine ⟨k + 1, A2, B2, ?_, ?_, h3⟩
      · rw [hA', h1, ← mul_assoc, ← C_mul, pow_succ']
      · rw [hB', h2, ← mul_assoc, ← C_mul, pow_succ']
    · refine ⟨0, A, B, by simp, by simp, ?_⟩
      rw [not_and_or] at hall
      rcases hall with h | h
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Or.inl (b12gC1_mapne red p hker A i hi)
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Or.inr (b12gC1_mapne red p hker B i hi)
theorem b12g_consts {O : Type u} [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) :
    IsUnit (2 : O) ∧ IsUnit (3 : O) ∧ IsUnit (5 : O) := by
  have hp' : p.Prime := Fact.out
  have u2 := b12gC1_unit (O := O) p 2 hp' Nat.prime_two (by omega) hloc hnu
  have u3 := b12gC1_unit (O := O) p 3 hp' Nat.prime_three (by omega) hloc hnu
  have u5 := b12gC1_unit (O := O) p 5 hp' (by norm_num) (by omega) hloc hnu
  exact ⟨by exact_mod_cast u2, by exact_mod_cast u3, by exact_mod_cast u5⟩
theorem b12g_resfield {O : Type u} [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) :
    ∃ (κ : Type u) (_ : Field κ) (red : O →+* κ), ∀ x : O, red x = 0 ↔ (p : O) ∣ x := by
  have hmax : (Ideal.span {(p : O)}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.mem_span_singleton]
      intro h
      exact hnu (isUnit_of_dvd_one h)
    · intro J x _ hx hxJ
      rw [Ideal.mem_span_singleton] at hx
      rcases hloc x with hu | hd
      · obtain ⟨y, hy⟩ := hu.exists_right_inv
        rw [← hy]
        exact J.mul_mem_right y hxJ
      · exact absurd hd hx
  refine ⟨O ⧸ Ideal.span {(p : O)}, @Ideal.Quotient.field _ _ _ hmax, Ideal.Quotient.mk _, ?_⟩
  intro x
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
theorem b12g_Lr_exists {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) :
    ∃ (L : Type u) (_ : CommRing L) (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ),
      (∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ)) ∧
      (∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red)) ∧
      (∀ o : L, rd o ≠ 0 → IsUnit o) ∧
      (∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) := by
  classical
  have hP : (RingHom.ker (Polynomial.mapRingHom red)).IsPrime :=
    RingHom.ker_isPrime _
  set P := RingHom.ker (Polynomial.mapRingHom red) with hPdef
  have hmem : ∀ y : O[X], y ∈ P.primeCompl ↔ y.map red ≠ 0 := by
    intro y
    simp [P, Ideal.primeCompl, RingHom.mem_ker]
  let gQ : O[X] →+* RatFunc K :=
    (algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom φ)
  let gb : O[X] →+* RatFunc κ :=
    (algebraMap κ[X] (RatFunc κ)).comp (Polynomial.mapRingHom red)
  have hgQ : ∀ y : P.primeCompl, IsUnit (gQ y) := by
    intro y
    have hy := (hmem y).mp y.2
    have hy0 : (y : O[X]) ≠ 0 := by
      intro h; apply hy; rw [h, Polynomial.map_zero]
    apply isUnit_iff_ne_zero.mpr
    simp only [gQ, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    apply RatFunc.algebraMap_ne_zero
    exact (Polynomial.map_ne_zero_iff hφ).mpr hy0
  have hgb : ∀ y : P.primeCompl, IsUnit (gb y) := by
    intro y
    have hy := (hmem y).mp y.2
    apply isUnit_iff_ne_zero.mpr
    simp only [gb, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom]
    exact RatFunc.algebraMap_ne_zero hy
  refine ⟨Localization.AtPrime P, inferInstance, algebraMap _ _,
    IsLocalization.lift (M := P.primeCompl) hgQ, IsLocalization.lift (M := P.primeCompl) hgb,
    ?_, ?_, ?_, ?_⟩
  · intro A
    rw [IsLocalization.lift_eq]
    rfl
  · intro A
    rw [IsLocalization.lift_eq]
    rfl
  · intro o ho
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    have hs := IsLocalization.mk'_spec (Localization.AtPrime P) a s
    have ha : a ∈ P.primeCompl := by
      rw [hmem]
      intro h0
      apply ho
      have := congrArg (IsLocalization.lift (M := P.primeCompl) hgb) hs
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at this
      have hga : gb a = 0 := by
        simp only [gb, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, h0, map_zero]
      rw [hga] at this
      exact (mul_eq_zero.mp this).resolve_right (hgb s).ne_zero
    have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime P) a s *
        algebraMap O[X] (Localization.AtPrime P) s) := by
      rw [hs]; exact IsLocalization.map_units (Localization.AtPrime P) (⟨a, ha⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left hu
  · intro o
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    exact ⟨a, s, (hmem s).mp s.2, IsLocalization.mk'_spec _ a s⟩
theorem b12g_red_curve {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (a b : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X)) :
    ∃ a2 a4 : L, ι a2 = algebraMap K (RatFunc K) (φ a) * FQ ∧ ι a4 = algebraMap K (RatFunc K) (φ b) * FQ ^ 2 ∧
      rd a2 = algebraMap κ (RatFunc κ) (red a) * Fb ∧ rd a4 = algebraMap κ (RatFunc κ) (red b) * Fb ^ 2 := by
  refine ⟨j (C a * (X ^ 3 + C a * X ^ 2 + C b * X)), j (C b * (X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    ?_, ?_, ?_, ?_⟩
  · rw [hιj, Polynomial.map_mul, Polynomial.map_C, map_mul, b12gC1_algC, b12gC1_mapf, hFQ]
  · rw [hιj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow, b12gC1_algC,
      b12gC1_mapf, hFQ]
  · rw [hrdj, Polynomial.map_mul, Polynomial.map_C, map_mul, b12gC1_algC, b12gC1_mapf, hFb]
  · rw [hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow, b12gC1_algC,
      b12gC1_mapf, hFb]
theorem b12g_rel_neg {L : Type*} [CommRing L] {E1 E2 : Type*} [Field E1] [Field E2]
    (ι : L →+* E1) (rd : L →+* E2) (a2 a4 : L)
    (W1 : WeierstrassCurve.Affine E1) (A2 A4 : E1) (hW1 : W1 = WeierstrassCurve.mk 0 A2 0 A4 0)
    (hA2 : ι a2 = A2) (hA4 : ι a4 = A4)
    (W2 : WeierstrassCurve.Affine E2) (B2 B4 : E2) (hW2 : W2 = WeierstrassCurve.mk 0 B2 0 B4 0)
    (hB2 : rd a2 = B2) (hB4 : rd a4 = B4) :
    ∀ (P : W1.Point) (Pb : W2.Point), ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) → ((-P = 0 ∧ -Pb = 0) ∨ ∃ u v : L, (∃ h, -P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, -Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) := by
  have ha1 : W1.a₁ = 0 := by rw [hW1]
  have ha3 : W1.a₃ = 0 := by rw [hW1]
  have hb1 : W2.a₁ = 0 := by rw [hW2]
  have hb3 : W2.a₃ = 0 := by rw [hW2]
  rintro P Pb (⟨rfl, rfl⟩ | ⟨u, v, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨u, -v, ?_, ?_⟩
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      exact b12gC1_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, ha1, ha3, map_neg]; ring)
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      exact b12gC1_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, hb1, hb3, map_neg]; ring)
theorem b12g_rel_add {L : Type*} [CommRing L] {E1 E2 : Type*} [Field E1] [Field E2]
    [DecidableEq E1] [DecidableEq E2]
    (ι : L →+* E1) (rd : L →+* E2) (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o) (a2 a4 : L)
    (W1 : WeierstrassCurve.Affine E1) (A2 A4 : E1) (hW1 : W1 = WeierstrassCurve.mk 0 A2 0 A4 0)
    (hA2 : ι a2 = A2) (hA4 : ι a4 = A4)
    (W2 : WeierstrassCurve.Affine E2) (B2 B4 : E2) (hW2 : W2 = WeierstrassCurve.mk 0 B2 0 B4 0)
    (hB2 : rd a2 = B2) (hB4 : rd a4 = B4) :
    ∀ (P : W1.Point) (Pb : W2.Point) (P' : W1.Point) (Pb' : W2.Point),
      ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) → ((P' = 0 ∧ Pb' = 0) ∨ ∃ u v : L, (∃ h, P' = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb' = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) → Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      ((P + P' = 0 ∧ Pb + Pb' = 0) ∨ ∃ u v : L, (∃ h, P + P' = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb + Pb' = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) := by
  have ha1 : W1.a₁ = 0 := by rw [hW1]
  have ha3 : W1.a₃ = 0 := by rw [hW1]
  have hb1 : W2.a₁ = 0 := by rw [hW2]
  have hb3 : W2.a₃ = 0 := by rw [hW2]
  have ha2 : W1.a₂ = ι a2 := by rw [hW1, hA2]
  have hb2 : W2.a₂ = rd a2 := by rw [hW2, hB2]
  intro P Pb P' Pb' hP hP' hn1 hn2 hne hne'
  rcases hP with ⟨-, rfl⟩ | ⟨u1, v1, ⟨h1, rfl⟩, ⟨h1', rfl⟩⟩
  · exact absurd rfl hn1
  rcases hP' with ⟨-, rfl⟩ | ⟨u2, v2, ⟨h2, rfl⟩, ⟨h2', rfl⟩⟩
  · exact absurd rfl hn2
  right
  have hx : rd u1 ≠ rd u2 := by
    intro h
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h1') (h₂ := h2')).mp h with h | h
    · exact hne h
    · exact hne' h
  have hd : rd (u1 - u2) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hx
  obtain ⟨w, hw⟩ := (hunit _ hd).exists_right_inv
  have hιw : ι (u1 - u2) * ι w = 1 := by rw [← map_mul, hw, map_one]
  have hrdw : rd (u1 - u2) * rd w = 1 := by rw [← map_mul, hw, map_one]
  have hxQ : ι u1 ≠ ι u2 := by
    intro h; rw [map_sub, h, sub_self, zero_mul] at hιw; exact zero_ne_one hιw
  have hιℓ : ι ((v1 - v2) * w) = (ι v1 - ι v2) / (ι u1 - ι u2) := by
    rw [map_mul, eq_inv_of_mul_eq_one_right hιw, map_sub, map_sub, div_eq_mul_inv]
  have hrdℓ : rd ((v1 - v2) * w) = (rd v1 - rd v2) / (rd u1 - rd u2) := by
    rw [map_mul, eq_inv_of_mul_eq_one_right hrdw, map_sub, map_sub, div_eq_mul_inv]
  refine ⟨((v1 - v2) * w) ^ 2 - a2 - u1 - u2,
    -(((v1 - v2) * w) * ((((v1 - v2) * w) ^ 2 - a2 - u1 - u2) - u1) + v1), ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxQ]
    apply b12gC1_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addX, ha1, ha2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, ha1, ha2, ha3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    apply b12gC1_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hrdℓ]
      simp only [WeierstrassCurve.Affine.addX, hb1, hb2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hrdℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hb1, hb2, hb3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring
theorem b12g_red_base {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A)
    (a b gt : O) (N Den Wp : O[X]) (hDen : Den.map red ≠ 0) (hgt : red gt ≠ 0)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc K)) (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ a) * FQ) 0
      (algebraMap K (RatFunc K) (φ b) * FQ ^ 2) 0) (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X))
    (Wb : WeierstrassCurve.Affine (RatFunc κ)) (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red a) * Fb) 0
      (algebraMap κ (RatFunc κ) (red b) * Fb ^ 2) 0)
    (P0 P1 : WQ.Point) (Pb0 Pb1 : Wb.Point)
    (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (FQ * (algebraMap K[X] (RatFunc K) (X))) (FQ ^ 2 * (1)) h)) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (FQ * ((algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (Den.map φ)))) (FQ ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp.map φ) / (algebraMap K (RatFunc K) (φ gt) * algebraMap K[X] (RatFunc K) (Den.map φ) ^ 2)))) h))
    (hPb0 : (∃ h, Pb0 = WeierstrassCurve.Affine.Point.some (Fb * (algebraMap κ[X] (RatFunc κ) (X))) (Fb ^ 2 * (1)) h))
    (hPb1 : (∃ h, Pb1 = WeierstrassCurve.Affine.Point.some (Fb * ((algebraMap κ[X] (RatFunc κ) (N.map red) / algebraMap κ[X] (RatFunc κ) (Den.map red)))) (Fb ^ 2 * ((algebraMap κ[X] (RatFunc κ) (Wp.map red) / (algebraMap κ (RatFunc κ) (red gt) * algebraMap κ[X] (RatFunc κ) (Den.map red) ^ 2)))) h)) :
    ((P0 = 0 ∧ Pb0 = 0) ∨ ∃ u v : L, (∃ h, P0 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb0 = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) ∧ ((P1 = 0 ∧ Pb1 = 0) ∨ ∃ u v : L, (∃ h, P1 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb1 = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) := by
  have hfQ : algebraMap K[X] (RatFunc K) ((X ^ 3 + C a * X ^ 2 + C b * X : O[X]).map φ) = FQ := by
    rw [hFQ, b12gC1_mapf]
  have hfb : algebraMap κ[X] (RatFunc κ) ((X ^ 3 + C a * X ^ 2 + C b * X : O[X]).map red) = Fb := by
    rw [hFb, b12gC1_mapf]
  have hD1 : rd (j Den) ≠ 0 := by
    rw [hrdj]; exact RatFunc.algebraMap_ne_zero hDen
  have hD2 : rd (j (C gt * Den ^ 2)) ≠ 0 := by
    rw [hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    exact RatFunc.algebraMap_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hgt) (pow_ne_zero _ hDen))
  obtain ⟨w1, hw1⟩ := (hunit _ hD1).exists_right_inv
  obtain ⟨w2, hw2⟩ := (hunit _ hD2).exists_right_inv
  have hιw1 : ι w1 = (algebraMap K[X] (RatFunc K) (Den.map φ))⁻¹ := by
    have h : ι (j Den) * ι w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj]
  have hrdw1 : rd w1 = (algebraMap κ[X] (RatFunc κ) (Den.map red))⁻¹ := by
    have h : rd (j Den) * rd w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hrdj]
  have hιw2 : ι w2 = (algebraMap K (RatFunc K) (φ gt) *
      algebraMap K[X] (RatFunc K) (Den.map φ) ^ 2)⁻¹ := by
    have h : ι (j (C gt * Den ^ 2)) * ι w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, b12gC1_algC]
  have hrdw2 : rd w2 = (algebraMap κ (RatFunc κ) (red gt) *
      algebraMap κ[X] (RatFunc κ) (Den.map red) ^ 2)⁻¹ := by
    have h : rd (j (C gt * Den ^ 2)) * rd w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, b12gC1_algC]
  obtain ⟨h0, rfl⟩ := hP0
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨hb0, rfl⟩ := hPb0
  obtain ⟨hb1, rfl⟩ := hPb1
  refine ⟨Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * X), j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    b12gC1_some_eq _ ?_ ?_, b12gC1_some_eq _ ?_ ?_⟩,
    Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * N) * w1,
      j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2 * Wp) * w2,
    b12gC1_some_eq _ ?_ ?_, b12gC1_some_eq _ ?_ ?_⟩⟩
  · rw [hιj, Polynomial.map_mul, map_mul, hfQ, Polynomial.map_X]
  · rw [hιj, Polynomial.map_pow, map_pow, hfQ, mul_one]
  · rw [hrdj, Polynomial.map_mul, map_mul, hfb, Polynomial.map_X]
  · rw [hrdj, Polynomial.map_pow, map_pow, hfb, mul_one]
  · rw [map_mul, hιw1, hιj, Polynomial.map_mul, map_mul, hfQ, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hιw2, hιj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfQ,
      div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hrdw1, hrdj, Polynomial.map_mul, map_mul, hfb, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hrdw2, hrdj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfb,
      div_eq_mul_inv, mul_assoc]
theorem b12g_red_x {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (a b : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X))
    (u : L) (z : RatFunc K) (hu : ι u = FQ * z) (A0 B0 : K[X]) (hB0 : B0 ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) (A0) / algebraMap K[X] (RatFunc K) (B0)) :
    ∃ A2 B2 : O[X], B2.map red ≠ 0 ∧ A2.map φ * B0 = A0 * B2.map φ ∧
      rd u = Fb * (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red)) := by
  have hιf : ι (j (X ^ 3 + C a * X ^ 2 + C b * X)) = FQ := by rw [hιj, hFQ, b12gC1_mapf]
  have hrdf : rd (j (X ^ 3 + C a * X ^ 2 + C b * X)) = Fb := by rw [hrdj, hFb, b12gC1_mapf]
  have hFQ0 : FQ ≠ 0 := hFQ ▸ b12gC1_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ b12gC1_cubic_ne _ _
  obtain ⟨w, hw⟩ := (hunit _ (hrdf ▸ hFb0)).exists_right_inv
  obtain ⟨A, B, hB, hAB⟩ := hrep (u * w)
  have key : u * j B = j (X ^ 3 + C a * X ^ 2 + C b * X) * j A := by
    rw [← hAB]; linear_combination (-(u * j B)) * hw
  refine ⟨A, B, hB, ?_, ?_⟩
  · have h := congrArg ι key
    rw [map_mul, map_mul, hu, hιf, hιj, hιj, hz, mul_assoc] at h
    have h2 := mul_left_cancel₀ hFQ0 h
    rw [div_mul_eq_mul_div, div_eq_iff (RatFunc.algebraMap_ne_zero hB0)] at h2
    apply RatFunc.algebraMap_injective K
    rw [map_mul, map_mul]
    exact h2.symm
  · have h := congrArg rd key
    rw [map_mul, map_mul, hrdf, hrdj, hrdj] at h
    rw [← mul_div_assoc, eq_div_iff (RatFunc.algebraMap_ne_zero hB), h]
theorem b12g_primitive {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A B : K[X]) (hAB : ¬(A = 0 ∧ B = 0)) :
    ∃ c : K, c ≠ 0 ∧ ∃ A' B' : O[X], A'.map φ = C c * A ∧ B'.map φ = C c * B ∧
      (A'.map red ≠ 0 ∨ B'.map red ≠ 0) := by
  classical
  obtain ⟨dA, hdA, lA⟩ := b12gC1_clear φ hfrac A
  obtain ⟨dB, hdB, lB⟩ := b12gC1_clear φ hfrac B
  obtain ⟨A1, hA1⟩ := (Polynomial.mem_lifts _).mp lA
  obtain ⟨B1, hB1⟩ := (Polynomial.mem_lifts _).mp lB
  have hd0 : φ (dA * dB) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (mul_ne_zero hdA hdB)
  have hA3 : (C dB * A1).map φ = C (φ (dA * dB)) * A := by
    rw [Polynomial.map_mul, Polynomial.map_C, hA1, map_mul φ, C_mul]; ring
  have hB3 : (C dA * B1).map φ = C (φ (dA * dB)) * B := by
    rw [Polynomial.map_mul, Polynomial.map_C, hB1, map_mul φ, C_mul]; ring
  have hex : ∃ i, (C dB * A1).coeff i ≠ 0 ∨ (C dA * B1).coeff i ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hAB
    constructor
    · have h0 : C dB * A1 = 0 := Polynomial.ext (fun i => by rw [(hne i).1, Polynomial.coeff_zero])
      have h3 := hA3
      rw [h0, Polynomial.map_zero] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (Polynomial.C_ne_zero.mpr hd0)
    · have h0 : C dA * B1 = 0 := Polynomial.ext (fun i => by rw [(hne i).2, Polynomial.coeff_zero])
      have h3 := hB3
      rw [h0, Polynomial.map_zero] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (Polynomial.C_ne_zero.mpr hd0)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ (C dB * A1).coeff i ∨
      ¬ (p : O) ^ (n + 1) ∣ (C dA * B1).coeff i := by
    rcases hi with h | h
    · obtain ⟨n, hn⟩ := hsep _ h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := hsep _ h
      exact ⟨n, Or.inr hn⟩
  obtain ⟨k, A2, B2, e1, e2, hr⟩ := b12gC1_desc red p hker n _ _ ⟨i, hn⟩
  have hpk : φ ((p : O) ^ k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ hφ]
    intro h0
    rw [h0, Polynomial.C_0, zero_mul] at e1 e2
    rcases hi with h | h
    · exact h (by rw [e1, Polynomial.coeff_zero])
    · exact h (by rw [e2, Polynomial.coeff_zero])
  refine ⟨(φ ((p : O) ^ k))⁻¹ * φ (dA * dB), mul_ne_zero (inv_ne_zero hpk) hd0, A2, B2, ?_, ?_, hr⟩
  · have h := congrArg (Polynomial.map φ) e1
    rw [hA3, Polynomial.map_mul, Polynomial.map_C] at h
    rw [C_mul, mul_assoc, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hpk, Polynomial.C_1, one_mul]
  · have h := congrArg (Polynomial.map φ) e2
    rw [hB3, Polynomial.map_mul, Polynomial.map_C] at h
    rw [C_mul, mul_assoc, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hpk, Polynomial.C_1, one_mul]
theorem b12g_red_height {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A2 B2 : O[X]) (hB2 : B2.map red ≠ 0) :
    (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree) ≤ (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A2.map φ) / algebraMap K[X] (RatFunc K) (B2.map φ))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A2.map φ) / algebraMap K[X] (RatFunc K) (B2.map φ))).natDegree) := by
  set z := algebraMap K[X] (RatFunc K) (A2.map φ) /
    algebraMap K[X] (RatFunc K) (B2.map φ) with hz
  have hB2' : B2 ≠ 0 := by intro h; apply hB2; rw [h, Polynomial.map_zero]
  have hB2Q : B2.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hB2'
  have hden : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  obtain ⟨c, hc, N', D', hN', hD', hred⟩ := b12g_primitive φ hφ red p hloc hnu hsep hfrac hker
    (RatFunc.num z) (RatFunc.denom z) (fun h => hden h.2)
  have hcross : RatFunc.num z * B2.map φ = A2.map φ * RatFunc.denom z := by
    apply RatFunc.algebraMap_injective K
    have h3 : algebraMap K[X] (RatFunc K) (RatFunc.denom z) ≠ 0 := RatFunc.algebraMap_ne_zero hden
    have h4 : algebraMap K[X] (RatFunc K) (B2.map φ) ≠ 0 := RatFunc.algebraMap_ne_zero hB2Q
    have h1 := RatFunc.num_div_denom z
    rw [div_eq_iff h3] at h1
    have hzB : z * algebraMap K[X] (RatFunc K) (B2.map φ) = algebraMap K[X] (RatFunc K) (A2.map φ) := by
      rw [hz, div_mul_cancel₀ _ h4]
    rw [map_mul, map_mul]
    linear_combination algebraMap K[X] (RatFunc K) (B2.map φ) * h1 +
      algebraMap K[X] (RatFunc K) (RatFunc.denom z) * hzB
  have hcrossZ : N' * B2 = A2 * D' := by
    apply Polynomial.map_injective _ hφ
    rw [Polynomial.map_mul, Polynomial.map_mul, hN', hD']
    linear_combination (C c) * hcross
  have hcrossb := congrArg (Polynomial.map red) hcrossZ
  rw [Polynomial.map_mul, Polynomial.map_mul] at hcrossb
  have hDb : D'.map red ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcrossb
    rcases hred with h | h
    · exact h ((mul_eq_zero.mp hcrossb).resolve_right hB2)
    · exact h h0
  have heq : algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red) =
      algebraMap κ[X] (RatFunc κ) (N'.map red) / algebraMap κ[X] (RatFunc κ) (D'.map red) := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hB2) (RatFunc.algebraMap_ne_zero hDb),
      ← map_mul, ← map_mul, hcrossb, mul_comm]
  rw [heq]
  refine (b12gC1_ht_le _ _ hDb).trans (max_le_max ?_ ?_)
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hN'
    rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_C_mul hc] at this
    rw [this]
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hD'
    rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_C_mul hc] at this
    rw [this]
theorem b12g_red_Dp {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (a b : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc K)) (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ a) * FQ) 0
      (algebraMap K (RatFunc K) (φ b) * FQ ^ 2) 0) (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X))
    (Wb : WeierstrassCurve.Affine (RatFunc κ)) (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red a) * Fb) 0
      (algebraMap κ (RatFunc κ) (red b) * Fb ^ 2) 0)
    (Dp : WQ.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / FQ)).natDegree (RatFunc.denom (u / FQ)).natDegree))
    (Dpb : Wb.Point → ℕ) (hDpb0 : Dpb 0 = 0)
    (hDpbs : ∀ u v h, Dpb (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / Fb)).natDegree (RatFunc.denom (u / Fb)).natDegree)) :
    ∀ (P : WQ.Point) (Pb : Wb.Point), ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) → Dpb Pb ≤ Dp P := by
  have hFQ0 : FQ ≠ 0 := hFQ ▸ b12gC1_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ b12gC1_cubic_ne _ _
  rintro P Pb (⟨rfl, rfl⟩ | ⟨u, v, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)
  · rw [hDpb0]; exact Nat.zero_le _
  · rw [hDpbs, hDps]
    have hu : ι u = FQ * (ι u / FQ) := by rw [mul_div_cancel₀ _ hFQ0]
    obtain ⟨A2, B2, hB2, hcross, hred⟩ := b12g_red_x φ hφ red L j ι rd hιj hrdj hunit hrep a b FQ hFQ Fb hFb
      u (ι u / FQ) hu (RatFunc.num (ι u / FQ)) (RatFunc.denom (ι u / FQ))
      (RatFunc.denom_ne_zero _) (RatFunc.num_div_denom _).symm
    have hB2' : B2 ≠ 0 := by intro h; apply hB2; rw [h, Polynomial.map_zero]
    have hB2Q : B2.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hB2'
    have e1 : rd u / Fb = algebraMap κ[X] (RatFunc κ) (A2.map red) /
        algebraMap κ[X] (RatFunc κ) (B2.map red) := by
      rw [hred, mul_div_cancel_left₀ _ hFb0]
    have e2 : ι u / FQ = algebraMap K[X] (RatFunc K) (A2.map φ) /
        algebraMap K[X] (RatFunc K) (B2.map φ) := by
      conv_lhs => rw [← RatFunc.num_div_denom (ι u / FQ)]
      rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        (RatFunc.algebraMap_ne_zero hB2Q), ← map_mul, ← map_mul, hcross]
    rw [e1, e2]
    exact b12g_red_height φ hφ red p hloc hnu hsep hfrac hker A2 B2 hB2
end

/-! from PG_D1.lean -/
section
theorem b12g_wronski {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (A B : κ[X]) (hB : B ≠ 0)
    (hW : derivative A * B = A * derivative B) (hAd : A.natDegree ≤ p) (hBd : B.natDegree ≤ p)
    (hH : (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A) / algebraMap κ[X] (RatFunc κ) (B))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A) / algebraMap κ[X] (RatFunc κ) (B))).natDegree) = p) :
    ∀ i, 0 < i → i < p → A.coeff i = 0 ∧ B.coeff i = 0 := by
  have hpp : p.Prime := Fact.out
  set x := algebraMap κ[X] (RatFunc κ) A / algebraMap κ[X] (RatFunc κ) B with hx
  have hnd : x.num * B = A * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hB).2 rfl
  have hn : x.num ∣ A := RatFunc.num_div_dvd A hB
  have hd : x.denom ∣ B := RatFunc.denom_div_dvd A B
  have hd0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨k, hAk, hBk, hk0⟩ : ∃ k : κ[X], A = x.num * k ∧ B = x.denom * k ∧
      k.natDegree = 0 := by
    rcases max_choice x.num.natDegree x.denom.natDegree with h | h
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hn
      have hn0 : x.num ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hH; exact hpp.ne_zero hH.symm
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        rw [hk, zero_mul] at hnd
        exact hn0 ((mul_eq_zero.1 hnd).resolve_right hB)
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hn0 hk0] at hdeg
      refine ⟨k, hk, ?_, by omega⟩
      rw [hk] at hnd
      apply mul_left_cancel₀ hn0
      rw [hnd]; ring
    · rw [h] at hH
      obtain ⟨k, hk⟩ := hd
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hB hk
      have hdeg := congrArg natDegree hk
      rw [natDegree_mul hd0 hk0] at hdeg
      refine ⟨k, ?_, hk, by omega⟩
      rw [hk] at hnd
      apply mul_right_cancel₀ hd0
      rw [← hnd]; ring
  have hkne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hBk; exact hB hBk
  have hku : IsUnit k := isUnit_iff_degree_eq_zero.2 ((degree_eq_iff_natDegree_eq hkne).2 hk0)
  have hcop : IsCoprime A B := by
    rw [hAk, hBk]; exact (isCoprime_mul_unit_right hku _ _).2 (RatFunc.isCoprime_num_denom x)
  have hder : ∀ P : κ[X], P ∣ derivative P → derivative P = 0 := by
    intro P hP
    by_cases h0 : P.natDegree = 0
    · exact derivative_of_natDegree_zero h0
    · exact eq_zero_of_dvd_of_natDegree_lt hP (natDegree_derivative_lt h0)
  have hA' : derivative A = 0 :=
    hder A (hcop.dvd_of_dvd_mul_right ⟨derivative B, hW⟩)
  have hB' : derivative B = 0 :=
    hder B (hcop.symm.dvd_of_dvd_mul_right ⟨derivative A, by rw [mul_comm, ← hW, mul_comm]⟩)
  intro i hi0 hip
  have hc : ∀ P : κ[X], derivative P = 0 → P.coeff i = 0 := by
    intro P hP
    have := congrArg (fun Q => coeff Q (i - 1)) hP
    simp only [coeff_derivative, coeff_zero] at this
    have e : i - 1 + 1 = i := by omega
    have hi : ((i - 1 : ℕ) : κ) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, e, Ne, CharP.cast_eq_zero_iff κ p]
      intro hdv
      exact absurd (Nat.le_of_dvd hi0 hdv) (by omega)
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_right hi
  exact ⟨hc A hA', hc B hB'⟩
theorem b12gD1_clear {O : Type*} [CommRing O] [IsDomain O] {K : Type*} [Field K] (φ : O →+* K)
    (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) :
    ∀ A : K[X], ∃ d : O, d ≠ 0 ∧ C (φ d) * A ∈ Polynomial.lifts φ := by
  intro A
  induction A using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨d1, h1, l1⟩ := hP
    obtain ⟨d2, h2, l2⟩ := hQ
    refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
    have e : C (φ (d1 * d2)) * (P + Q) = C (φ d2) * (C (φ d1) * P) + C (φ d1) * (C (φ d2) * Q) := by
      rw [map_mul φ, C_mul]; ring
    rw [e]
    exact add_mem (mul_mem (Polynomial.C_mem_lifts _ _) l1) (mul_mem (Polynomial.C_mem_lifts _ _) l2)
  | monomial n x =>
    obtain ⟨a, b, hb, hab⟩ := hfrac x
    refine ⟨b, hb, ?_⟩
    rw [Polynomial.C_mul_monomial, mul_comm, hab]
    exact (Polynomial.mem_lifts _).mpr ⟨monomial n a, by rw [Polynomial.map_monomial]⟩
theorem b12gD1_mapne {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
    (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A : O[X]) (i : ℕ) (hi : ¬ (p : O) ∣ A.coeff i) :
    A.map red ≠ 0 := by
  intro h0
  apply hi
  have := congrArg (fun R => R.coeff i) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  exact (hker _).mp this
theorem b12gD1_desc {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
    (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) :
    ∀ (n : ℕ) (A B : O[X]), (∃ i, ¬ (p : O) ^ (n + 1) ∣ A.coeff i ∨ ¬ (p : O) ^ (n + 1) ∣ B.coeff i) →
      ∃ (k : ℕ) (A2 B2 : O[X]), A = C ((p : O) ^ k) * A2 ∧ B = C ((p : O) ^ k) * B2 ∧
        (A2.map red ≠ 0 ∨ B2.map red ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro A B hi
    obtain ⟨i, hi⟩ := hi
    refine ⟨0, A, B, by simp, by simp, ?_⟩
    rcases hi with h | h
    · rw [zero_add, pow_one] at h
      exact Or.inl (b12gD1_mapne red p hker A i h)
    · rw [zero_add, pow_one] at h
      exact Or.inr (b12gD1_mapne red p hker B i h)
  | succ m ih =>
    intro A B hi
    by_cases hall : (∀ i, (p : O) ∣ A.coeff i) ∧ (∀ i, (p : O) ∣ B.coeff i)
    · obtain ⟨A', hA'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hall.1
      obtain ⟨B', hB'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hall.2
      obtain ⟨i, hi⟩ := hi
      have hi' : ∃ i, ¬ (p : O) ^ (m + 1) ∣ A'.coeff i ∨ ¬ (p : O) ^ (m + 1) ∣ B'.coeff i := by
        refine ⟨i, ?_⟩
        rcases hi with h | h
        · left
          intro hd
          apply h
          rw [hA', Polynomial.coeff_C_mul, pow_succ' (p : O) (m + 1)]
          exact mul_dvd_mul_left _ hd
        · right
          intro hd
          apply h
          rw [hB', Polynomial.coeff_C_mul, pow_succ' (p : O) (m + 1)]
          exact mul_dvd_mul_left _ hd
      obtain ⟨k, A2, B2, h1, h2, h3⟩ := ih A' B' hi'
      refine ⟨k + 1, A2, B2, ?_, ?_, h3⟩
      · rw [hA', h1, ← mul_assoc, ← C_mul, pow_succ']
      · rw [hB', h2, ← mul_assoc, ← C_mul, pow_succ']
    · refine ⟨0, A, B, by simp, by simp, ?_⟩
      rw [not_and_or] at hall
      rcases hall with h | h
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Or.inl (b12gD1_mapne red p hker A i hi)
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Or.inr (b12gD1_mapne red p hker B i hi)
theorem b12gD1_primitive {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A B : K[X]) (hAB : ¬(A = 0 ∧ B = 0)) :
    ∃ c : K, c ≠ 0 ∧ ∃ A' B' : O[X], A'.map φ = C c * A ∧ B'.map φ = C c * B ∧
      (A'.map red ≠ 0 ∨ B'.map red ≠ 0) := by
  classical
  obtain ⟨dA, hdA, lA⟩ := b12gD1_clear φ hfrac A
  obtain ⟨dB, hdB, lB⟩ := b12gD1_clear φ hfrac B
  obtain ⟨A1, hA1⟩ := (Polynomial.mem_lifts _).mp lA
  obtain ⟨B1, hB1⟩ := (Polynomial.mem_lifts _).mp lB
  have hd0 : φ (dA * dB) ≠ 0 := (map_ne_zero_iff φ hφ).mpr (mul_ne_zero hdA hdB)
  have hA3 : (C dB * A1).map φ = C (φ (dA * dB)) * A := by
    rw [Polynomial.map_mul, Polynomial.map_C, hA1, map_mul φ, C_mul]; ring
  have hB3 : (C dA * B1).map φ = C (φ (dA * dB)) * B := by
    rw [Polynomial.map_mul, Polynomial.map_C, hB1, map_mul φ, C_mul]; ring
  have hex : ∃ i, (C dB * A1).coeff i ≠ 0 ∨ (C dA * B1).coeff i ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hAB
    constructor
    · have h0 : C dB * A1 = 0 := Polynomial.ext (fun i => by rw [(hne i).1, Polynomial.coeff_zero])
      have h3 := hA3
      rw [h0, Polynomial.map_zero] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (Polynomial.C_ne_zero.mpr hd0)
    · have h0 : C dA * B1 = 0 := Polynomial.ext (fun i => by rw [(hne i).2, Polynomial.coeff_zero])
      have h3 := hB3
      rw [h0, Polynomial.map_zero] at h3
      exact (mul_eq_zero.mp h3.symm).resolve_left (Polynomial.C_ne_zero.mpr hd0)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ (C dB * A1).coeff i ∨
      ¬ (p : O) ^ (n + 1) ∣ (C dA * B1).coeff i := by
    rcases hi with h | h
    · obtain ⟨n, hn⟩ := hsep _ h
      exact ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := hsep _ h
      exact ⟨n, Or.inr hn⟩
  obtain ⟨k, A2, B2, e1, e2, hr⟩ := b12gD1_desc red p hker n _ _ ⟨i, hn⟩
  have hpk : φ ((p : O) ^ k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ hφ]
    intro h0
    rw [h0, Polynomial.C_0, zero_mul] at e1 e2
    rcases hi with h | h
    · exact h (by rw [e1, Polynomial.coeff_zero])
    · exact h (by rw [e2, Polynomial.coeff_zero])
  refine ⟨(φ ((p : O) ^ k))⁻¹ * φ (dA * dB), mul_ne_zero (inv_ne_zero hpk) hd0, A2, B2, ?_, ?_, hr⟩
  · have h := congrArg (Polynomial.map φ) e1
    rw [hA3, Polynomial.map_mul, Polynomial.map_C] at h
    rw [C_mul, mul_assoc, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hpk, Polynomial.C_1, one_mul]
  · have h := congrArg (Polynomial.map φ) e2
    rw [hB3, Polynomial.map_mul, Polynomial.map_C] at h
    rw [C_mul, mul_assoc, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hpk, Polynomial.C_1, one_mul]
theorem b12gD1_fne {κ : Type*} [Field κ] (a b : κ) : (X ^ 3 + C a * X ^ 2 + C b * X : κ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [coeff_C_mul, coeff_X_pow] at this
theorem b12gD1_hle {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    max (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree
      (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤
      max A.natDegree B.natDegree := by
  set z := algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B with hz
  have h : RatFunc.num z * B = A * RatFunc.denom z := (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
  have hc := RatFunc.isCoprime_num_denom z
  have hd : RatFunc.denom z ∣ B := by
    have : RatFunc.denom z ∣ RatFunc.num z * B := ⟨A, by rw [h]; ring⟩
    exact hc.symm.dvd_of_dvd_mul_left this
  have hdB : (RatFunc.denom z).natDegree ≤ B.natDegree := Polynomial.natDegree_le_of_dvd hd hB
  by_cases hA : A = 0
  · have h0 : z = 0 := by rw [hz, hA]; simp
    rw [h0]
    simp
  · have hn : RatFunc.num z ∣ A := by
      have : RatFunc.num z ∣ A * RatFunc.denom z := ⟨B, by rw [← h]⟩
      exact hc.dvd_of_dvd_mul_right this
    have := Polynomial.natDegree_le_of_dvd hn hA
    omega
theorem b12g_shape {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) [CharZero O] (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hp : 13 ≤ p) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x)
    (a b la : O) (hla : (p : O) ∣ la) (hbu : IsUnit b) (habu : IsUnit (a ^ 2 - 4 * b))
    (A0 B0 : K[X]) (hB0 : B0 ≠ 0) (hcop : IsCoprime A0 B0) (hAd : A0.natDegree = p)
    (hBd : B0.natDegree + 1 = p)
    (hdgl : (derivative A0 * B0 - A0 * derivative B0) ^ 2 * (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) = C ((φ la) ^ 2) * A0 * B0 * (A0 ^ 2 + C (φ a) * A0 * B0 + C (φ b) * B0 ^ 2))
    (hiv : ∃ A2 B2 : O[X], B2.map red ≠ 0 ∧ A2.map φ * B0 = A0 * B2.map φ ∧
      (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree) = p) :
    ∃ A B : O[X], (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * A * B * (A ^ 2 + C a * A * B + C b * B ^ 2) ∧ A.map φ * B0 = A0 * B.map φ := by
  have hpp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hpp.ne_zero
  have hinjP : Function.Injective (Polynomial.map φ) := Polynomial.map_injective _ hφ
  obtain ⟨c, hc, A', B', hA', hB', hprim⟩ :=
    b12gD1_primitive φ hφ red p hloc hnu hsep hfrac hker A0 B0 (fun h => hB0 h.2)
  have hA'd : A'.natDegree = p := by
    rw [← natDegree_map_eq_of_injective hφ A', hA', natDegree_C_mul hc, hAd]
  have hB'd : B'.natDegree + 1 = p := by
    rw [← natDegree_map_eq_of_injective hφ B', hB', natDegree_C_mul hc]
    exact hBd
  have hdglO : (derivative A' * B' - A' * derivative B') ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) =
      C (la ^ 2) * A' * B' * (A' ^ 2 + C a * A' * B' + C b * B' ^ 2) := by
    apply hinjP
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map, hA', hB', derivative_C_mul,
      map_pow]
    simp only [map_pow] at hdgl
    linear_combination (C c) ^ 4 * hdgl
  obtain ⟨A2, B2, hB2, hcross, hH⟩ := hiv
  have hcrossO : A2 * B' = A' * B2 := by
    apply hinjP
    rw [Polynomial.map_mul, Polynomial.map_mul, hA', hB']
    linear_combination C c * hcross
  have hcrossF := congrArg (Polynomial.map red) hcrossO
  rw [Polynomial.map_mul, Polynomial.map_mul] at hcrossF
  have hB'b : B'.map red ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcrossF
    rcases mul_eq_zero.mp hcrossF.symm with h | h
    · rcases hprim with h' | h'
      · exact h' h
      · exact h' h0
    · exact hB2 h
  have hz : algebraMap κ[X] (RatFunc κ) (A'.map red) / algebraMap κ[X] (RatFunc κ) (B'.map red) =
      algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red) := by
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hB'b) (RatFunc.algebraMap_ne_zero hB2),
      ← map_mul, ← map_mul, hcrossF]
  have hH' := hH
  rw [← hz] at hH'
  have hla0 : red la = 0 := (hker la).2 hla
  have hdglF := congrArg (Polynomial.map red) hdglO
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, ← Polynomial.derivative_map, map_pow, hla0] at hdglF
  have hWF : derivative (A'.map red) * B'.map red = A'.map red * derivative (B'.map red) := by
    have h1 : (derivative (A'.map red) * B'.map red - A'.map red * derivative (B'.map red)) ^ 2 *
        (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X) = 0 := by
      rw [hdglF]; simp
    rcases mul_eq_zero.mp h1 with h | h
    · exact sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h)
    · exact absurd h (b12gD1_fne _ _)
  haveI : CharP κ p := by
    rw [CharP.charP_iff_prime_eq_zero hpp]
    have h1 : red (p : O) = 0 := (hker _).2 dvd_rfl
    rwa [map_natCast] at h1
  have hw := b12g_wronski p _ _ hB'b hWF
    (natDegree_map_le.trans (le_of_eq hA'd)) (natDegree_map_le.trans (by omega)) hH'
  have hAi : ∀ i, 0 < i → i < p → (p : O) ∣ A'.coeff i := fun i h0 h1 =>
    (hker _).1 (by rw [← coeff_map]; exact (hw i h0 h1).1)
  have hBi : ∀ i, 0 < i → (p : O) ∣ B'.coeff i := by
    intro i h0
    rcases lt_or_ge i p with h1 | h1
    · exact (hker _).1 (by rw [← coeff_map]; exact (hw i h0 h1).2)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact dvd_zero _
  have hunit : ∀ x : O, red x ≠ 0 → IsUnit x := fun x hx =>
    (hloc x).resolve_right (fun h => hx ((hker x).2 h))
  have hB0u : IsUnit (B'.coeff 0) := by
    apply hunit
    intro h0
    apply hB'b
    ext n
    rw [coeff_map, coeff_zero]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, h0]
    · exact (hker _).2 (hBi n hn)
  have hAp : IsUnit (A'.coeff p) := by
    apply hunit
    intro h0
    have hAc : A'.map red = C (red (A'.coeff 0)) := by
      ext n
      rw [coeff_map, coeff_C]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [if_pos hn, hn]
      · rw [if_neg (by omega)]
        rcases lt_trichotomy n p with h1 | h1 | h1
        · exact (hker _).2 (hAi n hn h1)
        · rw [h1, h0]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hBc : B'.map red = C (red (B'.coeff 0)) := by
      ext n
      rw [coeff_map, coeff_C]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [if_pos hn, hn]
      · rw [if_neg (by omega)]
        exact (hker _).2 (hBi n hn)
    have hle := b12gD1_hle (A'.map red) (B'.map red) hB'b
    rw [hH'] at hle
    rw [hAc, hBc, natDegree_C, natDegree_C, max_self] at hle
    omega
  refine ⟨A', B', ⟨le_of_eq hA'd, hAp, hAi, by omega, hB0u, hBi⟩, hdglO, ?_⟩
  rw [hA', hB']
  ring
end

/-! from PG_D2.lean -/
section
theorem b12gD2_evdvd {O : Type*} [CommRing O] (q : O) (g : O[X]) (h : ∀ i, q ∣ g.coeff i) (r : O) :
    q ∣ g.eval r := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _
theorem b12gD2_unit {O : Type*} [CommRing O] (p : ℕ) (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x)
    (hnu : ¬ IsUnit (p : O)) (u y : O) (hu : IsUnit u) (hd : (p : O) ∣ y - u) : IsUnit y := by
  rcases hloc y with h | h
  · exact h
  · exfalso
    apply hnu
    have h2 : (p : O) ∣ u := by
      have := dvd_sub h hd
      rwa [sub_sub_cancel] at this
    exact isUnit_of_dvd_unit h2 hu
theorem b12gD2_shiftA {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] (AL : O[X]) (r : O)
    (hd : AL.natDegree ≤ p) (hA : ∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) (n : ℕ) (hn0 : 0 < n)
    (hnp : n < p) : (p : O) ∣ (taylor r AL).coeff n := by
  have hpp : p.Prime := Fact.out
  rw [taylor_coeff]
  apply b12gD2_evdvd
  intro k
  rw [hasseDeriv_coeff]
  rcases lt_trichotomy (k + n) p with h | h | h
  · exact dvd_mul_of_dvd_right (hA _ (by omega) h) _
  · apply dvd_mul_of_dvd_left
    rw [h]
    exact Nat.cast_dvd_cast (hpp.dvd_choose_self (by omega) hnp)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact dvd_zero _
theorem b12gD2_shiftB {O : Type*} [CommRing O] (p : ℕ) (BL : O[X]) (r : O)
    (hB : ∀ i, 0 < i → (p : O) ∣ BL.coeff i) (n : ℕ) (hn0 : 0 < n) :
    (p : O) ∣ (taylor r BL).coeff n := by
  rw [taylor_coeff]
  apply b12gD2_evdvd
  intro k
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (hB _ (by omega)) _
theorem b12g_tate {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (a b c t b2 b4 b6 la : O)
    (hr1 : 4 * a = 12 * c + b2) (hr2 : 4 * b = 12 * c ^ 2 + 2 * b2 * c + 2 * b4)
    (hr3 : 4 * c ^ 3 + b2 * c ^ 2 + 2 * b4 * c + b6 = 0)
    (AL BL : O[X]) (hsh : (AL.natDegree ≤ p ∧ IsUnit (AL.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) ∧ BL.natDegree ≤ p - 1 ∧ IsUnit (BL.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ BL.coeff i))) (hdgl : (derivative AL * BL - AL * derivative BL) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * AL * BL * (AL ^ 2 + C a * AL * BL + C b * BL ^ 2)) :
    ∃ A B : O[X], (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2 * A ^ 2 * B ^ 2 + C (2 * b4) * A * B ^ 3 + C b6 * B ^ 4) ∧
      A.coeff 0 = AL.eval (-c) + c * BL.eval (-c) ∧ B.coeff 0 = BL.eval (-c) ∧
      A.eval t = AL.eval (t - c) + c * BL.eval (t - c) ∧ B.eval t = BL.eval (t - c) := by
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  obtain ⟨hAd, hAu, hAi, hBd, hBu, hBi⟩ := hsh
  have hnt : Nontrivial O := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact hnu (isUnit_of_subsingleton _)
  have hAn : AL.natDegree = p := le_antisymm hAd (le_natDegree_of_ne_zero hAu.ne_zero)
  refine ⟨taylor (-c) AL + C c * taylor (-c) BL, taylor (-c) BL, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le ?_ ((natDegree_C_mul_le _ _).trans ?_)
    · rw [natDegree_taylor]; exact hAd
    · rw [natDegree_taylor]; omega
  · have h1 : (taylor (-c) AL).coeff p = AL.coeff p := by
      have := leadingCoeff_taylor (r := -c) (f := AL)
      rwa [leadingCoeff, leadingCoeff, natDegree_taylor, hAn] at this
    have h2 : (taylor (-c) BL).coeff p = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
    rw [coeff_add, coeff_C_mul, h1, h2, mul_zero, add_zero]
    exact hAu
  · intro i hi0 hip
    rw [coeff_add, coeff_C_mul]
    exact dvd_add (b12gD2_shiftA p AL (-c) hAd hAi i hi0 hip)
      (dvd_mul_of_dvd_right (b12gD2_shiftB p BL (-c) hBi i hi0) _)
  · rw [natDegree_taylor]; exact hBd
  · rw [taylor_coeff_zero]
    apply b12gD2_unit p hloc hnu (BL.coeff 0) _ hBu
    have : BL.eval (-c) - BL.coeff 0 = (BL - C (BL.coeff 0)).eval (-c) := by
      rw [eval_sub, eval_C]
    rw [this]
    apply b12gD2_evdvd
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, coeff_sub, coeff_C_zero, sub_self]; exact dvd_zero _
    · rw [coeff_sub, coeff_C, if_neg (by omega), sub_zero]; exact hBi i h
  · intro i hi0
    exact b12gD2_shiftB p BL (-c) hBi i hi0
  · have hcomp := congrArg (fun q => q.comp (X + C (-c))) hdgl
    simp only [mul_comp, sub_comp, pow_comp, add_comp, X_comp, C_comp] at hcomp
    have hb2 : b2 = 4 * a - 12 * c := by linear_combination -hr1
    have h2b4 : 2 * b4 = 4 * b - 12 * c ^ 2 - 2 * b2 * c := by linear_combination -hr2
    have hb6 : b6 = -4 * c ^ 3 - b2 * c ^ 2 - 2 * b4 * c := by linear_combination hr3
    rw [hb6, h2b4, hb2]
    simp only [taylor_apply, derivative_add, derivative_C_mul, derivative_comp, derivative_X,
      derivative_C, add_zero, one_mul]
    simp only [map_sub, map_mul, map_add, map_neg, map_pow, map_ofNat] at hcomp ⊢
    linear_combination 4 * hcomp
  · rw [coeff_add, coeff_C_mul, taylor_coeff_zero, taylor_coeff_zero]
  · rw [taylor_coeff_zero]
  · rw [eval_add, eval_mul, eval_C, taylor_eval, taylor_eval, sub_eq_add_neg]
  · rw [taylor_eval, sub_eq_add_neg]
end

/-! from PG_E1.lean -/
section
theorem b12gE_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩
theorem b12gE_algC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
theorem b12gE_evf {K : Type*} [Field K] (a b ρ : K) :
    Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = ρ ^ 3 + a * ρ ^ 2 + b * ρ := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
theorem b12gE_core {K : Type u} [Field K] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L)
    (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A)
    (a b : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) (hFr0 : Fr ≠ 0)
    (u : L) (R : RatFunc K) (xs : K) (hι : ι u = F * R) (hev : ev u = Fr * xs) :
    Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = xs * Polynomial.eval ρ (RatFunc.denom R) := by
  obtain ⟨A, B, hB, hAB⟩ := hrep u
  have e1 := congrArg ι hAB
  rw [map_mul, hι, hιj, hιj] at e1
  have e2 := congrArg ev hAB
  rw [map_mul, hev, hevj, hevj] at e2
  have hd0 : algebraMap K[X] (RatFunc K) (RatFunc.denom R) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R)
  have hN : algebraMap K[X] (RatFunc K) (RatFunc.num R) =
      R * algebraMap K[X] (RatFunc K) (RatFunc.denom R) :=
    (div_eq_iff hd0).mp (RatFunc.num_div_denom R)
  have e3 : (X ^ 3 + C a * X ^ 2 + C b * X) * RatFunc.num R * B = A * RatFunc.denom R := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul]
    rw [hN, ← hF, ← e1]
    ring
  have e4 := congrArg (Polynomial.eval ρ) e3
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, b12gE_evf, ← hFr, ← e2] at e4
  have key : Polynomial.eval ρ (RatFunc.num R) = xs * Polynomial.eval ρ (RatFunc.denom R) := by
    have h : (Fr * Polynomial.eval ρ B) *
        (Polynomial.eval ρ (RatFunc.num R) - xs * Polynomial.eval ρ (RatFunc.denom R)) = 0 := by
      linear_combination e4
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hFr0 hB))
  refine ⟨fun hd => ?_, key⟩
  obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom R
  have h1 := congrArg (Polynomial.eval ρ) hst
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, key, hd,
    Polynomial.eval_one] at h1
  simp at h1
theorem b12g_Ls_exists {K : Type u} [Field K] (ρ : K) :
    ∃ (L : Type u) (_ : CommRing L) (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K),
      (∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A) ∧ (∀ A : K[X], ev (j A) = A.eval ρ) ∧
      (∀ o : L, ev o ≠ 0 → IsUnit o) ∧ (∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A) := by
  classical
  have hP : (RingHom.ker (Polynomial.evalRingHom ρ)).IsPrime :=
    RingHom.ker_isPrime _
  set P := RingHom.ker (Polynomial.evalRingHom ρ) with hPdef
  have hmem : ∀ y : K[X], y ∈ P.primeCompl ↔ y.eval ρ ≠ 0 := by
    intro y
    simp [P, Ideal.primeCompl, RingHom.mem_ker, Polynomial.coe_evalRingHom]
  have hgQ : ∀ y : P.primeCompl, IsUnit (algebraMap K[X] (RatFunc K) (y : K[X])) := by
    intro y
    have hy := (hmem y).mp y.2
    have hy0 : (y : K[X]) ≠ 0 := by
      intro h; apply hy; rw [h, Polynomial.eval_zero]
    exact isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hy0)
  have hgev : ∀ y : P.primeCompl, IsUnit (Polynomial.evalRingHom ρ (y : K[X])) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    rw [Polynomial.coe_evalRingHom]
    exact (hmem y).mp y.2
  refine ⟨Localization.AtPrime P, inferInstance, algebraMap _ _,
    IsLocalization.lift (M := P.primeCompl) hgQ, IsLocalization.lift (M := P.primeCompl) hgev,
    ?_, ?_, ?_, ?_⟩
  · intro A
    rw [IsLocalization.lift_eq]
  · intro A
    rw [IsLocalization.lift_eq, Polynomial.coe_evalRingHom]
  · intro o ho
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    have hs := IsLocalization.mk'_spec (Localization.AtPrime P) a s
    have ha : a ∈ P.primeCompl := by
      rw [hmem]
      intro h0
      apply ho
      have h1 := congrArg (IsLocalization.lift (M := P.primeCompl) hgev) hs
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      have hga : Polynomial.evalRingHom ρ a = 0 := by
        rw [Polynomial.coe_evalRingHom]; exact h0
      rw [hga] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hgev s).ne_zero
    have hu : IsUnit (IsLocalization.mk' (Localization.AtPrime P) a s *
        algebraMap K[X] (Localization.AtPrime P) s) := by
      rw [hs]; exact IsLocalization.map_units (Localization.AtPrime P) (⟨a, ha⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left hu
  · intro o
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl o
    exact ⟨a, s, (hmem s).mp s.2, IsLocalization.mk'_spec _ a s⟩
theorem b12g_spec_curve {K : Type u} [Field K] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A) (a b : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) :
    ∃ a2 a4 : L, ι a2 = algebraMap K (RatFunc K) (a) * F ∧ ι a4 = algebraMap K (RatFunc K) (b) * F ^ 2 ∧ ev a2 = a * Fr ∧ ev a4 = b * Fr ^ 2 := by
  have hev : Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = Fr := by rw [hFr, b12gE_evf]
  refine ⟨j (C a * (X ^ 3 + C a * X ^ 2 + C b * X)), j (C b * (X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    ?_, ?_, ?_, ?_⟩
  · rw [hιj, map_mul, b12gE_algC, ← hF]
  · rw [hιj, map_mul, map_pow, b12gE_algC, ← hF]
  · rw [hevj, Polynomial.eval_mul, Polynomial.eval_C, hev]
  · rw [hevj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hev]
theorem b12g_twE_mk {E : Type*} [Field E] (a b F : E) (W : WeierstrassCurve.Affine E)
    (hW : W = WeierstrassCurve.mk 0 (a * F) 0 (b * F ^ 2) 0)
    (h2 : (2 : E) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (hF : F ≠ 0) (x g : E)
    (hxg : F * g ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hE : W.Equation (F * x) (F ^ 2 * g) := by
    subst hW
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only
    linear_combination F ^ 3 * hxg
  have hΔ : W.Δ ≠ 0 := by
    have e : W.Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) * F ^ 6 := by
      subst hW
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    have h16 : (16 : E) ≠ 0 := by
      rw [show (16 : E) = 2 ^ 4 by norm_num]
      exact pow_ne_zero _ h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hb)) hab) (pow_ne_zero _ hF)
  exact ⟨_, (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hE, rfl⟩
theorem b12g_spec_pts {E : Type*} [Field E] [DecidableEq E] (a b F : E) (W : WeierstrassCurve.Affine E)
    (hW : W = WeierstrassCurve.mk 0 (a * F) 0 (b * F ^ 2) 0) (hF : F ≠ 0) (h2 : (2 : E) ≠ 0)
    (ρ x2 g2 lam2 lam3 : E) (hFρ : F = ρ ^ 3 + a * ρ ^ 2 + b * ρ)
    (P : W.Point) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (ρ)) (F ^ 2 * (1)) h))
    (hT1 : 2 * (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam2 = 3 * ρ ^ 2 + 2 * a * ρ + b)
    (hT2 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam2 ^ 2 - a - 2 * ρ)
    (hT3 : g2 = -(lam2 * (x2 - ρ) + 1))
    (hT5 : lam3 * (x2 - ρ) = g2 - 1)
    (hT6 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lam3 ^ 2 - a - ρ - x2)
    (hne : x2 - ρ ≠ 0) :
    (∃ h, (2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h) ∧ (∃ h, (-2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (-g2)) h) ∧ (5 : ℤ) • P = 0 ∧ P ≠ 0 := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = b * F ^ 2 := by subst hW; rfl
  rw [← hFρ] at hT1 hT2 hT6
  obtain ⟨h, hPe⟩ := hP
  have h2F : (2 : E) * F ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hF)
  have hy : F ^ 2 * 1 ≠ W.negY (F * ρ) (F ^ 2 * 1) := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
    exact h2F (by linear_combination e)
  have hden : F ^ 2 * 1 - W.negY (F * ρ) (F ^ 2 * 1) ≠ 0 := sub_ne_zero.mpr hy
  have hsl : W.slope (F * ρ) (F * ρ) (F ^ 2 * 1) (F ^ 2 * 1) = F * lam2 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_iff hden]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
    linear_combination (-F ^ 2) * hT1
  have hA : ∃ hA, (2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * g2) hA := by
    rw [two_zsmul, hPe, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine b12gE_some_eq _ ?_ ?_
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2]
      linear_combination (-F) * hT2
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, hsl]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
      linear_combination (F ^ 2 * lam2) * hT2 + (-F ^ 2) * hT3
  have hB : ∃ hB, (-2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * (-g2)) hB := by
    obtain ⟨hA', eA⟩ := hA
    have en : (-2 : ℤ) • P = -((2 : ℤ) • P) := by
      exact neg_zsmul P 2
    rw [en, eA, WeierstrassCurve.Affine.Point.neg_some]
    refine b12gE_some_eq _ rfl ?_
    simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
    ring
  have hFx : F * ρ ≠ F * x2 := fun e => hne (sub_eq_zero.mpr (mul_left_cancel₀ hF e).symm)
  have hC : ∃ hC, P + (2 : ℤ) • P =
      WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * (-g2)) hC := by
    obtain ⟨hA', eA⟩ := hA
    rw [eA, hPe, WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
    have hdiv : (F ^ 2 * 1 - F ^ 2 * g2) / (F * ρ - F * x2) = F * lam3 := by
      rw [div_eq_iff (sub_ne_zero.mpr hFx)]
      linear_combination F ^ 2 * hT5
    refine b12gE_some_eq _ ?_ ?_
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2]
      linear_combination (-F) * hT6
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
      linear_combination (-F ^ 2) * hT5 + (F ^ 2 * lam3) * hT6
  have h5 : (5 : ℤ) • P = 0 := by
    obtain ⟨hB', eB⟩ := hB
    obtain ⟨hC', eC⟩ := hC
    have k : P + (2 : ℤ) • P = (-2 : ℤ) • P := by rw [eC, eB]
    have e5 : (5 : ℤ) • P = (2 : ℤ) • P + (P + (2 : ℤ) • P) := by
      rw [show (5 : ℤ) = 2 + (1 + 2) by norm_num, add_zsmul, add_zsmul, one_zsmul]
    rw [e5, k]
    rw [← add_zsmul]; norm_num
  have hP0 : P ≠ 0 := by
    rw [hPe]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  exact ⟨hA, hB, h5, hP0⟩
theorem b12g_spec_base {K : Type u} [Field K] [DecidableEq K] [DecidableEq (RatFunc K)] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A)
    (a b γ : K) (N Den Wp : K[X]) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) (hFr0 : Fr ≠ 0)
    (Wr : WeierstrassCurve.Affine K) (hWr : Wr = WeierstrassCurve.mk 0 (a * Fr) 0 (b * Fr ^ 2) 0)
    (hDρ : Polynomial.eval ρ Den ≠ 0) (hγ : γ ≠ 0) (xφ gφ : K)
    (hNρ : Polynomial.eval ρ N = xφ * Polynomial.eval ρ Den)
    (hWρ : Polynomial.eval ρ Wp = gφ * γ * Polynomial.eval ρ Den ^ 2)
    (P0 P1 : W.Point) (hP0 : (∃ h, P0 = WeierstrassCurve.Affine.Point.some (F * (algebraMap K[X] (RatFunc K) (X))) (F ^ 2 * (1)) h)) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (γ) * algebraMap K[X] (RatFunc K) (Den) ^ 2)))) h))
    (Pb Pφ : Wr.Point) (hPb : (∃ h, Pb = WeierstrassCurve.Affine.Point.some (Fr * (ρ)) (Fr ^ 2 * (1)) h)) (hPφ : (∃ h, Pφ = WeierstrassCurve.Affine.Point.some (Fr * (xφ)) (Fr ^ 2 * (gφ)) h)) :
    ((P0 = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P0 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h) ∧ ((P1 = 0 ∧ Pφ = 0) ∨ ∃ u v : L, (∃ h, P1 = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pφ = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h) := by
  have hev : Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = Fr := by rw [hFr, b12gE_evf]
  have hD1 : ev (j Den) ≠ 0 := by
    rw [hevj]; exact hDρ
  have hD2 : ev (j (C γ * Den ^ 2)) ≠ 0 := by
    rw [hevj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact mul_ne_zero hγ (pow_ne_zero _ hDρ)
  obtain ⟨w1, hw1⟩ := (hunit _ hD1).exists_right_inv
  obtain ⟨w2, hw2⟩ := (hunit _ hD2).exists_right_inv
  have hιw1 : ι w1 = (algebraMap K[X] (RatFunc K) Den)⁻¹ := by
    have h : ι (j Den) * ι w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj]
  have hevw1 : ev w1 = (Polynomial.eval ρ Den)⁻¹ := by
    have h : ev (j Den) * ev w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hevj]
  have hιw2 : ι w2 = (algebraMap K (RatFunc K) γ * algebraMap K[X] (RatFunc K) Den ^ 2)⁻¹ := by
    have h : ι (j (C γ * Den ^ 2)) * ι w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, map_mul, map_pow, b12gE_algC]
  have hevw2 : ev w2 = (γ * Polynomial.eval ρ Den ^ 2)⁻¹ := by
    have h : ev (j (C γ * Den ^ 2)) * ev w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hevj, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C]
  obtain ⟨h0, rfl⟩ := hP0
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨hb0, rfl⟩ := hPb
  obtain ⟨hb1, rfl⟩ := hPφ
  refine ⟨Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * X), j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    b12gE_some_eq _ ?_ ?_, b12gE_some_eq _ ?_ ?_⟩,
    Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * N) * w1,
      j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2 * Wp) * w2,
    b12gE_some_eq _ ?_ ?_, b12gE_some_eq _ ?_ ?_⟩⟩
  · rw [hιj, map_mul, ← hF]
  · rw [hιj, map_pow, ← hF, mul_one]
  · rw [hevj, Polynomial.eval_mul, Polynomial.eval_X, hev]
  · rw [hevj, Polynomial.eval_pow, hev, mul_one]
  · rw [map_mul, hιw1, hιj, map_mul, ← hF, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hιw2, hιj, map_mul, map_pow, ← hF, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hevw1, hevj, Polynomial.eval_mul, hev, hNρ]
    rw [← mul_assoc Fr xφ, mul_inv_cancel_right₀ hDρ]
  · rw [map_mul, hevw2, hevj, Polynomial.eval_mul, Polynomial.eval_pow, hev, hWρ]
    rw [mul_assoc gφ γ, ← mul_assoc (Fr ^ 2) gφ, mul_inv_cancel_right₀ (mul_ne_zero hγ (pow_ne_zero 2 hDρ))]
theorem b12g_spec_val {K : Type u} [Field K] [DecidableEq K] [DecidableEq (RatFunc K)] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A)
    (a b : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) (hFr0 : Fr ≠ 0)
    (Wr : WeierstrassCurve.Affine K) (hWr : Wr = WeierstrassCurve.mk 0 (a * Fr) 0 (b * Fr ^ 2) 0)
    (x2 g2 : K) (Pb : Wr.Point) (hPb : (∃ h, Pb = WeierstrassCurve.Affine.Point.some (Fr * (ρ)) (Fr ^ 2 * (1)) h)) (h2P : (∃ h, (2 : ℤ) • Pb = WeierstrassCurve.Affine.Point.some (Fr * (x2)) (Fr ^ 2 * (g2)) h))
    (h5 : (5 : ℤ) • Pb = 0) (Q : W.Point) (R g : RatFunc K) (hQ : (∃ h, Q = WeierstrassCurve.Affine.Point.some (F * (R)) (F ^ 2 * (g)) h)) (j0 : ℤ)
    (hrel : ((Q = 0 ∧ j0 • Pb = 0) ∨ ∃ u v : L, (∃ h, Q = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, j0 • Pb = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h)) :
    ((j0 % 5 = 1 ∨ j0 % 5 = 4) → Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = ρ * Polynomial.eval ρ (RatFunc.denom R)) ∧
    ((j0 % 5 = 2 ∨ j0 % 5 = 3) → Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = x2 * Polynomial.eval ρ (RatFunc.denom R)) := by
  obtain ⟨hq, rfl⟩ := hQ
  rcases hrel with ⟨hq0, -⟩ | ⟨u, v, ⟨hu, eu⟩, ⟨hv, ev'⟩⟩
  · exact absurd hq0 (WeierstrassCurve.Affine.Point.some_ne_zero _)
  rw [WeierstrassCurve.Affine.Point.some.injEq] at eu
  have hιu : ι u = F * R := eu.1.symm
  have hX : ∀ (P' : Wr.Point) (xs gs : K),
      (∃ h, P' = WeierstrassCurve.Affine.Point.some (Fr * xs) (Fr ^ 2 * gs) h) →
      ((∃ h, P' = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h) ∨
        (∃ h, -P' = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h)) → ev u = Fr * xs := by
    intro P' xs gs hP' hh
    obtain ⟨h1, rfl⟩ := hP'
    rcases hh with ⟨h2, e⟩ | ⟨h2, e⟩
    · rw [WeierstrassCurve.Affine.Point.some.injEq] at e
      exact e.1.symm
    · rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at e
      exact e.1.symm
  have hred : j0 • Pb = (j0 % 5) • Pb := by
    have e : (j0 % 5 + 5 * (j0 / 5)) • Pb = (j0 % 5) • Pb := by
      rw [add_zsmul, mul_zsmul', h5, zsmul_zero, add_zero]
    rwa [Int.emod_add_mul_ediv] at e
  have hc := b12gE_core ρ L j ι ev hιj hevj hrep a b F hF Fr hFr hFr0 u R
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases hm with hm | hm
    · rw [hm, one_zsmul] at hred
      exact hc ρ hιu (hX Pb ρ 1 hPb (Or.inl ⟨hv, hred.symm.trans ev'⟩))
    · have h5' := h5
      rw [show (5 : ℤ) = 4 + 1 by norm_num, add_zsmul, one_zsmul] at h5'
      rw [hm, eq_neg_of_add_eq_zero_left h5'] at hred
      exact hc ρ hιu (hX Pb ρ 1 hPb (Or.inr ⟨hv, hred.symm.trans ev'⟩))
  · rcases hm with hm | hm
    · rw [hm] at hred
      exact hc x2 hιu (hX _ x2 g2 h2P (Or.inl ⟨hv, hred.symm.trans ev'⟩))
    · have h5' := h5
      rw [show (5 : ℤ) = 3 + 2 by norm_num, add_zsmul] at h5'
      rw [hm, eq_neg_of_add_eq_zero_left h5'] at hred
      exact hc x2 hιu (hX _ x2 g2 h2P (Or.inr ⟨hv, hred.symm.trans ev'⟩))
end

/-! from gen/data_proofs.lean -/
section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12g_Dgam {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (gt : R) (h_gt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) :
    gt ^ 2 - gt + 4 = 0 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have key : ((2 ^ 0 * 3 ^ 0 * 5 ^ 2) : R) * ((gt ^ 2 - gt + 4) - (0)) = 0 := by
    linear_combination (1 * ((1) * 1 * ((2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) + (5 * gt)) + (-(5)) * 1 * (1))) * h_gt + (94 + 71 * k - 84 * k ^ 2 - 28 * k ^ 3 + 64 * k ^ 4 + 15 * k ^ 5 + 9 * k ^ 6) * hk
  exact sub_eq_zero.mp ((((hu2.pow 0).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12g_Dtate {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b c t : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_c : 2 ^ 2 * c = -(1) + 2 * k - k ^ 2) (h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) :
    4 * a = 12 * c + (t ^ 2 - 6 * t + 1) ∧
    4 * b = 12 * c ^ 2 + 2 * (t ^ 2 - 6 * t + 1) * c + 2 * -(t * (1 - t)) ∧
    4 * c ^ 3 + (t ^ 2 - 6 * t + 1) * c ^ 2 + 2 * -(t * (1 - t)) * c + t ^ 2 = 0 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  refine ⟨?_, ?_, ?_⟩
  · have key : ((2 ^ 13 * 3 ^ 0 * 5 ^ 0) : R) * ((4 * a) - (12 * c + (t ^ 2 - 6 * t + 1))) = 0 := by
      linear_combination (256 * ((4) * 1 * (1))) * h_a + (64 * ((-(384)) * 1 * (1))) * h_c + (1 * ((-(128)) * 1 * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (6144) * 1 * (1))) * h_t + (33664 - 13440 * k - 39936 * k ^ 2 + 46336 * k ^ 3 - 20992 * k ^ 4 + 640 * k ^ 5 - 3200 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 13).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 14 * 3 ^ 0 * 5 ^ 0) : R) * ((4 * b) - (12 * c ^ 2 + 2 * (t ^ 2 - 6 * t + 1) * c + 2 * -(t * (1 - t)))) = 0 := by
      linear_combination (1024 * ((4) * 1 * (1))) * h_b + (64 * ((-(192)) * 1 * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(128) + 768 * t - 128 * t ^ 2) * 1 * (1))) * h_c + (1 * ((-(384) - 256 * k + 128 * k ^ 2) * 1 * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(2048) + 12288 * k - 6144 * k ^ 2) * 1 * (1))) * h_t + (-(78208) + 95616 * k - 180352 * k ^ 2 + 72576 * k ^ 3 + 69632 * k ^ 4 - 86400 * k ^ 5 + 12672 * k ^ 6 - 7040 * k ^ 7 + 3200 * k ^ 8) * hk
    exact sub_eq_zero.mp ((((hu2.pow 14).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 0) : R) * ((4 * c ^ 3 + (t ^ 2 - 6 * t + 1) * c ^ 2 + 2 * -(t * (1 - t)) * c + t ^ 2) - (0)) = 0 := by
      linear_combination (64 * ((4) * 1 * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (4 - 24 * t + 4 * t ^ 2) * 1 * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(32 * t) + 32 * t ^ 2) * 1 * (1))) * h_c + (1 * ((36 + 48 * k - 8 * k ^ 2 - 16 * k ^ 3 + 4 * k ^ 4) * 1 * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (64 + 256 * k - 896 * k ^ 2 + 768 * k ^ 3 - 192 * k ^ 4) * 1 * (1))) * h_t + (1316 - 1132 * k + 8488 * k ^ 2 + 7456 * k ^ 3 - 16700 * k ^ 4 + 6016 * k ^ 5 + 6388 * k ^ 6 - 2832 * k ^ 7 + 536 * k ^ 8 - 420 * k ^ 9 + 100 * k ^ 10) * hk
    exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
end

/-! from stubsG.lean (glue) -/
section
theorem b12g_exdiv {S : Type*} [CommRing S] (e : S) (he : IsUnit e) (E : S) : ∃ x : S, e * x = E := by
  obtain ⟨w, rfl⟩ := he
  exact ⟨↑w⁻¹ * E, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
theorem b12g_Dp_ex {K : Type*} [Field K] (W : WeierstrassCurve.Affine (RatFunc K)) (F : RatFunc K) :
    ∃ Dp : W.Point → ℕ, Dp 0 = 0 ∧ ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) =
      max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree :=
  ⟨fun P => match P with
    | .zero => 0
    | .some u _ _ => max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree,
    rfl, fun _ _ _ => rfl⟩
theorem b12g_lat_glue {G : Type*} [AddCommGroup G] (Dp : G → ℕ)
    (hpar : ∀ P Q : G, Dp (P + Q) + Dp (P - Q) = 2 * Dp P + 2 * Dp Q)
    (P0 P1 : G) (h0 : Dp P0 = 1) (h1 : Dp P1 = 4) (hpm : Dp (P0 + P1) ≤ 6)
    (hmm : Dp (P0 - P1) ≤ 4) :
    ∀ m n : ℤ, (Dp (m • P0 + n • P1) : ℤ) = m ^ 2 + m * n + 4 * n ^ 2 := by
  refine b12g_lattice (fun m n => (Dp (m • P0 + n • P1) : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro m n m' n'
    have e1 : (m + m') • P0 + (n + n') • P1 = (m • P0 + n • P1) + (m' • P0 + n' • P1) := by
      rw [add_zsmul, add_zsmul]; abel
    have e2 : (m - m') • P0 + (n - n') • P1 = (m • P0 + n • P1) - (m' • P0 + n' • P1) := by
      rw [sub_zsmul, sub_zsmul]; abel
    simp only [e1, e2]
    have h := hpar (m • P0 + n • P1) (m' • P0 + n' • P1)
    exact_mod_cast h
  · simp [h0]
  · simp [h1]
  · show (Dp ((1 : ℤ) • P0 + (1 : ℤ) • P1) : ℤ) ≤ 6
    rw [one_zsmul, one_zsmul]
    exact_mod_cast hpm
  · show (Dp ((1 : ℤ) • P0 + (-1 : ℤ) • P1) : ℤ) ≤ 4
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg]
    exact_mod_cast hmm
theorem b12g_side {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P0 P1 : W.Point) (h0 : Dp P0 = 1) (h1 : Dp P1 = 4) (hpm : Dp (P0 + P1) ≤ 6)
    (hmm : Dp (P0 - P1) ≤ 4) :
    (∀ v w : ℤ × ℤ, (v.1 • P0 + v.2 • P1) = (w.1 • P0 + w.2 • P1) → v = w) ∧
    (∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P0 + v.2 • P1) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = v.1 ^ 2 + v.1 * v.2 + 4 * v.2 ^ 2) := by
  have hpar := b12g_parallelogram a b F hF W hW h2 hb hab Dp hDp0 hDps
  have hlat := b12g_lat_glue Dp hpar P0 P1 h0 h1 hpm hmm
  have hF0 := b12g_F_ne a b F hF
  refine ⟨fun v w hvw => ?_, fun v x g hxg => ?_⟩
  · have hz : (v - w).1 • P0 + (v - w).2 • P1 = 0 := by
      have e : (v - w).1 • P0 + (v - w).2 • P1 = (v.1 • P0 + v.2 • P1) - (w.1 • P0 + w.2 • P1) := by
        rw [Prod.fst_sub, Prod.snd_sub, sub_zsmul, sub_zsmul]; abel
      rw [e, hvw, sub_self]
    have h := hlat (v - w).1 (v - w).2
    rw [hz, hDp0, Nat.cast_zero] at h
    have hb' : (v - w).2 ^ 2 = 0 := le_antisymm
      (by nlinarith [sq_nonneg (2 * (v - w).1 + (v - w).2), sq_nonneg (v - w).2]) (sq_nonneg _)
    have e2 : (v - w).2 = 0 := (pow_eq_zero_iff two_ne_zero).mp hb'
    have ha : (v - w).1 ^ 2 = 0 := by
      rw [e2] at h
      nlinarith [sq_nonneg (v - w).1]
    have e1 : (v - w).1 = 0 := (pow_eq_zero_iff two_ne_zero).mp ha
    exact sub_eq_zero.mp (Prod.ext e1 e2)
  · obtain ⟨h, hQ⟩ := hxg
    have h' := hlat v.1 v.2
    rw [hQ, hDps, mul_div_cancel_left₀ _ hF0] at h'
    exact h'
theorem b12g_chain_rel {G Gb : Type*} [AddCommGroup G] [AddCommGroup Gb] (REL : G → Gb → Prop)
    (h0 : REL 0 0) (hneg : ∀ P Pb, REL P Pb → REL (-P) (-Pb))
    (hadd : ∀ P Pb P' Pb', REL P Pb → REL P' Pb' → Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      REL (P + P') (Pb + Pb'))
    (P0 P1 : G) (Pb0 Pb1 : Gb) (hr0 : REL P0 Pb0) (hr1 : REL P1 Pb1)
    (hinj : ∀ v w : ℤ × ℤ, v.1 • Pb0 + v.2 • Pb1 = w.1 • Pb0 + w.2 • Pb1 → v = w) :
    ∀ v : ℤ × ℤ, REL (v.1 • P0 + v.2 • P1) (v.1 • Pb0 + v.2 • Pb1) := by
  have hne0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • Pb0 + v.2 • Pb1 ≠ 0 := by
    intro v hv h
    apply hv
    apply hinj v 0
    rw [h]
    simp
  have eneg : ∀ v : ℤ × ℤ, (-v).1 • Pb0 + (-v).2 • Pb1 = -(v.1 • Pb0 + v.2 • Pb1) := by
    intro v; rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
  have enegG : ∀ v : ℤ × ℤ, (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
    intro v; rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
  have eadd : ∀ v w : ℤ × ℤ, (v + w).1 • Pb0 + (v + w).2 • Pb1 =
      (v.1 • Pb0 + v.2 • Pb1) + (w.1 • Pb0 + w.2 • Pb1) := by
    intro v w; rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
  have eaddG : ∀ v w : ℤ × ℤ, (v + w).1 • P0 + (v + w).2 • P1 =
      (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
    intro v w; rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
  refine b12g_chain (fun v => REL (v.1 • P0 + v.2 • P1) (v.1 • Pb0 + v.2 • Pb1)) ?_ ?_ ?_ ?_ ?_
  · simpa using h0
  · simpa using hr0
  · simpa using hr1
  · intro v hv
    show REL ((-v).1 • P0 + (-v).2 • P1) ((-v).1 • Pb0 + (-v).2 • Pb1)
    rw [eneg, enegG]
    exact hneg _ _ hv
  · intro v w hv hw hv0 hw0 _ hvw hvnw _ _ _ _
    show REL ((v + w).1 • P0 + (v + w).2 • P1) ((v + w).1 • Pb0 + (v + w).2 • Pb1)
    rw [eadd, eaddG]
    refine hadd _ _ _ _ hv hw (hne0 v hv0) (hne0 w hw0) (fun h => hvw (hinj v w h))
      (fun h => hvnw (hinj v (-w) ?_))
    rw [eneg]
    exact h
theorem b12g_spec_chain {G Gb : Type*} [AddCommGroup G] [AddCommGroup Gb] (REL : G → Gb → Prop)
    (hneg : ∀ P Pb, REL P Pb → REL (-P) (-Pb))
    (hadd : ∀ P Pb P' Pb', REL P Pb → REL P' Pb' → Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      REL (P + P') (Pb + Pb'))
    (P0 P1 : G) (Pb : Gb) (hPb : Pb ≠ 0) (h5 : (5 : ℤ) • Pb = 0) (hr0 : REL P0 Pb)
    (hr1 : REL P1 ((-2 : ℤ) • Pb)) :
    ∀ v : ℤ × ℤ, (v.1 - 2 * v.2) % 5 ≠ 0 → REL (v.1 • P0 + v.2 • P1) ((v.1 - 2 * v.2) • Pb) := by
  refine b12g_chain5 (fun v => REL (v.1 • P0 + v.2 • P1) ((v.1 - 2 * v.2) • Pb)) ?_ ?_ ?_ ?_
  · show REL ((1 : ℤ) • P0 + (0 : ℤ) • P1) (((1 : ℤ) - 2 * 0) • Pb)
    rw [one_zsmul, zero_zsmul, add_zero, show ((1 : ℤ) - 2 * 0) = 1 by norm_num, one_zsmul]
    exact hr0
  · show REL ((0 : ℤ) • P0 + (1 : ℤ) • P1) (((0 : ℤ) - 2 * 1) • Pb)
    rw [one_zsmul, zero_zsmul, zero_add, show ((0 : ℤ) - 2 * 1) = -2 by norm_num]
    exact hr1
  · intro v hv
    have e1 : (-v).1 • P0 + (-v).2 • P1 = -(v.1 • P0 + v.2 • P1) := by
      rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
    have e2 : ((-v).1 - 2 * (-v).2) • Pb = -((v.1 - 2 * v.2) • Pb) := by
      rw [← neg_zsmul, Prod.fst_neg, Prod.snd_neg]
      congr 1
      ring
    show REL ((-v).1 • P0 + (-v).2 • P1) (((-v).1 - 2 * (-v).2) • Pb)
    rw [e1, e2]
    exact hneg _ _ hv
  · intro v w hv hw hjv hjw
    obtain ⟨n1, n2, n3, n4⟩ := b12g_ord5 Pb hPb h5 _ _ hjv hjw
    have e1 : (v + w).1 • P0 + (v + w).2 • P1 = (v.1 • P0 + v.2 • P1) + (w.1 • P0 + w.2 • P1) := by
      rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
    have e2 : ((v + w).1 - 2 * (v + w).2) • Pb = (v.1 - 2 * v.2) • Pb + (w.1 - 2 * w.2) • Pb := by
      rw [← add_zsmul, Prod.fst_add, Prod.snd_add]
      congr 1
      ring
    show REL ((v + w).1 • P0 + (v + w).2 • P1) (((v + w).1 - 2 * (v + w).2) • Pb)
    rw [e1, e2]
    exact hadd _ _ _ _ hv hw n1 n2 n3 n4
set_option maxHeartbeats 4000000 in
theorem b12g_core {O : Type u} [CommRing O] [IsDomain O] [CharZero O] {K : Type u} [Field K] [CharZero K]
    (φ : O →+* K) (hφ : Function.Injective φ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hp : 13 ≤ p) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a)
    (h2 : IsUnit (2 : O)) (h3 : IsUnit (3 : O))
    (a b gt c t lam2 lam3 g2 lam2p lam3p g2p : O) (N Den Wp U V Zp Np Zm Nm : O[X])
    (hbu : IsUnit b) (habu : IsUnit (a ^ 2 - 4 * b))
    (hgam : gt ^ 2 - gt + 4 = 0)
    (hW : Wp = derivative N * Den - N * derivative Den)
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C (gt ^ 2) * Den * (N ^ 3 + C a * N ^ 2 * Den + C b * N * Den ^ 2))
    (hD2 : U * N + V * Den = 1)
    (hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zp * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zm * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2))
    (hlead : (N.natDegree ≤ 4 ∧ N.coeff 4 * gt ^ 2 = 1 ∧ Den.natDegree ≤ 3 ∧ Den.coeff 3 = 1 ∧ Wp.natDegree ≤ 6 ∧ Zp.natDegree ≤ 6 ∧ Np.natDegree ≤ 5 ∧ Np.coeff 5 = 1 ∧ Zm.natDegree ≤ 4 ∧ Nm.natDegree ≤ 3 ∧ Nm.coeff 3 = 1))
    (hT51 : 2 * ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lam2 = 3 * (-c) ^ 2 + 2 * a * (-c) + b)
    (hT52 : (t - c) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lam2 ^ 2 - a - 2 * (-c))
    (hT53 : g2 = -(lam2 * ((t - c) - (-c)) + 1))
    (hT55 : lam3 * ((t - c) - (-c)) = g2 - 1)
    (hT56 : (t - c) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lam3 ^ 2 - a - (-c) - (t - c))
    (hT57 : Polynomial.eval (-c) N = (t - c) * Polynomial.eval (-c) Den)
    (hT58 : Polynomial.eval (-c) Wp = -g2 * gt * Polynomial.eval (-c) Den ^ 2)
    (hTp1 : 2 * ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lam2p = 3 * (t - c) ^ 2 + 2 * a * (t - c) + b)
    (hTp2 : (-c) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lam2p ^ 2 - a - 2 * (t - c))
    (hTp3 : g2p = -(lam2p * ((-c) - (t - c)) + 1))
    (hTp5 : lam3p * ((-c) - (t - c)) = g2p - 1)
    (hTp6 : (-c) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lam3p ^ 2 - a - (t - c) - (-c))
    (hTp7 : Polynomial.eval (t - c) N = (-c) * Polynomial.eval (t - c) Den)
    (hTp8 : Polynomial.eval (t - c) Wp = -g2p * gt * Polynomial.eval (t - c) Den ^ 2)
    (hu5 : IsUnit ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c))) (hup : IsUnit ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)))
    (hd5 : IsUnit (Polynomial.eval (-c) Den)) (hdp : IsUnit (Polynomial.eval (t - c) Den))
    (ht1 : IsUnit (t - c - -c)) (ht2 : IsUnit (-c - (t - c)))
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = (p : ℤ)) (la : O)
    (hla : la = (m0 : O) + (n0 : O) * gt) (hpla : (p : O) ∣ la) :
    ∃ AL BL : O[X], (AL.natDegree ≤ p ∧ IsUnit (AL.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) ∧ BL.natDegree ≤ p - 1 ∧ IsUnit (BL.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ BL.coeff i)) ∧ (derivative AL * BL - AL * derivative BL) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * AL * BL * (AL ^ 2 + C a * AL * BL + C b * BL ^ 2) ∧
      (((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4) →
        AL.eval (-c) = (-c) * BL.eval (-c) ∧ AL.eval (t - c) = (t - c) * BL.eval (t - c)) ∧
      (((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3) →
        AL.eval (-c) = (t - c) * BL.eval (-c) ∧ AL.eval (t - c) = (-c) * BL.eval (t - c)) := by
  classical
  obtain ⟨κ, _, red, hker⟩ := b12g_resfield p hloc hnu
  obtain ⟨hK2, hKb, hKab, hKg0, hKgam, hKW, hKD1, hKcop, hKNd, hKDd, hKD0, hKlc, hKDlc, hKWd, hKWlc,
    hKM, hKD6p, hKD6m, hKZp, hKNp, hKNp0, hKZm, hKNm, hKNm0⟩ :=
    b12g_dataF φ a b gt N Den Wp U V Zp Np Zm Nm h2 h3 hbu habu hgam hW hD1 hD2 hD6p hD6m hlead
  obtain ⟨hk2, hkb, hkab, hkg0, -, -, hkD1, hkcop, hkNd, hkDd, hkD0, -, -, -, -, -, -, -, -, -, -, -,
    -, -⟩ := b12g_dataF red a b gt N Den Wp U V Zp Np Zm Nm h2 h3 hbu habu hgam hW hD1 hD2 hD6p hD6m hlead
  obtain ⟨FQ, hFQ⟩ : ∃ F : RatFunc K, F = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) := ⟨_, rfl⟩
  obtain ⟨WQ, hWQ⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc K),
      W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ a) * FQ) 0 (algebraMap K (RatFunc K) (φ b) * FQ ^ 2) 0 := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ F : RatFunc κ, F = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc κ),
      W = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red a) * Fb) 0 (algebraMap κ (RatFunc κ) (red b) * Fb ^ 2) 0 := ⟨_, rfl⟩
  obtain ⟨P0, P1, hP0, hP1⟩ := b12g_points (φ a) (φ b) (φ gt) FQ hFQ WQ hWQ hK2 hKb hKab
    (N.map φ) (Den.map φ) (Wp.map φ) hKD1 hKD0 hKg0
  obtain ⟨Pb0, Pb1, hPb0, hPb1⟩ := b12g_points (red a) (red b) (red gt) Fb hFb Wb hWb hk2 hkb hkab
    (N.map red) (Den.map red) (Wp.map red) hkD1 hkD0 hkg0
  obtain ⟨Dp, hDp0, hDps⟩ := b12g_Dp_ex WQ FQ
  obtain ⟨Dpb, hDpb0, hDpbs⟩ := b12g_Dp_ex Wb Fb
  obtain ⟨h0Q, h1Q⟩ := b12g_P_heights (φ a) (φ b) FQ hFQ WQ hWQ (N.map φ) (Den.map φ) hKcop hKNd hKDd
    Dp hDp0 hDps P0 P1 1 _ hP0 hP1
  obtain ⟨hpmQ, hmmQ⟩ := b12g_P0P1_height (φ a) (φ b) (φ gt) FQ hFQ WQ hWQ (N.map φ) (Den.map φ)
    (Wp.map φ) (Zp.map φ) (Np.map φ) (Zm.map φ) (Nm.map φ) hKg0 hKD0 hKM hKD6p hKD6m hKZp hKNp hKNp0
    hKZm hKNm hKNm0 Dp hDp0 hDps P0 P1 hP0 hP1 h0Q h1Q
  obtain ⟨hQinj, hQht⟩ := b12g_side (φ a) (φ b) FQ hFQ WQ hWQ hK2 hKb hKab Dp hDp0 hDps P0 P1 h0Q h1Q
    hpmQ hmmQ
  obtain ⟨L, _, j, ι, rd, hιj, hrdj, hunit, hrep⟩ := b12g_Lr_exists φ hφ red
  obtain ⟨a2, a4, ha2, ha4, hb2, hb4⟩ := b12g_red_curve φ hφ red L j ι rd hιj hrdj hunit hrep a b
    FQ hFQ Fb hFb
  obtain ⟨hr0, hr1⟩ := b12g_red_base φ hφ red L j ι rd hιj hrdj hunit hrep a b gt N Den Wp hkD0 hkg0
    FQ hFQ WQ hWQ Fb hFb Wb hWb P0 P1 Pb0 Pb1 hP0 hP1 hPb0 hPb1
  have hneg := b12g_rel_neg ι rd a2 a4 WQ _ _ hWQ ha2 ha4 Wb _ _ hWb hb2 hb4
  have hadd := b12g_rel_add ι rd hunit a2 a4 WQ _ _ hWQ ha2 ha4 Wb _ _ hWb hb2 hb4
  have hDle := b12g_red_Dp φ hφ red p hloc hnu hsep hfrac hker L j ι rd hιj hrdj hunit hrep a b
    FQ hFQ WQ hWQ Fb hFb Wb hWb Dp hDp0 hDps Dpb hDpb0 hDpbs
  obtain ⟨h0b, h1b⟩ := b12g_P_heights (red a) (red b) Fb hFb Wb hWb (N.map red) (Den.map red) hkcop
    hkNd hkDd Dpb hDpb0 hDpbs Pb0 Pb1 1 _ hPb0 hPb1
  have hparb := b12g_parallelogram (red a) (red b) Fb hFb Wb hWb hk2 hkb hkab Dpb hDpb0 hDpbs
  have hb0ne : Pb0 ≠ 0 := by
    intro h; rw [h, hDpb0] at h0b; exact absurd h0b (by norm_num)
  have hb1ne : Pb1 ≠ 0 := by
    intro h; rw [h, hDpb0] at h1b; exact absurd h1b (by norm_num)
  have hne1 : Pb0 ≠ Pb1 := by
    intro h; rw [h, h1b] at h0b; exact absurd h0b (by norm_num)
  have hnegD : Dpb (-Pb1) = Dpb Pb1 := by
    have h := hparb 0 Pb1
    rw [zero_add, zero_sub, hDpb0] at h
    omega
  have hne2 : Pb0 ≠ -Pb1 := by
    intro h; rw [h, hnegD, h1b] at h0b; exact absurd h0b (by norm_num)
  have hrp := hadd P0 Pb0 P1 Pb1 hr0 hr1 hb0ne hb1ne hne1 hne2
  have hrm := hadd P0 Pb0 (-P1) (-Pb1) hr0 (hneg P1 Pb1 hr1) hb0ne (neg_ne_zero.mpr hb1ne) hne2
    (by rw [neg_neg]; exact hne1)
  have hpmb : Dpb (Pb0 + Pb1) ≤ 6 := (hDle _ _ hrp).trans hpmQ
  have hmmb : Dpb (Pb0 - Pb1) ≤ 4 := by
    have e1 : Pb0 - Pb1 = Pb0 + -Pb1 := sub_eq_add_neg _ _
    have e2 : P0 - P1 = P0 + -P1 := sub_eq_add_neg _ _
    rw [e1]
    rw [e2] at hmmQ
    exact (hDle _ _ hrm).trans hmmQ
  obtain ⟨hQbinj, hQbht⟩ := b12g_side (red a) (red b) Fb hFb Wb hWb hk2 hkb hkab
    Dpb hDpb0 hDpbs Pb0 Pb1 h0b h1b hpmb hmmb
  have hrel := b12g_chain_rel (fun (P : WQ.Point) (Pb : Wb.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h))
    (Or.inl ⟨rfl, rfl⟩) hneg hadd P0 P1 Pb0 Pb1 hr0 hr1 hQbinj (m0, n0)
  have hv0 : ((m0, n0) : ℤ × ℤ) ≠ 0 := by
    intro h
    have hx0 : m0 = 0 := congrArg Prod.fst h
    have hy0 : n0 = 0 := congrArg Prod.snd h
    have h' : (p : ℤ) = 0 := by rw [← hmn, hx0, hy0]; ring
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h')
  have hQne : (m0, n0).1 • P0 + (m0, n0).2 • P1 ≠ 0 := by
    intro h
    apply hv0
    apply hQinj (m0, n0) 0
    rw [h]
    simp
  obtain ⟨R, g, hRg⟩ := b12g_tw_exists (φ a) (φ b) FQ hFQ WQ hWQ _ hQne
  have hRg' := hRg
  have hRht := hQht (m0, n0) R g hRg
  dsimp only at hRht
  have hRp : max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree = p := by
    have h1 : ((max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree : ℕ) : ℤ) = (p : ℤ) := by
      rw [hRht, hmn]
    exact_mod_cast h1
  obtain ⟨d, hd⟩ := b12g_deriv_exists (K := K)
  have hbase := b12g_dgl_base (φ gt) hKg0 (N.map φ) (Den.map φ) (Wp.map φ) hKD0 hKW d hd
  have hdx := b12g_dx_chain (φ a) (φ b) FQ hFQ WQ hWQ hK2 hKb hKab (φ gt) d hd P0 P1 hP0 _ _ hP1 hbase
    hQinj hQht
  have hdx0 := hdx (m0, n0) hv0 R g hRg
  have hπ : ((((m0, n0) : ℤ × ℤ).1 : ℤ) : K) + ((((m0, n0) : ℤ × ℤ).2 : ℤ) : K) * φ gt = φ la := by
    rw [hla]
    simp
  rw [hπ] at hdx0
  have hdgl := b12g_dgl_poly (φ a) (φ b) (φ la) FQ hFQ d hd R g hdx0
    (b12g_tw_eq (φ a) (φ b) FQ hFQ WQ hWQ _ R g hRg) (RatFunc.num R) (RatFunc.denom R)
    (RatFunc.denom_ne_zero R) (RatFunc.num_div_denom R).symm
  obtain ⟨hx1, hg1⟩ := b12g_inf_base (φ gt) hKg0 (N.map φ) (Den.map φ) (Wp.map φ) hKD0 hKNd hKDd hKlc
    hKDlc hKWd hKWlc
  have hinf := b12g_inf_chain (φ a) (φ b) FQ hFQ WQ hWQ hK2 hKb hKab (φ gt) hKgam d hd P0 P1 hP0 _ _ hP1
    hx1 hg1 hQinj hQht hdx (m0, n0) hv0 R g hRg
  rw [hinf, max_eq_left (Nat.le_add_right _ 1)] at hRp
  have hAd : (RatFunc.num R).natDegree = p := by rw [hinf]; exact hRp
  rcases hrel with ⟨h0, -⟩ | ⟨u, v, ⟨hu1, hQu⟩, hub, hQbu⟩
  · exact absurd h0 hQne
  obtain ⟨hR1, hQR⟩ := hRg
  have huR : ι u = FQ * R := by
    have h := hQu.symm.trans hQR
    injection h with h1 h2
  obtain ⟨A2, B2, hB2, hcross, hredu⟩ := b12g_red_x φ hφ red L j ι rd hιj hrdj hunit hrep a b
    FQ hFQ Fb hFb u R huR (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R)
    (RatFunc.num_div_denom R).symm
  have hQbne : (m0, n0).1 • Pb0 + (m0, n0).2 • Pb1 ≠ 0 := by
    rw [hQbu]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  obtain ⟨xb, gb, hxbg⟩ := b12g_tw_exists (red a) (red b) Fb hFb Wb hWb _ hQbne
  have hxbH := hQbht (m0, n0) xb gb hxbg
  dsimp only at hxbH
  have hFb0 := b12g_F_ne (red a) (red b) Fb hFb
  have hxb : xb = algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red) := by
    obtain ⟨hh, hQx⟩ := hxbg
    have h := hQbu.symm.trans hQx
    injection h with h1 h2
    rw [hredu] at h1
    exact (mul_left_cancel₀ hFb0 h1).symm
  have hiv : ∃ A2 B2 : O[X], B2.map red ≠ 0 ∧ A2.map φ * RatFunc.denom R = RatFunc.num R * B2.map φ ∧
      (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree) = p := by
    refine ⟨A2, B2, hB2, hcross, ?_⟩
    rw [← hxb]
    have h1 : ((max (RatFunc.num xb).natDegree (RatFunc.denom xb).natDegree : ℕ) : ℤ) = (p : ℤ) := by
      rw [hxbH, hmn]
    exact_mod_cast h1
  obtain ⟨AL, BL, ⟨hALd, hALp, hALi, hBLd, hBL0, hBLi⟩, hdglL, hxL⟩ := b12g_shape φ hφ red p hloc hnu hsep hp
    hfrac hker a b la hpla hbu habu (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R)
    (RatFunc.isCoprime_num_denom R) hAd hRp hdgl hiv
  have hj0 : (((m0, n0) : ℤ × ℤ).1 - 2 * ((m0, n0) : ℤ × ℤ).2) % 5 ≠ 0 := by
    dsimp only
    intro h
    have h5 : (5 : ℤ) ∣ m0 - 2 * n0 := Int.dvd_of_emod_eq_zero h
    obtain ⟨e, he⟩ := h5
    have h5p : (5 : ℤ) ∣ (p : ℤ) := by
      rw [← hmn]
      exact ⟨5 * e ^ 2 + 5 * e * n0 + 2 * n0 ^ 2, by linear_combination (m0 + 5 * e + 3 * n0) * he⟩
    have h5n : 5 ∣ p := by exact_mod_cast h5p
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).mp h5n
    omega
  obtain ⟨s1, s2, s3, s5, s6, s7, s8, sF, sD, sx⟩ := b12g_spec_map φ a b gt (-c) (t - c) g2 lam2 lam3
    N Den Wp hT51 hT52 hT53 hT55 hT56 hT57 hT58 hu5 hd5 ht1
  obtain ⟨Ls, _, js, ιs, evs, hιjs, hevjs, hunits, hreps⟩ := b12g_Ls_exists (φ (-c))
  obtain ⟨Fr, hFr⟩ : ∃ y : K, y = φ (-c) ^ 3 + φ a * φ (-c) ^ 2 + φ b * φ (-c) := ⟨_, rfl⟩
  obtain ⟨Wr, hWr⟩ : ∃ W : WeierstrassCurve.Affine K,
      W = WeierstrassCurve.mk 0 (φ a * Fr) 0 (φ b * Fr ^ 2) 0 := ⟨_, rfl⟩
  have hFr0 : Fr ≠ 0 := by rw [hFr]; exact sF
  obtain ⟨Pb, hPb⟩ := b12g_twE_mk (φ a) (φ b) Fr Wr hWr hK2 hKb hKab hFr0 (φ (-c)) 1
    (by rw [hFr]; ring)
  obtain ⟨h2P, hm2P, h5P, hPbne⟩ := b12g_spec_pts (φ a) (φ b) Fr Wr hWr hFr0 hK2 (φ (-c)) (φ (t - c))
    (φ g2) (φ lam2) (φ lam3) hFr Pb hPb s1 s2 s3 s5 s6 sx
  obtain ⟨a2s, a4s, ha2s, ha4s, hb2s, hb4s⟩ := b12g_spec_curve (φ (-c)) Ls js ιs evs hιjs hevjs hunits
    hreps (φ a) (φ b) FQ hFQ Fr hFr
  obtain ⟨hs0, hs1⟩ := b12g_spec_base (φ (-c)) Ls js ιs evs hιjs hevjs hunits hreps (φ a) (φ b) (φ gt)
    (N.map φ) (Den.map φ) (Wp.map φ) FQ hFQ WQ hWQ Fr hFr hFr0 Wr hWr sD hKg0 (φ (t - c)) (-(φ g2))
    s7 s8 P0 P1 hP0 hP1 Pb ((-2 : ℤ) • Pb) hPb hm2P
  have hnegs := b12g_rel_neg ιs evs a2s a4s WQ _ _ hWQ ha2s ha4s Wr _ _ hWr hb2s hb4s
  have hadds := b12g_rel_add ιs evs hunits a2s a4s WQ _ _ hWQ ha2s ha4s Wr _ _ hWr hb2s hb4s
  have hrs := b12g_spec_chain (fun (P : WQ.Point) (Pb : Wr.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : Ls, (∃ h, P = WeierstrassCurve.Affine.Point.some (ιs u) (ιs v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (evs u) (evs v) h))
    hnegs hadds P0 P1 Pb hPbne h5P hs0 hs1 (m0, n0) hj0
  obtain ⟨hv5a, hv5b⟩ := b12g_spec_val (φ (-c)) Ls js ιs evs hιjs hevjs hunits hreps (φ a) (φ b)
    FQ hFQ WQ hWQ Fr hFr hFr0 Wr hWr (φ (t - c)) (φ g2) Pb hPb h2P h5P _ R g hRg' _ hrs
  obtain ⟨q1, q2, q3, q5, q6, q7, q8, qF, qD, qx⟩ := b12g_spec_map φ a b gt (t - c) (-c) g2p lam2p lam3p
    N Den Wp hTp1 hTp2 hTp3 hTp5 hTp6 hTp7 hTp8 hup hdp ht2
  obtain ⟨Lp, _, jp, ιp, evp, hιjp, hevjp, hunitp, hrepp⟩ := b12g_Ls_exists (φ (t - c))
  obtain ⟨Fp, hFp⟩ : ∃ y : K, y = φ (t - c) ^ 3 + φ a * φ (t - c) ^ 2 + φ b * φ (t - c) := ⟨_, rfl⟩
  obtain ⟨Wpc, hWpc⟩ : ∃ W : WeierstrassCurve.Affine K,
      W = WeierstrassCurve.mk 0 (φ a * Fp) 0 (φ b * Fp ^ 2) 0 := ⟨_, rfl⟩
  have hFp0 : Fp ≠ 0 := by rw [hFp]; exact qF
  obtain ⟨Pp, hPp⟩ := b12g_twE_mk (φ a) (φ b) Fp Wpc hWpc hK2 hKb hKab hFp0 (φ (t - c)) 1
    (by rw [hFp]; ring)
  obtain ⟨h2Pp, hm2Pp, h5Pp, hPpne⟩ := b12g_spec_pts (φ a) (φ b) Fp Wpc hWpc hFp0 hK2 (φ (t - c)) (φ (-c))
    (φ g2p) (φ lam2p) (φ lam3p) hFp Pp hPp q1 q2 q3 q5 q6 qx
  obtain ⟨a2p, a4p, ha2p, ha4p, hb2p, hb4p⟩ := b12g_spec_curve (φ (t - c)) Lp jp ιp evp hιjp hevjp hunitp
    hrepp (φ a) (φ b) FQ hFQ Fp hFp
  obtain ⟨hp0, hp1⟩ := b12g_spec_base (φ (t - c)) Lp jp ιp evp hιjp hevjp hunitp hrepp (φ a) (φ b) (φ gt)
    (N.map φ) (Den.map φ) (Wp.map φ) FQ hFQ WQ hWQ Fp hFp hFp0 Wpc hWpc qD hKg0 (φ (-c)) (-(φ g2p))
    q7 q8 P0 P1 hP0 hP1 Pp ((-2 : ℤ) • Pp) hPp hm2Pp
  have hnegp := b12g_rel_neg ιp evp a2p a4p WQ _ _ hWQ ha2p ha4p Wpc _ _ hWpc hb2p hb4p
  have haddp := b12g_rel_add ιp evp hunitp a2p a4p WQ _ _ hWQ ha2p ha4p Wpc _ _ hWpc hb2p hb4p
  have hrp' := b12g_spec_chain (fun (P : WQ.Point) (Pb : Wpc.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : Lp, (∃ h, P = WeierstrassCurve.Affine.Point.some (ιp u) (ιp v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (evp u) (evp v) h))
    hnegp haddp P0 P1 Pp hPpne h5Pp hp0 hp1 (m0, n0) hj0
  obtain ⟨hvpa, hvpb⟩ := b12g_spec_val (φ (t - c)) Lp jp ιp evp hιjp hevjp hunitp hrepp (φ a) (φ b)
    FQ hFQ WQ hWQ Fp hFp hFp0 Wpc hWpc (φ (-c)) (φ g2p) Pp hPp h2Pp h5Pp _ R g hRg' _ hrp'
  dsimp only at hv5a hv5b hvpa hvpb
  refine ⟨AL, BL, ⟨hALd, hALp, hALi, hBLd, hBL0, hBLi⟩, hdglL, fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨hB5, hA5⟩ := hv5a hj
    obtain ⟨hBp, hAp⟩ := hvpa hj
    exact ⟨b12g_eval_transfer φ hφ AL BL _ _ hxL (-c) (-c) hB5 hA5,
      b12g_eval_transfer φ hφ AL BL _ _ hxL (t - c) (t - c) hBp hAp⟩
  · obtain ⟨hB5, hA5⟩ := hv5b hj
    obtain ⟨hBp, hAp⟩ := hvpb hj
    exact ⟨b12g_eval_transfer φ hφ AL BL _ _ hxL (-c) (t - c) hB5 hA5,
      b12g_eval_transfer φ hφ AL BL _ _ hxL (t - c) (-c) hBp hAp⟩
end

/-! glue -/
theorem b12g_bridge_N {O : Type*} [CommRing O] (k : O) (N : O[X])
    (h : (2 ^ 12 * 5 : O[X]) * N = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1) :
    (2 ^ 12 * 5 : O[X]) * N = 178560 - 344875 * C k + 1480385 * C k ^ 2 + 139565 * C k ^ 3 - 1157970 * C k ^ 4 + 809715 * C k ^ 5 + 78145 * C k ^ 6 + 125195 * C k ^ 7 + 113328 * X - 407392 * C k * X + 1499152 * C k ^ 2 * X - 2056320 * C k ^ 3 * X + 1318480 * C k ^ 4 * X - 364896 * C k ^ 5 * X + 93424 * C k ^ 6 * X - 49344 * C k ^ 7 * X - 78112 * X ^ 2 + 88192 * C k * X ^ 2 - 474816 * C k ^ 2 * X ^ 2 - 795520 * C k ^ 3 * X ^ 2 + 1222880 * C k ^ 4 * X ^ 2 - 664576 * C k ^ 5 * X ^ 2 - 20224 * C k ^ 6 * X ^ 2 - 100608 * C k ^ 7 * X ^ 2 - 13824 * X ^ 3 + 9472 * C k * X ^ 3 - 122112 * C k ^ 2 * X ^ 3 - 48640 * C k ^ 3 * X ^ 3 + 143360 * C k ^ 4 * X ^ 3 - 93952 * C k ^ 5 * X ^ 3 - 7424 * C k ^ 6 * X ^ 3 - 14336 * C k ^ 7 * X ^ 3 - 4352 * X ^ 4 - 5888 * C k * X ^ 4 - 6656 * C k ^ 2 * X ^ 4 + 3840 * C k ^ 3 * X ^ 4 + 3840 * C k ^ 4 * X ^ 4 - 5376 * C k ^ 5 * X ^ 4 - 1024 * C k ^ 6 * X ^ 4 - 768 * C k ^ 7 * X ^ 4 := by
  rw [h]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
    Int.cast_ofNat, Int.cast_neg, zero_add, add_zero]
  ring
theorem b12g_bridge_Den {O : Type*} [CommRing O] (k : O) (Den : O[X])
    (h : (2 ^ 4 * 5 : O[X]) * Den = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1) :
    (2 ^ 4 * 5 : O[X]) * Den = -(85 * X) + 260 * C k * X - 960 * C k ^ 2 * X + 1040 * C k ^ 3 * X - 535 * C k ^ 4 * X + 90 * C k ^ 5 * X - 60 * C k ^ 6 * X + 10 * C k ^ 7 * X - 12 * X ^ 2 + 72 * C k * X ^ 2 + 68 * C k ^ 2 * X ^ 2 - 600 * C k ^ 3 * X ^ 2 + 600 * C k ^ 4 * X ^ 2 - 236 * C k ^ 5 * X ^ 2 + 16 * C k ^ 6 * X ^ 2 - 36 * C k ^ 7 * X ^ 2 + 80 * X ^ 3 := by
  rw [h]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
    Int.cast_ofNat, Int.cast_neg, zero_add, add_zero]
  ring

set_option maxHeartbeats 4000000 in
theorem b12g_satzG3 (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {O : Type} [CommRing O] [IsDomain O]
    [CharZero O]
    (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x)
    (k : O) (hk : k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0)
    (t10 : O) (ht10 : 10 * t10 = 1)
    (z : O) (hz : z = t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 +
      4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))
    (t b2 b4 b6 : O) (ht : t = -z) (hb2 : b2 = t ^ 2 - 6 * t + 1) (hb4 : b4 = -(t * (1 - t)))
    (hb6 : b6 = t ^ 2)
    (gt : O) (hgt : 5 * gt = 3 * k ^ 7 + 4 * k ^ 6 + 21 * k ^ 5 - 15 * k ^ 4 - 15 * k ^ 3 + 26 * k ^ 2 +
      23 * k + 2)
    (m0 n0 : ℤ) (hmn : m0 ^ 2 + m0 * n0 + 4 * n0 ^ 2 = (p : ℤ))
    (la lb : O) (hla : la = (m0 : O) + (n0 : O) * gt) (hll : la * lb = p) (hlb : IsUnit lb) :
    ∃ A B : Polynomial O, A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧
      (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧
      (∀ i, 0 < i → (p : O) ∣ B.coeff i) ∧
      (Polynomial.derivative A * B - A * Polynomial.derivative B) ^ 2 *
          (4 * Polynomial.X ^ 3 + Polynomial.C b2 * Polynomial.X ^ 2 +
            Polynomial.C (2 * b4) * Polynomial.X + Polynomial.C b6) =
        Polynomial.C (la ^ 2) * (4 * A ^ 3 * B + Polynomial.C b2 * A ^ 2 * B ^ 2 +
          Polynomial.C (2 * b4) * A * B ^ 3 + Polynomial.C b6 * B ^ 4) ∧
      (((m0 - 2 * n0) % 5 = 1 ∨ (m0 - 2 * n0) % 5 = 4) →
        A.coeff 0 = 0 ∧ A.eval t = t * B.eval t) ∧
      (((m0 - 2 * n0) % 5 = 2 ∨ (m0 - 2 * n0) % 5 = 3) →
        A.coeff 0 = t * B.coeff 0 ∧ A.eval t = 0) := by
  obtain ⟨u2, u3, u5⟩ := b12g_consts p hp hloc hnu
  have h8 : (125 : O) * (8 * t + (7 - 8 * k + 37 * k ^ 2 + 26 * k ^ 3 - 54 * k ^ 4 + 33 * k ^ 5 +
      2 * k ^ 6 + 5 * k ^ 7)) = 0 := by
    rw [ht, hz]
    linear_combination (-(875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 +
      250 * k ^ 6 + 625 * k ^ 7) * (100 * t10 ^ 2 + 10 * t10 + 1)) * ht10
  have h8' := (mul_eq_zero.mp h8).resolve_left (by norm_num)
  have h2 := u2
  have h3 := u3
  have h5 := u5
  have u30 : IsUnit (30 : O) := by
    have h := (u2.mul u3).mul u5
    rwa [show (2 : O) * 3 * 5 = 30 by norm_num] at h
  have hk0 := hk
  have hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0 := by linear_combination hk0
  have hu2 : IsUnit (2 : Polynomial O) := by
    have h := h2.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  have hu3 : IsUnit (3 : Polynomial O) := by
    have h := h3.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  have hu5 : IsUnit (5 : Polynomial O) := by
    have h := h5.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  have h_gt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 := by linear_combination hgt
  have h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7 := by linear_combination h8'
  obtain ⟨a, h_a⟩ : ∃ x : O, 2 ^ 5 * x = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 :=
    b12g_exdiv _ (h2.pow 5) _
  obtain ⟨b, h_b⟩ : ∃ x : O, 2 ^ 4 * x = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 :=
    b12g_exdiv _ (h2.pow 4) _
  obtain ⟨c, h_c⟩ : ∃ x : O, 2 ^ 2 * x = -(1) + 2 * k - k ^ 2 :=
    b12g_exdiv _ (h2.pow 2) _
  obtain ⟨N, hN⟩ : ∃ x : O[X], (2 ^ 12 * 5 : O[X]) * x = ∑ i : Fin 5, ∑ j : Fin 8, C (((![![178560, -344875, 1480385, 139565, -1157970, 809715, 78145, 125195], ![113328, -407392, 1499152, -2056320, 1318480, -364896, 93424, -49344], ![-78112, 88192, -474816, -795520, 1222880, -664576, -20224, -100608], ![-13824, 9472, -122112, -48640, 143360, -93952, -7424, -14336], ![-4352, -5888, -6656, 3840, 3840, -5376, -1024, -768]] : Fin 5 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 :=
    b12g_exdiv _ ((hu2.pow 12).mul hu5) _
  obtain ⟨Den, hDen⟩ : ∃ x : O[X], (2 ^ 4 * 5 : O[X]) * x = ∑ i : Fin 4, ∑ j : Fin 8, C (((![![0, 0, 0, 0, 0, 0, 0, 0], ![-85, 260, -960, 1040, -535, 90, -60, 10], ![-12, 72, 68, -600, 600, -236, 16, -36], ![80, 0, 0, 0, 0, 0, 0, 0]] : Fin 4 → Fin 8 → ℤ) i j : O) * k ^ j.1) * X ^ i.1 :=
    b12g_exdiv _ ((hu2.pow 4).mul hu5) _
  obtain ⟨Wp, hW⟩ : ∃ x : O[X], x = derivative N * Den - N * derivative Den := ⟨_, rfl⟩
  have hgam := b12g_Dgam (k := k) (hk := hk) (h2 := h2) (h3 := h3) (h5 := h5) (gt := gt) (h_gt := h_gt)
  obtain ⟨hr1, hr2, hr3⟩ := b12g_Dtate (k := k) (hk := hk) (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (c := c) (h_c := h_c) (t := t) (h_t := h_t)
  obtain ⟨hD1, ⟨U, V, hD2⟩, hl1, hl2, hl3, hl4, hl5, hbu, habu⟩ := hH1 O k gt a b N Den Wp hk0 u30 h_gt h_a h_b hN hDen hW
  obtain ⟨Zp, Np, Zm, Nm, hD6p', hD6m', hl6, hl7, hl8, hl9, hl10, hl11⟩ :=
    hH2 O k gt a b N Den Wp hk0 u30 h_gt h_a h_b hN hDen hW _ _ _ rfl rfl rfl
  have hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zp * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2) := by
    linear_combination hD6p'
  have hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (-Wp - C gt * Den ^ 2) ^ 2 - (C a + X) * C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2 - C (gt ^ 2) * N * Den * (N - X * Den) ^ 2) = Zm * (C (gt ^ 2) * Den ^ 2 * (N - X * Den) ^ 2) := by
    linear_combination hD6m'
  obtain ⟨lam2, lam3, g2, huf5, hud5, hut1, hT51, hT52, hT53, hT55, hT56, hT57, hT58⟩ :=
    hH3 O k gt a b c t N Den Wp hk0 u30 h_gt h_a h_b h_c h_t hN hDen hW (-c) (t - c) _ rfl rfl rfl
  obtain ⟨lam2p, lam3p, g2p, hufp, hudp, hut2, hTp1, hTp2, hTp3, hTp5, hTp6, hTp7, hTp8⟩ :=
    hH4 O k gt a b c t N Den Wp hk0 u30 h_gt h_a h_b h_c h_t hN hDen hW (t - c) (-c) _ rfl rfl rfl
  have hlead : N.natDegree ≤ 4 ∧ N.coeff 4 * gt ^ 2 = 1 ∧ Den.natDegree ≤ 3 ∧ Den.coeff 3 = 1 ∧ Wp.natDegree ≤ 6 ∧ Zp.natDegree ≤ 6 ∧ Np.natDegree ≤ 5 ∧ Np.coeff 5 = 1 ∧ Zm.natDegree ≤ 4 ∧ Nm.natDegree ≤ 3 ∧ Nm.coeff 3 = 1 :=
    ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11⟩
  have hpla : (p : O) ∣ la := by
    obtain ⟨w, rfl⟩ := hlb
    exact ⟨↑w⁻¹, by rw [← hll, mul_assoc, Units.mul_inv, mul_one]⟩
  have hfrac : ∀ x : FractionRing O, ∃ a b : O, b ≠ 0 ∧
      x * algebraMap O (FractionRing O) b = algebraMap O (FractionRing O) a := by
    intro x
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) x
    exact ⟨a, b, nonZeroDivisors.ne_zero b.2, h⟩
  have : CharZero (FractionRing O) :=
    (RingHom.charZero_iff (IsFractionRing.injective O (FractionRing O))).mp inferInstance
  obtain ⟨AL, BL, hsh, hdglL, hv14, hv23⟩ := b12g_core (algebraMap O (FractionRing O))
    (IsFractionRing.injective O (FractionRing O)) p hloc hnu hsep hp hfrac u2 u3 a b gt c t lam2 lam3 g2
    lam2p lam3p g2p N Den Wp U V Zp Np Zm Nm hbu habu
    hgam hW hD1 hD2 hD6p hD6m hlead hT51 hT52 hT53 hT55 hT56 hT57 hT58 hTp1 hTp2 hTp3 hTp5 hTp6 hTp7 hTp8
    huf5 hufp hud5 hudp hut1 hut2
    m0 n0 hmn la hla hpla
  obtain ⟨A, B, ⟨hAd, hAp, hAi, hBd, hB0, hBi⟩, hdgl, hA0, hB0e, hAt, hBt⟩ :=
    b12g_tate p hloc hnu a b c t b2 b4 b6 la (by rw [hb2]; linear_combination hr1)
      (by rw [hb2, hb4]; linear_combination hr2) (by rw [hb2, hb4, hb6]; linear_combination hr3)
      AL BL hsh hdglL
  refine ⟨A, B, hAd, hAp, hAi, hBd, hB0, hBi, hdgl, fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨e1, e2⟩ := hv14 hj
    refine ⟨?_, ?_⟩
    · rw [hA0, e1]; ring
    · rw [hAt, hBt, e2]; ring
  · obtain ⟨e1, e2⟩ := hv23 hj
    refine ⟨?_, ?_⟩
    · rw [hA0, hB0e, e1]; ring
    · rw [hAt, e2]; ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a329478_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 hH3 hH4 p hp h13 O _ _ _ hloc hnu hsep k t z hk ht hz gt la lb m0 n0 hgt hmn hla hll hlb
  haveI := Fact.mk hp
  exact b12g_satzG3 hH1 hH2 hH3 hH4 p h13 hloc hnu hsep k hk t ht z hz (-z) (z ^ 2 + 6 * z + 1) (z * (1 + z))
    (z ^ 2) rfl (by ring) (by ring) (by ring) gt (by linear_combination hgt) m0 n0 hmn la lb hla hll hlb

end OMA.R_oeis_a329478_R1_H2_R1_H2_R1_H2_R1
