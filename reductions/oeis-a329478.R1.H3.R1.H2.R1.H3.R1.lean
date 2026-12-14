import OMAReductions.R_oeis_a329478_R1_H3_R1_H2_R1

-- Reduction oeis-a329478.R1.H3.R1.H2.R1.H3.R1 of step oeis-a329478.R1.H3.R1.H2.R1.H3
-- Credit: @MK-Henry

/-!
# Satz G3e (`p ≡ 8 mod 15`): the isogeny polynomials from `E_t` to `E_t′`, `k′ = τ₈(k)`

The step is hypothesis `H3` of `oeis-a329478.R1.H3.R1.H2.R1`: for a local domain `O` of characteristic `0` with maximal ideal `(p)`
and `⋂ pⁿO = 0`, a root `k` of `P₈`, and `p = 2m0² + m0 n0 + 2n0² = la lb` with `la = m0 l1 + n0 l2`, there are
polynomials `A`, `B` of the formal-group shape solving the differential equation of an isogeny of degree `p` from
`E_t` to `E_t′` with multiplier `la`, with the stated values at the 5-torsion points.

Proof (development lean-a329478/b12/glob3, everything here except the four hypotheses): Legendre models
`y² = X³ + a X² + b X` of `E_t` and `y² = X³ + a′ X² + b′ X` of `E_t′` over `ℤ[k]/(P₈)` (`2, 3, 5` inverted); the two
explicit isogenies `φ1`, `φ2` of degrees 2 and 2 (`x = N_i/D_i`, multipliers `l1`, `l2`, `2 l1 = γ l2`,
`γ² - γ + 4 = 0`) give the points `P_i = φ_i(P0)` on the twist of `E_t′` by `F = X³ + a X² + b X` over `K(X)`,
`K = Frac O`; the lattice `v.1 P1 + v.2 P2` has heights `2v.1² + v.1 v.2 + 2v.2²` (`H1`, from the parallelogram law
and the height certificates `H4` and `D6m`); the point for `(m0, n0)` has height `p`, multiplier `la` and a simple
pole at infinity (`H2`), it reduces modulo `p` (local ring of `O[X]`), the Wronskian modulo `p` gives the shape
`A ≡ a_p Xᵖ`, `B ≡ B(0)`; specialisation at the 5-torsion abscissae `-c`, `t - c` (chain lemma for `u = m - n`
modulo 5) gives the values; the target `τ₈(k)` is reached only in the Tate step, by the isomorphism with scale `e = 1/x̂′²` from the Legendre model of `τ₂(k)` (same data, multipliers `l1`, `l2` times `x̂′`).
The hypotheses are the same four statements in the sibling reduction for the other residue class, so one set of
proofs serves both.
* `H1`, `H2`: two generic lemmas on twisted Weierstrass curves over `K(X)` (any field `K`).
* `H3`, `H4`: polynomial identities for the explicit data (`N1`, `N2`, `D2` as integer coefficient matrices in `k`
  and `X`), proved by certificates.
-/

namespace OMA.R_oeis_a329478_R1_H3_R1_H2_R1_H3_R1

open Polynomial

universe u

/-- Geometry: the points `v.1 • P1 + v.2 • P2` are distinct and have height `2v.1² + v.1 v.2 + 2v.2²`. -/
def H1 : Prop := ∀ (K : Type) [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P1 P2 : W.Point) (h1 : Dp P1 = 2) (h2' : Dp P2 = 2) (hpm : Dp (P1 + P2) ≤ 5)
    (hmm : Dp (P1 - P2) ≤ 3),
    (∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w) ∧
    (∀ (v : ℤ × ℤ) (x g : RatFunc K), (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (((max (RatFunc.num (x)).natDegree (RatFunc.denom (x)).natDegree) : ℕ) : ℤ) = 2 * v.1 ^ 2 + v.1 * v.2 + 2 * v.2 ^ 2)

/-- Geometry: along the lattice, `x` has a pole of order one at infinity (degrees of numerator and denominator). -/
def H2 : Prop := ∀ (K : Type) [Field K] [CharZero K] [DecidableEq (RatFunc K)] (a b : K)
    (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0) (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0)
    (γ l1 l2 : K) (hγ : γ ^ 2 - γ + 4 = 0) (hl2 : l2 ≠ 0) (hl12 : 2 * l1 = γ * l2)
    (P1 P2 : W.Point) (x1 g1 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (x2 g2 : RatFunc K) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx1 : ∃ A B : K[X], B ≠ 0 ∧ x1 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree + 1 ∧ A.leadingCoeff * l1 ^ 2 = B.leadingCoeff)
    (hg1 : ∃ A B : K[X], B ≠ 0 ∧ g1 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree ∧ A.leadingCoeff * l1 ^ 3 = B.leadingCoeff)
    (hx2 : ∃ A B : K[X], B ≠ 0 ∧ x2 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree + 1 ∧ A.leadingCoeff * l2 ^ 2 = B.leadingCoeff)
    (hg2 : ∃ A B : K[X], B ≠ 0 ∧ g2 = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree ∧ A.leadingCoeff * l2 ^ 3 = B.leadingCoeff)
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w),
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (RatFunc.num x).natDegree = (RatFunc.denom x).natDegree + 1

/-- Curve data I: the height certificate for `P1 - P2` (explicit `Zm`, `Nm`; `D1 = X`, `W_i = N_i′ D_i - N_i D_i′`). -/
def H3 : Prop := ∀ (O : Type) [CommRing O] (k a b ap l1 l2 : O) (N1 N2 D2 Zm Nm : O[X]), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → IsUnit (30 : O) → 32 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 → 16 * b = -17 + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 → 160 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7 → 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7 → 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7 → (2 ^ 6 * 5 : O[X]) * N1 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![5, -30, 35, 20, -45, 10, 5, 0], ![-56, 0, 80, 160, 40, 32, 0, 0], ![-120, 400, -120, -880, -720, 840, 160, 120]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 5 * 5 : O[X]) * N2 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![20, -16, 36, 200, 160, -60, -8, -12], ![21, -196, 63, 470, 430, -237, -38, -41]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 5 * 5 : O[X]) * D2 = ∑ i : Fin 2, ∑ j : Fin 8, C ((![![-11, 140, 15, 70, -130, 107, 10, 15], ![160, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 4 * 3 * 5 : O[X]) * Zm = ∑ i : Fin 4, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![-27, 42, -201, 0, 165, -96, -9, -18], ![4, 88, 172, 200, 0, -28, -16, -4], ![78, -8, -6, -60, -140, -366, -84, -38]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 4 * 3 * 5 : O[X]) * Nm = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![27, 8, 146, 420, -585, 316, 4, 48], ![112, 120, 440, 400, -800, 536, 40, 80], ![240, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1 → Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * -(derivative N2 * D2 - N2 * derivative D2) * X ^ 2 - C l2 * (derivative N1 * X - N1) * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * X * D2 * (N2 * X - N1 * D2) ^ 2 * (C ap * X * D2 + N1 * D2 + N2 * X)) = Zm * (C l1 ^ 2 * C l2 ^ 2 * X ^ 2 * D2 ^ 2 * (N2 * X - N1 * D2) ^ 2)

/-- Curve data II: the height certificate for `P1 + P2` (`Zp`, `Np` with degrees `≤ 5`, `≤ 4`, `Np` monic). -/
def H4 : Prop := ∀ (O : Type) [CommRing O] (k a b ap l1 l2 : O) (N1 N2 D2 : O[X]), k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0 → IsUnit (30 : O) → 32 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 → 16 * b = -17 + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 → 160 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7 → 4 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7 → 10 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7 → (2 ^ 6 * 5 : O[X]) * N1 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![5, -30, 35, 20, -45, 10, 5, 0], ![-56, 0, 80, 160, 40, 32, 0, 0], ![-120, 400, -120, -880, -720, 840, 160, 120]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 5 * 5 : O[X]) * N2 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![20, -16, 36, 200, 160, -60, -8, -12], ![21, -196, 63, 470, 430, -237, -38, -41]] i j : O) * k ^ j.1) * X ^ i.1 → (2 ^ 5 * 5 : O[X]) * D2 = ∑ i : Fin 2, ∑ j : Fin 8, C ((![![-11, 140, 15, 70, -130, 107, 10, 15], ![160, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1 → ∃ Zp Np : O[X], Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * (derivative N2 * D2 - N2 * derivative D2) * X ^ 2 - C l2 * (derivative N1 * X - N1) * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * X * D2 * (N2 * X - N1 * D2) ^ 2 * (C ap * X * D2 + N1 * D2 + N2 * X)) = Zp * (C l1 ^ 2 * C l2 ^ 2 * X ^ 2 * D2 ^ 2 * (N2 * X - N1 * D2) ^ 2) ∧ Zp.natDegree ≤ 5 ∧ Np.natDegree ≤ 4 ∧ Np.coeff 4 = 1

namespace G3

open Polynomial

section
open Finset
section
open Finset
open Polynomial
theorem b12hG1_dvd {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    RatFunc.num z * B = A * RatFunc.denom z :=
  (RatFunc.num_mul_eq_mul_denom_iff hB).mpr hz
theorem b12hG1_le {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree ≤ max A.natDegree B.natDegree := by
  have h := b12hG1_dvd z A B hB hz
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
theorem b12hG1_eq {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
    (hAB : IsCoprime A B)
    (hz : z = algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) :
    max (RatFunc.num z).natDegree (RatFunc.denom z).natDegree = max A.natDegree B.natDegree := by
  apply le_antisymm (b12hG1_le z A B hB hz)
  have h := b12hG1_dvd z A B hB hz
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
theorem b12h_ht_coprime {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) (hAB : IsCoprime A B) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) =
      max A.natDegree B.natDegree := by
  exact b12hG1_eq _ A B hB hAB rfl
theorem b12h_ht_le {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) ≤
      max A.natDegree B.natDegree := by
  exact b12hG1_le _ A B hB rfl
end
section
open Finset
theorem b12hG2_step (S : ℤ × ℤ → Prop)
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
theorem b12h_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → v ≠ 0 → w ≠ 0 → v + w ≠ 0 → v ≠ w → v ≠ -w →
      v + w ≠ v → v + w ≠ -v → v + w ≠ w → v + w ≠ -w → S (v + w)) :
    ∀ v, S v := by
  have st := b12hG2_step S hstep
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
section
open Finset
open Polynomial
theorem b12hG3_Fne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  intro h
  have h1 : (X ^ 3 + C a * X ^ 2 + C b * X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by rw [h, map_zero])
  have h2 := congrArg (fun p : K[X] => p.coeff 3) h1
  simp [coeff_X_pow] at h2
theorem b12hG3_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12hG3_eqn {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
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
theorem b12hG3_Delta {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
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
theorem b12h_F_ne {K : Type*} [Field K] (a b : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X)) : F ≠ 0 := by
  subst hF
  exact b12hG3_Fne a b
theorem b12h_tw_mk3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (x g : RatFunc K)
    (hxg : F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := hF
  have hE := (b12hG3_eqn a b F hF0 W hW x g).mpr hxg
  have hN := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (b12hG3_Delta a b F hF0 W hW h2 hb hab)).mp hE
  exact ⟨_, hN, rfl⟩
theorem b12h_tw_eq3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x := by
  have hF0 : F ≠ 0 := hF
  obtain ⟨h, -⟩ := hP
  exact (b12hG3_eqn a b F hF0 W hW x g).mp h.1
theorem b12h_tw_exists3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (hP : P ≠ 0) : ∃ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
  have hF0 : F ≠ 0 := hF
  cases P with
  | zero => exact absurd rfl hP
  | some u v h =>
    refine ⟨u / F, v / F ^ 2, b12hG3_of _ h rfl ?_ ?_⟩
    · field_simp
    · field_simp
theorem b12h_tw_neg3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h)) :
    (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (-g)) h) := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  obtain ⟨h, rfl⟩ := hP
  rw [WeierstrassCurve.Affine.Point.neg_some]
  refine b12hG3_of _ _ rfl rfl ?_
  simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
  ring
theorem b12h_tw_unique3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  have hF0 : F ≠ 0 := hF
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨h2, h⟩ := hP'
  rw [WeierstrassCurve.Affine.Point.some.injEq] at h
  obtain ⟨e1, e2⟩ := h
  exact ⟨mul_left_cancel₀ hF0 e1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e2⟩
end
section
open Finset
open Polynomial
theorem b12hG4_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12h_chord3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P1 P2 : W.Point) (x1 g1 x2 g2 lam x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hx : x1 ≠ x2) (hlam : lam * (x2 - x1) = g2 - g1)
    (hx3 : x3 = F * lam ^ 2 - algebraMap K (RatFunc K) a - x1 - x2) (hg3 : g3 = -(lam * (x3 - x1) + g1)) :
    (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
  have hF0 : F ≠ 0 := hF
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
  refine b12hG4_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
theorem b12hG9_rep {K : Type*} [Field K] (z : RatFunc K) (A B : K[X]) (hB : B ≠ 0)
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
theorem b12h_deriv_exists {K : Type*} [Field K] :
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
    fun A B hB => b12hG9_rep _ A B hB rfl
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
theorem b12h_dgl_poly3 {K : Type*} [Field K] (a0 b0 a b π : K) (F : RatFunc K)
    (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a0 * X ^ 2 + C b0 * X))
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) A) = algebraMap K[X] (RatFunc K) (derivative A))
    (z g : RatFunc K) (hdz : d z = algebraMap K (RatFunc K) π * g)
    (heq : F * g ^ 2 = z ^ 3 + algebraMap K (RatFunc K) a * z ^ 2 + algebraMap K (RatFunc K) b * z)
    (A B : K[X]) (hB : B ≠ 0) (hz : z = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B)) :
    (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a0 * X ^ 2 + C b0 * X) =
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
end
section
open Finset
theorem b12hT_mul {S : Type*} [CommRing S] {A B Y1 Y2 P d1 d2 : S} (d3 e Y3 q : S) (he : IsUnit e)
    (hd : d1 * d2 = e * d3) (h1 : d1 * A = Y1) (h2 : d2 * B = Y2) (hP : P = 0)
    (hq : Y1 * Y2 = e * Y3 + q * P) : d3 * (A * B) = Y3 := by
  have key : e * (d3 * (A * B) - Y3) = 0 := by
    linear_combination (d2 * B) * h1 + Y1 * h2 + hq + q * hP - (A * B) * hd
  exact sub_eq_zero.mp (he.mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dgam {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (gt l1 l2 : R) (h_gt : 5 * gt = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) :
    gt ^ 2 - gt + 4 = 0 ∧
    2 * l1 = gt * l2 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  refine ⟨?_, ?_⟩
  · have key : ((2 ^ 0 * 3 ^ 0 * 5 ^ 2) : R) * ((gt ^ 2 - gt + 4) - (0)) = 0 := by
      linear_combination (1 * ((1) * ((2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) + (5 * gt)) + (-(5)) * (1))) * h_gt + (94 + 71 * k - 84 * k ^ 2 - 28 * k ^ 3 + 64 * k ^ 4 + 15 * k ^ 5 + 9 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 0).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 3 * 3 ^ 0 * 5 ^ 2) : R) * ((2 * l1) - (gt * l2)) = 0 := by
      linear_combination (50 * ((2) * (1))) * h_l1 + (5 * ((-(4 * gt)) * (1))) * h_l2 + (1 * ((-(12) + 212 * k - 296 * k ^ 2 + 80 * k ^ 3 + 80 * k ^ 4 - 36 * k ^ 5 - 4 * k ^ 6 - 8 * k ^ 7) * (1))) * h_gt + (276 - 876 * k + 364 * k ^ 2 + 208 * k ^ 3 - 104 * k ^ 4 - 20 * k ^ 5 - 24 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 3).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12hT_D1a_gen {S : Type*} [CommRing S] (k x a b ap bp l1 N1 D1 W1 : S)
    (hP8 : (((((((((1) * k + 1) * k + 7) * k + (-7)) * k + 0) * k + 7) * k + 7) * k + (-1)) * k + 1) = 0)
    (hu2 : IsUnit (2 : S)) (hu3 : IsUnit (3 : S)) (hu5 : IsUnit (5 : S))
    (hH_a : (2 ^ 5 : S) * a = ((((((((67) * k + 26) * k + 439) * k + (-730)) * k + 350) * k + 475) * k + (-60)) * k + 65))
    (hH_b : (2 ^ 4 : S) * b = ((((((((2) * k + (-12)) * k + 18) * k + (-107)) * k + 208) * k + (-192)) * k + 52) * k + (-17)))
    (hH_ap : (2 ^ 5 * 5 : S) * ap = ((((((((15) * k + 20) * k + 57) * k + (-170)) * k + (-430)) * k + (-185)) * k + (-10)) * k + 39))
    (hH_bp : (2 ^ 4 * 5 : S) * bp = ((((((((37) * k + 81) * k + 329) * k + 50) * k + (-175)) * k + (-141)) * k + 17) * k + (-22)))
    (hH_l1 : (2 ^ 2 : S) * l1 = (((((((((-4)) * k + (-1)) * k + (-27)) * k + 48) * k + (-34)) * k + (-8)) * k + (-13)) * k + 3))
    (hH_N1 : (2 ^ 6 * 5 : S) * N1 = ((((((((((120) * k + 160) * k + 840) * k + (-720)) * k + (-880)) * k + (-120)) * k + 400) * k + (-120))) * x + ((((((32) * k + 40) * k + 160) * k + 80) * k + 0) * k + (-56))) * x + (((((((5) * k + 10) * k + (-45)) * k + 20) * k + 35) * k + (-30)) * k + 5))
    (hH_D1 : (1 : S) * D1 = ((1)) * x + (0))
    (hH_W1 : (2 ^ 6 : S) * W1 = ((((((((((24) * k + 32) * k + 168) * k + (-144)) * k + (-176)) * k + (-24)) * k + 80) * k + (-24))) * x + (0)) * x + ((((((((-1)) * k + (-2)) * k + 9) * k + (-4)) * k + (-7)) * k + 6) * k + (-1))) :
    (x ^ 3 + a * x ^ 2 + b * x) * W1 ^ 2 = l1 ^ 2 * D1 * (N1 ^ 3 + ap * N1 ^ 2 * D1 + bp * N1 * D1 ^ 2) := by
  have h_one : (1 : S) * 1 = 1 := one_mul 1
  have s1 : (2 ^ 5 : S) * ((((((1)) * x + (0)) * x + (0)) * x + (0)) * 1 + ((((1)) * x + (0)) * x + (0)) * a + (((1)) * x + (0)) * b) = ((((32)) * x + ((((((((67) * k + 26) * k + 439) * k + (-730)) * k + 350) * k + 475) * k + (-60)) * k + 65)) * x + ((((((((4) * k + (-24)) * k + 36) * k + (-214)) * k + 416) * k + (-384)) * k + 104) * k + (-34))) * x + (0) := by
    linear_combination (((((32)) * x + (0)) * x + (0)) * x + (0)) * h_one + ((((1)) * x + (0)) * x + (0)) * hH_a + (((2)) * x + (0)) * hH_b
  have s2 := b12hT_mul (d3 := (2 ^ 12 : S)) (e := (1 : S))
    (Y3 := ((((((((((((3584) * k + 14336) * k + 51712) * k + 81152) * k + 57344) * k + 17408) * k + 2048) * k + 1792)) * x + (0)) * x + (((((((((-224)) * k + (-416)) * k + (-736)) * k + 320) * k + 992) * k + 608) * k + (-32)) * k + 0)) * x + (0)) * x + (((((((((-423)) * k + (-2512)) * k + 2542) * k + 279) * k + (-2203)) * k + (-2170)) * k + 324) * k + (-317)))
    (q := (((((((((((576) * k + 960) * k + 4096) * k + (-2944)) * k + (-8448)) * k + (-7104)) * k + (-1216))) * x + (0)) * x + (((((((-48)) * k + (-112)) * k + 416) * k + 32) * k + (-368)) * k + 48)) * x + (0)) * x + (((((1) * k + 3) * k + (-24)) * k + (-18)) * k + 318))
    isUnit_one (by norm_num) hH_W1 hH_W1 hP8 (by ring)
  have s3 := b12hT_mul (d3 := (2 ^ 16 : S)) (e := (2 : S))
    (Y3 := (((((((((((((((57344) * k + 229376) * k + 827392) * k + 1298432) * k + 917504) * k + 278528) * k + 32768) * k + 28672)) * x + ((((((((26624) * k + 104448) * k + 370688) * k + 555008) * k + 356352) * k + 86016) * k + 8192) * k + 16384)) * x + (((((((((-1792)) * k + (-3328)) * k + (-5888)) * k + 2560) * k + 7936) * k + 4864) * k + (-256)) * k + 0)) * x + (((((((((-11520)) * k + 28160) * k + (-21504)) * k + (-11264)) * k + 18176) * k + 20992) * k + (-5632)) * k + 3072)) * x + ((((((((6768) * k + 40192) * k + (-40672)) * k + (-4464)) * k + 35248) * k + 34720) * k + (-5184)) * k + 5072)) * x + (((((((((-121528)) * k + 84328) * k + 69536) * k + (-110240)) * k + (-109880)) * k + 40424) * k + (-20784)) * k + 2512)) * x + (((((((((-20942)) * k + 741374) * k + (-581379)) * k + (-208960)) * k + 481240) * k + 582626) * k + (-99127)) * k + 82432)) * x + (0))
    (q := (((((((((((((240128) * k + 813568) * k + 2916352) * k + 3528448) * k + 1194752) * k + 92928) * k + 83712)) * x + (((((((14336) * k + (-43008)) * k + (-65536)) * k + (-700416)) * k + (-575488)) * k + 55296) * k + (-60928))) * x + ((((((((-15008)) * k + (-18688)) * k + (-34720)) * k + 43680) * k + 45504) * k + 3040) * k + (-6144))) * x + ((((((((-896)) * k + 4608) * k + 640) * k + 12736) * k + (-19328)) * k + 1536) * k + (-20288))) * x + ((((((((-28341)) * k + (-150961)) * k + 268653) * k + (-119506)) * k + (-156491)) * k + 56019) * k + (-25629))) * x + ((((((((-1692)) * k + 1796) * k + 65276) * k + (-149494)) * k + 142738) * k + 184) * k + (-154086))) * x + (0))
    hu2 (by norm_num) s1 s2 hP8 (by ring)
  have s4 := b12hT_mul (d3 := (1 : S)) (e := (1 : S))
    (Y3 := (((1)) * x + (0)) * x + (0))
    (q := 0)
    isUnit_one (by norm_num) hH_D1 hH_D1 hP8 (by ring)
  have s5 := b12hT_mul (d3 := (2 ^ 12 * 5 : S)) (e := (5 : S))
    (Y3 := ((((((((((((17920) * k + 71680) * k + 258560) * k + 405760) * k + 286720) * k + 87040) * k + 10240) * k + 8960)) * x + (((((((((-17408)) * k + (-37632)) * k + (-160256)) * k + (-47360)) * k + 40960) * k + 35584) * k + (-18944)) * k + 8448)) * x + ((((((((3360) * k + 6240) * k + 11040) * k + (-4800)) * k + (-14880)) * k + (-9120)) * k + 480) * k + 0)) * x + ((((((((3568) * k + (-8608)) * k + 4032) * k + 4160) * k + 560) * k + (-4704)) * k + 1824) * k + (-576))) * x + (((((((((-2115)) * k + (-12560)) * k + 12710) * k + 1395) * k + (-11015)) * k + (-10850)) * k + 1620) * k + (-1585)))
    (q := (((((((((((14400) * k + 24000) * k + 102400) * k + (-73600)) * k + (-211200)) * k + (-177600)) * k + (-30400))) * x + (((((7680) * k + 12160) * k + 39040) * k + 21120) * k + (-28800))) * x + ((((((1200) * k + 2800) * k + (-10400)) * k + 224) * k + 10736) * k + 1936)) * x + ((((320) * k + 720) * k + (-3440)) * k + 2320)) * x + (((((25) * k + 75) * k + (-600)) * k + (-450)) * k + 7950))
    hu5 (by norm_num) hH_N1 hH_N1 hP8 (by ring)
  have s6 := b12hT_mul (d3 := (2 ^ 6 * 5 : S)) (e := (1 : S))
    (Y3 := (((((((((((120) * k + 160) * k + 840) * k + (-720)) * k + (-880)) * k + (-120)) * k + 400) * k + (-120))) * x + ((((((32) * k + 40) * k + 160) * k + 80) * k + 0) * k + (-56))) * x + (((((((5) * k + 10) * k + (-45)) * k + 20) * k + 35) * k + (-30)) * k + 5)) * x + (0))
    (q := 0)
    isUnit_one (by norm_num) hH_N1 hH_D1 hP8 (by ring)
  have s7 := b12hT_mul (d3 := (2 ^ 7 * 5 : S)) (e := (2 ^ 4 * 5 : S))
    (Y3 := (((((((((((1076) * k + 2784) * k + 11132) * k + 7640) * k + 1560) * k + (-828)) * k + 968) * k + (-236))) * x + (((((((((-288)) * k + (-584)) * k + (-1776)) * k + 0) * k + 1320) * k + 944) * k + (-88)) * k + 88)) * x + (((((((((-111)) * k + 266) * k + (-84)) * k + (-140)) * k + (-115)) * k + 118) * k + (-58)) * k + 12)) * x + (0))
    (q := ((((((((((1800) * k + 3000) * k + 7040) * k + (-20720)) * k + (-66080)) * k + (-46440)) * k + 14200)) * x + (((((480) * k + 760) * k + 904) * k + (-1624)) * k + (-9224))) * x + ((((((75) * k + 175) * k + (-890)) * k + (-690)) * k + 2655) * k + (-765))) * x + (0))
    ((hu2.pow 4).mul hu5) (by norm_num) hH_ap s6 hP8 (by ring)
  have s8 := b12hT_mul (d3 := (2 ^ 4 * 5 : S)) (e := (1 : S))
    (Y3 := ((((((((((37) * k + 81) * k + 329) * k + 50) * k + (-175)) * k + (-141)) * k + 17) * k + (-22))) * x + (0)) * x + (0))
    (q := 0)
    isUnit_one (by norm_num) hH_bp s4 hP8 (by ring)
  have s9 : (2 ^ 12 * 5 : S) * (((1)) * (N1 * N1) + ((1)) * (ap * (N1 * D1)) + ((1)) * (bp * (D1 * D1))) = ((((((((((((17920) * k + 71680) * k + 258560) * k + 405760) * k + 286720) * k + 87040) * k + 10240) * k + 8960)) * x + ((((((((17024) * k + 51456) * k + 195968) * k + 197120) * k + 90880) * k + 9088) * k + 12032) * k + 896)) * x + ((((((((3616) * k + 8288) * k + 38432) * k + 8000) * k + (-17440)) * k + (-15008)) * k + 2016) * k + (-2816))) * x + ((((((((16) * k + (-96)) * k + 1344) * k + (-320)) * k + (-3120)) * k + (-928)) * k + (-32)) * k + (-192))) * x + (((((((((-2115)) * k + (-12560)) * k + 12710) * k + 1395) * k + (-11015)) * k + (-10850)) * k + 1620) * k + (-1585)) := by
    linear_combination ((1)) * s5 + ((32)) * s7 + ((256)) * s8
  have s10 := b12hT_mul (d3 := (2 : S)) (e := (2 ^ 3 : S))
    (Y3 := (((((((((-4)) * k + (-11)) * k + (-24)) * k + (-20)) * k + 122) * k + (-170)) * k + 31) * k + (-16)))
    (q := (((((((16) * k + (-8)) * k + 113) * k + (-275)) * k + 333) * k + (-189)) * k + 137))
    (hu2.pow 3) (by norm_num) hH_l1 hH_l1 hP8 (by ring)
  have s11 := b12hT_mul (d3 := (2 ^ 18 : S)) (e := (5 ^ 2 : S))
    (Y3 := (((((((((((((((-6684672)) * k + (-12775424)) * k + (-55042048)) * k + 6680576) * k + 44548096) * k + 30666752) * k + (-3006464)) * k + 4788224)) * x + (((((((((-2824192)) * k + (-5294080)) * k + (-22951936)) * k + 4067328) * k + 20068352) * k + 13539328) * k + (-1206272)) * k + 2105344)) * x + (((((((((-6912)) * k + (-28160)) * k + (-146432)) * k + (-354304)) * k + (-302848)) * k + (-117248)) * k + (-14848)) * k + (-16384))) * x + ((((((((65792) * k + 82944) * k + (-297472)) * k + (-292096)) * k + (-74496)) * k + 41472) * k + (-25600)) * k + 7936)) * x + ((((((((64336) * k + (-150768)) * k + 63104) * k + 64064) * k + (-7728)) * k + (-86512)) * k + 20832) * k + (-10848))) * x + ((((((((342672) * k + 1748048) * k + (-1758120)) * k + (-241280)) * k + 1589600) * k + 1611184) * k + (-241864)) * k + 232320)) * x + ((((((((1417917) * k + (-550254)) * k + (-838131)) * k + 772980) * k + 1559895) * k + 313554) * k + 75807) * k + 71368))
    (q := (((((((((((((2150400) * k + 9318400) * k + 33177600) * k + 54016000) * k + 28108800) * k + (-43264000)) * k + (-120780800))) * x + (((((((2042880) * k + 6855680) * k + 25466880) * k + 29829120) * k + 8929280) * k + (-24744960)) * k + (-53242880))) * x + (((((((433920) * k + 1228800) * k + 5791488) * k + 3642624) * k + (-460544)) * k + (-1146368)) * k + 742144)) * x + (((((((1920) * k + 74240) * k + 614912) * k + 101504) * k + (-17664)) * k + 474240) * k + (-13184))) * x + ((((((((-253800)) * k + (-1573720)) * k + 1167432) * k + 1355296) * k + 104248) * k + (-794776)) * k + 458072)) * x + ((((((80) * k + (-68080)) * k + (-413960)) * k + 473480) * k + 241280) * k + (-5720200))) * x + (((((((-10575)) * k + (-73375)) * k + 180525) * k + 916050) * k + (-3631650)) * k + (-1792125)))
    (hu5.pow 2) (by norm_num) hH_N1 s9 hP8 (by ring)
  have s12 := b12hT_mul (d3 := (2 ^ 18 : S)) (e := (1 : S))
    (Y3 := ((((((((((((((((-6684672)) * k + (-12775424)) * k + (-55042048)) * k + 6680576) * k + 44548096) * k + 30666752) * k + (-3006464)) * k + 4788224)) * x + (((((((((-2824192)) * k + (-5294080)) * k + (-22951936)) * k + 4067328) * k + 20068352) * k + 13539328) * k + (-1206272)) * k + 2105344)) * x + (((((((((-6912)) * k + (-28160)) * k + (-146432)) * k + (-354304)) * k + (-302848)) * k + (-117248)) * k + (-14848)) * k + (-16384))) * x + ((((((((65792) * k + 82944) * k + (-297472)) * k + (-292096)) * k + (-74496)) * k + 41472) * k + (-25600)) * k + 7936)) * x + ((((((((64336) * k + (-150768)) * k + 63104) * k + 64064) * k + (-7728)) * k + (-86512)) * k + 20832) * k + (-10848))) * x + ((((((((342672) * k + 1748048) * k + (-1758120)) * k + (-241280)) * k + 1589600) * k + 1611184) * k + (-241864)) * k + 232320)) * x + ((((((((1417917) * k + (-550254)) * k + (-838131)) * k + 772980) * k + 1559895) * k + 313554) * k + 75807) * k + 71368)) * x + (0))
    (q := 0)
    isUnit_one (by norm_num) hH_D1 s11 hP8 (by ring)
  have s13 := b12hT_mul (d3 := (2 ^ 16 : S)) (e := (2 ^ 3 : S))
    (Y3 := (((((((((((((((57344) * k + 229376) * k + 827392) * k + 1298432) * k + 917504) * k + 278528) * k + 32768) * k + 28672)) * x + ((((((((26624) * k + 104448) * k + 370688) * k + 555008) * k + 356352) * k + 86016) * k + 8192) * k + 16384)) * x + (((((((((-1792)) * k + (-3328)) * k + (-5888)) * k + 2560) * k + 7936) * k + 4864) * k + (-256)) * k + 0)) * x + (((((((((-11520)) * k + 28160) * k + (-21504)) * k + (-11264)) * k + 18176) * k + 20992) * k + (-5632)) * k + 3072)) * x + ((((((((6768) * k + 40192) * k + (-40672)) * k + (-4464)) * k + 35248) * k + 34720) * k + (-5184)) * k + 5072)) * x + (((((((((-121528)) * k + 84328) * k + 69536) * k + (-110240)) * k + (-109880)) * k + 40424) * k + (-20784)) * k + 2512)) * x + (((((((((-20942)) * k + 741374) * k + (-581379)) * k + (-208960)) * k + 481240) * k + 582626) * k + (-99127)) * k + 82432)) * x + (0))
    (q := ((((((((((((((26738688) * k + 97894400) * k + 236064768) * k + 284889088) * k + (-742772736)) * k + 119435264) * k + (-76840960))) * x + (((((((11296768) * k + 40945664) * k + 97800192) * k + 114401280) * k + (-325220352)) * k + 50683904) * k + (-33816576))) * x + (((((((27648) * k + 161024) * k + 706816) * k + 2201600) * k + 2320896) * k + (-6144)) * k + 262144)) * x + ((((((((-263168)) * k + (-792320)) * k + 1332992) * k + 3505152) * k + (-1364224)) * k + 549120) * k + (-151552))) * x + ((((((((-257344)) * k + 152720) * k + 1510656) * k + (-2999792)) * k + 2170304) * k + (-495136)) * k + 132992)) * x + ((((((((-1370688)) * k + (-9390896)) * k + (-1434464)) * k + 29073768) * k + (-39433208)) * k + 7500800) * k + (-3737216))) * x + ((((((((-5671668)) * k + (-7724403)) * k + 22801389) * k + (-17456967)) * k + (-6859839)) * k + (-8832)) * k + (-1801344))) * x + (0))
    (hu2.pow 3) (by norm_num) s10 s12 hP8 (by ring)
  have key : (2 ^ 16 : S) * (((x ^ 3 + a * x ^ 2 + b * x) * W1 ^ 2) - (l1 ^ 2 * D1 * (N1 ^ 3 + ap * N1 ^ 2 * D1 + bp * N1 * D1 ^ 2))) = 0 := by
    linear_combination ((1)) * s3 + (((-1))) * s13
  exact sub_eq_zero.mp ((hu2.pow 16).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_D1a {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b ap bp l1 : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7)
    (N1 D1 W1 : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2) (h_D1 : (1 : Polynomial R) * D1 = X) (h_W1 : (2 ^ 6 : Polynomial R) * W1 = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2) :
    (X ^ 3 + C a * X ^ 2 + C b * X) * W1 ^ 2 = C l1 ^ 2 * D1 * (N1 ^ 3 + C ap * N1 ^ 2 * D1 + C bp * N1 * D1 ^ 2) := by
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
  have hc_a := congrArg Polynomial.C h_a
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_a
  have hc_b := congrArg Polynomial.C h_b
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_b
  have hc_ap := congrArg Polynomial.C h_ap
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_ap
  have hc_bp := congrArg Polynomial.C h_bp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_bp
  have hc_l1 := congrArg Polynomial.C h_l1
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_l1
  have hg := b12hT_D1a_gen (C k) X (C a) (C b) (C ap) (C bp) (C l1) N1 D1 W1 (by linear_combination hkk) hu2 hu3 hu5 (by linear_combination hc_a) (by linear_combination hc_b) (by linear_combination hc_ap) (by linear_combination hc_bp) (by linear_combination hc_l1) (by linear_combination h_N1) (by linear_combination h_D1) (by linear_combination h_W1)
  linear_combination hg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12hT_D1b_gen {S : Type*} [CommRing S] (k x a b ap bp l2 N2 D2 W2 : S)
    (hP8 : (((((((((1) * k + 1) * k + 7) * k + (-7)) * k + 0) * k + 7) * k + 7) * k + (-1)) * k + 1) = 0)
    (hu2 : IsUnit (2 : S)) (hu3 : IsUnit (3 : S)) (hu5 : IsUnit (5 : S))
    (hH_a : (2 ^ 5 : S) * a = ((((((((67) * k + 26) * k + 439) * k + (-730)) * k + 350) * k + 475) * k + (-60)) * k + 65))
    (hH_b : (2 ^ 4 : S) * b = ((((((((2) * k + (-12)) * k + 18) * k + (-107)) * k + 208) * k + (-192)) * k + 52) * k + (-17)))
    (hH_ap : (2 ^ 5 * 5 : S) * ap = ((((((((15) * k + 20) * k + 57) * k + (-170)) * k + (-430)) * k + (-185)) * k + (-10)) * k + 39))
    (hH_bp : (2 ^ 4 * 5 : S) * bp = ((((((((37) * k + 81) * k + 329) * k + 50) * k + (-175)) * k + (-141)) * k + 17) * k + (-22)))
    (hH_l2 : (2 * 5 : S) * l2 = ((((((((2) * k + 1) * k + 9) * k + (-20)) * k + (-20)) * k + 74) * k + (-53)) * k + 3))
    (hH_N2 : (2 ^ 5 * 5 : S) * N2 = (((((((((((-41)) * k + (-38)) * k + (-237)) * k + 430) * k + 470) * k + 63) * k + (-196)) * k + 21)) * x + (((((((((-12)) * k + (-8)) * k + (-60)) * k + 160) * k + 200) * k + 36) * k + (-16)) * k + 20)) * x + (0))
    (hH_D2 : (2 ^ 5 * 5 : S) * D2 = ((160)) * x + ((((((((15) * k + 10) * k + 107) * k + (-130)) * k + 70) * k + 15) * k + 140) * k + (-11)))
    (hH_W2 : (2 ^ 6 * 5 : S) * W2 = (((((((((((-82)) * k + (-76)) * k + (-474)) * k + 860) * k + 940) * k + 126) * k + (-392)) * k + 42)) * x + (((((((((-9)) * k + 4) * k + (-63)) * k + 150) * k + (-30)) * k + (-113)) * k + (-42)) * k + 79)) * x + (((((((-20)) * k + 60) * k + (-40)) * k + (-20)) * k + 20) * k + 0)) :
    (x ^ 3 + a * x ^ 2 + b * x) * W2 ^ 2 = l2 ^ 2 * D2 * (N2 ^ 3 + ap * N2 ^ 2 * D2 + bp * N2 * D2 ^ 2) := by
  have h_one : (1 : S) * 1 = 1 := one_mul 1
  have s1 : (2 ^ 5 : S) * ((((((1)) * x + (0)) * x + (0)) * x + (0)) * 1 + ((((1)) * x + (0)) * x + (0)) * a + (((1)) * x + (0)) * b) = ((((32)) * x + ((((((((67) * k + 26) * k + 439) * k + (-730)) * k + 350) * k + 475) * k + (-60)) * k + 65)) * x + ((((((((4) * k + (-24)) * k + 36) * k + (-214)) * k + 416) * k + (-384)) * k + 104) * k + (-34))) * x + (0) := by
    linear_combination (((((32)) * x + (0)) * x + (0)) * x + (0)) * h_one + ((((1)) * x + (0)) * x + (0)) * hH_a + (((2)) * x + (0)) * hH_b
  have s2 := b12hT_mul (d3 := (2 ^ 9 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := ((((((((((((6748) * k + 14224) * k + 59716) * k + 8920) * k + (-28280)) * k + (-22724)) * k + 3928) * k + (-4228))) * x + (((((((((-108)) * k + (-272)) * k + (-1284)) * k + (-2680)) * k + (-3240)) * k + (-2796)) * k + (-1624)) * k + (-508))) * x + ((((((((79) * k + 732) * k + (-1267)) * k + (-370)) * k + (-70)) * k + (-57)) * k + (-466)) * k + 251)) * x + ((((((((784) * k + 96) * k + (-784)) * k + 320) * k + 1120) * k + 528) * k + 32) * k + 112)) * x + ((((((((330) * k + (-1440)) * k + 940) * k + 390) * k + (-430)) * k + (-980)) * k + 200) * k + (-130)))
    (q := (((((((((((6724) * k + 5740) * k + 30704) * k + (-92808)) * k + (-142144)) * k + (-19164)) * k + 170884)) * x + (((((((1476) * k + (-764)) * k + 8688) * k + (-27304)) * k + (-7056)) * k + 26452) * k + 26956)) * x + (((((((81) * k + (-153)) * k + 4016) * k + (-12382)) * k + 5308) * k + 9885) * k + (-3799))) * x + (((((360) * k + (-1600)) * k + 2800) * k + (-2600)) * k + (-4480))) * x + (((400) * k + (-2800)) * k + 5200))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_W2 hH_W2 hP8 (by ring)
  have s3 := b12hT_mul (d3 := (2 ^ 12 * 5 : S)) (e := (2 ^ 2 : S))
    (Y3 := (((((((((((((((53984) * k + 113792) * k + 477728) * k + 71360) * k + (-226240)) * k + (-181792)) * k + 31424) * k + (-33824))) * x + ((((((((21448) * k + 45152) * k + 187096) * k + 3920) * k + (-132240)) * k + (-110904)) * k + (-6256)) * k + (-18648))) * x + ((((((((1264) * k + 13632) * k + (-24112)) * k + (-13600)) * k + (-8800)) * k + (-4752)) * k + (-9376)) * k + 4016)) * x + ((((((((32980) * k + (-8780)) * k + (-21280)) * k + 13480) * k + 34880) * k + 12020) * k + 3180) * k + 3040)) * x + ((((((((19360) * k + (-269920)) * k + 208720) * k + 65200) * k + (-145200)) * k + (-208880)) * k + 37760) * k + (-28960))) * x + (((((((((-118400)) * k + (-244600)) * k + 318280) * k + (-13200)) * k + (-307000)) * k + (-263200)) * k + 34000) * k + (-38840))) * x + (((((((((-74310)) * k + 99670) * k + (-18495)) * k + (-54400)) * k + (-30600)) * k + 31530) * k + (-11235)) * k + 3360)) * x + (0))
    (q := (((((((((((((452116) * k + 676340) * k + 3492016) * k + (-1593032)) * k + (-1585936)) * k + 265572) * k + (-216484))) * x + (((((((19756) * k + (-145844)) * k + 7456) * k + (-1431280)) * k + 1254312) * k + (-523052)) * k + 102700)) * x + (((((((4861) * k + 47741) * k + (-115440)) * k + 54642) * k + 28808) * k + (-29651)) * k + 25011)) * x + (((((((52844) * k + (-24996)) * k + (-70560)) * k + 124694) * k + (-23038)) * k + 3094) * k + 110426)) * x + (((((((25246) * k + (-131578)) * k + 148050) * k + (-16996)) * k + (-105534)) * k + 38462) * k + 143102)) * x + (((((((1320) * k + (-15000)) * k + 55960) * k + (-85180)) * k + 56660) * k + 15600) * k + (-9020))) * x + (0))
    (hu2.pow 2) (by norm_num) s1 s2 hP8 (by ring)
  have s4 := b12hT_mul (d3 := (2 ^ 7 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := (((640)) * x + ((((((((120) * k + 80) * k + 856) * k + (-1040)) * k + 560) * k + 120) * k + 1120) * k + (-88))) * x + (((((((((-41)) * k + (-28)) * k + (-207)) * k + 350) * k + (-190)) * k + (-257)) * k + 54) * k + (-89)))
    (q := (((((((225) * k + 75) * k + 1660) * k + (-2370)) * k + 2224) * k + (-1559)) * k + 3681))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_D2 hH_D2 hP8 (by ring)
  have s5 := b12hT_mul (d3 := (2 ^ 7 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := ((((((((((((1687) * k + 3556) * k + 14929) * k + 2230) * k + (-7070)) * k + (-5681)) * k + 982) * k + (-1057))) * x + ((((((((1408) * k + 2992) * k + 12496) * k + 1920) * k + (-6240)) * k + (-5184)) * k + 624) * k + (-848))) * x + ((((((((296) * k + 648) * k + 2632) * k + 400) * k + (-1400)) * k + (-1128)) * k + 136) * k + (-176))) * x + (0)) * x + (0))
    (q := (((((((((((1681) * k + 1435) * k + 7676) * k + (-23202)) * k + (-35536)) * k + (-4791)) * k + 42721)) * x + (((((((984) * k + 584) * k + 3744) * k + (-16032)) * k + (-24368)) * k + 1288) * k + 34760)) * x + (((((((144) * k + 48) * k + 448) * k + (-2656)) * k + (-3904)) * k + 1360) * k + 7440)) * x + (0)) * x + (0))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_N2 hH_N2 hP8 (by ring)
  have s6 := b12hT_mul (d3 := (2 ^ 7 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := ((((((((((((-164)) * k + (-152)) * k + (-948)) * k + 1720) * k + 1880) * k + 252) * k + (-784)) * k + 84)) * x + (((((((((-57)) * k + (-28)) * k + (-303)) * k + 790) * k + 770) * k + 31) * k + (-106)) * k + 159)) * x + (((((((-40)) * k + 120) * k + (-80)) * k + (-40)) * k + 40) * k + 0)) * x + (0))
    (q := ((((((((((-615)) * k + (-365)) * k + (-3652)) * k + 7246) * k + 3824) * k + 3385) * k + (-3391))) * x + ((((((((-180)) * k + (-60)) * k + (-944)) * k + 2608) * k + 1960) * k + 1156) * k + (-220))) * x + (0))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_N2 hH_D2 hP8 (by ring)
  have s7 := b12hT_mul (d3 := (2 ^ 9 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := ((((((((((((-5740)) * k + (-12240)) * k + (-51268)) * k + (-10360)) * k + 21720) * k + 17940) * k + (-4120)) * k + 2884)) * x + (((((((((-2289)) * k + (-4452)) * k + (-22323)) * k + (-3570)) * k + 11130) * k + 8967) * k + (-1554)) * k + 1659)) * x + ((((((((576) * k + (-256)) * k + (-336)) * k + 640) * k + 1040) * k + 112) * k + 128) * k + 48)) * x + (0))
    (q := (((((((((((-2460)) * k + (-3100)) * k + (-6288)) * k + 36824) * k + 90416) * k + 21300) * k + (-112084))) * x + ((((((((-855)) * k + (-705)) * k + (-1664)) * k + 14498) * k + 31564) * k + (-3723)) * k + (-60159))) * x + ((((((-600)) * k + 1600) * k + 1520) * k + (-5480)) * k + (-1920))) * x + (0))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_ap s6 hP8 (by ring)
  have s8 := b12hT_mul (d3 := (2 ^ 8 * 5 : S)) (e := (2 ^ 3 * 5 : S))
    (Y3 := ((((((((((592) * k + 1296) * k + 5264) * k + 800) * k + (-2800)) * k + (-2256)) * k + 272) * k + (-352))) * x + ((((((((104) * k + 176) * k + (-224)) * k + (-160)) * k + 40) * k + 208) * k + (-48)) * k + 32)) * x + ((((((((165) * k + (-720)) * k + 470) * k + 195) * k + (-215)) * k + (-490)) * k + 100) * k + (-65)))
    (q := ((((((((4440) * k + 8240) * k + 38312) * k + (-1736)) * k + (-7664)) * k + (-23560)) * k + 656)) * x + ((((((((-1517)) * k + (-2840)) * k + (-9957)) * k + 4139) * k + 4672) * k + (-2143)) * k + 4558))
    ((hu2.pow 3).mul hu5) (by norm_num) hH_bp s4 hP8 (by ring)
  have s9 : (2 ^ 9 * 5 : S) * (((1)) * (N2 * N2) + ((1)) * (ap * (N2 * D2)) + ((1)) * (bp * (D2 * D2))) = ((((((((((((6748) * k + 14224) * k + 59716) * k + 8920) * k + (-28280)) * k + (-22724)) * k + 3928) * k + (-4228))) * x + (((((((((-108)) * k + (-272)) * k + (-1284)) * k + (-2680)) * k + (-3240)) * k + (-2796)) * k + (-1624)) * k + (-508))) * x + ((((((((79) * k + 732) * k + (-1267)) * k + (-370)) * k + (-70)) * k + (-57)) * k + (-466)) * k + 251)) * x + ((((((((784) * k + 96) * k + (-784)) * k + 320) * k + 1120) * k + 528) * k + 32) * k + 112)) * x + ((((((((330) * k + (-1440)) * k + 940) * k + 390) * k + (-430)) * k + (-980)) * k + 200) * k + (-130)) := by
    linear_combination ((4)) * s5 + ((1)) * s7 + ((2)) * s8
  have s10 := b12hT_mul (d3 := (5 : S)) (e := (2 ^ 2 * 5 : S))
    (Y3 := (((((((((-12)) * k + 19) * k + (-84)) * k + 290) * k + (-420)) * k + 261) * k + (-42)) * k + 12))
    (q := (((((((4) * k + 0) * k + 9) * k + (-43)) * k + (-59)) * k + 291) * k + (-231)))
    ((hu2.pow 2).mul hu5) (by norm_num) hH_l2 hH_l2 hP8 (by ring)
  have s11 := b12hT_mul (d3 := (2 ^ 10 * 5 : S)) (e := (2 ^ 4 * 5 : S))
    (Y3 := (((((((((((((((-4806)) * k + (-102568)) * k + (-315602)) * k + (-1052060)) * k + (-978100)) * k + (-408902)) * k + (-22636)) * k + (-60014))) * x + (((((((((-11066)) * k + (-61784)) * k + (-209342)) * k + (-444180)) * k + (-359420)) * k + (-132682)) * k + (-12868)) * k + (-19954))) * x + (((((((((-6437)) * k + (-10051)) * k + (-41974)) * k + 4070) * k + 32660) * k + 22771) * k + (-2817)) * k + 3302)) * x + (((((((((-2308)) * k + 11208) * k + (-14932)) * k + (-1960)) * k + 11640) * k + 12924) * k + (-2224)) * k + 1876)) * x + ((((((((5750) * k + 17400) * k + (-19550)) * k + (-1100)) * k + 19200) * k + 17350) * k + (-2400)) * k + 2550)) * x + ((((((((5090) * k + (-2790)) * k + (-2345)) * k + 3000) * k + 5100) * k + 430) * k + 395) * k + 160)) * x + (0))
    (q := ((((((((((((((-276668)) * k + (-562940)) * k + (-2088528)) * k + 988056) * k + 5646768) * k + 7434388) * k + 4712332)) * x + ((((((((-76548)) * k + (-132868)) * k + (-477984)) * k + 690392) * k + 2407168) * k + 2742204) * k + 1501092)) * x + ((((((((-1943)) * k + (-26943)) * k + 70016) * k + 70258) * k + (-7632)) * k + (-127023)) * k + (-269049))) * x + ((((((((-33092)) * k + (-10052)) * k + 88992) * k + 64064) * k + (-7144)) * k + 596) * k + (-142708))) * x + ((((((((-22938)) * k + 62014) * k + (-1878)) * k + (-39204)) * k + 5578) * k + 16038) * k + (-204490))) * x + ((((((((-3960)) * k + 18600) * k + (-10440)) * k + (-20480)) * k + 5000) * k + (-40920)) * k + (-15400))) * x + (0))
    ((hu2.pow 4).mul hu5) (by norm_num) hH_N2 s9 hP8 (by ring)
  have s12 := b12hT_mul (d3 := (2 ^ 13 * 5 : S)) (e := (2 ^ 2 * 5 : S))
    (Y3 := ((((((((((((((((-38448)) * k + (-820544)) * k + (-2524816)) * k + (-8416480)) * k + (-7824800)) * k + (-3271216)) * k + (-181088)) * k + (-480112))) * x + (((((((((-104516)) * k + (-526384)) * k + (-1807596)) * k + (-3547080)) * k + (-2774360)) * k + (-987492)) * k + (-108008)) * k + (-149492))) * x + (((((((((-64592)) * k + (-90416)) * k + (-389984)) * k + 42720) * k + 308160) * k + 213936) * k + (-29072)) * k + 30432)) * x + (((((((((-17375)) * k + 237590) * k + (-242495)) * k + (-41990)) * k + 195010) * k + 224745) * k + (-39740)) * k + 32735)) * x + ((((((((240360) * k + 344480) * k + (-503080)) * k + 34000) * k + 549200) * k + 410920) * k + (-47440)) * k + 62440)) * x + ((((((((299120) * k + (-695720)) * k + 302440) * k + 296000) * k + (-45200)) * k + (-407760)) * k + 96360) * k + (-51320))) * x + (((((((((-49470)) * k + (-620460)) * k + 558210) * k + 119400) * k + (-467850)) * k + (-533340)) * k + 85830) * k + (-75680))) * x + (0))
    (q := ((((((((((((((-72090)) * k + (-1514490)) * k + (-4254832)) * k + (-14935284)) * k + (-11846416)) * k + (-7594330)) * k + 457354)) * x + ((((((((-165990)) * k + (-871430)) * k + (-2908672)) * k + (-6081676)) * k + (-4633024)) * k + (-2382118)) * k + 139174)) * x + ((((((((-96555)) * k + (-118580)) * k + (-624414)) * k + 181252) * k + 255008) * k + 541365) * k + (-390862))) * x + ((((((((-34620)) * k + 179660) * k + (-296176)) * k + 116792) * k + 152736) * k + (-9532)) * k + (-861436))) * x + (((((((86250) * k + 232250) * k + (-340000)) * k + 220300) * k + 111100) * k + (-456650)) * k + 1023950)) * x + (((((((76350) * k + (-67300)) * k + 14405) * k + 52465) * k + (-49815)) * k + (-186705)) * k + 1511840)) * x + (0))
    ((hu2.pow 2).mul hu5) (by norm_num) hH_D2 s11 hP8 (by ring)
  have s13 := b12hT_mul (d3 := (2 ^ 12 * 5 : S)) (e := (2 * 5 : S))
    (Y3 := (((((((((((((((53984) * k + 113792) * k + 477728) * k + 71360) * k + (-226240)) * k + (-181792)) * k + 31424) * k + (-33824))) * x + ((((((((21448) * k + 45152) * k + 187096) * k + 3920) * k + (-132240)) * k + (-110904)) * k + (-6256)) * k + (-18648))) * x + ((((((((1264) * k + 13632) * k + (-24112)) * k + (-13600)) * k + (-8800)) * k + (-4752)) * k + (-9376)) * k + 4016)) * x + ((((((((32980) * k + (-8780)) * k + (-21280)) * k + 13480) * k + 34880) * k + 12020) * k + 3180) * k + 3040)) * x + ((((((((19360) * k + (-269920)) * k + 208720) * k + 65200) * k + (-145200)) * k + (-208880)) * k + 37760) * k + (-28960))) * x + (((((((((-118400)) * k + (-244600)) * k + 318280) * k + (-13200)) * k + (-307000)) * k + (-263200)) * k + 34000) * k + (-38840))) * x + (((((((((-74310)) * k + 99670) * k + (-18495)) * k + (-54400)) * k + (-30600)) * k + 31530) * k + (-11235)) * k + 3360)) * x + (0))
    (q := ((((((((((((((461376) * k + 8654640) * k + 6052816) * k + 47396368) * k + (-104924176)) * k + 12254304) * k + (-5423104))) * x + (((((((1254192) * k + 3076612) * k + 8613244) * k + 757068) * k + (-30532268)) * k + 3437704) * k + (-1607424))) * x + (((((((775104) * k + (-917360)) * k + 3879264) * k + (-11091088)) * k + 8295136) * k + (-1208224)) * k + 325024)) * x + (((((((208500) * k + (-3389705)) * k + 10813855) * k + (-14726255)) * k + 8731585) * k + (-1521130)) * k + 362420)) * x + ((((((((-2884320)) * k + 3317400) * k + 9264680) * k + (-21875160)) * k + 15506520) * k + (-2530480)) * k + 1038880)) * x + ((((((((-3589440)) * k + 17621360) * k + (-34469320)) * k + 33373360) * k + (-15366360)) * k + 2744320) * k + (-227440))) * x + (((((((593640) * k + 5911950) * k + (-24399210)) * k + 34116570) * k + (-20101290)) * k + 3379110) * k + (-941760))) * x + (0))
    (hu2.mul hu5) (by norm_num) s10 s12 hP8 (by ring)
  have key : (2 ^ 12 * 5 : S) * (((x ^ 3 + a * x ^ 2 + b * x) * W2 ^ 2) - (l2 ^ 2 * D2 * (N2 ^ 3 + ap * N2 ^ 2 * D2 + bp * N2 * D2 ^ 2))) = 0 := by
    linear_combination ((1)) * s3 + (((-1))) * s13
  exact sub_eq_zero.mp (((hu2.pow 12).mul hu5).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_D1b {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b ap bp l2 : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (N2 D2 W2 : Polynomial R) (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_W2 : (2 ^ 6 * 5 : Polynomial R) * W2 = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2) :
    (X ^ 3 + C a * X ^ 2 + C b * X) * W2 ^ 2 = C l2 ^ 2 * D2 * (N2 ^ 3 + C ap * N2 ^ 2 * D2 + C bp * N2 * D2 ^ 2) := by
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
  have hc_a := congrArg Polynomial.C h_a
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_a
  have hc_b := congrArg Polynomial.C h_b
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_b
  have hc_ap := congrArg Polynomial.C h_ap
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_ap
  have hc_bp := congrArg Polynomial.C h_bp
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_bp
  have hc_l2 := congrArg Polynomial.C h_l2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at hc_l2
  have hg := b12hT_D1b_gen (C k) X (C a) (C b) (C ap) (C bp) (C l2) N2 D2 W2 (by linear_combination hkk) hu2 hu3 hu5 (by linear_combination hc_a) (by linear_combination hc_b) (by linear_combination hc_ap) (by linear_combination hc_bp) (by linear_combination hc_l2) (by linear_combination h_N2) (by linear_combination h_D2) (by linear_combination h_W2)
  linear_combination hg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_D2a {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N1 D1 U1 V1 : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2) (h_D1 : (1 : Polynomial R) * D1 = X) (h_U1 : (2 ^ 3 * 5 ^ 2 : Polynomial R) * U1 = -(2761) + 20286 * C k + 20287 * C k ^ 2 - 2510 * C k ^ 3 - 18570 * C k ^ 4 + 18137 * C k ^ 5 + 2668 * C k ^ 6 + 2631 * C k ^ 7) (h_V1 : (2 ^ 3 * 5 ^ 2 : Polynomial R) * V1 = -(638) + 4332 * C k + 3818 * C k ^ 2 - 1780 * C k ^ 3 - 4780 * C k ^ 4 + 3566 * C k ^ 5 + 496 * C k ^ 6 + 554 * C k ^ 7 + 3711 * X + 5814 * C k * X + 6763 * C k ^ 2 * X + 5610 * C k ^ 3 * X + 5470 * C k ^ 4 * X - 287 * C k ^ 5 * X + 132 * C k ^ 6 * X - 181 * C k ^ 7 * X) :
    U1 * N1 + V1 * D1 = 1 := by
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
  have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 5) : Polynomial R) * ((U1 * N1 + V1 * D1) - (1)) = 0 := by
    linear_combination (64000 * ((N1) * (1))) * h_U1 + (320 * ((200 * D1) * (1))) * h_V1 + (1 * ((-(552200) + 4057200 * C k + 4057400 * C k ^ 2 - 502000 * C k ^ 3 - 3714000 * C k ^ 4 + 3627400 * C k ^ 5 + 533600 * C k ^ 6 + 526200 * C k ^ 7) * (1))) * h_N1 + (1 * ((-(40832000) + 277248000 * C k + 244352000 * C k ^ 2 - 113920000 * C k ^ 3 - 305920000 * C k ^ 4 + 228224000 * C k ^ 5 + 31744000 * C k ^ 6 + 35456000 * C k ^ 7 + 237504000 * X + 372096000 * C k * X + 432832000 * C k ^ 2 * X + 359040000 * C k ^ 3 * X + 350080000 * C k ^ 4 * X - 18368000 * C k ^ 5 * X + 8448000 * C k ^ 6 * X - 11584000 * C k ^ 7 * X) * (1))) * h_D1 + (-(15561000) + 21291000 * C k + 9462000 * C k ^ 2 - 23922000 * C k ^ 3 + 5299000 * C k ^ 4 + 2631000 * C k ^ 5 - 9908800 * X + 40136000 * C k * X + 82459200 * C k ^ 2 * X + 21284800 * C k ^ 3 * X + 16838400 * C k ^ 4 * X + 303768000 * X ^ 2 - 31880000 * C k * X ^ 2 - 523168000 * C k ^ 2 * X ^ 2 - 385072000 * C k ^ 3 * X ^ 2 + 435584000 * C k ^ 4 * X ^ 2 + 85080000 * C k ^ 5 * X ^ 2 + 63144000 * C k ^ 6 * X ^ 2) * hkk
  exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_D2b {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N2 D2 U2 V2 : Polynomial R) (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_U2 : (5 : Polynomial R) * U2 = -(35) - 536 * C k - 382 * C k ^ 2 + 140 * C k ^ 3 + 253 * C k ^ 4 - 412 * C k ^ 5 - 76 * C k ^ 6 - 56 * C k ^ 7) (h_V2 : (5 ^ 2 : Polynomial R) * V2 = -(28) - 218 * C k - 412 * C k ^ 2 - 420 * C k ^ 3 - 120 * C k ^ 4 - 4 * C k ^ 5 + 6 * C k ^ 6 + 4 * C k ^ 7 + 335 * X - 590 * C k * X - 1455 * C k ^ 2 * X - 1100 * C k ^ 3 * X + 285 * C k ^ 4 * X - 310 * C k ^ 5 * X - 5 * C k ^ 6 * X - 40 * C k ^ 7 * X) :
    U2 * N2 + V2 * D2 = 1 := by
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
  have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 5) : Polynomial R) * ((U2 * N2 + V2 * D2) - (1)) = 0 := by
    linear_combination (640000 * ((N2) * (1))) * h_U2 + (25600 * ((5 * D2) * (1))) * h_V2 + (160 * ((-(875) - 13400 * C k - 9550 * C k ^ 2 + 3500 * C k ^ 3 + 6325 * C k ^ 4 - 10300 * C k ^ 5 - 1900 * C k ^ 6 - 1400 * C k ^ 7) * (1))) * h_N2 + (1 * ((-(22400) - 174400 * C k - 329600 * C k ^ 2 - 336000 * C k ^ 3 - 96000 * C k ^ 4 - 3200 * C k ^ 5 + 4800 * C k ^ 6 + 3200 * C k ^ 7 + 268000 * X - 472000 * C k * X - 1164000 * C k ^ 2 * X - 880000 * C k ^ 3 * X + 228000 * C k ^ 4 * X - 248000 * C k ^ 5 * X - 4000 * C k ^ 6 * X - 32000 * C k ^ 7 * X) * (1))) * h_D2 + (-(2953600) - 4171200 * C k - 4622400 * C k ^ 2 - 1380800 * C k ^ 3 - 49600 * C k ^ 4 + 56000 * C k ^ 5 + 48000 * C k ^ 6 - 9332000 * X - 35164000 * C k * X - 73128000 * C k ^ 2 * X - 26552000 * C k ^ 3 * X + 10156000 * C k ^ 4 * X + 2852000 * C k ^ 5 * X + 2208000 * C k ^ 6 * X + 39940000 * X ^ 2 - 53164000 * C k * X ^ 2 - 139668000 * C k ^ 2 * X ^ 2 - 77524000 * C k ^ 3 * X ^ 2 + 56128000 * C k ^ 4 * X ^ 2 + 11792000 * C k ^ 5 * X ^ 2 + 9184000 * C k ^ 6 * X ^ 2) * hkk
  exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dtate {R : Type*} [CommRing R] (k : R)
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
      linear_combination (256 * ((4) * (1))) * h_a + (64 * ((-(384)) * (1))) * h_c + (1 * ((-(128)) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (6144) * (1))) * h_t + (33664 - 13440 * k - 39936 * k ^ 2 + 46336 * k ^ 3 - 20992 * k ^ 4 + 640 * k ^ 5 - 3200 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 13).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 14 * 3 ^ 0 * 5 ^ 0) : R) * ((4 * b) - (12 * c ^ 2 + 2 * (t ^ 2 - 6 * t + 1) * c + 2 * -(t * (1 - t)))) = 0 := by
      linear_combination (1024 * ((4) * (1))) * h_b + (64 * ((-(192)) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(128) + 768 * t - 128 * t ^ 2) * (1))) * h_c + (1 * ((-(384) - 256 * k + 128 * k ^ 2) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(2048) + 12288 * k - 6144 * k ^ 2) * (1))) * h_t + (-(78208) + 95616 * k - 180352 * k ^ 2 + 72576 * k ^ 3 + 69632 * k ^ 4 - 86400 * k ^ 5 + 12672 * k ^ 6 - 7040 * k ^ 7 + 3200 * k ^ 8) * hk
    exact sub_eq_zero.mp ((((hu2.pow 14).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 0) : R) * ((4 * c ^ 3 + (t ^ 2 - 6 * t + 1) * c ^ 2 + 2 * -(t * (1 - t)) * c + t ^ 2) - (0)) = 0 := by
      linear_combination (64 * ((4) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (4 - 24 * t + 4 * t ^ 2) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(32 * t) + 32 * t ^ 2) * (1))) * h_c + (1 * ((36 + 48 * k - 8 * k ^ 2 - 16 * k ^ 3 + 4 * k ^ 4) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (64 + 256 * k - 896 * k ^ 2 + 768 * k ^ 3 - 192 * k ^ 4) * (1))) * h_t + (1316 - 1132 * k + 8488 * k ^ 2 + 7456 * k ^ 3 - 16700 * k ^ 4 + 6016 * k ^ 5 + 6388 * k ^ 6 - 2832 * k ^ 7 + 536 * k ^ 8 - 420 * k ^ 9 + 100 * k ^ 10) * hk
    exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dtatep {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (ap bp cp tp : R) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) :
    4 * ap = 12 * cp + (tp ^ 2 - 6 * tp + 1) ∧
    4 * bp = 12 * cp ^ 2 + 2 * (tp ^ 2 - 6 * tp + 1) * cp + 2 * -(tp * (1 - tp)) ∧
    4 * cp ^ 3 + (tp ^ 2 - 6 * tp + 1) * cp ^ 2 + 2 * -(tp * (1 - tp)) * cp + tp ^ 2 = 0 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  refine ⟨?_, ?_, ?_⟩
  · have key : ((2 ^ 13 * 3 ^ 0 * 5 ^ 2) : R) * ((4 * ap) - (12 * cp + (tp ^ 2 - 6 * tp + 1))) = 0 := by
      linear_combination (1280 * ((4) * (1))) * h_ap + (64 * ((-(1920)) * (1))) * h_cp + (1 * ((-(3200)) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp)) + (153600) * (1))) * h_tp + (22400 - 28800 * k - 51200 * k ^ 2 - 44800 * k ^ 3 - 38400 * k ^ 4 - 9600 * k ^ 5 - 3200 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 13).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 14 * 3 ^ 0 * 5 ^ 3) : R) * ((4 * bp) - (12 * cp ^ 2 + 2 * (tp ^ 2 - 6 * tp + 1) * cp + 2 * -(tp * (1 - tp)))) = 0 := by
      linear_combination (25600 * ((4) * (1))) * h_bp + (64 * ((-(960)) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (-(3200) + 19200 * tp - 3200 * tp ^ 2) * (1))) * h_cp + (1 * ((-(67200) + 32000 * k ^ 2 + 64000 * k ^ 3 + 16000 * k ^ 4 + 6400 * k ^ 5) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp)) + (665600 - 1536000 * k ^ 2 - 3072000 * k ^ 3 - 768000 * k ^ 4 - 307200 * k ^ 5) * (1))) * h_tp + (-(1920640) - 179840 * k + 67840 * k ^ 2 - 665600 * k ^ 3 + 323200 * k ^ 4 + 1369600 * k ^ 5 + 1526400 * k ^ 6 + 1190400 * k ^ 7 + 505600 * k ^ 8 + 188800 * k ^ 9 + 35200 * k ^ 10 + 6400 * k ^ 11) * hk
    exact sub_eq_zero.mp ((((hu2.pow 14).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 3) : R) * ((4 * cp ^ 3 + (tp ^ 2 - 6 * tp + 1) * cp ^ 2 + 2 * -(tp * (1 - tp)) * cp + tp ^ 2) - (0)) = 0 := by
      linear_combination (64 * ((4) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) ^ 2 + (20 * cp) * (1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp) ^ 2) + (20 - 120 * tp + 20 * tp ^ 2) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (-(800 * tp) + 800 * tp ^ 2) * (1))) * h_cp + (1 * ((7600 + 900 * k - 16700 * k ^ 2 - 27500 * k ^ 3 - 5000 * k ^ 4 + 14300 * k ^ 5 + 3700 * k ^ 6 + 1900 * k ^ 7) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp)) + (51200 - 43200 * k + 481600 * k ^ 2 + 680000 * k ^ 3 + 80000 * k ^ 4 - 750400 * k ^ 5 - 177600 * k ^ 6 - 91200 * k ^ 7) * (1))) * h_tp + (60336 - 468480 * tp + 78080 * tp ^ 2 + 18036 * k - 122880 * tp * k + 20480 * tp ^ 2 * k - 39096 * k ^ 2 - 30720 * tp * k ^ 2 + 5120 * tp ^ 2 * k ^ 2 - 93160 * k ^ 3 - 173180 * k ^ 4 - 753492 * k ^ 5 - 520012 * k ^ 6 - 202448 * k ^ 7 + 117300 * k ^ 8 + 211300 * k ^ 9 + 108900 * k ^ 10 + 48200 * k ^ 11 + 9400 * k ^ 12 + 1900 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dunits {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (ap bp l1 l2 bpinv abpinv l1inv l2inv minv : R) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) (h_bpinv : 2 ^ 3 * 5 * bpinv = -(693) + 15548 * k + 12517 * k ^ 2 - 3254 * k ^ 3 - 10222 * k ^ 4 + 12501 * k ^ 5 + 2086 * k ^ 6 + 1757 * k ^ 7) (h_abpinv : 2 ^ 4 * 5 * abpinv = 414 - 217 * k + 421 * k ^ 2 - 2630 * k ^ 3 + 2768 * k ^ 4 - 1125 * k ^ 5 + 61 * k ^ 6 - 172 * k ^ 7) (h_l1inv : 2 ^ 3 * l1inv = 3 + 12 * k + 9 * k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7) (h_l2inv : 2 ^ 4 * 5 * l2inv = -(29) + 104 * k + 153 * k ^ 2 + 50 * k ^ 3 - 110 * k ^ 4 + 53 * k ^ 5 + 2 * k ^ 6 + 9 * k ^ 7) (h_minv : 2 * 5 ^ 2 * minv = -(5193) - 6516 * k + 7101 * k ^ 2 + 18290 * k ^ 3 + 6090 * k ^ 4 - 4959 * k ^ 5 - 1338 * k ^ 6 - 827 * k ^ 7)
    (N1 D1 N2 D2 : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2) (h_D1 : (1 : Polynomial R) * D1 = X) (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) :
    bp * bpinv = 1 ∧
    (ap ^ 2 - 4 * bp) * abpinv = 1 ∧
    l1 * l1inv = 1 ∧
    l2 * l2inv = 1 ∧
    (Polynomial.eval 0 N2 * Polynomial.eval 0 D1 - Polynomial.eval 0 N1 * Polynomial.eval 0 D2) * minv = 1 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have he_e0N1 := congrArg (Polynomial.eval (0)) h_N1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e0N1
  have he_e0D1 := congrArg (Polynomial.eval (0)) h_D1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e0D1
  have he_e0N2 := congrArg (Polynomial.eval (0)) h_N2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e0N2
  have he_e0D2 := congrArg (Polynomial.eval (0)) h_D2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e0D2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 7 * 3 ^ 0 * 5 ^ 2) : R) * ((bp * bpinv) - (1)) = 0 := by
      linear_combination (80 * ((bp) * (1))) * h_bpinv + (1 * ((-(693) + 15548 * k + 12517 * k ^ 2 - 3254 * k ^ 3 - 10222 * k ^ 4 + 12501 * k ^ 5 + 2086 * k ^ 6 + 1757 * k ^ 7) * (1))) * h_bp + (12046 - 341791 * k - 339458 * k ^ 2 + 182141 * k ^ 3 + 600003 * k ^ 4 + 154490 * k ^ 5 + 65009 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 7).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 18 * 3 ^ 0 * 5 ^ 4) : R) * (((ap ^ 2 - 4 * bp) * abpinv) - (1)) = 0 := by
      linear_combination (2048000 * ((ap ^ 2 - 4 * bp) * (1))) * h_abpinv + (80 * ((414 - 217 * k + 421 * k ^ 2 - 2630 * k ^ 3 + 2768 * k ^ 4 - 1125 * k ^ 5 + 61 * k ^ 6 - 172 * k ^ 7) * ((39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) + (160 * ap)))) * h_ap + (1 * ((-(42393600) + 22220800 * k - 43110400 * k ^ 2 + 269312000 * k ^ 3 - 283443200 * k ^ 4 + 115200000 * k ^ 5 - 6246400 * k ^ 6 + 17612800 * k ^ 7) * (1))) * h_bp + (819194720 - 442592240 * k + 716883200 * k ^ 2 - 5377148560 * k ^ 3 + 5102618560 * k ^ 4 - 442810960 * k ^ 5 - 1199319760 * k ^ 6 - 222043280 * k ^ 7 + 321134160 * k ^ 8 + 151837760 * k ^ 9 + 72307600 * k ^ 10 - 20621600 * k ^ 11 - 4062000 * k ^ 12 - 3096000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 18).mul (hu3.pow 0)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 5 * 3 ^ 0 * 5 ^ 0) : R) * ((l1 * l1inv) - (1)) = 0 := by
      linear_combination (4 * ((l1) * (1))) * h_l1inv + (1 * ((3 + 12 * k + 9 * k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7) * (1))) * h_l1 + (-(23) - 26 * k - 18 * k ^ 2 + 16 * k ^ 3 - 32 * k ^ 4 - 5 * k ^ 5 - 4 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 5).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 5 * 3 ^ 0 * 5 ^ 2) : R) * ((l2 * l2inv) - (1)) = 0 := by
      linear_combination (10 * ((l2) * (1))) * h_l2inv + (1 * ((-(29) + 104 * k + 153 * k ^ 2 + 50 * k ^ 3 - 110 * k ^ 4 + 53 * k ^ 5 + 2 * k ^ 6 + 9 * k ^ 7) * (1))) * h_l2 + (-(887) + 962 * k - 28 * k ^ 2 - 236 * k ^ 3 + 68 * k ^ 4 - 5 * k ^ 5 + 18 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 5).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 17 * 3 ^ 0 * 5 ^ 5) : R) * (((Polynomial.eval 0 N2 * Polynomial.eval 0 D1 - Polynomial.eval 0 N1 * Polynomial.eval 0 D2) * minv) - (1)) = 0 := by
      linear_combination (8192000 * ((Polynomial.eval (0) N2 * Polynomial.eval (0) D1 - Polynomial.eval (0) N1 * Polynomial.eval (0) D2) * (1))) * h_minv + (51200 * ((-(5193 * Polynomial.eval (0) D1) - 6516 * Polynomial.eval (0) D1 * k + 7101 * Polynomial.eval (0) D1 * k ^ 2 + 18290 * Polynomial.eval (0) D1 * k ^ 3 + 6090 * Polynomial.eval (0) D1 * k ^ 4 - 4959 * Polynomial.eval (0) D1 * k ^ 5 - 1338 * Polynomial.eval (0) D1 * k ^ 6 - 827 * Polynomial.eval (0) D1 * k ^ 7) * (1))) * he_e0N2 + (160 * ((830880 * Polynomial.eval (0) D2 + 1042560 * Polynomial.eval (0) D2 * k - 1136160 * Polynomial.eval (0) D2 * k ^ 2 - 2926400 * Polynomial.eval (0) D2 * k ^ 3 - 974400 * Polynomial.eval (0) D2 * k ^ 4 + 793440 * Polynomial.eval (0) D2 * k ^ 5 + 214080 * Polynomial.eval (0) D2 * k ^ 6 + 132320 * Polynomial.eval (0) D2 * k ^ 7) * (1))) * he_e0N1 + (1 * ((-(2867200) - 22323200 * k - 42188800 * k ^ 2 - 43008000 * k ^ 3 - 12288000 * k ^ 4 - 409600 * k ^ 5 + 614400 * k ^ 6 + 409600 * k ^ 7) * (1))) * he_e0D2 + (-(378060800) + 1123456000 * Polynomial.eval (0) D2 - 533913600 * k + 1540992000 * Polynomial.eval (0) D2 * k - 591667200 * k ^ 2 - 833280000 * Polynomial.eval (0) D2 * k ^ 2 - 176742400 * k ^ 3 - 993536000 * Polynomial.eval (0) D2 * k ^ 3 - 6348800 * k ^ 4 + 277120000 * Polynomial.eval (0) D2 * k ^ 4 + 7168000 * k ^ 5 + 105856000 * Polynomial.eval (0) D2 * k ^ 5 + 6144000 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 17).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dl12 {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (l1 l2 l12inv : R) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) (h_l12inv : 2 ^ 3 * 3 * 5 * l12inv = 59 + 16 * k - 63 * k ^ 2 - 30 * k ^ 3 + 130 * k ^ 4 + 37 * k ^ 5 + 18 * k ^ 6 + k ^ 7) :
    (l1 - l2) * l12inv = 1 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have key : ((2 ^ 6 * 3 ^ 1 * 5 ^ 2) : R) * (((l1 - l2) * l12inv) - (1)) = 0 := by
    linear_combination (40 * ((l1 - l2) * (1))) * h_l12inv + (10 * ((59 + 16 * k - 63 * k ^ 2 - 30 * k ^ 3 + 130 * k ^ 4 + 37 * k ^ 5 + 18 * k ^ 6 + k ^ 7) * (1))) * h_l1 + (1 * ((-(236) - 64 * k + 252 * k ^ 2 + 120 * k ^ 3 - 520 * k ^ 4 - 148 * k ^ 5 - 72 * k ^ 6 - 4 * k ^ 7) * (1))) * h_l2 + (-(3738) + 1388 * k + 5548 * k ^ 2 - 5064 * k ^ 3 - 1168 * k ^ 4 - 830 * k ^ 5 - 48 * k ^ 6) * hk
  exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 1)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dspec5 {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b ap bp c t cp tp l1 l2 gB5 g25 lT5 lS5 : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_c : 2 ^ 2 * c = -(1) + 2 * k - k ^ 2) (h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) (h_gB5 : 2 ^ 3 * gB5 = -(3) - 4 * k + 11 * k ^ 2 - 2 * k ^ 3 - 42 * k ^ 4 - 53 * k ^ 5 - 14 * k ^ 6 - 5 * k ^ 7) (h_g25 : 2 ^ 3 * g25 = -(5) + 14 * k - 33 * k ^ 2 + 18 * k ^ 3 + 158 * k ^ 4 + 237 * k ^ 5 + 60 * k ^ 6 + 23 * k ^ 7) (h_lT5 : 2 ^ 2 * lT5 = 14 + k - 7 * k ^ 2 - 8 * k ^ 3 + 2 * k ^ 4 - 26 * k ^ 5 - 5 * k ^ 6 - 3 * k ^ 7) (h_lS5 : 2 ^ 2 * lS5 = 17 + 5 * k - 18 * k ^ 2 - 6 * k ^ 3 + 44 * k ^ 4 + 27 * k ^ 5 + 9 * k ^ 6 + 2 * k ^ 7)
    (N1 D1 W1 N2 D2 W2 Zm Nm Wm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2) (h_D1 : (1 : Polynomial R) * D1 = X) (h_W1 : (2 ^ 6 : Polynomial R) * W1 = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2) (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_W2 : (2 ^ 6 * 5 : Polynomial R) * W2 = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2) (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3) (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) (h_Wm : (2 ^ 8 * 3 ^ 2 * 5 : Polynomial R) * Wm = -(1800) + 2850 * C k - 12750 * C k ^ 2 - 9765 * C k ^ 3 + 23520 * C k ^ 4 - 17460 * C k ^ 5 + 3030 * C k ^ 6 - 2265 * C k ^ 7 - 1024 * X + 1776 * C k * X - 8336 * C k ^ 2 * X + 2480 * C k ^ 3 * X - 1120 * C k ^ 4 * X + 1168 * C k ^ 5 * X - 1552 * C k ^ 6 * X - 1328 * C k ^ 7 * X + 288 * X ^ 2 + 1152 * C k * X ^ 2 + 7584 * C k ^ 2 * X ^ 2 + 3840 * C k ^ 3 * X ^ 2 - 12000 * C k ^ 4 * X ^ 2 + 8064 * C k ^ 5 * X ^ 2 - 864 * C k ^ 6 * X ^ 2 + 1152 * C k ^ 7 * X ^ 2 + 1920 * X ^ 3 + 5632 * C k * X ^ 3 + 3968 * C k ^ 2 * X ^ 3 - 1280 * C k ^ 3 * X ^ 3 - 2560 * C k ^ 4 * X ^ 3 + 1920 * C k ^ 5 * X ^ 3 + 256 * C k ^ 6 * X ^ 3 + 384 * C k ^ 7 * X ^ 3 + 3744 * X ^ 4 - 384 * C k * X ^ 4 - 288 * C k ^ 2 * X ^ 4 - 2880 * C k ^ 3 * X ^ 4 - 6720 * C k ^ 4 * X ^ 4 - 17568 * C k ^ 5 * X ^ 4 - 4032 * C k ^ 6 * X ^ 4 - 1824 * C k ^ 7 * X ^ 4) :
    ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 ^ 2 = (-cp) ^ 3 + ap * (-cp) ^ 2 + bp * (-cp) ∧
    2 * ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 * lT5 = 3 * (-cp) ^ 2 + 2 * ap * (-cp) + bp ∧
    (tp - cp) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lT5 ^ 2 - ap - 2 * (-cp) ∧
    g25 = -(lT5 * ((tp - cp) - (-cp)) + gB5) ∧
    lS5 * ((tp - cp) - (-cp)) = g25 - gB5 ∧
    (tp - cp) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lS5 ^ 2 - ap - (-cp) - (tp - cp) ∧
    Polynomial.eval (-c) N1 = (-cp) * Polynomial.eval (-c) D1 ∧
    Polynomial.eval (-c) W1 = gB5 * l1 * Polynomial.eval (-c) D1 ^ 2 ∧
    Polynomial.eval (-c) N2 = (-cp) * Polynomial.eval (-c) D2 ∧
    Polynomial.eval (-c) W2 = -gB5 * l2 * Polynomial.eval (-c) D2 ^ 2 ∧
    Polynomial.eval (-c) Zm = (tp - cp) * Polynomial.eval (-c) Nm ∧
    Polynomial.eval (-c) Wm = g25 * (l1 - l2) * Polynomial.eval (-c) Nm ^ 2 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have he_e5N1 := congrArg (Polynomial.eval ((-c))) h_N1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5N1
  have he_e5D1 := congrArg (Polynomial.eval ((-c))) h_D1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5D1
  have he_e5W1 := congrArg (Polynomial.eval ((-c))) h_W1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5W1
  have he_e5N2 := congrArg (Polynomial.eval ((-c))) h_N2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5N2
  have he_e5D2 := congrArg (Polynomial.eval ((-c))) h_D2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5D2
  have he_e5W2 := congrArg (Polynomial.eval ((-c))) h_W2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5W2
  have he_e5Zm := congrArg (Polynomial.eval ((-c))) h_Zm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5Zm
  have he_e5Nm := congrArg (Polynomial.eval ((-c))) h_Nm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5Nm
  have he_e5Wm := congrArg (Polynomial.eval ((-c))) h_Wm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_e5Wm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 36 * 3 ^ 0 * 5 ^ 5) : R) * ((((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 ^ 2) - ((-cp) ^ 3 + ap * (-cp) ^ 2 + bp * (-cp))) = 0 := by
      linear_combination (3355443200000 * ((-(b * c) + a * c ^ 2 - c ^ 3) * ((-(3) - 4 * k + 11 * k ^ 2 - 2 * k ^ 3 - 42 * k ^ 4 - 53 * k ^ 5 - 14 * k ^ 6 - 5 * k ^ 7) + (8 * gB5)))) * h_gB5 + (104857600000 * ((344 * c ^ 2 - 800 * c ^ 2 * k + 1864 * c ^ 2 * k ^ 2 - 1072 * c ^ 2 * k ^ 3 - 9072 * c ^ 2 * k ^ 4 - 13720 * c ^ 2 * k ^ 5 - 3472 * c ^ 2 * k ^ 6 - 1336 * c ^ 2 * k ^ 7) * (1))) * h_a + (6553600000 * ((-(11008 * c) + 25600 * c * k - 59648 * c * k ^ 2 + 34304 * c * k ^ 3 + 290304 * c * k ^ 4 + 439040 * c * k ^ 5 + 111104 * c * k ^ 6 + 42752 * c * k ^ 7) * (1))) * h_b + (40960000 * ((-(32768 * cp ^ 2)) * (1))) * h_ap + (512000 * ((5242880 * cp) * (1))) * h_bp + (8000 * ((-(2254438400) + 5242880000 * k - 12215910400 * k ^ 2 + 7025459200 * k ^ 3 + 59454259200 * k ^ 4 + 89915392000 * k ^ 5 + 22754099200 * k ^ 6 + 8755609600 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (4508876800 - 8493465600 * k + 27262976000 * k ^ 2 - 1468006400 * k ^ 3 - 95210700800 * k ^ 4 - 156762112000 * k ^ 5 - 39531315200 * k ^ 6 - 15518924800 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(838860800) - 6291456000 * k ^ 2 - 11744051200 * k ^ 3 - 7549747200 * k ^ 4 + 4194304000 * k ^ 5 + 1258291200 * k ^ 6 + 838860800 * k ^ 7) * (1))) * h_c + (1 * ((26843545600) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) ^ 2 + (20 * cp) * (1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp) ^ 2) + (-(130862284800) + 33554432000 * k + 620756992000 * k ^ 2 + 1442840576000 * k ^ 3 + 570425344000 * k ^ 4 - 191260262400 * k ^ 5 - 67108864000 * k ^ 6 - 50331648000 * k ^ 7) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (-(2952790016000) + 2281701376000 * k - 18924699648000 * k ^ 2 - 23488102400000 * k ^ 3 + 6710886400000 * k ^ 4 + 44157632512000 * k ^ 5 + 10871635968000 * k ^ 6 + 4966055936000 * k ^ 7) * (1))) * h_cp + (57760599244800 + 1253258035200000 * c + 1124073472000000 * b * c + 1767479705600000 * c ^ 2 - 1124073472000000 * a * c ^ 2 + 1124073472000000 * c ^ 3 - 315733783347200 * k - 5350254182400000 * c * k - 1640811724800000 * b * c * k - 4762212761600000 * c ^ 2 * k + 1640811724800000 * a * c ^ 2 * k - 1640811724800000 * c ^ 3 * k + 676259377971200 * k ^ 2 + 15299143270400000 * c * k ^ 2 - 3087007744000000 * b * c * k ^ 2 + 14247211827200000 * c ^ 2 * k ^ 2 + 3087007744000000 * a * c ^ 2 * k ^ 2 - 3087007744000000 * c ^ 3 * k ^ 2 - 576045711360000 * k ^ 3 - 27012995481600000 * c * k ^ 3 - 2811861401600000 * b * c * k ^ 3 - 10856536473600000 * c ^ 2 * k ^ 3 + 2811861401600000 * a * c ^ 2 * k ^ 3 - 2811861401600000 * c ^ 3 * k ^ 3 + 309539635200000 * k ^ 4 + 603979776000000 * c * k ^ 4 - 1462973235200000 * b * c * k ^ 4 - 83003598438400000 * c ^ 2 * k ^ 4 + 1462973235200000 * a * c ^ 2 * k ^ 4 - 1462973235200000 * c ^ 3 * k ^ 4 - 85288655257600 * k ^ 5 - 2466250752000000 * c * k ^ 5 - 385875968000000 * b * c * k ^ 5 - 18648714444800000 * c ^ 2 * k ^ 5 + 385875968000000 * a * c ^ 2 * k ^ 5 - 385875968000000 * c ^ 3 * k ^ 5 - 11049474457600 * k ^ 6 + 560359014400000 * c * k ^ 6 - 83886080000000 * b * c * k ^ 6 - 9386013491200000 * c ^ 2 * k ^ 6 + 83886080000000 * a * c ^ 2 * k ^ 6 - 83886080000000 * c ^ 3 * k ^ 6 - 5123761766400 * k ^ 7 - 1073741824000 * k ^ 8 - 201326592000 * k ^ 9) * hk
    exact sub_eq_zero.mp ((((hu2.pow 36).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 33 * 3 ^ 0 * 5 ^ 4) : R) * ((2 * ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 * lT5) - (3 * (-cp) ^ 2 + 2 * ap * (-cp) + bp)) = 0 := by
      linear_combination (1342177280000 * ((-(2 * gB5 * b * c) + 2 * gB5 * a * c ^ 2 - 2 * gB5 * c ^ 3) * (1))) * h_lT5 + (167772160000 * ((-(28 * b * c) + 28 * a * c ^ 2 - 28 * c ^ 3 - 2 * b * c * k + 2 * a * c ^ 2 * k - 2 * c ^ 3 * k + 14 * b * c * k ^ 2 - 14 * a * c ^ 2 * k ^ 2 + 14 * c ^ 3 * k ^ 2 + 16 * b * c * k ^ 3 - 16 * a * c ^ 2 * k ^ 3 + 16 * c ^ 3 * k ^ 3 - 4 * b * c * k ^ 4 + 4 * a * c ^ 2 * k ^ 4 - 4 * c ^ 3 * k ^ 4 + 52 * b * c * k ^ 5 - 52 * a * c ^ 2 * k ^ 5 + 52 * c ^ 3 * k ^ 5 + 10 * b * c * k ^ 6 - 10 * a * c ^ 2 * k ^ 6 + 10 * c ^ 3 * k ^ 6 + 6 * b * c * k ^ 7 - 6 * a * c ^ 2 * k ^ 7 + 6 * c ^ 3 * k ^ 7) * (1))) * h_gB5 + (5242880000 * ((120 * c ^ 2 - 640 * c ^ 2 * k + 1544 * c ^ 2 * k ^ 2 - 752 * c ^ 2 * k ^ 3 - 7152 * c ^ 2 * k ^ 4 - 10488 * c ^ 2 * k ^ 5 - 2672 * c ^ 2 * k ^ 6 - 1016 * c ^ 2 * k ^ 7) * (1))) * h_a + (327680000 * ((-(3840 * c) + 20480 * c * k - 49408 * c * k ^ 2 + 24064 * c * k ^ 3 + 228864 * c * k ^ 4 + 335616 * c * k ^ 5 + 85504 * c * k ^ 6 + 32512 * c * k ^ 7) * (1))) * h_b + (2048000 * ((32768 * cp) * (1))) * h_ap + (25600 * ((-(2621440)) * (1))) * h_bp + (400 * ((-(786432000) + 4194304000 * k - 10118758400 * k ^ 2 + 4928307200 * k ^ 3 + 46871347200 * k ^ 4 + 68734156800 * k ^ 5 + 17511219200 * k ^ 6 + 6658457600 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (3303014400 - 11219763200 * k + 17353932800 * k ^ 2 + 104857600 * k ^ 3 - 70569164800 * k ^ 4 - 124098969600 * k ^ 5 - 31037849600 * k ^ 6 - 12425625600 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(1258291200) + 838860800 * k - 2936012800 * k ^ 2 - 9227468800 * k ^ 3 - 7130316800 * k ^ 4 + 4194304000 * k ^ 5 + 1258291200 * k ^ 6 + 838860800 * k ^ 7) * (1))) * h_c + (1 * ((-(40265318400)) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (130862284800 - 33554432000 * k - 620756992000 * k ^ 2 - 1442840576000 * k ^ 3 - 570425344000 * k ^ 4 + 191260262400 * k ^ 5 + 67108864000 * k ^ 6 + 50331648000 * k ^ 7) * (1))) * h_cp + (3706087014400 + 23404216320000 * c + 34225520640000 * b * c + 19755171840000 * c ^ 2 - 34225520640000 * a * c ^ 2 + 34225520640000 * c ^ 3 - 12148382105600 * k - 157454172160000 * c * k - 53351546880000 * b * c * k - 164290887680000 * c ^ 2 * k + 53351546880000 * a * c ^ 2 * k - 53351546880000 * c ^ 3 * k + 24248949145600 * k ^ 2 + 549202165760000 * c * k ^ 2 - 91268055040000 * b * c * k ^ 2 + 612703928320000 * c ^ 2 * k ^ 2 + 91268055040000 * a * c ^ 2 * k ^ 2 - 91268055040000 * c ^ 3 * k ^ 2 - 23668457472000 * k ^ 3 - 1023829606400000 * c * k ^ 3 - 95294586880000 * b * c * k ^ 3 - 491824087040000 * c ^ 2 * k ^ 3 + 95294586880000 * a * c ^ 2 * k ^ 3 - 95294586880000 * c ^ 3 * k ^ 3 + 11538530304000 * k ^ 4 + 19461570560000 * c * k ^ 4 - 67779952640000 * b * c * k ^ 4 - 3168377241600000 * c ^ 2 * k ^ 4 + 67779952640000 * a * c ^ 2 * k ^ 4 - 67779952640000 * c ^ 3 * k ^ 4 - 2663383040000 * k ^ 5 - 93113548800000 * c * k ^ 5 - 17448304640000 * b * c * k ^ 5 - 720203939840000 * c ^ 2 * k ^ 5 + 17448304640000 * a * c ^ 2 * k ^ 5 - 17448304640000 * c ^ 3 * k ^ 5 + 21307064320000 * c * k ^ 6 - 5033164800000 * b * c * k ^ 6 - 356893327360000 * c ^ 2 * k ^ 6 + 5033164800000 * a * c ^ 2 * k ^ 6 - 5033164800000 * c ^ 3 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 33).mul (hu3.pow 0)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 29 * 3 ^ 0 * 5 ^ 2) : R) * (((tp - cp)) - (((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lT5 ^ 2 - ap - 2 * (-cp))) = 0 := by
      linear_combination (838860800 * ((b * c - a * c ^ 2 + c ^ 3) * ((14 + k - 7 * k ^ 2 - 8 * k ^ 3 + 2 * k ^ 4 - 26 * k ^ 5 - 5 * k ^ 6 - 3 * k ^ 7) + (4 * lT5)))) * h_lT5 + (26214400 * ((-(248 * c ^ 2) + 84 * c ^ 2 * k - 124 * c ^ 2 * k ^ 2 + 256 * c ^ 2 * k ^ 3 + 1096 * c ^ 2 * k ^ 4 + 2104 * c ^ 2 * k ^ 5 + 508 * c ^ 2 * k ^ 6 + 212 * c ^ 2 * k ^ 7) * (1))) * h_a + (1638400 * ((7936 * c - 2688 * c * k + 3968 * c * k ^ 2 - 8192 * c * k ^ 3 - 35072 * c * k ^ 4 - 67328 * c * k ^ 5 - 16256 * c * k ^ 6 - 6784 * c * k ^ 7) * (1))) * h_b + (10240 * ((8192) * (1))) * h_ap + (160 * ((20316160 - 6881280 * k + 10158080 * k ^ 2 - 20971520 * k ^ 3 - 89784320 * k ^ 4 - 172359680 * k ^ 5 - 41615360 * k ^ 6 - 17367040 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (-(11632640) - 63569920 * k - 115507200 * k ^ 2 + 20643840 * k ^ 3 + 226426880 * k ^ 4 + 223969280 * k ^ 5 + 61931520 * k ^ 6 + 19496960 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(10485760) + 18350080 * k + 27525120 * k ^ 2 + 30146560 * k ^ 3 - 15728640 * k ^ 4 + 13107200 * k ^ 5 - 1310720 * k ^ 6 + 1310720 * k ^ 7) * (1))) * h_c + (8 * ((-(251658240)) * (1))) * h_cp + (1 * ((1677721600) * (1))) * h_tp + (-(498073600) - 214328934400 * c - 43620761600 * b * c - 392796569600 * c ^ 2 + 43620761600 * a * c ^ 2 - 43620761600 * c ^ 3 + 10249830400 * k + 524917145600 * c * k + 50331648000 * b * c * k + 303143321600 * c ^ 2 * k - 50331648000 * a * c ^ 2 * k + 50331648000 * c ^ 3 * k - 26135756800 * k ^ 2 - 828375040000 * c * k ^ 2 + 88080384000 * b * c * k ^ 2 - 83047219200 * c ^ 2 * k ^ 2 - 88080384000 * a * c ^ 2 * k ^ 2 + 88080384000 * c ^ 3 * k ^ 2 + 25768755200 * k ^ 3 + 1094503628800 * c * k ^ 3 + 56203673600 * b * c * k ^ 3 - 106535321600 * c ^ 2 * k ^ 3 - 56203673600 * a * c ^ 2 * k ^ 3 + 56203673600 * c ^ 3 * k ^ 3 - 12792627200 * k ^ 4 - 47815065600 * c * k ^ 4 + 81369497600 * b * c * k ^ 4 + 3210529996800 * c ^ 2 * k ^ 4 - 81369497600 * a * c ^ 2 * k ^ 4 + 81369497600 * c ^ 3 * k ^ 4 + 2778726400 * k ^ 5 + 102341017600 * c * k ^ 5 + 17616076800 * b * c * k ^ 5 + 664377753600 * c ^ 2 * k ^ 5 - 17616076800 * a * c ^ 2 * k ^ 5 + 17616076800 * c ^ 3 * k ^ 5 - 22229811200 * c * k ^ 6 + 7549747200 * b * c * k ^ 6 + 372349337600 * c ^ 2 * k ^ 6 - 7549747200 * a * c ^ 2 * k ^ 6 + 7549747200 * c ^ 3 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 29).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 11 * 3 ^ 0 * 5 ^ 0) : R) * ((g25) - (-(lT5 * ((tp - cp) - (-cp)) + gB5))) = 0 := by
      linear_combination (256 * ((1) * (1))) * h_g25 + (64 * ((8 * tp) * (1))) * h_lT5 + (8 * ((32) * (1))) * h_gB5 + (1 * ((896 + 64 * k - 448 * k ^ 2 - 512 * k ^ 3 + 128 * k ^ 4 - 1664 * k ^ 5 - 320 * k ^ 6 - 192 * k ^ 7) * (1))) * h_tp + (-(1152) + 1472 * k + 2560 * k ^ 2 + 2048 * k ^ 3 + 2176 * k ^ 4 + 512 * k ^ 5 + 192 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 11).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 11 * 3 ^ 0 * 5 ^ 0) : R) * ((lS5 * ((tp - cp) - (-cp))) - (g25 - gB5)) = 0 := by
      linear_combination (512 * ((tp) * (1))) * h_lS5 + (64 * ((-(4)) * (1))) * h_g25 + (8 * ((32) * (1))) * h_gB5 + (1 * ((1088 + 320 * k - 1152 * k ^ 2 - 384 * k ^ 3 + 2816 * k ^ 4 + 1728 * k ^ 5 + 576 * k ^ 6 + 128 * k ^ 7) * (1))) * h_tp + (1600 - 2688 * k - 4864 * k ^ 2 - 5248 * k ^ 3 - 2432 * k ^ 4 - 704 * k ^ 5 - 128 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 11).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 29 * 3 ^ 0 * 5 ^ 2) : R) * (((tp - cp)) - (((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lS5 ^ 2 - ap - (-cp) - (tp - cp))) = 0 := by
      linear_combination (838860800 * ((b * c - a * c ^ 2 + c ^ 3) * ((17 + 5 * k - 18 * k ^ 2 - 6 * k ^ 3 + 44 * k ^ 4 + 27 * k ^ 5 + 9 * k ^ 6 + 2 * k ^ 7) + (4 * lS5)))) * h_lS5 + (26214400 * ((-(472 * c ^ 2) + 244 * c ^ 2 * k - 444 * c ^ 2 * k ^ 2 + 576 * c ^ 2 * k ^ 3 + 3016 * c ^ 2 * k ^ 4 + 5336 * c ^ 2 * k ^ 5 + 1308 * c ^ 2 * k ^ 6 + 532 * c ^ 2 * k ^ 7) * (1))) * h_a + (1638400 * ((15104 * c - 7808 * c * k + 14208 * c * k ^ 2 - 18432 * c * k ^ 3 - 96512 * c * k ^ 4 - 170752 * c * k ^ 5 - 41856 * c * k ^ 6 - 17024 * c * k ^ 7) * (1))) * h_b + (10240 * ((8192) * (1))) * h_ap + (160 * ((38666240 - 19988480 * k + 36372480 * k ^ 2 - 47185920 * k ^ 3 - 247070720 * k ^ 4 - 437125120 * k ^ 5 - 107151360 * k ^ 6 - 43581440 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (-(26705920) - 97648640 * k - 239370240 * k ^ 2 + 40304640 * k ^ 3 + 534446080 * k ^ 4 + 632258560 * k ^ 5 + 168099840 * k ^ 6 + 58163200 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(15728640) + 28835840 * k + 69468160 * k ^ 2 + 61603840 * k ^ 3 - 10485760 * k ^ 4 + 13107200 * k ^ 5 - 1310720 * k ^ 6 + 1310720 * k ^ 7) * (1))) * h_c + (8 * ((-(251658240)) * (1))) * h_cp + (1 * ((3355443200) * (1))) * h_tp + (-(3329228800) - 410622361600 * c - 153511526400 * b * c - 735890636800 * c ^ 2 + 153511526400 * a * c ^ 2 - 153511526400 * c ^ 3 + 27970764800 * k + 1075209830400 * c * k + 193776844800 * b * c * k + 672242073600 * c ^ 2 * k - 193776844800 * a * c ^ 2 * k + 193776844800 * c ^ 3 * k - 66086502400 * k ^ 2 - 1907150028800 * c * k ^ 2 + 403492044800 * b * c * k ^ 2 - 581330534400 * c ^ 2 * k ^ 2 - 403492044800 * a * c ^ 2 * k ^ 2 + 403492044800 * c ^ 3 * k ^ 2 + 63832064000 * k ^ 3 + 2728604467200 * c * k ^ 3 + 282696089600 * b * c * k ^ 3 + 148478361600 * c ^ 2 * k ^ 3 - 282696089600 * a * c ^ 2 * k ^ 3 + 282696089600 * c ^ 3 * k ^ 3 - 31666995200 * k ^ 4 - 101502156800 * c * k ^ 4 + 108213043200 * b * c * k ^ 4 + 8119543398400 * c ^ 2 * k ^ 4 - 108213043200 * a * c ^ 2 * k ^ 4 + 108213043200 * c ^ 3 * k ^ 4 + 6973030400 * k ^ 5 + 253335961600 * c * k ^ 5 + 26843545600 * b * c * k ^ 5 + 1725536665600 * c ^ 2 * k ^ 5 - 26843545600 * a * c ^ 2 * k ^ 5 + 26843545600 * c ^ 3 * k ^ 5 - 55784243200 * c * k ^ 6 + 3355443200 * b * c * k ^ 6 + 934386073600 * c ^ 2 * k ^ 6 - 3355443200 * a * c ^ 2 * k ^ 6 + 3355443200 * c ^ 3 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 29).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 2) : R) * ((Polynomial.eval (-c) N1) - ((-cp) * Polynomial.eval (-c) D1)) = 0 := by
      linear_combination (320 * ((1) * (1))) * he_e5N1 + (320 * ((320 * cp) * (1))) * he_e5D1 + (20 * ((-(120) + 400 * k - 120 * k ^ 2 - 880 * k ^ 3 - 720 * k ^ 4 + 840 * k ^ 5 + 160 * k ^ 6 + 120 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (224 - 1280 * cp - 320 * k ^ 2 - 640 * k ^ 3 - 160 * k ^ 4 - 128 * k ^ 5) * (1))) * h_c + (1 * ((1280 - 2560 * k + 1280 * k ^ 2) * (1))) * h_cp + (-(4000) + 10400 * k - 8800 * k ^ 2 + 2400 * k ^ 3) * hk
    exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 15 * 3 ^ 0 * 5 ^ 0) : R) * ((Polynomial.eval (-c) W1) - (gB5 * l1 * Polynomial.eval (-c) D1 ^ 2)) = 0 := by
      linear_combination (512 * ((1) * (1))) * he_e5W1 + (512 * ((-(64 * gB5 * l1)) * ((-(c)) + (1 * Polynomial.eval ((-c)) D1)))) * he_e5D1 + (64 * ((-(64 * l1 * c ^ 2)) * (1))) * h_gB5 + (16 * ((192 * c ^ 2 + 256 * c ^ 2 * k - 704 * c ^ 2 * k ^ 2 + 128 * c ^ 2 * k ^ 3 + 2688 * c ^ 2 * k ^ 4 + 3392 * c ^ 2 * k ^ 5 + 896 * c ^ 2 * k ^ 6 + 320 * c ^ 2 * k ^ 7) * (1))) * h_l1 + (1 * ((768 - 1024 * k - 1792 * k ^ 2 - 512 * k ^ 3 - 512 * k ^ 4 - 2304 * k ^ 5 - 512 * k ^ 6 - 256 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)))) * h_c + (256 - 15360 * c ^ 2 - 768 * k + 14336 * c ^ 2 * k + 768 * k ^ 2 + 26624 * c ^ 2 * k ^ 2 - 256 * k ^ 3 - 32768 * c ^ 2 * k ^ 3 - 184320 * c ^ 2 * k ^ 4 - 41984 * c ^ 2 * k ^ 5 - 20480 * c ^ 2 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 15).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 16 * 3 ^ 0 * 5 ^ 3) : R) * ((Polynomial.eval (-c) N2) - ((-cp) * Polynomial.eval (-c) D2)) = 0 := by
      linear_combination (51200 * ((1) * (1))) * he_e5N2 + (320 * ((160 * cp) * (1))) * he_e5D2 + (20 * ((3360 - 31360 * k + 10080 * k ^ 2 + 75200 * k ^ 3 + 68800 * k ^ 4 - 37920 * k ^ 5 - 6080 * k ^ 6 - 6560 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(12800) - 102400 * cp + 10240 * k - 23040 * k ^ 2 - 128000 * k ^ 3 - 102400 * k ^ 4 + 38400 * k ^ 5 + 5120 * k ^ 6 + 7680 * k ^ 7) * (1))) * h_c + (1 * ((74240 + 153600 * k + 140800 * k ^ 2 + 179200 * k ^ 3 - 332800 * k ^ 4 + 273920 * k ^ 5 + 25600 * k ^ 6 + 38400 * k ^ 7) * (1))) * h_cp + (397440 - 1061760 * k - 205440 * k ^ 2 - 297600 * k ^ 3 - 76800 * k ^ 4) * hk
    exact sub_eq_zero.mp ((((hu2.pow 16).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 24 * 3 ^ 0 * 5 ^ 4) : R) * ((Polynomial.eval (-c) W2) - (-gB5 * l2 * Polynomial.eval (-c) D2 ^ 2)) = 0 := by
      linear_combination (32768000 * ((1) * (1))) * he_e5W2 + (1280 * ((320 * gB5 * l2) * ((-(11) - 160 * c + 140 * k + 15 * k ^ 2 + 70 * k ^ 3 - 130 * k ^ 4 + 107 * k ^ 5 + 10 * k ^ 6 + 15 * k ^ 7) + (160 * Polynomial.eval ((-c)) D2)))) * he_e5D2 + (160 * ((-(1139200 * l2) + 1126400 * l2 * c + 8192000 * l2 * c ^ 2 + 691200 * l2 * k - 14336000 * l2 * c * k - 3289600 * l2 * k ^ 2 - 1536000 * l2 * c * k ^ 2 - 2432000 * l2 * k ^ 3 - 7168000 * l2 * c * k ^ 3 + 4480000 * l2 * k ^ 4 + 13312000 * l2 * c * k ^ 4 - 2649600 * l2 * k ^ 5 - 10956800 * l2 * c * k ^ 5 - 358400 * l2 * k ^ 6 - 1024000 * l2 * c * k ^ 6 - 524800 * l2 * k ^ 7 - 1536000 * l2 * c * k ^ 7) * (1))) * h_gB5 + (16 * ((3174400 - 3276800 * c - 24576000 * c ^ 2 + 409600 * k + 57344000 * c * k - 32768000 * c ^ 2 * k - 716800 * k ^ 2 + 40960000 * c * k ^ 2 + 90112000 * c ^ 2 * k ^ 2 + 1024000 * k ^ 3 - 32768000 * c * k ^ 3 - 16384000 * c ^ 2 * k ^ 3 + 5120000 * k ^ 4 - 49152000 * c * k ^ 4 - 344064000 * c ^ 2 * k ^ 4 - 4812800 * k ^ 5 + 55705600 * c * k ^ 5 - 434176000 * c ^ 2 * k ^ 5 + 2252800 * k ^ 6 + 8192000 * c * k ^ 6 - 114688000 * c ^ 2 * k ^ 6 + 921600 * k ^ 7 + 8192000 * c * k ^ 7 - 40960000 * c ^ 2 * k ^ 7) * (1))) * h_l2 + (1 * ((282624000 + 311296000 * k + 520192000 * k ^ 2 - 40960000 * k ^ 3 - 204800000 * k ^ 4 - 380928000 * k ^ 5 - 90112000 * k ^ 6 - 36864000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (270336000 - 1490944000 * k - 1826816000 * k ^ 2 - 1064960000 * k ^ 3 + 2703360000 * k ^ 4 - 1974272000 * k ^ 5 - 294912000 * k ^ 6 - 319488000 * k ^ 7) * (1))) * h_c + (164659200 + 38912000 * l2 + 1507737600 * gB5 * l2 - 3827302400 * c - 16384000 * l2 * c - 4325376000 * c ^ 2 - 639795200 * k + 370688000 * l2 * k - 638566400 * gB5 * l2 * k + 9043968000 * c * k - 3031040000 * l2 * c * k - 2883584000 * c ^ 2 * k + 474316800 * k ^ 2 - 655360000 * l2 * k ^ 2 + 910950400 * gB5 * l2 * k ^ 2 - 3696230400 * c * k ^ 2 + 2424832000 * l2 * c * k ^ 2 + 26214400000 * c ^ 2 * k ^ 2 + 133529600 * k ^ 3 + 1167360000 * l2 * k ^ 3 - 970752000 * gB5 * l2 * k ^ 3 - 2333081600 * c * k ^ 3 + 7831552000 * l2 * c * k ^ 3 - 249036800 * k ^ 4 + 3391488000 * l2 * k ^ 4 + 679936000 * gB5 * l2 * k ^ 4 + 1127219200 * c * k ^ 4 + 12451840000 * l2 * c * k ^ 4 - 9437184000 * c ^ 2 * k ^ 4 + 57344000 * k ^ 5 + 1042432000 * l2 * k ^ 5 + 30720000 * gB5 * l2 * k ^ 5 + 131072000 * c * k ^ 5 + 3031040000 * l2 * c * k ^ 5 - 3014656000 * c ^ 2 * k ^ 5 + 29491200 * k ^ 6 + 419840000 * l2 * k ^ 6 + 92160000 * gB5 * l2 * k ^ 6 + 262144000 * c * k ^ 6 + 1228800000 * l2 * c * k ^ 6 - 1310720000 * c ^ 2 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 24).mul (hu3.pow 0)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 19 * 3 ^ 2 * 5 ^ 3) : R) * ((Polynomial.eval (-c) Zm) - ((tp - cp) * Polynomial.eval (-c) Nm)) = 0 := by
      linear_combination (2457600 * ((1) * (1))) * he_e5Zm + (10240 * ((240 * cp - 240 * tp) * (1))) * he_e5Nm + (160 * ((-(18720) + 1920 * k + 1440 * k ^ 2 + 14400 * k ^ 3 + 33600 * k ^ 4 + 87840 * k ^ 5 + 20160 * k ^ 6 + 9120 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (3840 + 230400 * cp - 230400 * tp + 84480 * k + 165120 * k ^ 2 + 192000 * k ^ 3 - 26880 * k ^ 5 - 15360 * k ^ 6 - 3840 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (103680 - 430080 * cp + 430080 * tp - 161280 * k - 460800 * cp * k + 460800 * tp * k + 771840 * k ^ 2 - 1689600 * cp * k ^ 2 + 1689600 * tp * k ^ 2 - 1536000 * cp * k ^ 3 + 1536000 * tp * k ^ 3 - 633600 * k ^ 4 + 3072000 * cp * k ^ 4 - 3072000 * tp * k ^ 4 + 368640 * k ^ 5 - 2058240 * cp * k ^ 5 + 2058240 * tp * k ^ 5 + 34560 * k ^ 6 - 153600 * cp * k ^ 6 + 153600 * tp * k ^ 6 + 69120 * k ^ 7 - 307200 * cp * k ^ 7 + 307200 * tp * k ^ 7) * (1))) * h_c + (8 * ((1843200 - 2273280 * k + 10506240 * k ^ 2 + 7372800 * k ^ 3 - 15360000 * k ^ 4 + 9216000 * k ^ 5 + 552960 * k ^ 6 + 1413120 * k ^ 7) * (1))) * h_cp + (1 * ((-(36864000) + 45465600 * k - 210124800 * k ^ 2 - 147456000 * k ^ 3 + 307200000 * k ^ 4 - 184320000 * k ^ 5 - 11059200 * k ^ 6 - 28262400 * k ^ 7) * (1))) * h_tp + (-(35097600) - 122880000 * cp + 122880000 * tp + 43944960 * k + 49152000 * cp * k - 49152000 * tp * k - 116152320 * k ^ 2 - 140298240 * k ^ 3 + 208020480 * k ^ 4 + 37862400 * k ^ 5 + 28262400 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 19).mul (hu3.pow 2)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 30 * 3 ^ 4 * 5 ^ 4) : R) * ((Polynomial.eval (-c) Wm) - (g25 * (l1 - l2) * Polynomial.eval (-c) Nm ^ 2)) = 0 := by
      linear_combination (4718592000 * ((1) * (1))) * he_e5Wm + (81920 * ((-(11520 * g25 * l1) + 11520 * g25 * l2) * ((27 - 112 * c + 240 * c ^ 2 + 8 * k - 120 * c * k + 146 * k ^ 2 - 440 * c * k ^ 2 + 420 * k ^ 3 - 400 * c * k ^ 3 - 585 * k ^ 4 + 800 * c * k ^ 4 + 316 * k ^ 5 - 536 * c * k ^ 5 + 4 * k ^ 6 - 40 * c * k ^ 6 + 48 * k ^ 7 - 80 * c * k ^ 7) + (240 * Polynomial.eval ((-c)) Nm)))) * he_e5Nm + (10240 * ((36864000 * l1 - 36864000 * l2 + 179712000 * l1 * c - 179712000 * l2 * c - 447897600 * l1 * c ^ 2 + 447897600 * l2 * c ^ 2 + 619315200 * l1 * c ^ 3 - 619315200 * l2 * c ^ 3 - 663552000 * l1 * c ^ 4 + 663552000 * l2 * c ^ 4 - 318240000 * l1 * k + 318240000 * l2 * k + 322560000 * l1 * c * k - 322560000 * l2 * c * k - 132710400 * l1 * c ^ 2 * k + 132710400 * l2 * c ^ 2 * k + 663552000 * l1 * c ^ 3 * k - 663552000 * l2 * c ^ 3 * k + 1060704000 * l1 * k ^ 2 - 1060704000 * l2 * k ^ 2 - 308736000 * l1 * c * k ^ 2 + 308736000 * l2 * c * k ^ 2 - 2421964800 * l1 * c ^ 2 * k ^ 2 + 2421964800 * l2 * c ^ 2 * k ^ 2 + 2433024000 * l1 * c ^ 3 * k ^ 2 - 2433024000 * l2 * c ^ 3 * k ^ 2 - 2877984000 * l1 * k ^ 3 + 2877984000 * l2 * k ^ 3 + 7704576000 * l1 * c * k ^ 3 - 7704576000 * l2 * c * k ^ 3 - 6967296000 * l1 * c ^ 2 * k ^ 3 + 6967296000 * l2 * c ^ 2 * k ^ 3 + 2211840000 * l1 * c ^ 3 * k ^ 3 - 2211840000 * l2 * c ^ 3 * k ^ 3 + 2786112000 * l1 * k ^ 4 - 2786112000 * l2 * k ^ 4 - 8769024000 * l1 * c * k ^ 4 + 8769024000 * l2 * c * k ^ 4 + 9704448000 * l1 * c ^ 2 * k ^ 4 - 9704448000 * l2 * c ^ 2 * k ^ 4 - 4423680000 * l1 * c ^ 3 * k ^ 4 + 4423680000 * l2 * c ^ 3 * k ^ 4 - 1296864000 * l1 * k ^ 5 + 1296864000 * l2 * k ^ 5 + 4340736000 * l1 * c * k ^ 5 - 4340736000 * l2 * c * k ^ 5 - 5242060800 * l1 * c ^ 2 * k ^ 5 + 5242060800 * l2 * c ^ 2 * k ^ 5 + 2963865600 * l1 * c ^ 3 * k ^ 5 - 2963865600 * l2 * c ^ 3 * k ^ 5 + 175968000 * l1 * k ^ 6 - 175968000 * l2 * k ^ 6 - 244224000 * l1 * c * k ^ 6 + 244224000 * l2 * c * k ^ 6 - 66355200 * l1 * c ^ 2 * k ^ 6 + 66355200 * l2 * c ^ 2 * k ^ 6 + 221184000 * l1 * c ^ 3 * k ^ 6 - 221184000 * l2 * c ^ 3 * k ^ 6 - 114912000 * l1 * k ^ 7 + 114912000 * l2 * k ^ 7 + 608256000 * l1 * c * k ^ 7 - 608256000 * l2 * c * k ^ 7 - 796262400 * l1 * c ^ 2 * k ^ 7 + 796262400 * l2 * c ^ 2 * k ^ 7 + 442368000 * l1 * c ^ 3 * k ^ 7 - 442368000 * l2 * c ^ 3 * k ^ 7) * (1))) * h_g25 + (2560 * ((-(1677312000) + 2248704000 * c - 530841600 * c ^ 2 - 707788800 * c ^ 3 + 3317760000 * c ^ 4 + 1396224000 * k - 2506752000 * c * k + 530841600 * c ^ 2 * k + 1769472000 * c ^ 3 * k - 9289728000 * c ^ 4 * k - 11185920000 * k ^ 2 + 15851520000 * c * k ^ 2 - 4246732800 * c ^ 2 * k ^ 2 - 5308416000 * c ^ 3 * k ^ 2 + 21897216000 * c ^ 4 * k ^ 2 - 14056704000 * k ^ 3 + 14340096000 * c * k ^ 3 - 1990656000 * c ^ 2 * k ^ 3 - 5308416000 * c ^ 3 * k ^ 3 - 11943936000 * c ^ 4 * k ^ 3 + 41472000 * k ^ 4 - 4091904000 * c * k ^ 4 + 2654208000 * c ^ 2 * k ^ 4 + 7077888000 * c ^ 3 * k ^ 4 - 104841216000 * c ^ 4 * k ^ 4 + 13298688000 * k ^ 5 - 16293888000 * c * k ^ 5 + 2388787200 * c ^ 2 * k ^ 5 + 20879769600 * c ^ 3 * k ^ 5 - 157261824000 * c ^ 4 * k ^ 5 - 10218240000 * k ^ 6 + 18432000000 * c * k ^ 6 - 6370099200 * c ^ 2 * k ^ 6 + 5308416000 * c ^ 3 * k ^ 6 - 39813120000 * c ^ 4 * k ^ 6 - 5393664000 * k ^ 7 + 1511424000 * c * k ^ 7 + 1194393600 * c ^ 2 * k ^ 7 + 1769472000 * c ^ 3 * k ^ 7 - 15261696000 * c ^ 4 * k ^ 7) * (1))) * h_l1 + (256 * ((6709248000 - 8994816000 * c + 2123366400 * c ^ 2 + 2831155200 * c ^ 3 - 13271040000 * c ^ 4 - 5584896000 * k + 10027008000 * c * k - 2123366400 * c ^ 2 * k - 7077888000 * c ^ 3 * k + 37158912000 * c ^ 4 * k + 44743680000 * k ^ 2 - 63406080000 * c * k ^ 2 + 16986931200 * c ^ 2 * k ^ 2 + 21233664000 * c ^ 3 * k ^ 2 - 87588864000 * c ^ 4 * k ^ 2 + 56226816000 * k ^ 3 - 57360384000 * c * k ^ 3 + 7962624000 * c ^ 2 * k ^ 3 + 21233664000 * c ^ 3 * k ^ 3 + 47775744000 * c ^ 4 * k ^ 3 - 165888000 * k ^ 4 + 16367616000 * c * k ^ 4 - 10616832000 * c ^ 2 * k ^ 4 - 28311552000 * c ^ 3 * k ^ 4 + 419364864000 * c ^ 4 * k ^ 4 - 53194752000 * k ^ 5 + 65175552000 * c * k ^ 5 - 9555148800 * c ^ 2 * k ^ 5 - 83519078400 * c ^ 3 * k ^ 5 + 629047296000 * c ^ 4 * k ^ 5 + 40872960000 * k ^ 6 - 73728000000 * c * k ^ 6 + 25480396800 * c ^ 2 * k ^ 6 - 21233664000 * c ^ 3 * k ^ 6 + 159252480000 * c ^ 4 * k ^ 6 + 21574656000 * k ^ 7 - 6045696000 * c * k ^ 7 - 4777574400 * c ^ 2 * k ^ 7 - 7077888000 * c ^ 3 * k ^ 7 + 61046784000 * c ^ 4 * k ^ 7) * (1))) * h_l2 + (1 * ((-(15925248000) + 130940928000 * k - 313196544000 * k ^ 2 + 159252480000 * k ^ 3 + 1468661760000 * k ^ 4 + 2181758976000 * k ^ 5 + 552075264000 * k ^ 6 + 210567168000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 3 + (4 * c) * (-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) ^ 2 * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 3) + (-(56623104000) - 245366784000 * k - 37748736000 * k ^ 2 + 94371840000 * k ^ 3 + 188743680000 * k ^ 4 - 1585446912000 * k ^ 5 - 358612992000 * k ^ 6 - 113246208000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (679477248000 - 679477248000 * k + 5718933504000 * k ^ 2 + 5803868160000 * k ^ 3 - 9059696640000 * k ^ 4 + 2038431744000 * k ^ 5 + 3906994176000 * k ^ 6 - 254803968000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(5303697408000) + 4416602112000 * k - 32350666752000 * k ^ 2 - 55018782720000 * k ^ 3 + 27084718080000 * k ^ 4 + 35710304256000 * k ^ 5 - 47714402304000 * k ^ 6 - 3529506816000 * k ^ 7) * (1))) * h_c + (-(10198646784000) + 15288238080000 * l1 - 3707869593600 * g25 * l1 - 15288238080000 * l2 + 3707869593600 * g25 * l2 + 36408655872000 * c - 32227983360000 * l1 * c - 9014398156800 * g25 * l1 * c + 32227983360000 * l2 * c + 9014398156800 * g25 * l2 * c - 11958799564800 * c ^ 2 + 28368175104000 * l1 * c ^ 2 + 12623177318400 * g25 * l1 * c ^ 2 - 28368175104000 * l2 * c ^ 2 - 12623177318400 * g25 * l2 * c ^ 2 - 8697308774400 * c ^ 3 - 24461180928000 * l1 * c ^ 3 + 24461180928000 * l2 * c ^ 3 + 37031510016000 * c ^ 4 - 43784404992000 * k + 22569615360000 * l1 * k + 21954664857600 * g25 * l1 * k - 22569615360000 * l2 * k - 21954664857600 * g25 * l2 * k + 46015709184000 * c * k + 2689597440000 * l1 * c * k - 27632074752000 * g25 * l1 * c * k - 2689597440000 * l2 * c * k + 27632074752000 * g25 * l2 * c * k - 4348654387200 * c ^ 2 * k - 34483470336000 * l1 * c ^ 2 * k - 5496215961600 * g25 * l1 * c ^ 2 * k + 34483470336000 * l2 * c ^ 2 * k + 5496215961600 * g25 * l2 * c ^ 2 * k - 26273120256000 * c ^ 3 * k + 12230590464000 * l1 * c ^ 3 * k - 12230590464000 * l2 * c ^ 3 * k + 28538044416000 * c ^ 4 * k + 163269771264000 * k ^ 2 - 82292244480000 * l1 * k ^ 2 - 46483793510400 * g25 * l1 * k ^ 2 + 82292244480000 * l2 * k ^ 2 + 46483793510400 * g25 * l2 * k ^ 2 - 236137218048000 * c * k ^ 2 + 67287121920000 * l1 * c * k ^ 2 + 115858420531200 * g25 * l1 * c * k ^ 2 - 67287121920000 * l2 * c * k ^ 2 - 115858420531200 * g25 * l2 * c * k ^ 2 + 66316979404800 * c ^ 2 * k ^ 2 + 66758639616000 * l1 * c ^ 2 * k ^ 2 - 68189316710400 * g25 * l1 * c ^ 2 * k ^ 2 - 66758639616000 * l2 * c ^ 2 * k ^ 2 + 68189316710400 * g25 * l2 * c ^ 2 * k ^ 2 + 99113081241600 * c ^ 3 * k ^ 2 - 905969664000 * l1 * c ^ 3 * k ^ 2 + 905969664000 * l2 * c ^ 3 * k ^ 2 - 565325070336000 * c ^ 4 * k ^ 2 + 144217276416000 * k ^ 3 + 210393169920000 * l1 * k ^ 3 + 37945029427200 * g25 * l1 * k ^ 3 - 210393169920000 * l2 * k ^ 3 - 37945029427200 * g25 * l2 * k ^ 3 - 114284298240000 * c * k ^ 3 - 387396403200000 * l1 * c * k ^ 3 - 109894120243200 * g25 * l1 * c * k ^ 3 + 387396403200000 * l2 * c * k ^ 3 + 109894120243200 * g25 * l2 * c * k ^ 3 - 8357570150400 * c ^ 2 * k ^ 3 + 101751717888000 * l1 * c ^ 2 * k ^ 3 + 78215380992000 * g25 * l1 * c ^ 2 * k ^ 3 - 101751717888000 * l2 * c ^ 2 * k ^ 3 - 78215380992000 * g25 * l2 * c ^ 2 * k ^ 3 + 84798760550400 * c ^ 3 * k ^ 3 + 264543141888000 * l1 * c ^ 3 * k ^ 3 - 264543141888000 * l2 * c ^ 3 * k ^ 3 - 679477248000 * c ^ 4 * k ^ 3 - 252238823424000 * k ^ 4 - 284657909760000 * l1 * k ^ 4 - 15235389849600 * g25 * l1 * k ^ 4 + 284657909760000 * l2 * k ^ 4 + 15235389849600 * g25 * l2 * k ^ 4 + 359103725568000 * c * k ^ 4 + 1172711669760000 * l1 * c * k ^ 4 + 48861963878400 * g25 * l1 * c * k ^ 4 - 1172711669760000 * l2 * c * k ^ 4 - 48861963878400 * g25 * l2 * c * k ^ 4 - 86021819596800 * c ^ 2 * k ^ 4 - 1577746169856000 * l1 * c ^ 2 * k ^ 4 - 40164655104000 * g25 * l1 * c ^ 2 * k ^ 4 + 1577746169856000 * l2 * c ^ 2 * k ^ 4 + 40164655104000 * g25 * l2 * c ^ 2 * k ^ 4 - 212178095308800 * c ^ 3 * k ^ 4 + 958515904512000 * l1 * c ^ 3 * k ^ 4 - 958515904512000 * l2 * c ^ 3 * k ^ 4 + 1601527873536000 * c ^ 4 * k ^ 4 + 82258624512000 * k ^ 5 - 2093875200000 * l1 * k ^ 5 + 1811939328000 * g25 * l1 * k ^ 5 + 2093875200000 * l2 * k ^ 5 - 1811939328000 * g25 * l2 * k ^ 5 - 213336981504000 * c * k ^ 5 + 172936396800000 * l1 * c * k ^ 5 - 3019898880000 * g25 * l1 * c * k ^ 5 - 172936396800000 * l2 * c * k ^ 5 + 3019898880000 * g25 * l2 * c * k ^ 5 + 88671780864000 * c ^ 2 * k ^ 5 - 317315874816000 * l1 * c ^ 2 * k ^ 5 + 317315874816000 * l2 * c ^ 2 * k ^ 5 - 49828331520000 * c ^ 3 * k ^ 5 + 219697643520000 * l1 * c ^ 3 * k ^ 5 - 219697643520000 * l2 * c ^ 3 * k ^ 5 + 356385816576000 * c ^ 4 * k ^ 5 + 64934313984000 * k ^ 6 - 27064074240000 * l1 * k ^ 6 - 2174327193600 * g25 * l1 * k ^ 6 + 27064074240000 * l2 * k ^ 6 + 2174327193600 * g25 * l2 * k ^ 6 - 18572378112000 * c * k ^ 6 + 143256453120000 * l1 * c * k ^ 6 + 7247757312000 * g25 * l1 * c * k ^ 6 - 143256453120000 * l2 * c * k ^ 6 - 7247757312000 * g25 * l2 * c * k ^ 6 - 14676708556800 * c ^ 2 * k ^ 6 - 187535720448000 * l1 * c ^ 2 * k ^ 6 - 6039797760000 * g25 * l1 * c ^ 2 * k ^ 6 + 187535720448000 * l2 * c ^ 2 * k ^ 6 + 6039797760000 * g25 * l2 * c ^ 2 * k ^ 6 - 21743271936000 * c ^ 3 * k ^ 6 + 104186511360000 * l1 * c ^ 3 * k ^ 6 - 104186511360000 * l2 * c ^ 3 * k ^ 6 + 187535720448000 * c ^ 4 * k ^ 6 + 210567168000 * k ^ 7) * hk
    exact sub_eq_zero.mp ((((hu2.pow 30).mul (hu3.pow 4)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dspecp {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b ap bp c t cp tp l1 l2 gBp g2p lTp lSp : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_c : 2 ^ 2 * c = -(1) + 2 * k - k ^ 2) (h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) (h_gBp : 2 ^ 3 * gBp = 43 - 100 * k + 233 * k ^ 2 - 134 * k ^ 3 - 1134 * k ^ 4 - 1715 * k ^ 5 - 434 * k ^ 6 - 167 * k ^ 7) (h_g2p : 2 * g2p = 7 - 5 * k + 10 * k ^ 2 - 10 * k ^ 3 - 60 * k ^ 4 - 101 * k ^ 5 - 25 * k ^ 6 - 10 * k ^ 7) (h_lTp : 2 ^ 3 * lTp = 165 - 2 * k - 51 * k ^ 2 - 114 * k ^ 3 - 134 * k ^ 4 - 549 * k ^ 5 - 120 * k ^ 6 - 59 * k ^ 7) (h_lSp : 2 ^ 3 * lSp = -(109) - 38 * k + 131 * k ^ 2 + 34 * k ^ 3 - 346 * k ^ 4 - 259 * k ^ 5 - 80 * k ^ 6 - 21 * k ^ 7)
    (N1 D1 W1 N2 D2 W2 Zm Nm Wm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2) (h_D1 : (1 : Polynomial R) * D1 = X) (h_W1 : (2 ^ 6 : Polynomial R) * W1 = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2) (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_W2 : (2 ^ 6 * 5 : Polynomial R) * W2 = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2) (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3) (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) (h_Wm : (2 ^ 8 * 3 ^ 2 * 5 : Polynomial R) * Wm = -(1800) + 2850 * C k - 12750 * C k ^ 2 - 9765 * C k ^ 3 + 23520 * C k ^ 4 - 17460 * C k ^ 5 + 3030 * C k ^ 6 - 2265 * C k ^ 7 - 1024 * X + 1776 * C k * X - 8336 * C k ^ 2 * X + 2480 * C k ^ 3 * X - 1120 * C k ^ 4 * X + 1168 * C k ^ 5 * X - 1552 * C k ^ 6 * X - 1328 * C k ^ 7 * X + 288 * X ^ 2 + 1152 * C k * X ^ 2 + 7584 * C k ^ 2 * X ^ 2 + 3840 * C k ^ 3 * X ^ 2 - 12000 * C k ^ 4 * X ^ 2 + 8064 * C k ^ 5 * X ^ 2 - 864 * C k ^ 6 * X ^ 2 + 1152 * C k ^ 7 * X ^ 2 + 1920 * X ^ 3 + 5632 * C k * X ^ 3 + 3968 * C k ^ 2 * X ^ 3 - 1280 * C k ^ 3 * X ^ 3 - 2560 * C k ^ 4 * X ^ 3 + 1920 * C k ^ 5 * X ^ 3 + 256 * C k ^ 6 * X ^ 3 + 384 * C k ^ 7 * X ^ 3 + 3744 * X ^ 4 - 384 * C k * X ^ 4 - 288 * C k ^ 2 * X ^ 4 - 2880 * C k ^ 3 * X ^ 4 - 6720 * C k ^ 4 * X ^ 4 - 17568 * C k ^ 5 * X ^ 4 - 4032 * C k ^ 6 * X ^ 4 - 1824 * C k ^ 7 * X ^ 4) :
    ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp ^ 2 = (tp - cp) ^ 3 + ap * (tp - cp) ^ 2 + bp * (tp - cp) ∧
    2 * ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp * lTp = 3 * (tp - cp) ^ 2 + 2 * ap * (tp - cp) + bp ∧
    (-cp) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lTp ^ 2 - ap - 2 * (tp - cp) ∧
    g2p = -(lTp * ((-cp) - (tp - cp)) + gBp) ∧
    lSp * ((-cp) - (tp - cp)) = g2p - gBp ∧
    (-cp) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lSp ^ 2 - ap - (tp - cp) - (-cp) ∧
    Polynomial.eval (t - c) N1 = (tp - cp) * Polynomial.eval (t - c) D1 ∧
    Polynomial.eval (t - c) W1 = gBp * l1 * Polynomial.eval (t - c) D1 ^ 2 ∧
    Polynomial.eval (t - c) N2 = (tp - cp) * Polynomial.eval (t - c) D2 ∧
    Polynomial.eval (t - c) W2 = -gBp * l2 * Polynomial.eval (t - c) D2 ^ 2 ∧
    Polynomial.eval (t - c) Zm = (-cp) * Polynomial.eval (t - c) Nm ∧
    Polynomial.eval (t - c) Wm = g2p * (l1 - l2) * Polynomial.eval (t - c) Nm ^ 2 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have he_epN1 := congrArg (Polynomial.eval ((t - c))) h_N1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epN1
  have he_epD1 := congrArg (Polynomial.eval ((t - c))) h_D1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epD1
  have he_epW1 := congrArg (Polynomial.eval ((t - c))) h_W1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epW1
  have he_epN2 := congrArg (Polynomial.eval ((t - c))) h_N2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epN2
  have he_epD2 := congrArg (Polynomial.eval ((t - c))) h_D2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epD2
  have he_epW2 := congrArg (Polynomial.eval ((t - c))) h_W2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epW2
  have he_epZm := congrArg (Polynomial.eval ((t - c))) h_Zm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epZm
  have he_epNm := congrArg (Polynomial.eval ((t - c))) h_Nm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epNm
  have he_epWm := congrArg (Polynomial.eval ((t - c))) h_Wm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_epWm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 54 * 3 ^ 0 * 5 ^ 5) : R) * ((((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp ^ 2) - ((tp - cp) ^ 3 + ap * (tp - cp) ^ 2 + bp * (tp - cp))) = 0 := by
      linear_combination (879609302220800000 * ((-(b * c) + a * c ^ 2 - c ^ 3 + b * t - 2 * a * c * t + 3 * c ^ 2 * t + a * t ^ 2 - 3 * c * t ^ 2 + t ^ 3) * ((43 - 100 * k + 233 * k ^ 2 - 134 * k ^ 3 - 1134 * k ^ 4 - 1715 * k ^ 5 - 434 * k ^ 6 - 167 * k ^ 7) + (8 * gBp)))) * h_gBp + (27487790694400000 * ((315528 * c ^ 2 - 631056 * c * t + 315528 * t ^ 2 - 784144 * c ^ 2 * k + 1568288 * c * t * k - 784144 * t ^ 2 * k + 1834280 * c ^ 2 * k ^ 2 - 3668560 * c * t * k ^ 2 + 1834280 * t ^ 2 * k ^ 2 - 1036304 * c ^ 2 * k ^ 3 + 2072608 * c * t * k ^ 3 - 1036304 * t ^ 2 * k ^ 3 - 8877744 * c ^ 2 * k ^ 4 + 17755488 * c * t * k ^ 4 - 8877744 * t ^ 2 * k ^ 4 - 13380488 * c ^ 2 * k ^ 5 + 26760976 * c * t * k ^ 5 - 13380488 * t ^ 2 * k ^ 5 - 3388736 * c ^ 2 * k ^ 6 + 6777472 * c * t * k ^ 6 - 3388736 * t ^ 2 * k ^ 6 - 1302296 * c ^ 2 * k ^ 7 + 2604592 * c * t * k ^ 7 - 1302296 * t ^ 2 * k ^ 7) * (1))) * h_a + (1717986918400000 * ((-(10096896 * c) + 10096896 * t + 25092608 * c * k - 25092608 * t * k - 58696960 * c * k ^ 2 + 58696960 * t * k ^ 2 + 33161728 * c * k ^ 3 - 33161728 * t * k ^ 3 + 284087808 * c * k ^ 4 - 284087808 * t * k ^ 4 + 428175616 * c * k ^ 5 - 428175616 * t * k ^ 5 + 108439552 * c * k ^ 6 - 108439552 * t * k ^ 6 + 41673472 * c * k ^ 7 - 41673472 * t * k ^ 7) * (1))) * h_b + (10737418240000 * ((-(32768 * cp ^ 2) + 65536 * cp * tp - 32768 * tp ^ 2) * (1))) * h_ap + (134217728000 * ((5242880 * cp - 5242880 * tp) * (1))) * h_bp + (2097152000 * ((-(2067844300800) + 5138966118400 * k - 12021137408000 * k ^ 2 + 6791521894400 * k ^ 3 + 58181183078400 * k ^ 4 + 87690366156800 * k ^ 5 + 22208420249600 * k ^ 6 + 8534727065600 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (4374868787200 + 24814131609600 * t - 8939215257600 * k - 61667593420800 * t * k + 26087417446400 * k ^ 2 + 144253648896000 * t * k ^ 2 - 1284295884800 * k ^ 3 - 81498262732800 * t * k ^ 3 - 92499712409600 * k ^ 4 - 698174196940800 * t * k ^ 4 - 153533965926400 * k ^ 5 - 1052284393881600 * t * k ^ 5 - 38632580710400 * k ^ 6 - 266501042995200 * t * k ^ 6 - 15231090688000 * k ^ 7 - 102416724787200 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(965109350400) - 34998950297600 * t - 99256526438400 * t ^ 2 + 204262604800 * k + 71513722060800 * t * k + 246670373683200 * t ^ 2 * k - 6353112268800 * k ^ 2 - 208699339571200 * t * k ^ 2 - 577014595584000 * t ^ 2 * k ^ 2 - 11682394931200 * k ^ 3 + 10274367078400 * t * k ^ 3 + 325993050931200 * t ^ 2 * k ^ 3 - 7571977011200 * k ^ 4 + 739997699276800 * t * k ^ 4 + 2792696787763200 * t ^ 2 * k ^ 4 + 4614992691200 * k ^ 5 + 1228271727411200 * t * k ^ 5 + 4209137575526400 * t ^ 2 * k ^ 5 + 884578713600 * k ^ 6 + 309060645683200 * t * k ^ 6 + 1066004171980800 * t ^ 2 * k ^ 6 + 776365670400 * k ^ 7 + 121848725504000 * t * k ^ 7 + 409666899148800 * t ^ 2 * k ^ 7) * (1))) * h_c + (4096000 * ((132342035251200 - 328893831577600 * k + 769352794112000 * k ^ 2 - 434657401241600 * k ^ 3 - 3723595717017600 * k ^ 4 - 5612183434035200 * k ^ 5 - 1421338895974400 * k ^ 6 - 546222532198400 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (50063212544000 - 124379568537600 * k + 290943768985600 * k ^ 2 - 164389873254400 * k ^ 3 - 1408185558630400 * k ^ 4 - 2122438619955200 * k ^ 5 - 537528578867200 * k ^ 6 - 206574505164800 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(504766031462400) + 1254559947161600 * k - 2934643779174400 * k ^ 2 + 1658072124620800 * k ^ 3 + 14203671596236800 * k ^ 4 + 21407512867635200 * k ^ 5 + 5421751966105600 * k ^ 6 + 2083596009472000 * k ^ 7) * (1))) * h_t + (512 * ((13743895347200) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) ^ 2 + (20 * cp) * (1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp) ^ 2) + (-(67001489817600) - 824633720832000 * tp + 17179869184000 * k + 317827579904000 * k ^ 2 + 738734374912000 * k ^ 3 + 292057776128000 * k ^ 4 - 97925254348800 * k ^ 5 - 34359738368000 * k ^ 6 - 25769803776000 * k ^ 7) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (-(1511828488192000) + 2680059592704000 * tp + 16492674416640000 * tp ^ 2 + 1168231104512000 * k - 687194767360000 * tp * k - 9689446219776000 * k ^ 2 - 12713103196160000 * tp * k ^ 2 - 12025908428800000 * k ^ 3 - 29549374996480000 * tp * k ^ 3 + 3435973836800000 * k ^ 4 - 11682311045120000 * tp * k ^ 4 + 22608707846144000 * k ^ 5 + 3917010173952000 * tp * k ^ 5 + 5566277615616000 * k ^ 6 + 1374389534720000 * tp * k ^ 6 + 2542620639232000 * k ^ 7 + 1030792151040000 * tp * k ^ 7) * (1))) * h_cp + (1 * ((-(109951162777600000)) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) ^ 2 + (8 * tp) * (1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp) ^ 2) + (-(82463372083200000) + 54975581388800000 * k - 302365697638400000 * k ^ 2 - 274877906944000000 * k ^ 3 + 274877906944000000 * k ^ 4 - 577243604582400000 * k ^ 5 - 109951162777600000 * k ^ 6 - 82463372083200000 * k ^ 7) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp)) + (879609302220800000 * k - 2638827906662400000 * k ^ 2 + 8796093022208000000 * k ^ 4 + 10555311626649600000 * k ^ 5 + 2638827906662400000 * k ^ 6 + 879609302220800000 * k ^ 7) * (1))) * h_tp + (-(145876156333150751948800) + 302983623173210112000000 * c + 275914966311318323200000 * b * c + 416959658215446937600000 * c ^ 2 - 275914966311318323200000 * a * c ^ 2 + 275914966311318323200000 * c ^ 3 - 152910401488761651200000 * t - 275914966311318323200000 * b * t - 833919316430893875200000 * c * t + 551829932622636646400000 * a * c * t - 827744898933954969600000 * c ^ 2 * t + 758788147588680908800000 * t ^ 2 - 275914966311318323200000 * a * t ^ 2 + 827744898933954969600000 * c * t ^ 2 - 275914966311318323200000 * t ^ 3 + 16431101765484544000 * tp + 756515386355470250803200 * k - 1333588417431837081600000 * c * k - 406260750370209792000000 * b * c * k - 1204515208130933555200000 * c ^ 2 * k + 406260750370209792000000 * a * c ^ 2 * k - 406260750370209792000000 * c ^ 3 * k + 806585017559731404800000 * t * k + 406260750370209792000000 * b * t * k + 2409030416261867110400000 * c * t * k - 812521500740419584000000 * a * c * t * k + 1218782251110629376000000 * c ^ 2 * t * k - 2063648965014637772800000 * t ^ 2 * k + 406260750370209792000000 * a * t ^ 2 * k - 1218782251110629376000000 * c * t ^ 2 * k + 406260750370209792000000 * t ^ 3 * k - 2920302883373056000 * tp * k - 3771945466545996772147200 * k ^ 2 + 3885262875211595776000000 * c * k ^ 2 - 750637467891977420800000 * b * c * k ^ 2 + 3691756305402088652800000 * c ^ 2 * k ^ 2 + 750637467891977420800000 * a * c ^ 2 * k ^ 2 - 750637467891977420800000 * c ^ 3 * k ^ 2 - 3370238874426435174400000 * t * k ^ 2 + 750637467891977420800000 * b * t * k ^ 2 - 7383512610804177305600000 * c * t * k ^ 2 - 1501274935783954841600000 * a * c * t * k ^ 2 + 2251912403675932262400000 * c ^ 2 * t * k ^ 2 + 3691756305402088652800000 * t ^ 2 * k ^ 2 + 750637467891977420800000 * a * t ^ 2 * k ^ 2 - 2251912403675932262400000 * c * t ^ 2 * k ^ 2 + 750637467891977420800000 * t ^ 3 * k ^ 2 - 9394227347718144000 * tp * k ^ 2 + 8775660121429387509760000 * k ^ 3 - 6899652287987397427200000 * c * k ^ 3 - 698633206726079283200000 * b * c * k ^ 3 - 2831775044955694694400000 * c ^ 2 * k ^ 3 + 698633206726079283200000 * a * c ^ 2 * k ^ 3 - 698633206726079283200000 * c ^ 3 * k ^ 3 + 6684868848766471372800000 * t * k ^ 3 + 698633206726079283200000 * b * t * k ^ 3 + 5663550089911389388800000 * c * t * k ^ 3 - 1397266413452158566400000 * a * c * t * k ^ 3 + 2095899620178237849600000 * c ^ 2 * t * k ^ 3 - 2831775044955694694400000 * t ^ 2 * k ^ 3 + 698633206726079283200000 * a * t ^ 2 * k ^ 3 - 2095899620178237849600000 * c * t ^ 2 * k ^ 3 + 698633206726079283200000 * t ^ 3 * k ^ 3 - 2990671627550720000 * tp * k ^ 3 - 9717673968051997900800000 * k ^ 4 + 151732604633088000000000 * c * k ^ 4 - 394835505143663820800000 * b * c * k ^ 4 - 21217269723928356454400000 * c ^ 2 * k ^ 4 + 394835505143663820800000 * a * c ^ 2 * k ^ 4 - 394835505143663820800000 * c ^ 3 * k ^ 4 - 151732604633088000000000 * t * k ^ 4 + 394835505143663820800000 * b * t * k ^ 4 + 42434539447856712908800000 * c * t * k ^ 4 - 789671010287327641600000 * a * c * t * k ^ 4 + 1184506515430991462400000 * c ^ 2 * t * k ^ 4 - 21217269723928356454400000 * t ^ 2 * k ^ 4 + 394835505143663820800000 * a * t ^ 2 * k ^ 4 - 1184506515430991462400000 * c * t ^ 2 * k ^ 4 + 394835505143663820800000 * t ^ 3 * k ^ 4 - 1055531162664960000 * tp * k ^ 4 - 8212608902327450363494400 * k ^ 5 - 629727252818008473600000 * c * k ^ 5 - 102973222183082393600000 * b * c * k ^ 5 - 4773287179724416614400000 * c ^ 2 * k ^ 5 + 102973222183082393600000 * a * c ^ 2 * k ^ 5 - 102973222183082393600000 * c ^ 3 * k ^ 5 + 629727252818008473600000 * t * k ^ 5 + 102973222183082393600000 * b * t * k ^ 5 + 9546574359448833228800000 * c * t * k ^ 5 - 205946444366164787200000 * a * c * t * k ^ 5 + 308919666549247180800000 * c ^ 2 * t * k ^ 5 - 4773287179724416614400000 * t ^ 2 * k ^ 5 + 102973222183082393600000 * a * t ^ 2 * k ^ 5 - 308919666549247180800000 * c * t ^ 2 * k ^ 5 + 102973222183082393600000 * t ^ 3 * k ^ 5 + 94106228174013999978905600 * k ^ 6 + 143188959480617369600000 * c * k ^ 6 - 24531423829635891200000 * b * c * k ^ 6 - 2398415071300340940800000 * c ^ 2 * k ^ 6 + 24531423829635891200000 * a * c ^ 2 * k ^ 6 - 24531423829635891200000 * c ^ 3 * k ^ 6 - 143188959480617369600000 * t * k ^ 6 + 24531423829635891200000 * b * t * k ^ 6 + 4796830142600681881600000 * c * t * k ^ 6 - 49062847659271782400000 * a * c * t * k ^ 6 + 73594271488907673600000 * c ^ 2 * t * k ^ 6 - 2398415071300340940800000 * t ^ 2 * k ^ 6 + 24531423829635891200000 * a * t ^ 2 * k ^ 6 - 73594271488907673600000 * c * t ^ 2 * k ^ 6 + 24531423829635891200000 * t ^ 3 * k ^ 6 - 98933224730389844171161600 * k ^ 7 + 108832819340285568876544000 * k ^ 8 + 333275609493520150167552000 * k ^ 9 - 419444510706170121420800000 * k ^ 10 + 48611026321886360371200000 * k ^ 11 + 348287080653149490380800000 * k ^ 12 - 179629113183980591513600000 * k ^ 13 + 85254696576406152806400000 * k ^ 14 - 44767005591820723814400000 * k ^ 15 + 36777625281704126054400000 * k ^ 16 + 5294547830364648243200000 * k ^ 17 + 6677013470405197824000000 * k ^ 18 + 783658702036008960000000 * k ^ 19 + 279665936485580800000000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 54).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 49 * 3 ^ 0 * 5 ^ 4) : R) * ((2 * ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp * lTp) - (3 * (tp - cp) ^ 2 + 2 * ap * (tp - cp) + bp)) = 0 := by
      linear_combination (43980465111040000 * ((-(2 * gBp * b * c) + 2 * gBp * a * c ^ 2 - 2 * gBp * c ^ 3 + 2 * gBp * b * t - 4 * gBp * a * c * t + 6 * gBp * c ^ 2 * t + 2 * gBp * a * t ^ 2 - 6 * gBp * c * t ^ 2 + 2 * gBp * t ^ 3) * (1))) * h_lTp + (5497558138880000 * ((-(330 * b * c) + 330 * a * c ^ 2 - 330 * c ^ 3 + 330 * b * t - 660 * a * c * t + 990 * c ^ 2 * t + 330 * a * t ^ 2 - 990 * c * t ^ 2 + 330 * t ^ 3 + 4 * b * c * k - 4 * a * c ^ 2 * k + 4 * c ^ 3 * k - 4 * b * t * k + 8 * a * c * t * k - 12 * c ^ 2 * t * k - 4 * a * t ^ 2 * k + 12 * c * t ^ 2 * k - 4 * t ^ 3 * k + 102 * b * c * k ^ 2 - 102 * a * c ^ 2 * k ^ 2 + 102 * c ^ 3 * k ^ 2 - 102 * b * t * k ^ 2 + 204 * a * c * t * k ^ 2 - 306 * c ^ 2 * t * k ^ 2 - 102 * a * t ^ 2 * k ^ 2 + 306 * c * t ^ 2 * k ^ 2 - 102 * t ^ 3 * k ^ 2 + 228 * b * c * k ^ 3 - 228 * a * c ^ 2 * k ^ 3 + 228 * c ^ 3 * k ^ 3 - 228 * b * t * k ^ 3 + 456 * a * c * t * k ^ 3 - 684 * c ^ 2 * t * k ^ 3 - 228 * a * t ^ 2 * k ^ 3 + 684 * c * t ^ 2 * k ^ 3 - 228 * t ^ 3 * k ^ 3 + 268 * b * c * k ^ 4 - 268 * a * c ^ 2 * k ^ 4 + 268 * c ^ 3 * k ^ 4 - 268 * b * t * k ^ 4 + 536 * a * c * t * k ^ 4 - 804 * c ^ 2 * t * k ^ 4 - 268 * a * t ^ 2 * k ^ 4 + 804 * c * t ^ 2 * k ^ 4 - 268 * t ^ 3 * k ^ 4 + 1098 * b * c * k ^ 5 - 1098 * a * c ^ 2 * k ^ 5 + 1098 * c ^ 3 * k ^ 5 - 1098 * b * t * k ^ 5 + 2196 * a * c * t * k ^ 5 - 3294 * c ^ 2 * t * k ^ 5 - 1098 * a * t ^ 2 * k ^ 5 + 3294 * c * t ^ 2 * k ^ 5 - 1098 * t ^ 3 * k ^ 5 + 240 * b * c * k ^ 6 - 240 * a * c ^ 2 * k ^ 6 + 240 * c ^ 3 * k ^ 6 - 240 * b * t * k ^ 6 + 480 * a * c * t * k ^ 6 - 720 * c ^ 2 * t * k ^ 6 - 240 * a * t ^ 2 * k ^ 6 + 720 * c * t ^ 2 * k ^ 6 - 240 * t ^ 3 * k ^ 6 + 118 * b * c * k ^ 7 - 118 * a * c ^ 2 * k ^ 7 + 118 * c ^ 3 * k ^ 7 - 118 * b * t * k ^ 7 + 236 * a * c * t * k ^ 7 - 354 * c ^ 2 * t * k ^ 7 - 118 * a * t ^ 2 * k ^ 7 + 354 * c * t ^ 2 * k ^ 7 - 118 * t ^ 3 * k ^ 7) * (1))) * h_gBp + (171798691840000 * ((180688 * c ^ 2 - 361376 * c * t + 180688 * t ^ 2 - 446720 * c ^ 2 * k + 893440 * c * t * k - 446720 * t ^ 2 * k + 1044656 * c ^ 2 * k ^ 2 - 2089312 * c * t * k ^ 2 + 1044656 * t ^ 2 * k ^ 2 - 591008 * c ^ 2 * k ^ 3 + 1182016 * c * t * k ^ 3 - 591008 * t ^ 2 * k ^ 3 - 5058208 * c ^ 2 * k ^ 4 + 10116416 * c * t * k ^ 4 - 5058208 * t ^ 2 * k ^ 4 - 7625680 * c ^ 2 * k ^ 5 + 15251360 * c * t * k ^ 5 - 7625680 * t ^ 2 * k ^ 5 - 1931168 * c ^ 2 * k ^ 6 + 3862336 * c * t * k ^ 6 - 1931168 * t ^ 2 * k ^ 6 - 742224 * c ^ 2 * k ^ 7 + 1484448 * c * t * k ^ 7 - 742224 * t ^ 2 * k ^ 7) * (1))) * h_a + (10737418240000 * ((-(5782016 * c) + 5782016 * t + 14295040 * c * k - 14295040 * t * k - 33428992 * c * k ^ 2 + 33428992 * t * k ^ 2 + 18912256 * c * k ^ 3 - 18912256 * t * k ^ 3 + 161862656 * c * k ^ 4 - 161862656 * t * k ^ 4 + 244021760 * c * k ^ 5 - 244021760 * t * k ^ 5 + 61797376 * c * k ^ 6 - 61797376 * t * k ^ 6 + 23751168 * c * k ^ 7 - 23751168 * t * k ^ 7) * (1))) * h_b + (67108864000 * ((65536 * cp - 65536 * tp) * (1))) * h_ap + (838860800 * ((-(5242880)) * (1))) * h_bp + (13107200 * ((-(1184156876800) + 2927624192000 * k - 6846257561600 * k ^ 2 + 3873230028800 * k ^ 3 + 33149471948800 * k ^ 4 + 49975656448000 * k ^ 5 + 12656102604800 * k ^ 6 + 4864239206400 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (2494247731200 + 14209882521600 * t - 5066090086400 * k - 35131490304000 * t * k + 14889254912000 * k ^ 2 + 82155090739200 * t * k ^ 2 - 738826649600 * k ^ 3 - 46478760345600 * t * k ^ 3 - 52730999603200 * k ^ 4 - 397793663385600 * t * k ^ 4 - 87474202214400 * k ^ 5 - 599707877376000 * t * k ^ 5 - 22012126822400 * k ^ 6 - 151873231257600 * t * k ^ 6 - 8676861542400 * k ^ 7 - 58370870476800 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(546098380800) - 19953981849600 * t - 56839530086400 * t ^ 2 + 110729625600 * k + 40528720691200 * t * k + 140525961216000 * t ^ 2 * k - 3629750681600 * k ^ 2 - 119114039296000 * t * k ^ 2 - 328620362956800 * t ^ 2 * k ^ 2 - 6658877030400 * k ^ 3 + 5910613196800 * t * k ^ 3 + 185915041382400 * t ^ 2 * k ^ 3 - 4305872486400 * k ^ 4 + 421847996825600 * t * k ^ 4 + 1591174653542400 * t ^ 2 * k ^ 4 + 2623956582400 * k ^ 5 + 699793617715200 * t * k ^ 5 + 2398831509504000 * t ^ 2 * k ^ 5 + 502477619200 * k ^ 6 + 176097014579200 * t * k ^ 6 + 607492925030400 * t ^ 2 * k ^ 6 + 441240780800 * k ^ 7 + 69414892339200 * t * k ^ 7 + 233483481907200 * t ^ 2 * k ^ 7) * (1))) * h_c + (25600 * ((75786040115200 - 187367948288000 * k + 438160483942400 * k ^ 2 - 247886721843200 * k ^ 3 - 2121566204723200 * k ^ 4 - 3198442012672000 * k ^ 5 - 809990566707200 * k ^ 6 - 311311309209600 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (30319784755200 - 70571681382400 * k + 164430138572800 * k ^ 2 - 94569811148800 * k ^ 3 - 800286624972800 * k ^ 4 - 1210254675148800 * k ^ 5 - 306284855296000 * k ^ 6 - 117856586956800 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(284326834995200) + 715541551513600 * k - 1675037245440000 * k ^ 2 + 943174818201600 * k ^ 3 + 8098590333337600 * k ^ 4 + 12198566114099200 * k ^ 5 + 3089799472742400 * k ^ 6 + 1187128960614400 * k ^ 7) * (1))) * h_t + (64 * ((-(41231686041600)) * ((1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) + (20 * cp)) + (134002979635200 + 1649267441664000 * tp - 34359738368000 * k - 635655159808000 * k ^ 2 - 1477468749824000 * k ^ 3 - 584115552256000 * k ^ 4 + 195850508697600 * k ^ 5 + 68719476736000 * k ^ 6 + 51539607552000 * k ^ 7) * (1))) * h_cp + (1 * ((-(16492674416640000)) * ((1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) + (8 * tp)) + (-(8246337208320000) + 5497558138880000 * k - 30236569763840000 * k ^ 2 - 27487790694400000 * k ^ 3 + 27487790694400000 * k ^ 4 - 57724360458240000 * k ^ 5 - 10995116277760000 * k ^ 6 - 8246337208320000 * k ^ 7) * (1))) * h_tp + (-(521028193266276761600) + 1084057991847608320000 * c + 915332435007242240000 * b * c + 1494645870228930560000 * c ^ 2 - 915332435007242240000 * a * c ^ 2 + 915332435007242240000 * c ^ 3 - 549403970167111680000 * t - 915332435007242240000 * b * t - 2989291740457861120000 * c * t + 1830664870014484480000 * a * c * t - 2745997305021726720000 * c ^ 2 * t + 2713058685432627200000 * t ^ 2 - 915332435007242240000 * a * t ^ 2 + 2745997305021726720000 * c * t ^ 2 - 915332435007242240000 * t ^ 3 + 2699373332207658598400 * k - 4759472475828387840000 * c * k - 1358171738210304000000 * b * c * k - 4293920011174543360000 * c ^ 2 * k + 1358171738210304000000 * a * c ^ 2 * k - 1358171738210304000000 * c ^ 3 * k + 2881995898261340160000 * t * k + 1358171738210304000000 * b * t * k + 8587840022349086720000 * c * t * k - 2716343476420608000000 * a * c * t * k + 4074515214630912000000 * c ^ 2 * t * k - 7354234705228595200000 * t ^ 2 * k + 1358171738210304000000 * a * t ^ 2 * k - 4074515214630912000000 * c * t ^ 2 * k + 1358171738210304000000 * t ^ 3 * k - 13457233726751008358400 * k ^ 2 + 13846111445676195840000 * c * k ^ 2 - 2423235666688081920000 * b * c * k ^ 2 + 13136327211923537920000 * c ^ 2 * k ^ 2 + 2423235666688081920000 * a * c ^ 2 * k ^ 2 - 2423235666688081920000 * c ^ 3 * k ^ 2 - 12011350894848245760000 * t * k ^ 2 + 2423235666688081920000 * b * t * k ^ 2 - 26272654423847075840000 * c * t * k ^ 2 - 4846471333376163840000 * a * c * t * k ^ 2 + 7269707000064245760000 * c ^ 2 * t * k ^ 2 + 13136327211923537920000 * t ^ 2 * k ^ 2 + 2423235666688081920000 * a * t ^ 2 * k ^ 2 - 7269707000064245760000 * c * t ^ 2 * k ^ 2 + 2423235666688081920000 * t ^ 3 * k ^ 2 + 31272924962680209408000 * k ^ 3 - 24577861703235010560000 * c * k ^ 3 - 2326412672746127360000 * b * c * k ^ 3 - 10071400066590965760000 * c ^ 2 * k ^ 3 + 2326412672746127360000 * a * c ^ 2 * k ^ 3 - 2326412672746127360000 * c ^ 3 * k ^ 3 + 23812783029721497600000 * t * k ^ 3 + 2326412672746127360000 * b * t * k ^ 3 + 20142800133181931520000 * c * t * k ^ 3 - 4652825345492254720000 * a * c * t * k ^ 3 + 6979238018238382080000 * c ^ 2 * t * k ^ 3 - 10071400066590965760000 * t ^ 2 * k ^ 3 + 2326412672746127360000 * a * t ^ 2 * k ^ 3 - 6979238018238382080000 * c * t ^ 2 * k ^ 3 + 2326412672746127360000 * t ^ 3 * k ^ 3 - 34600593502530174976000 * k ^ 4 + 541179623191347200000 * c * k ^ 4 - 1541339380281507840000 * b * c * k ^ 4 - 75575470495880970240000 * c ^ 2 * k ^ 4 + 1541339380281507840000 * a * c ^ 2 * k ^ 4 - 1541339380281507840000 * c ^ 3 * k ^ 4 - 541179623191347200000 * t * k ^ 4 + 1541339380281507840000 * b * t * k ^ 4 + 151150940991761940480000 * c * t * k ^ 4 - 3082678760563015680000 * a * c * t * k ^ 4 + 4624018140844523520000 * c ^ 2 * t * k ^ 4 - 75575470495880970240000 * t ^ 2 * k ^ 4 + 1541339380281507840000 * a * t ^ 2 * k ^ 4 - 4624018140844523520000 * c * t ^ 2 * k ^ 4 + 1541339380281507840000 * t ^ 3 * k ^ 4 - 29449344520961392640000 * k ^ 5 - 2243278598569984000000 * c * k ^ 5 - 393548196929863680000 * b * c * k ^ 5 - 17000695517916692480000 * c ^ 2 * k ^ 5 + 393548196929863680000 * a * c ^ 2 * k ^ 5 - 393548196929863680000 * c ^ 3 * k ^ 5 + 2243278598569984000000 * t * k ^ 5 + 393548196929863680000 * b * t * k ^ 5 + 34001391035833384960000 * c * t * k ^ 5 - 787096393859727360000 * a * c * t * k ^ 5 + 1180644590789591040000 * c ^ 2 * t * k ^ 5 - 17000695517916692480000 * t ^ 2 * k ^ 5 + 393548196929863680000 * a * t ^ 2 * k ^ 5 - 1180644590789591040000 * c * t ^ 2 * k ^ 5 + 393548196929863680000 * t ^ 3 * k ^ 5 + 335480440951406592000000 * k ^ 6 + 510052449009008640000 * c * k ^ 6 - 108334880684769280000 * b * c * k ^ 6 - 8543378520900894720000 * c ^ 2 * k ^ 6 + 108334880684769280000 * a * c ^ 2 * k ^ 6 - 108334880684769280000 * c ^ 3 * k ^ 6 - 510052449009008640000 * t * k ^ 6 + 108334880684769280000 * b * t * k ^ 6 + 17086757041801789440000 * c * t * k ^ 6 - 216669761369538560000 * a * c * t * k ^ 6 + 325004642054307840000 * c ^ 2 * t * k ^ 6 - 8543378520900894720000 * t ^ 2 * k ^ 6 + 108334880684769280000 * a * t ^ 2 * k ^ 6 - 325004642054307840000 * c * t ^ 2 * k ^ 6 + 108334880684769280000 * t ^ 3 * k ^ 6 - 352277160054300344320000 * k ^ 7 + 386970689880247500800000 * k ^ 8 + 1187592523822001029120000 * k ^ 9 - 1493861686166494904320000 * k ^ 10 + 172691749715616727040000 * k ^ 11 + 1240859064022083829760000 * k ^ 12 - 639974050071838720000000 * k ^ 13 + 303754505721930055680000 * k ^ 14 - 159494122153464299520000 * k ^ 15 + 131005834804739440640000 * k ^ 16 + 18854180064570900480000 * k ^ 17 + 23783654561520025600000 * k ^ 18 + 2791209051357184000000 * k ^ 19 + 996196189470720000000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 49).mul (hu3.pow 0)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 40 * 3 ^ 0 * 5 ^ 2) : R) * (((-cp)) - (((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lTp ^ 2 - ap - 2 * (tp - cp))) = 0 := by
      linear_combination (429496729600 * ((b * c - a * c ^ 2 + c ^ 3 - b * t + 2 * a * c * t - 3 * c ^ 2 * t - a * t ^ 2 + 3 * c * t ^ 2 - t ^ 3) * ((165 - 2 * k - 51 * k ^ 2 - 114 * k ^ 3 - 134 * k ^ 4 - 549 * k ^ 5 - 120 * k ^ 6 - 59 * k ^ 7) + (8 * lTp)))) * h_lTp + (13421772800 * ((-(51720 * c ^ 2) + 103440 * c * t - 51720 * t ^ 2 + 59136 * c ^ 2 * k - 118272 * c * t * k + 59136 * t ^ 2 * k - 128856 * c ^ 2 * k ^ 2 + 257712 * c * t * k ^ 2 - 128856 * t ^ 2 * k ^ 2 + 97104 * c ^ 2 * k ^ 3 - 194208 * c * t * k ^ 3 + 97104 * t ^ 2 * k ^ 3 + 688464 * c ^ 2 * k ^ 4 - 1376928 * c * t * k ^ 4 + 688464 * t ^ 2 * k ^ 4 + 1096712 * c ^ 2 * k ^ 5 - 2193424 * c * t * k ^ 5 + 1096712 * t ^ 2 * k ^ 5 + 274512 * c ^ 2 * k ^ 6 - 549024 * c * t * k ^ 6 + 274512 * t ^ 2 * k ^ 6 + 107688 * c ^ 2 * k ^ 7 - 215376 * c * t * k ^ 7 + 107688 * t ^ 2 * k ^ 7) * (1))) * h_a + (838860800 * ((1655040 * c - 1655040 * t - 1892352 * c * k + 1892352 * t * k + 4123392 * c * k ^ 2 - 4123392 * t * k ^ 2 - 3107328 * c * k ^ 3 + 3107328 * t * k ^ 3 - 22030848 * c * k ^ 4 + 22030848 * t * k ^ 4 - 35094784 * c * k ^ 5 + 35094784 * t * k ^ 5 - 8784384 * c * k ^ 6 + 8784384 * t * k ^ 6 - 3446016 * c * k ^ 7 + 3446016 * t * k ^ 7) * (1))) * h_b + (5242880 * ((32768) * (1))) * h_ap + (81920 * ((4236902400 - 4844421120 * k + 10555883520 * k ^ 2 - 7954759680 * k ^ 3 - 56398970880 * k ^ 4 - 89842647040 * k ^ 5 - 22488023040 * k ^ 6 - 8821800960 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (-(4839833600) - 50842828800 * t - 1477181440 * k + 58133053440 * t * k - 34836971520 * k ^ 2 - 126670602240 * t * k ^ 2 + 3896770560 * k ^ 3 + 95457116160 * t * k ^ 3 + 100153425920 * k ^ 4 + 676787650560 * t * k ^ 4 + 147419955200 * k ^ 5 + 1078111764480 * t * k ^ 5 + 37748736000 * k ^ 6 + 269856276480 * t * k ^ 6 + 14288814080 * k ^ 7 + 105861611520 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(519045120) + 38718668800 * t + 203371315200 * t ^ 2 + 1955594240 * k + 11817451520 * t * k - 232532213760 * t ^ 2 * k + 9604956160 * k ^ 2 + 278695772160 * t * k ^ 2 + 506682408960 * t ^ 2 * k ^ 2 + 12048138240 * k ^ 3 - 31174164480 * t * k ^ 3 - 381828464640 * t ^ 2 * k ^ 3 + 4262461440 * k ^ 4 - 801227407360 * t * k ^ 4 - 2707150602240 * t ^ 2 * k ^ 4 - 2112880640 * k ^ 5 - 1179359641600 * t * k ^ 5 - 4312447057920 * t ^ 2 * k ^ 5 - 597688320 * k ^ 6 - 301989888000 * t * k ^ 6 - 1079425105920 * t ^ 2 * k ^ 6 - 398458880 * k ^ 7 - 114310512640 * t * k ^ 7 - 423446446080 * t ^ 2 * k ^ 7) * (1))) * h_c + (160 * ((-(271161753600) + 310042951680 * k - 675576545280 * k ^ 2 + 509104619520 * k ^ 3 + 3609534136320 * k ^ 4 + 5749929410560 * k ^ 5 + 1439233474560 * k ^ 6 + 564595261440 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (-(719155363840) + 10234101760 * k + 218691010560 * k ^ 2 + 498786631680 * k ^ 3 + 601127649280 * k ^ 4 + 2418351800320 * k ^ 5 + 529488936960 * k ^ 6 + 259627417600 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(735513149440) - 1489816780800 * k + 3937948139520 * k ^ 2 - 1063004405760 * k ^ 3 - 15961172213760 * k ^ 4 - 21233244569600 * k ^ 5 - 5532454748160 * k ^ 6 - 2021318983680 * k ^ 7) * (1))) * h_t + (8 * ((-(515396075520)) * (1))) * h_cp + (1 * ((6871947673600) * (1))) * h_tp + (9375356603596800 - 23431838328422400 * c - 10520522391552000 * b * c - 38777649102848000 * c ^ 2 + 10520522391552000 * a * c ^ 2 - 10520522391552000 * c ^ 3 + 17206497981235200 * t + 10520522391552000 * b * t + 77555298205696000 * c * t - 21041044783104000 * a * c * t + 31561567174656000 * c ^ 2 * t - 54417343014502400 * t ^ 2 + 10520522391552000 * a * t ^ 2 - 31561567174656000 * c * t ^ 2 + 10520522391552000 * t ^ 3 - 41269636104192000 * k + 75107596343705600 * c * k + 14594728368537600 * b * c * k + 56400114666700800 * c ^ 2 * k - 14594728368537600 * a * c ^ 2 * k + 14594728368537600 * c ^ 3 * k - 53268761385369600 * t * k - 14594728368537600 * b * t * k - 112800229333401600 * c * t * k + 29189456737075200 * a * c * t * k - 43784185105612800 * c ^ 2 * t * k + 91088847529574400 * t ^ 2 * k - 14594728368537600 * a * t ^ 2 * k + 43784185105612800 * c * t ^ 2 * k - 14594728368537600 * t ^ 3 * k + 201780596886732800 * k ^ 2 - 171927755607244800 * c * k ^ 2 + 25668442547814400 * b * c * k ^ 2 - 116266053192908800 * c ^ 2 * k ^ 2 - 25668442547814400 * a * c ^ 2 * k ^ 2 + 25668442547814400 * c ^ 3 * k ^ 2 + 150673465697894400 * t * k ^ 2 - 25668442547814400 * b * t * k ^ 2 + 232532106385817600 * c * t * k ^ 2 + 51336885095628800 * a * c * t * k ^ 2 - 77005327643443200 * c ^ 2 * t * k ^ 2 - 116266053192908800 * t ^ 2 * k ^ 2 - 25668442547814400 * a * t ^ 2 * k ^ 2 + 77005327643443200 * c * t ^ 2 * k ^ 2 - 25668442547814400 * t ^ 3 * k ^ 2 - 385224649631334400 * k ^ 3 + 280133014179020800 * c * k ^ 3 + 22784801505280000 * b * c * k ^ 3 + 77803976812134400 * c ^ 2 * k ^ 3 - 22784801505280000 * a * c ^ 2 * k ^ 3 + 22784801505280000 * c ^ 3 * k ^ 3 - 271460830963302400 * t * k ^ 3 - 22784801505280000 * b * t * k ^ 3 - 155607953624268800 * c * t * k ^ 3 + 45569603010560000 * a * c * t * k ^ 3 - 68354404515840000 * c ^ 2 * t * k ^ 3 + 77803976812134400 * t ^ 2 * k ^ 3 - 22784801505280000 * a * t ^ 2 * k ^ 3 + 68354404515840000 * c * t ^ 2 * k ^ 3 - 22784801505280000 * t ^ 3 * k ^ 3 + 358149504630784000 * k ^ 4 - 7748121001984000 * c * k ^ 4 + 18956267657625600 * b * c * k ^ 4 + 851064949571584000 * c ^ 2 * k ^ 4 - 18956267657625600 * a * c ^ 2 * k ^ 4 + 18956267657625600 * c ^ 3 * k ^ 4 + 7748121001984000 * t * k ^ 4 - 18956267657625600 * b * t * k ^ 4 - 1702129899143168000 * c * t * k ^ 4 + 37912535315251200 * a * c * t * k ^ 4 - 56868802972876800 * c ^ 2 * t * k ^ 4 + 851064949571584000 * t ^ 2 * k ^ 4 - 18956267657625600 * a * t ^ 2 * k ^ 4 + 56868802972876800 * c * t ^ 2 * k ^ 4 - 18956267657625600 * t ^ 3 * k ^ 4 + 787612216747622400 * k ^ 5 + 25732437560524800 * c * k ^ 5 + 4586595575398400 * b * c * k ^ 5 + 187597406915788800 * c ^ 2 * k ^ 5 - 4586595575398400 * a * c ^ 2 * k ^ 5 + 4586595575398400 * c ^ 3 * k ^ 5 - 25732437560524800 * t * k ^ 5 - 4586595575398400 * b * t * k ^ 5 - 375194813831577600 * c * t * k ^ 5 + 9173191150796800 * a * c * t * k ^ 5 - 13759786726195200 * c ^ 2 * t * k ^ 5 + 187597406915788800 * t ^ 2 * k ^ 5 - 4586595575398400 * a * t ^ 2 * k ^ 5 + 13759786726195200 * c * t ^ 2 * k ^ 5 - 4586595575398400 * t ^ 3 * k ^ 5 - 4419305008739123200 * k ^ 6 - 5781455477145600 * c * k ^ 6 + 1495078115737600 * b * c * k ^ 6 + 96839379242188800 * c ^ 2 * k ^ 6 - 1495078115737600 * a * c ^ 2 * k ^ 6 + 1495078115737600 * c ^ 3 * k ^ 6 + 5781455477145600 * t * k ^ 6 - 1495078115737600 * b * t * k ^ 6 - 193678758484377600 * c * t * k ^ 6 + 2990156231475200 * a * c * t * k ^ 6 - 4485234347212800 * c ^ 2 * t * k ^ 6 + 96839379242188800 * t ^ 2 * k ^ 6 - 1495078115737600 * a * t ^ 2 * k ^ 6 + 4485234347212800 * c * t ^ 2 * k ^ 6 - 1495078115737600 * t ^ 3 * k ^ 6 + 3686127227633664000 * k ^ 7 - 2755678840448614400 * k ^ 8 - 14470042280263680000 * k ^ 9 + 16379328028527820800 * k ^ 10 - 876585705642393600 * k ^ 11 - 14595825383715635200 * k ^ 12 + 7529771642650624000 * k ^ 13 - 3604300094557388800 * k ^ 14 + 1877341036452249600 * k ^ 15 - 1486183540457472000 * k ^ 16 - 200959157547827200 * k ^ 17 - 268453642502144000 * k ^ 18 - 31043050536960000 * k ^ 19 - 11291905228800000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 40).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 0) : R) * ((g2p) - (-(lTp * ((-cp) - (tp - cp)) + gBp))) = 0 := by
      linear_combination (512 * ((1) * (1))) * h_g2p + (64 * ((-(2 * tp)) * (1))) * h_lTp + (8 * ((16) * (1))) * h_gBp + (1 * ((-(2640) + 32 * k + 816 * k ^ 2 + 1824 * k ^ 3 + 2144 * k ^ 4 + 8784 * k ^ 5 + 1920 * k ^ 6 + 944 * k ^ 7) * (1))) * h_tp + (6448 - 8880 * k - 15616 * k ^ 2 - 13792 * k ^ 3 - 11648 * k ^ 4 - 2864 * k ^ 5 - 944 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 0) : R) * ((lSp * ((-cp) - (tp - cp))) - (g2p - gBp)) = 0 := by
      linear_combination (128 * ((-(tp)) * (1))) * h_lSp + (64 * ((-(8)) * (1))) * h_g2p + (8 * ((16) * (1))) * h_gBp + (1 * ((1744 + 608 * k - 2096 * k ^ 2 - 544 * k ^ 3 + 5536 * k ^ 4 + 4144 * k ^ 5 + 1280 * k ^ 6 + 336 * k ^ 7) * (1))) * h_tp + (3664 - 5968 * k - 10752 * k ^ 2 - 11296 * k ^ 3 - 5760 * k ^ 4 - 1616 * k ^ 5 - 336 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 40 * 3 ^ 0 * 5 ^ 2) : R) * (((-cp)) - (((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lSp ^ 2 - ap - (tp - cp) - (-cp))) = 0 := by
      linear_combination (429496729600 * ((b * c - a * c ^ 2 + c ^ 3 - b * t + 2 * a * c * t - 3 * c ^ 2 * t - a * t ^ 2 + 3 * c * t ^ 2 - t ^ 3) * ((-(109) - 38 * k + 131 * k ^ 2 + 34 * k ^ 3 - 346 * k ^ 4 - 259 * k ^ 5 - 80 * k ^ 6 - 21 * k ^ 7) + (8 * lSp)))) * h_lSp + (13421772800 * ((-(24936 * c ^ 2) + 49872 * c * t - 24936 * t ^ 2 + 22208 * c ^ 2 * k - 44416 * c * t * k + 22208 * t ^ 2 * k - 46520 * c ^ 2 * k ^ 2 + 93040 * c * t * k ^ 2 - 46520 * t ^ 2 * k ^ 2 + 40208 * c ^ 2 * k ^ 3 - 80416 * c * t * k ^ 3 + 40208 * t ^ 2 * k ^ 3 + 262288 * c ^ 2 * k ^ 4 - 524576 * c * t * k ^ 4 + 262288 * t ^ 2 * k ^ 4 + 429160 * c ^ 2 * k ^ 5 - 858320 * c * t * k ^ 5 + 429160 * t ^ 2 * k ^ 5 + 106832 * c ^ 2 * k ^ 6 - 213664 * c * t * k ^ 6 + 106832 * t ^ 2 * k ^ 6 + 42312 * c ^ 2 * k ^ 7 - 84624 * c * t * k ^ 7 + 42312 * t ^ 2 * k ^ 7) * (1))) * h_a + (838860800 * ((797952 * c - 797952 * t - 710656 * c * k + 710656 * t * k + 1488640 * c * k ^ 2 - 1488640 * t * k ^ 2 - 1286656 * c * k ^ 3 + 1286656 * t * k ^ 3 - 8393216 * c * k ^ 4 + 8393216 * t * k ^ 4 - 13733120 * c * k ^ 5 + 13733120 * t * k ^ 5 - 3418624 * c * k ^ 6 + 3418624 * t * k ^ 6 - 1353984 * c * k ^ 7 + 1353984 * t * k ^ 7) * (1))) * h_b + (5242880 * ((32768) * (1))) * h_ap + (81920 * ((2042757120 - 1819279360 * k + 3810918400 * k ^ 2 - 3293839360 * k ^ 3 - 21486632960 * k ^ 4 - 35156787200 * k ^ 5 - 8751677440 * k ^ 6 - 3466199040 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (-(1958871040) - 24513085440 * t - 2510028800 * k + 21831352320 * t * k - 15105392640 * k ^ 2 - 45731020800 * t * k ^ 2 + 1993605120 * k ^ 3 + 39526072320 * t * k ^ 3 + 40169635840 * k ^ 4 + 257839595520 * t * k ^ 4 + 55892377600 * k ^ 5 + 421881446400 * t * k ^ 5 + 14438891520 * k ^ 6 + 105020129280 * t * k ^ 6 + 5352325120 * k ^ 7 + 41594388480 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(477102080) + 15670968320 * t + 98052341760 * t ^ 2 + 1158676480 * k + 20080230400 * t * k - 87325409280 * t ^ 2 * k + 4320133120 * k ^ 2 + 120843141120 * t * k ^ 2 + 182924083200 * t ^ 2 * k ^ 2 + 4729077760 * k ^ 3 - 15948840960 * t * k ^ 3 - 158104289280 * t ^ 2 * k ^ 3 + 1032847360 * k ^ 4 - 321357086720 * t * k ^ 4 - 1031358382080 * t ^ 2 * k ^ 4 - 351272960 * k ^ 5 - 447139020800 * t * k ^ 5 - 1687525785600 * t ^ 2 * k ^ 5 - 178257920 * k ^ 6 - 115511132160 * t * k ^ 6 - 420080517120 * t ^ 2 * k ^ 6 - 83886080 * k ^ 7 - 42818600960 * t * k ^ 7 - 166377553920 * t ^ 2 * k ^ 7) * (1))) * h_c + (160 * ((-(130736455680) + 116433879040 * k - 243898777600 * k ^ 2 + 210805719040 * k ^ 3 + 1375144509440 * k ^ 4 + 2250034380800 * k ^ 5 + 560107356160 * k ^ 6 + 221836738560 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (-(402737070080) - 17280532480 * k + 179432325120 * k ^ 2 + 255181455360 * k ^ 3 + 82376130560 * k ^ 4 + 990610718720 * k ^ 5 + 203339857920 * k ^ 6 + 110310195200 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(515396075520) - 620085903360 * k + 1709933854720 * k ^ 2 - 300647710720 * k ^ 3 - 6501506744320 * k ^ 4 - 8181912698880 * k ^ 5 - 2160905420800 * k ^ 6 - 770409758720 * k ^ 7) * (1))) * h_t + (8 * ((-(515396075520)) * (1))) * h_cp + (1 * ((3435973836800) * (1))) * h_tp + (4311885440614400 - 11222964292812800 * c - 5607079804928000 * b * c - 19187014775603200 * c ^ 2 + 5607079804928000 * a * c ^ 2 - 5607079804928000 * c ^ 3 + 8747130395033600 * t + 5607079804928000 * b * t + 38374029551206400 * c * t - 11214159609856000 * a * c * t + 16821239414784000 * c ^ 2 * t - 25662966464512000 * t ^ 2 + 5607079804928000 * a * t ^ 2 - 16821239414784000 * c * t ^ 2 + 5607079804928000 * t ^ 3 - 18146471706624000 * k + 33339039390105600 * c * k + 7489134474035200 * b * c * k + 23558647237836800 * c ^ 2 * k - 7489134474035200 * a * c ^ 2 * k + 7489134474035200 * c ^ 3 * k - 24657407246336000 * t * k - 7489134474035200 * b * t * k - 47117294475673600 * c * t * k + 14978268948070400 * a * c * t * k - 22467403422105600 * c ^ 2 * t * k + 37188296454963200 * t ^ 2 * k - 7489134474035200 * a * t ^ 2 * k + 22467403422105600 * c * t ^ 2 * k - 7489134474035200 * t ^ 3 * k + 88191918931968000 * k ^ 2 - 70263302730547200 * c * k ^ 2 + 15113130921164800 * b * c * k ^ 2 - 39777839611904000 * c ^ 2 * k ^ 2 - 15113130921164800 * a * c ^ 2 * k ^ 2 + 15113130921164800 * c ^ 3 * k ^ 2 + 61829490199756800 * t * k ^ 2 - 15113130921164800 * b * t * k ^ 2 + 79555679223808000 * c * t * k ^ 2 + 30226261842329600 * a * c * t * k ^ 2 - 45339392763494400 * c ^ 2 * t * k ^ 2 - 39777839611904000 * t ^ 2 * k ^ 2 - 15113130921164800 * a * t ^ 2 * k ^ 2 + 45339392763494400 * c * t ^ 2 * k ^ 2 - 15113130921164800 * t ^ 3 * k ^ 2 - 156920777487155200 * k ^ 3 + 110346944013926400 * c * k ^ 3 + 11748453541478400 * b * c * k ^ 3 + 23992331560550400 * c ^ 2 * k ^ 3 - 11748453541478400 * a * c ^ 2 * k ^ 3 + 11748453541478400 * c ^ 3 * k ^ 3 - 106939531709644800 * t * k ^ 3 - 11748453541478400 * b * t * k ^ 3 - 47984663121100800 * c * t * k ^ 3 + 23496907082956800 * a * c * t * k ^ 3 - 35245360624435200 * c ^ 2 * t * k ^ 3 + 23992331560550400 * t ^ 2 * k ^ 3 - 11748453541478400 * a * t ^ 2 * k ^ 3 + 35245360624435200 * c * t ^ 2 * k ^ 3 - 11748453541478400 * t ^ 3 * k ^ 3 + 134559117502054400 * k ^ 4 - 3336330595532800 * c * k ^ 4 + 4841287136051200 * b * c * k ^ 4 + 333383951450112000 * c ^ 2 * k ^ 4 - 4841287136051200 * a * c ^ 2 * k ^ 4 + 4841287136051200 * c ^ 3 * k ^ 4 + 3336330595532800 * t * k ^ 4 - 4841287136051200 * b * t * k ^ 4 - 666767902900224000 * c * t * k ^ 4 + 9682574272102400 * a * c * t * k ^ 4 - 14523861408153600 * c ^ 2 * t * k ^ 4 + 333383951450112000 * t ^ 2 * k ^ 4 - 4841287136051200 * a * t ^ 2 * k ^ 4 + 14523861408153600 * c * t ^ 2 * k ^ 4 - 4841287136051200 * t ^ 3 * k ^ 4 + 391571349648179200 * k ^ 5 + 10165758092902400 * c * k ^ 5 + 1253700953702400 * b * c * k ^ 5 + 72785629649305600 * c ^ 2 * k ^ 5 - 1253700953702400 * a * c ^ 2 * k ^ 5 + 1253700953702400 * c ^ 3 * k ^ 5 - 10165758092902400 * t * k ^ 5 - 1253700953702400 * b * t * k ^ 5 - 145571259298611200 * c * t * k ^ 5 + 2507401907404800 * a * c * t * k ^ 5 - 3761102861107200 * c ^ 2 * t * k ^ 5 + 72785629649305600 * t ^ 2 * k ^ 5 - 1253700953702400 * a * t ^ 2 * k ^ 5 + 3761102861107200 * c * t ^ 2 * k ^ 5 - 1253700953702400 * t ^ 3 * k ^ 5 - 1847967976574156800 * k ^ 6 - 2271608202854400 * c * k ^ 6 + 189408057753600 * b * c * k ^ 6 + 38049437397811200 * c ^ 2 * k ^ 6 - 189408057753600 * a * c ^ 2 * k ^ 6 + 189408057753600 * c ^ 3 * k ^ 6 + 2271608202854400 * t * k ^ 6 - 189408057753600 * b * t * k ^ 6 - 76098874795622400 * c * t * k ^ 6 + 378816115507200 * a * c * t * k ^ 6 - 568224173260800 * c ^ 2 * t * k ^ 6 + 38049437397811200 * t ^ 2 * k ^ 6 - 189408057753600 * a * t ^ 2 * k ^ 6 + 568224173260800 * c * t ^ 2 * k ^ 6 - 189408057753600 * t ^ 3 * k ^ 6 + 1392789818861158400 * k ^ 7 - 787706840245862400 * k ^ 8 - 5867963641390694400 * k ^ 9 + 6335481132770918400 * k ^ 10 - 148857318644121600 * k ^ 11 - 5830901046548889600 * k ^ 12 + 3008418392152473600 * k ^ 13 - 1445348588598067200 * k ^ 14 + 750201065177088000 * k ^ 15 - 584163125729689600 * k ^ 16 - 76651959209164800 * k ^ 17 - 105273607847936000 * k ^ 18 - 12089494077440000 * k ^ 19 - 4436734771200000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 40).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 21 * 3 ^ 0 * 5 ^ 2) : R) * ((Polynomial.eval (t - c) N1) - ((tp - cp) * Polynomial.eval (t - c) D1)) = 0 := by
      linear_combination (163840 * ((1) * (1))) * he_epN1 + (163840 * ((320 * cp - 320 * tp) * (1))) * he_epD1 + (10240 * ((-(120) + 400 * k - 120 * k ^ 2 - 880 * k ^ 3 - 720 * k ^ 4 + 840 * k ^ 5 + 160 * k ^ 6 + 120 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (224 + 960 * t - 1280 * cp + 1280 * tp - 3200 * t * k - 320 * k ^ 2 + 960 * t * k ^ 2 - 640 * k ^ 3 + 7040 * t * k ^ 3 - 160 * k ^ 4 + 5760 * t * k ^ 4 - 128 * k ^ 5 - 6720 * t * k ^ 5 - 1280 * t * k ^ 6 - 960 * t * k ^ 7) * (1))) * h_c + (160 * ((-(1920) + 6400 * k - 1920 * k ^ 2 - 14080 * k ^ 3 - 11520 * k ^ 4 + 13440 * k ^ 5 + 2560 * k ^ 6 + 1920 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(2048) + 40960 * cp - 40960 * tp + 20480 * k + 40960 * k ^ 2 + 40960 * k ^ 3 + 10240 * k ^ 4 + 4096 * k ^ 5) * (1))) * h_t + (8 * ((-(204800) + 163840 * k - 1433600 * k ^ 2 - 1064960 * k ^ 3 + 2211840 * k ^ 4 - 1351680 * k ^ 5 - 81920 * k ^ 6 - 204800 * k ^ 7) * (1))) * h_cp + (1 * ((4096000 - 3276800 * k + 28672000 * k ^ 2 + 21299200 * k ^ 3 - 44236800 * k ^ 4 + 27033600 * k ^ 5 + 1638400 * k ^ 6 + 4096000 * k ^ 7) * (1))) * h_tp + (-(13004800) - 16384000 * t + 52736000 * k + 9830400 * t * k - 161075200 * k ^ 2 + 100864000 * k ^ 3 + 271974400 * k ^ 4 - 1122304000 * k ^ 5 + 382156800 * k ^ 6 + 958054400 * k ^ 7 - 917094400 * k ^ 8 + 253132800 * k ^ 9 - 100864000 * k ^ 10 + 102092800 * k ^ 11 + 8704000 * k ^ 12 + 7680000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 21).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 21 * 3 ^ 0 * 5 ^ 0) : R) * ((Polynomial.eval (t - c) W1) - (gBp * l1 * Polynomial.eval (t - c) D1 ^ 2)) = 0 := by
      linear_combination (32768 * ((1) * (1))) * he_epW1 + (32768 * ((-(64 * gBp * l1)) * ((-(c) + t) + (1 * Polynomial.eval ((t - c)) D1)))) * he_epD1 + (4096 * ((-(64 * l1 * c ^ 2) + 128 * l1 * c * t - 64 * l1 * t ^ 2) * (1))) * h_gBp + (1024 * ((-(2752 * c ^ 2) + 5504 * c * t - 2752 * t ^ 2 + 6400 * c ^ 2 * k - 12800 * c * t * k + 6400 * t ^ 2 * k - 14912 * c ^ 2 * k ^ 2 + 29824 * c * t * k ^ 2 - 14912 * t ^ 2 * k ^ 2 + 8576 * c ^ 2 * k ^ 3 - 17152 * c * t * k ^ 3 + 8576 * t ^ 2 * k ^ 3 + 72576 * c ^ 2 * k ^ 4 - 145152 * c * t * k ^ 4 + 72576 * t ^ 2 * k ^ 4 + 109760 * c ^ 2 * k ^ 5 - 219520 * c * t * k ^ 5 + 109760 * t ^ 2 * k ^ 5 + 27776 * c ^ 2 * k ^ 6 - 55552 * c * t * k ^ 6 + 27776 * t ^ 2 * k ^ 6 + 10688 * c ^ 2 * k ^ 7 - 21376 * c * t * k ^ 7 + 10688 * t ^ 2 * k ^ 7) * (1))) * h_l1 + (64 * ((12288 - 3072 * k + 90112 * k ^ 2 + 128000 * k ^ 3 + 25600 * k ^ 4 - 136704 * k ^ 5 - 31744 * k ^ 6 - 16896 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(98304 * t) + 24576 * t * k - 720896 * t * k ^ 2 - 1024000 * t * k ^ 3 - 204800 * t * k ^ 4 + 1093632 * t * k ^ 5 + 253952 * t * k ^ 6 + 135168 * t * k ^ 7) * (1))) * h_c + (1 * ((196608 - 49152 * k + 1441792 * k ^ 2 + 2048000 * k ^ 3 + 409600 * k ^ 4 - 2187264 * k ^ 5 - 507904 * k ^ 6 - 270336 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(425984) + 524288 * k - 2621440 * k ^ 2 - 4456448 * k ^ 3 - 1409024 * k ^ 4 + 4653056 * k ^ 5 + 1048576 * k ^ 6 + 589824 * k ^ 7) * (1))) * h_t + (13369344 - 21823488 * c ^ 2 + 9699328 * t + 43646976 * c * t - 21823488 * t ^ 2 - 21282816 * k + 40239104 * c ^ 2 * k - 8650752 * t * k - 80478208 * c * t * k + 40239104 * t ^ 2 * k + 125059072 * k ^ 2 - 8519680 * c ^ 2 * k ^ 2 + 17039360 * c * t * k ^ 2 - 8519680 * t ^ 2 * k ^ 2 + 28459008 * k ^ 3 - 6029312 * c ^ 2 * k ^ 3 + 12058624 * c * t * k ^ 3 - 6029312 * t ^ 2 * k ^ 3 + 21692416 * k ^ 4 - 386138112 * c ^ 2 * k ^ 4 + 772276224 * c * t * k ^ 4 - 386138112 * t ^ 2 * k ^ 4 + 622190592 * k ^ 5 - 80936960 * c ^ 2 * k ^ 5 + 161873920 * c * t * k ^ 5 - 80936960 * t ^ 2 * k ^ 5 - 551018496 * k ^ 6 - 43778048 * c ^ 2 * k ^ 6 + 87556096 * c * t * k ^ 6 - 43778048 * t ^ 2 * k ^ 6 - 485498880 * k ^ 7 + 697917440 * k ^ 8 - 210042880 * k ^ 9 + 35741696 * k ^ 10 - 96477184 * k ^ 11 - 11345920 * k ^ 12 - 6758400 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 21).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 25 * 3 ^ 0 * 5 ^ 3) : R) * ((Polynomial.eval (t - c) N2) - ((tp - cp) * Polynomial.eval (t - c) D2)) = 0 := by
      linear_combination (26214400 * ((1) * (1))) * he_epN2 + (163840 * ((160 * cp - 160 * tp) * (1))) * he_epD2 + (10240 * ((3360 - 31360 * k + 10080 * k ^ 2 + 75200 * k ^ 3 + 68800 * k ^ 4 - 37920 * k ^ 5 - 6080 * k ^ 6 - 6560 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(12800) - 26880 * t - 102400 * cp + 102400 * tp + 10240 * k + 250880 * t * k - 23040 * k ^ 2 - 80640 * t * k ^ 2 - 128000 * k ^ 3 - 601600 * t * k ^ 3 - 102400 * k ^ 4 - 550400 * t * k ^ 4 + 38400 * k ^ 5 + 303360 * t * k ^ 5 + 5120 * k ^ 6 + 48640 * t * k ^ 6 + 7680 * k ^ 7 + 52480 * t * k ^ 7) * (1))) * h_c + (160 * ((53760 - 501760 * k + 161280 * k ^ 2 + 1203200 * k ^ 3 + 1100800 * k ^ 4 - 606720 * k ^ 5 - 97280 * k ^ 6 - 104960 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(245760) + 3276800 * cp - 3276800 * tp - 1474560 * k - 901120 * k ^ 2 + 2457600 * k ^ 3 + 1638400 * k ^ 4 - 1556480 * k ^ 5 - 327680 * k ^ 6 - 245760 * k ^ 7) * (1))) * h_t + (8 * ((-(18186240) + 36044800 * k - 112230400 * k ^ 2 - 73728000 * k ^ 3 + 155648000 * k ^ 4 - 90603520 * k ^ 5 - 4915200 * k ^ 6 - 13926400 * k ^ 7) * (1))) * h_cp + (1 * ((363724800 - 720896000 * k + 2244608000 * k ^ 2 + 1474560000 * k ^ 3 - 3112960000 * k ^ 4 + 1812070400 * k ^ 5 + 98304000 * k ^ 6 + 278528000 * k ^ 7) * (1))) * h_tp + (1080442880 + 1114112000 * t - 3738091520 * k - 537395200 * t * k + 9146449920 * k ^ 2 - 8615116800 * k ^ 3 - 14965145600 * k ^ 4 + 79787622400 * k ^ 5 - 21041152000 * k ^ 6 - 61827481600 * k ^ 7 + 57089228800 * k ^ 8 - 11593318400 * k ^ 9 + 8415232000 * k ^ 10 - 5103206400 * k ^ 11 - 305152000 * k ^ 12 - 419840000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 25).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 30 * 3 ^ 0 * 5 ^ 4) : R) * ((Polynomial.eval (t - c) W2) - (-gBp * l2 * Polynomial.eval (t - c) D2 ^ 2)) = 0 := by
      linear_combination (2097152000 * ((1) * (1))) * he_epW2 + (81920 * ((320 * gBp * l2) * ((-(11) - 160 * c + 160 * t + 140 * k + 15 * k ^ 2 + 70 * k ^ 3 - 130 * k ^ 4 + 107 * k ^ 5 + 10 * k ^ 6 + 15 * k ^ 7) + (160 * Polynomial.eval ((t - c)) D2)))) * he_epD2 + (10240 * ((-(1139200 * l2) + 1126400 * l2 * c + 8192000 * l2 * c ^ 2 - 1126400 * l2 * t - 16384000 * l2 * c * t + 8192000 * l2 * t ^ 2 + 691200 * l2 * k - 14336000 * l2 * c * k + 14336000 * l2 * t * k - 3289600 * l2 * k ^ 2 - 1536000 * l2 * c * k ^ 2 + 1536000 * l2 * t * k ^ 2 - 2432000 * l2 * k ^ 3 - 7168000 * l2 * c * k ^ 3 + 7168000 * l2 * t * k ^ 3 + 4480000 * l2 * k ^ 4 + 13312000 * l2 * c * k ^ 4 - 13312000 * l2 * t * k ^ 4 - 2649600 * l2 * k ^ 5 - 10956800 * l2 * c * k ^ 5 + 10956800 * l2 * t * k ^ 5 - 358400 * l2 * k ^ 6 - 1024000 * l2 * c * k ^ 6 + 1024000 * l2 * t * k ^ 6 - 524800 * l2 * k ^ 7 - 1536000 * l2 * c * k ^ 7 + 1536000 * l2 * t * k ^ 7) * (1))) * h_gBp + (1024 * ((-(2457600) - 44236800 * c + 352256000 * c ^ 2 + 44236800 * t - 704512000 * c * t + 352256000 * t ^ 2 + 409600 * k - 24576000 * c * k - 819200000 * c ^ 2 * k + 24576000 * t * k + 1638400000 * c * t * k - 819200000 * t ^ 2 * k - 3276800 * k ^ 2 - 327680000 * c * k ^ 2 + 1908736000 * c ^ 2 * k ^ 2 + 327680000 * t * k ^ 2 - 3817472000 * c * t * k ^ 2 + 1908736000 * t ^ 2 * k ^ 2 - 4096000 * k ^ 3 - 540672000 * c * k ^ 3 - 1097728000 * c ^ 2 * k ^ 3 + 540672000 * t * k ^ 3 + 2195456000 * c * t * k ^ 3 - 1097728000 * t ^ 2 * k ^ 3 - 327680000 * c * k ^ 4 - 9289728000 * c ^ 2 * k ^ 4 + 327680000 * t * k ^ 4 + 18579456000 * c * t * k ^ 4 - 9289728000 * t ^ 2 * k ^ 4 + 9011200 * k ^ 5 + 194969600 * c * k ^ 5 - 14049280000 * c ^ 2 * k ^ 5 - 194969600 * t * k ^ 5 + 28098560000 * c * t * k ^ 5 - 14049280000 * t ^ 2 * k ^ 5 - 2867200 * k ^ 6 + 40960000 * c * k ^ 6 - 3555328000 * c ^ 2 * k ^ 6 - 40960000 * t * k ^ 6 + 7110656000 * c * t * k ^ 6 - 3555328000 * t ^ 2 * k ^ 6 - 1638400 * k ^ 7 + 32768000 * c * k ^ 7 - 1368064000 * c ^ 2 * k ^ 7 - 32768000 * t * k ^ 7 + 2736128000 * c * t * k ^ 7 - 1368064000 * t ^ 2 * k ^ 7) * (1))) * h_l2 + (64 * ((-(3158016000) - 2310144000 * k - 20942848000 * k ^ 2 - 44933120000 * k ^ 3 - 45096960000 * k ^ 4 - 10702848000 * k ^ 5 - 3694592000 * k ^ 6 + 126976000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(1695744000) + 25264128000 * t + 1785856000 * k + 18481152000 * t * k - 516096000 * k ^ 2 + 167542784000 * t * k ^ 2 - 3686400000 * k ^ 3 + 359464960000 * t * k ^ 3 - 2539520000 * k ^ 4 + 360775680000 * t * k ^ 4 + 7856128000 * k ^ 5 + 85622784000 * t * k ^ 5 + 1671168000 * k ^ 6 + 29556736000 * t * k ^ 6 + 991232000 * k ^ 7 - 1015808000 * t * k ^ 7) * (1))) * h_c + (1 * ((-(50528256000) - 36962304000 * k - 335085568000 * k ^ 2 - 718929920000 * k ^ 3 - 721551360000 * k ^ 4 - 171245568000 * k ^ 5 - 59113472000 * k ^ 6 + 2031616000 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (112984064000 - 69730304000 * k + 603717632000 * k ^ 2 + 1544028160000 * k ^ 3 + 1549271040000 * k ^ 4 + 134479872000 * k ^ 5 + 76546048000 * k ^ 6 - 31719424000 * k ^ 7) * (1))) * h_t + (-(3367908147200) - 476446720000 * l2 + 96495206400 * gBp * l2 + 132540006400 * c + 948961280000 * l2 * c + 4404019200000 * c ^ 2 - 2219206246400 * t - 948961280000 * l2 * t - 8808038400000 * c * t + 4404019200000 * t ^ 2 + 2377921331200 * k + 990248960000 * l2 * k - 40868249600 * gBp * l2 * k + 2088763392000 * c * k - 6265241600000 * l2 * c * k - 15686696960000 * c ^ 2 * k - 2023751680000 * t * k + 6265241600000 * l2 * t * k + 31373393920000 * c * t * k - 15686696960000 * t ^ 2 * k - 26549800140800 * k ^ 2 - 515375104000 * l2 * k ^ 2 + 58300825600 * gBp * l2 * k ^ 2 - 1494849945600 * c * k ^ 2 + 7138705408000 * l2 * c * k ^ 2 + 52210696192000 * c ^ 2 * k ^ 2 + 1494849945600 * t * k ^ 2 - 7138705408000 * l2 * t * k ^ 2 - 104421392384000 * c * t * k ^ 2 + 52210696192000 * t ^ 2 * k ^ 2 - 31020194201600 * k ^ 3 + 1439956992000 * l2 * k ^ 3 - 62128128000 * gBp * l2 * k ^ 3 - 870737510400 * c * k ^ 3 + 12555649024000 * l2 * c * k ^ 3 + 2919235584000 * c ^ 2 * k ^ 3 + 870737510400 * t * k ^ 3 - 12555649024000 * l2 * t * k ^ 3 - 5838471168000 * c * t * k ^ 3 + 2919235584000 * t ^ 2 * k ^ 3 - 25286095667200 * k ^ 4 + 7010254848000 * l2 * k ^ 4 + 43515904000 * gBp * l2 * k ^ 4 + 223136972800 * c * k ^ 4 + 25924993024000 * l2 * c * k ^ 4 - 19528679424000 * c ^ 2 * k ^ 4 - 223136972800 * t * k ^ 4 - 25924993024000 * l2 * t * k ^ 4 + 39057358848000 * c * t * k ^ 4 - 19528679424000 * t ^ 2 * k ^ 4 - 157893132288000 * k ^ 5 + 2047737856000 * l2 * k ^ 5 + 1966080000 * gBp * l2 * k ^ 5 + 50331648000 * c * k ^ 5 + 5950668800000 * l2 * c * k ^ 5 - 5880414208000 * c ^ 2 * k ^ 5 - 50331648000 * t * k ^ 5 - 5950668800000 * l2 * t * k ^ 5 + 11760828416000 * c * t * k ^ 5 - 5880414208000 * t ^ 2 * k ^ 5 - 22581162803200 * k ^ 6 + 897449984000 * l2 * k ^ 6 + 5898240000 * gBp * l2 * k ^ 6 + 67108864000 * c * k ^ 6 + 2626682880000 * l2 * c * k ^ 6 - 2801795072000 * c ^ 2 * k ^ 6 - 67108864000 * t * k ^ 6 - 2626682880000 * l2 * t * k ^ 6 + 5603590144000 * c * t * k ^ 6 - 2801795072000 * t ^ 2 * k ^ 6 + 83878608896000 * k ^ 7 - 79356100608000 * k ^ 8 - 20416823296000 * k ^ 9 - 27612610560000 * k ^ 10 - 3652386816000 * k ^ 11 - 1487994880000 * k ^ 12 + 50790400000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 30).mul (hu3.pow 0)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 25 * 3 ^ 2 * 5 ^ 3) : R) * ((Polynomial.eval (t - c) Zm) - ((-cp) * Polynomial.eval (t - c) Nm)) = 0 := by
      linear_combination (157286400 * ((1) * (1))) * he_epZm + (655360 * ((240 * cp) * (1))) * he_epNm + (10240 * ((-(18720) + 1920 * k + 1440 * k ^ 2 + 14400 * k ^ 3 + 33600 * k ^ 4 + 87840 * k ^ 5 + 20160 * k ^ 6 + 9120 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (3840 + 224640 * t + 230400 * cp + 84480 * k - 23040 * t * k + 165120 * k ^ 2 - 17280 * t * k ^ 2 + 192000 * k ^ 3 - 172800 * t * k ^ 3 - 403200 * t * k ^ 4 - 26880 * k ^ 5 - 1054080 * t * k ^ 5 - 15360 * k ^ 6 - 241920 * t * k ^ 6 - 3840 * k ^ 7 - 109440 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (103680 - 30720 * t - 898560 * t ^ 2 - 430080 * cp - 1843200 * t * cp - 161280 * k - 675840 * t * k + 92160 * t ^ 2 * k - 460800 * cp * k + 771840 * k ^ 2 - 1320960 * t * k ^ 2 + 69120 * t ^ 2 * k ^ 2 - 1689600 * cp * k ^ 2 - 1536000 * t * k ^ 3 + 691200 * t ^ 2 * k ^ 3 - 1536000 * cp * k ^ 3 - 633600 * k ^ 4 + 1612800 * t ^ 2 * k ^ 4 + 3072000 * cp * k ^ 4 + 368640 * k ^ 5 + 215040 * t * k ^ 5 + 4216320 * t ^ 2 * k ^ 5 - 2058240 * cp * k ^ 5 + 34560 * k ^ 6 + 122880 * t * k ^ 6 + 967680 * t ^ 2 * k ^ 6 - 153600 * cp * k ^ 6 + 69120 * k ^ 7 + 30720 * t * k ^ 7 + 437760 * t ^ 2 * k ^ 7 - 307200 * cp * k ^ 7) * (1))) * h_c + (20 * ((1198080 - 122880 * k - 92160 * k ^ 2 - 921600 * k ^ 3 - 2150400 * k ^ 4 - 5621760 * k ^ 5 - 1290240 * k ^ 6 - 583680 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (4915200 + 29491200 * cp + 1966080 * k + 6389760 * k ^ 2 + 24576000 * k ^ 3 + 22118400 * k ^ 4 + 2457600 * k ^ 5 + 983040 * k ^ 6 - 491520 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(19660800) + 228065280 * cp + 51118080 * k - 117964800 * cp * k - 212336640 * k ^ 2 + 550502400 * cp * k ^ 2 + 393216000 * cp * k ^ 3 + 78643200 * k ^ 4 - 786432000 * cp * k ^ 4 - 58982400 * k ^ 5 + 526909440 * cp * k ^ 5 - 3932160 * k ^ 6 + 39321600 * cp * k ^ 6 - 7864320 * k ^ 7 + 78643200 * cp * k ^ 7) * (1))) * h_t + (1 * ((4608491520 - 7140802560 * k + 32982958080 * k ^ 2 + 23121100800 * k ^ 3 - 48286924800 * k ^ 4 + 28610396160 * k ^ 5 + 1698693120 * k ^ 6 + 4419747840 * k ^ 7) * (1))) * h_cp + (3128401920 + 1513881600 * t + 3538944000 * t ^ 2 - 84187545600 * cp + 8936693760 * k - 3204710400 * t * k - 4482662400 * t ^ 2 * k + 33305395200 * cp * k - 90150912000 * k ^ 2 + 3126067200 * t * k ^ 2 + 90911539200 * cp * k ^ 2 + 29327523840 * k ^ 3 - 1120665600 * t * k ^ 3 - 105617817600 * cp * k ^ 3 + 13823877120 * k ^ 4 + 44826624000 * cp * k ^ 4 - 359290060800 * k ^ 5 - 2162688000 * cp * k ^ 5 + 1044581376000 * k ^ 6 + 6881280000 * cp * k ^ 6 - 230277120000 * k ^ 7 - 974169292800 * k ^ 8 + 2738729164800 * k ^ 9 - 1649810227200 * k ^ 10 - 785939865600 * k ^ 11 + 2336734003200 * k ^ 12 - 1207345152000 * k ^ 13 + 601672704000 * k ^ 14 - 301130956800 * k ^ 15 + 193550131200 * k ^ 16 + 15391948800 * k ^ 17 + 33785856000 * k ^ 18 + 3517440000 * k ^ 19 + 1459200000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 25).mul (hu3.pow 2)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 40 * 3 ^ 4 * 5 ^ 4) : R) * ((Polynomial.eval (t - c) Wm) - (g2p * (l1 - l2) * Polynomial.eval (t - c) Nm ^ 2)) = 0 := by
      linear_combination (4831838208000 * ((1) * (1))) * he_epWm + (83886080 * ((-(11520 * g2p * l1) + 11520 * g2p * l2) * ((27 - 112 * c + 240 * c ^ 2 + 112 * t - 480 * c * t + 240 * t ^ 2 + 8 * k - 120 * c * k + 120 * t * k + 146 * k ^ 2 - 440 * c * k ^ 2 + 440 * t * k ^ 2 + 420 * k ^ 3 - 400 * c * k ^ 3 + 400 * t * k ^ 3 - 585 * k ^ 4 + 800 * c * k ^ 4 - 800 * t * k ^ 4 + 316 * k ^ 5 - 536 * c * k ^ 5 + 536 * t * k ^ 5 + 4 * k ^ 6 - 40 * c * k ^ 6 + 40 * t * k ^ 6 + 48 * k ^ 7 - 80 * c * k ^ 7 + 80 * t * k ^ 7) + (240 * Polynomial.eval ((t - c)) Nm)))) * he_epNm + (41943040 * ((36864000 * l1 - 36864000 * l2 + 179712000 * l1 * c - 179712000 * l2 * c - 447897600 * l1 * c ^ 2 + 447897600 * l2 * c ^ 2 + 619315200 * l1 * c ^ 3 - 619315200 * l2 * c ^ 3 - 663552000 * l1 * c ^ 4 + 663552000 * l2 * c ^ 4 - 179712000 * l1 * t + 179712000 * l2 * t + 895795200 * l1 * c * t - 895795200 * l2 * c * t - 1857945600 * l1 * c ^ 2 * t + 1857945600 * l2 * c ^ 2 * t + 2654208000 * l1 * c ^ 3 * t - 2654208000 * l2 * c ^ 3 * t - 447897600 * l1 * t ^ 2 + 447897600 * l2 * t ^ 2 + 1857945600 * l1 * c * t ^ 2 - 1857945600 * l2 * c * t ^ 2 - 3981312000 * l1 * c ^ 2 * t ^ 2 + 3981312000 * l2 * c ^ 2 * t ^ 2 - 619315200 * l1 * t ^ 3 + 619315200 * l2 * t ^ 3 + 2654208000 * l1 * c * t ^ 3 - 2654208000 * l2 * c * t ^ 3 - 663552000 * l1 * t ^ 4 + 663552000 * l2 * t ^ 4 - 318240000 * l1 * k + 318240000 * l2 * k + 322560000 * l1 * c * k - 322560000 * l2 * c * k - 132710400 * l1 * c ^ 2 * k + 132710400 * l2 * c ^ 2 * k + 663552000 * l1 * c ^ 3 * k - 663552000 * l2 * c ^ 3 * k - 322560000 * l1 * t * k + 322560000 * l2 * t * k + 265420800 * l1 * c * t * k - 265420800 * l2 * c * t * k - 1990656000 * l1 * c ^ 2 * t * k + 1990656000 * l2 * c ^ 2 * t * k - 132710400 * l1 * t ^ 2 * k + 132710400 * l2 * t ^ 2 * k + 1990656000 * l1 * c * t ^ 2 * k - 1990656000 * l2 * c * t ^ 2 * k - 663552000 * l1 * t ^ 3 * k + 663552000 * l2 * t ^ 3 * k + 1060704000 * l1 * k ^ 2 - 1060704000 * l2 * k ^ 2 - 308736000 * l1 * c * k ^ 2 + 308736000 * l2 * c * k ^ 2 - 2421964800 * l1 * c ^ 2 * k ^ 2 + 2421964800 * l2 * c ^ 2 * k ^ 2 + 2433024000 * l1 * c ^ 3 * k ^ 2 - 2433024000 * l2 * c ^ 3 * k ^ 2 + 308736000 * l1 * t * k ^ 2 - 308736000 * l2 * t * k ^ 2 + 4843929600 * l1 * c * t * k ^ 2 - 4843929600 * l2 * c * t * k ^ 2 - 7299072000 * l1 * c ^ 2 * t * k ^ 2 + 7299072000 * l2 * c ^ 2 * t * k ^ 2 - 2421964800 * l1 * t ^ 2 * k ^ 2 + 2421964800 * l2 * t ^ 2 * k ^ 2 + 7299072000 * l1 * c * t ^ 2 * k ^ 2 - 7299072000 * l2 * c * t ^ 2 * k ^ 2 - 2433024000 * l1 * t ^ 3 * k ^ 2 + 2433024000 * l2 * t ^ 3 * k ^ 2 - 2877984000 * l1 * k ^ 3 + 2877984000 * l2 * k ^ 3 + 7704576000 * l1 * c * k ^ 3 - 7704576000 * l2 * c * k ^ 3 - 6967296000 * l1 * c ^ 2 * k ^ 3 + 6967296000 * l2 * c ^ 2 * k ^ 3 + 2211840000 * l1 * c ^ 3 * k ^ 3 - 2211840000 * l2 * c ^ 3 * k ^ 3 - 7704576000 * l1 * t * k ^ 3 + 7704576000 * l2 * t * k ^ 3 + 13934592000 * l1 * c * t * k ^ 3 - 13934592000 * l2 * c * t * k ^ 3 - 6635520000 * l1 * c ^ 2 * t * k ^ 3 + 6635520000 * l2 * c ^ 2 * t * k ^ 3 - 6967296000 * l1 * t ^ 2 * k ^ 3 + 6967296000 * l2 * t ^ 2 * k ^ 3 + 6635520000 * l1 * c * t ^ 2 * k ^ 3 - 6635520000 * l2 * c * t ^ 2 * k ^ 3 - 2211840000 * l1 * t ^ 3 * k ^ 3 + 2211840000 * l2 * t ^ 3 * k ^ 3 + 2786112000 * l1 * k ^ 4 - 2786112000 * l2 * k ^ 4 - 8769024000 * l1 * c * k ^ 4 + 8769024000 * l2 * c * k ^ 4 + 9704448000 * l1 * c ^ 2 * k ^ 4 - 9704448000 * l2 * c ^ 2 * k ^ 4 - 4423680000 * l1 * c ^ 3 * k ^ 4 + 4423680000 * l2 * c ^ 3 * k ^ 4 + 8769024000 * l1 * t * k ^ 4 - 8769024000 * l2 * t * k ^ 4 - 19408896000 * l1 * c * t * k ^ 4 + 19408896000 * l2 * c * t * k ^ 4 + 13271040000 * l1 * c ^ 2 * t * k ^ 4 - 13271040000 * l2 * c ^ 2 * t * k ^ 4 + 9704448000 * l1 * t ^ 2 * k ^ 4 - 9704448000 * l2 * t ^ 2 * k ^ 4 - 13271040000 * l1 * c * t ^ 2 * k ^ 4 + 13271040000 * l2 * c * t ^ 2 * k ^ 4 + 4423680000 * l1 * t ^ 3 * k ^ 4 - 4423680000 * l2 * t ^ 3 * k ^ 4 - 1296864000 * l1 * k ^ 5 + 1296864000 * l2 * k ^ 5 + 4340736000 * l1 * c * k ^ 5 - 4340736000 * l2 * c * k ^ 5 - 5242060800 * l1 * c ^ 2 * k ^ 5 + 5242060800 * l2 * c ^ 2 * k ^ 5 + 2963865600 * l1 * c ^ 3 * k ^ 5 - 2963865600 * l2 * c ^ 3 * k ^ 5 - 4340736000 * l1 * t * k ^ 5 + 4340736000 * l2 * t * k ^ 5 + 10484121600 * l1 * c * t * k ^ 5 - 10484121600 * l2 * c * t * k ^ 5 - 8891596800 * l1 * c ^ 2 * t * k ^ 5 + 8891596800 * l2 * c ^ 2 * t * k ^ 5 - 5242060800 * l1 * t ^ 2 * k ^ 5 + 5242060800 * l2 * t ^ 2 * k ^ 5 + 8891596800 * l1 * c * t ^ 2 * k ^ 5 - 8891596800 * l2 * c * t ^ 2 * k ^ 5 - 2963865600 * l1 * t ^ 3 * k ^ 5 + 2963865600 * l2 * t ^ 3 * k ^ 5 + 175968000 * l1 * k ^ 6 - 175968000 * l2 * k ^ 6 - 244224000 * l1 * c * k ^ 6 + 244224000 * l2 * c * k ^ 6 - 66355200 * l1 * c ^ 2 * k ^ 6 + 66355200 * l2 * c ^ 2 * k ^ 6 + 221184000 * l1 * c ^ 3 * k ^ 6 - 221184000 * l2 * c ^ 3 * k ^ 6 + 244224000 * l1 * t * k ^ 6 - 244224000 * l2 * t * k ^ 6 + 132710400 * l1 * c * t * k ^ 6 - 132710400 * l2 * c * t * k ^ 6 - 663552000 * l1 * c ^ 2 * t * k ^ 6 + 663552000 * l2 * c ^ 2 * t * k ^ 6 - 66355200 * l1 * t ^ 2 * k ^ 6 + 66355200 * l2 * t ^ 2 * k ^ 6 + 663552000 * l1 * c * t ^ 2 * k ^ 6 - 663552000 * l2 * c * t ^ 2 * k ^ 6 - 221184000 * l1 * t ^ 3 * k ^ 6 + 221184000 * l2 * t ^ 3 * k ^ 6 - 114912000 * l1 * k ^ 7 + 114912000 * l2 * k ^ 7 + 608256000 * l1 * c * k ^ 7 - 608256000 * l2 * c * k ^ 7 - 796262400 * l1 * c ^ 2 * k ^ 7 + 796262400 * l2 * c ^ 2 * k ^ 7 + 442368000 * l1 * c ^ 3 * k ^ 7 - 442368000 * l2 * c ^ 3 * k ^ 7 - 608256000 * l1 * t * k ^ 7 + 608256000 * l2 * t * k ^ 7 + 1592524800 * l1 * c * t * k ^ 7 - 1592524800 * l2 * c * t * k ^ 7 - 1327104000 * l1 * c ^ 2 * t * k ^ 7 + 1327104000 * l2 * c ^ 2 * t * k ^ 7 - 796262400 * l1 * t ^ 2 * k ^ 7 + 796262400 * l2 * t ^ 2 * k ^ 7 + 1327104000 * l1 * c * t ^ 2 * k ^ 7 - 1327104000 * l2 * c * t ^ 2 * k ^ 7 - 442368000 * l1 * t ^ 3 * k ^ 7 + 442368000 * l2 * t ^ 3 * k ^ 7) * (1))) * h_g2p + (10485760 * ((-(8064000) - 64512000 * c + 33177600 * c ^ 2 + 2034892800 * c ^ 3 - 4644864000 * c ^ 4 + 64512000 * t - 66355200 * c * t - 6104678400 * c ^ 2 * t + 18579456000 * c ^ 3 * t + 33177600 * t ^ 2 + 6104678400 * c * t ^ 2 - 27869184000 * c ^ 2 * t ^ 2 - 2034892800 * t ^ 3 + 18579456000 * c * t ^ 3 - 4644864000 * t ^ 4 + 14400000 * k + 184320000 * c * k - 2189721600 * c ^ 2 * k + 4866048000 * c ^ 3 * k + 3317760000 * c ^ 4 * k - 184320000 * t * k + 4379443200 * c * t * k - 14598144000 * c ^ 2 * t * k - 13271040000 * c ^ 3 * t * k - 2189721600 * t ^ 2 * k + 14598144000 * c * t ^ 2 * k + 19906560000 * c ^ 2 * t ^ 2 * k - 4866048000 * t ^ 3 * k - 13271040000 * c * t ^ 3 * k + 3317760000 * t ^ 4 * k - 103104000 * k ^ 2 + 377856000 * c * k ^ 2 - 2057011200 * c ^ 2 * k ^ 2 + 5308416000 * c ^ 3 * k ^ 2 - 6635520000 * c ^ 4 * k ^ 2 - 377856000 * t * k ^ 2 + 4114022400 * c * t * k ^ 2 - 15925248000 * c ^ 2 * t * k ^ 2 + 26542080000 * c ^ 3 * t * k ^ 2 - 2057011200 * t ^ 2 * k ^ 2 + 15925248000 * c * t ^ 2 * k ^ 2 - 39813120000 * c ^ 2 * t ^ 2 * k ^ 2 - 5308416000 * t ^ 3 * k ^ 2 + 26542080000 * c * t ^ 3 * k ^ 2 - 6635520000 * t ^ 4 * k ^ 2 - 86976000 * k ^ 3 + 36864000 * c * k ^ 3 + 331776000 * c ^ 2 * k ^ 3 + 6635520000 * c ^ 4 * k ^ 3 - 36864000 * t * k ^ 3 - 663552000 * c * t * k ^ 3 - 26542080000 * c ^ 3 * t * k ^ 3 + 331776000 * t ^ 2 * k ^ 3 + 39813120000 * c ^ 2 * t ^ 2 * k ^ 3 - 26542080000 * c * t ^ 3 * k ^ 3 + 6635520000 * t ^ 4 * k ^ 3 - 18432000 * k ^ 4 - 193536000 * c * k ^ 4 + 1492992000 * c ^ 2 * k ^ 4 - 4423680000 * c ^ 3 * k ^ 4 + 39813120000 * c ^ 4 * k ^ 4 + 193536000 * t * k ^ 4 - 2985984000 * c * t * k ^ 4 + 13271040000 * c ^ 2 * t * k ^ 4 - 159252480000 * c ^ 3 * t * k ^ 4 + 1492992000 * t ^ 2 * k ^ 4 - 13271040000 * c * t ^ 2 * k ^ 4 + 238878720000 * c ^ 2 * t ^ 2 * k ^ 4 + 4423680000 * t ^ 3 * k ^ 4 - 159252480000 * c * t ^ 3 * k ^ 4 + 39813120000 * t ^ 4 * k ^ 4 + 114624000 * k ^ 5 + 36864000 * c * k ^ 5 - 1393459200 * c ^ 2 * k ^ 5 - 4954521600 * c ^ 3 * k ^ 5 + 67018752000 * c ^ 4 * k ^ 5 - 36864000 * t * k ^ 5 + 2786918400 * c * t * k ^ 5 + 14863564800 * c ^ 2 * t * k ^ 5 - 268075008000 * c ^ 3 * t * k ^ 5 - 1393459200 * t ^ 2 * k ^ 5 - 14863564800 * c * t ^ 2 * k ^ 5 + 402112512000 * c ^ 2 * t ^ 2 * k ^ 5 + 4954521600 * t ^ 3 * k ^ 5 - 268075008000 * c * t ^ 3 * k ^ 5 + 67018752000 * t ^ 4 * k ^ 5 - 82368000 * k ^ 6 + 175104000 * c * k ^ 6 - 265420800 * c ^ 2 * k ^ 6 - 1327104000 * c ^ 3 * k ^ 6 + 16588800000 * c ^ 4 * k ^ 6 - 175104000 * t * k ^ 6 + 530841600 * c * t * k ^ 6 + 3981312000 * c ^ 2 * t * k ^ 6 - 66355200000 * c ^ 3 * t * k ^ 6 - 265420800 * t ^ 2 * k ^ 6 - 3981312000 * c * t ^ 2 * k ^ 6 + 99532800000 * c ^ 2 * t ^ 2 * k ^ 6 + 1327104000 * t ^ 3 * k ^ 6 - 66355200000 * c * t ^ 3 * k ^ 6 + 16588800000 * t ^ 4 * k ^ 6 - 42048000 * k ^ 7 + 36864000 * c * k ^ 7 - 199065600 * c ^ 2 * k ^ 7 - 442368000 * c ^ 3 * k ^ 7 + 6635520000 * c ^ 4 * k ^ 7 - 36864000 * t * k ^ 7 + 398131200 * c * t * k ^ 7 + 1327104000 * c ^ 2 * t * k ^ 7 - 26542080000 * c ^ 3 * t * k ^ 7 - 199065600 * t ^ 2 * k ^ 7 - 1327104000 * c * t ^ 2 * k ^ 7 + 39813120000 * c ^ 2 * t ^ 2 * k ^ 7 + 442368000 * t ^ 3 * k ^ 7 - 26542080000 * c * t ^ 3 * k ^ 7 + 6635520000 * t ^ 4 * k ^ 7) * (1))) * h_l1 + (1048576 * ((32256000 + 258048000 * c - 132710400 * c ^ 2 - 8139571200 * c ^ 3 + 18579456000 * c ^ 4 - 258048000 * t + 265420800 * c * t + 24418713600 * c ^ 2 * t - 74317824000 * c ^ 3 * t - 132710400 * t ^ 2 - 24418713600 * c * t ^ 2 + 111476736000 * c ^ 2 * t ^ 2 + 8139571200 * t ^ 3 - 74317824000 * c * t ^ 3 + 18579456000 * t ^ 4 - 57600000 * k - 737280000 * c * k + 8758886400 * c ^ 2 * k - 19464192000 * c ^ 3 * k - 13271040000 * c ^ 4 * k + 737280000 * t * k - 17517772800 * c * t * k + 58392576000 * c ^ 2 * t * k + 53084160000 * c ^ 3 * t * k + 8758886400 * t ^ 2 * k - 58392576000 * c * t ^ 2 * k - 79626240000 * c ^ 2 * t ^ 2 * k + 19464192000 * t ^ 3 * k + 53084160000 * c * t ^ 3 * k - 13271040000 * t ^ 4 * k + 412416000 * k ^ 2 - 1511424000 * c * k ^ 2 + 8228044800 * c ^ 2 * k ^ 2 - 21233664000 * c ^ 3 * k ^ 2 + 26542080000 * c ^ 4 * k ^ 2 + 1511424000 * t * k ^ 2 - 16456089600 * c * t * k ^ 2 + 63700992000 * c ^ 2 * t * k ^ 2 - 106168320000 * c ^ 3 * t * k ^ 2 + 8228044800 * t ^ 2 * k ^ 2 - 63700992000 * c * t ^ 2 * k ^ 2 + 159252480000 * c ^ 2 * t ^ 2 * k ^ 2 + 21233664000 * t ^ 3 * k ^ 2 - 106168320000 * c * t ^ 3 * k ^ 2 + 26542080000 * t ^ 4 * k ^ 2 + 347904000 * k ^ 3 - 147456000 * c * k ^ 3 - 1327104000 * c ^ 2 * k ^ 3 - 26542080000 * c ^ 4 * k ^ 3 + 147456000 * t * k ^ 3 + 2654208000 * c * t * k ^ 3 + 106168320000 * c ^ 3 * t * k ^ 3 - 1327104000 * t ^ 2 * k ^ 3 - 159252480000 * c ^ 2 * t ^ 2 * k ^ 3 + 106168320000 * c * t ^ 3 * k ^ 3 - 26542080000 * t ^ 4 * k ^ 3 + 73728000 * k ^ 4 + 774144000 * c * k ^ 4 - 5971968000 * c ^ 2 * k ^ 4 + 17694720000 * c ^ 3 * k ^ 4 - 159252480000 * c ^ 4 * k ^ 4 - 774144000 * t * k ^ 4 + 11943936000 * c * t * k ^ 4 - 53084160000 * c ^ 2 * t * k ^ 4 + 637009920000 * c ^ 3 * t * k ^ 4 - 5971968000 * t ^ 2 * k ^ 4 + 53084160000 * c * t ^ 2 * k ^ 4 - 955514880000 * c ^ 2 * t ^ 2 * k ^ 4 - 17694720000 * t ^ 3 * k ^ 4 + 637009920000 * c * t ^ 3 * k ^ 4 - 159252480000 * t ^ 4 * k ^ 4 - 458496000 * k ^ 5 - 147456000 * c * k ^ 5 + 5573836800 * c ^ 2 * k ^ 5 + 19818086400 * c ^ 3 * k ^ 5 - 268075008000 * c ^ 4 * k ^ 5 + 147456000 * t * k ^ 5 - 11147673600 * c * t * k ^ 5 - 59454259200 * c ^ 2 * t * k ^ 5 + 1072300032000 * c ^ 3 * t * k ^ 5 + 5573836800 * t ^ 2 * k ^ 5 + 59454259200 * c * t ^ 2 * k ^ 5 - 1608450048000 * c ^ 2 * t ^ 2 * k ^ 5 - 19818086400 * t ^ 3 * k ^ 5 + 1072300032000 * c * t ^ 3 * k ^ 5 - 268075008000 * t ^ 4 * k ^ 5 + 329472000 * k ^ 6 - 700416000 * c * k ^ 6 + 1061683200 * c ^ 2 * k ^ 6 + 5308416000 * c ^ 3 * k ^ 6 - 66355200000 * c ^ 4 * k ^ 6 + 700416000 * t * k ^ 6 - 2123366400 * c * t * k ^ 6 - 15925248000 * c ^ 2 * t * k ^ 6 + 265420800000 * c ^ 3 * t * k ^ 6 + 1061683200 * t ^ 2 * k ^ 6 + 15925248000 * c * t ^ 2 * k ^ 6 - 398131200000 * c ^ 2 * t ^ 2 * k ^ 6 - 5308416000 * t ^ 3 * k ^ 6 + 265420800000 * c * t ^ 3 * k ^ 6 - 66355200000 * t ^ 4 * k ^ 6 + 168192000 * k ^ 7 - 147456000 * c * k ^ 7 + 796262400 * c ^ 2 * k ^ 7 + 1769472000 * c ^ 3 * k ^ 7 - 26542080000 * c ^ 4 * k ^ 7 + 147456000 * t * k ^ 7 - 1592524800 * c * t * k ^ 7 - 5308416000 * c ^ 2 * t * k ^ 7 + 106168320000 * c ^ 3 * t * k ^ 7 + 796262400 * t ^ 2 * k ^ 7 + 5308416000 * c * t ^ 2 * k ^ 7 - 159252480000 * c ^ 2 * t ^ 2 * k ^ 7 - 1769472000 * t ^ 3 * k ^ 7 + 106168320000 * c * t ^ 3 * k ^ 7 - 26542080000 * t ^ 4 * k ^ 7) * (1))) * h_l2 + (4096 * ((-(176504832000) - 99975168000 * k + 306561024000 * k ^ 2 + 13271040000 * k ^ 3 - 986480640000 * k ^ 4 - 1033814016000 * k ^ 5 - 286654464000 * k ^ 6 - 93339648000 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 3 + (4 * c) * (-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) ^ 2 * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 3) + (410517504000 + 2824077312000 * t + 1425014784000 * k + 1599602688000 * t * k + 627572736000 * k ^ 2 - 4904976384000 * t * k ^ 2 - 613416960000 * k ^ 3 - 212336640000 * t * k ^ 3 - 165150720000 * k ^ 4 + 15783690240000 * t * k ^ 4 + 1514668032000 * k ^ 5 + 16541024256000 * t * k ^ 5 + 335020032000 * k ^ 6 + 4586471424000 * t * k ^ 6 + 184025088000 * k ^ 7 + 1493434368000 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (63700992000 - 4926210048000 * t - 16944463872000 * t ^ 2 - 2399404032000 * k - 17100177408000 * t * k - 9597616128000 * t ^ 2 * k - 1649147904000 * k ^ 2 - 7530872832000 * t * k ^ 2 + 29429858304000 * t ^ 2 * k ^ 2 + 389283840000 * k ^ 3 + 7361003520000 * t * k ^ 3 + 1274019840000 * t ^ 2 * k ^ 3 + 1450967040000 * k ^ 4 + 1981808640000 * t * k ^ 4 - 94702141440000 * t ^ 2 * k ^ 4 - 1932263424000 * k ^ 5 - 18176016384000 * t * k ^ 5 - 99246145536000 * t ^ 2 * k ^ 5 - 403439616000 * k ^ 6 - 4020240384000 * t * k ^ 6 - 27518828544000 * t ^ 2 * k ^ 6 - 276037632000 * k ^ 7 - 2208301056000 * t * k ^ 7 - 8960606208000 * t ^ 2 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(51904512000) - 509607936000 * t + 19704840192000 * t ^ 2 + 45185236992000 * t ^ 3 + 537919488000 * k + 19195232256000 * t * k + 68400709632000 * t ^ 2 * k + 25593643008000 * t ^ 3 * k + 3166175232000 * k ^ 2 + 13193183232000 * t * k ^ 2 + 30123491328000 * t ^ 2 * k ^ 2 - 78479622144000 * t ^ 3 * k ^ 2 + 1108869120000 * k ^ 3 - 3114270720000 * t * k ^ 3 - 29444014080000 * t ^ 2 * k ^ 3 - 3397386240000 * t ^ 3 * k ^ 3 - 3137863680000 * k ^ 4 - 11607736320000 * t * k ^ 4 - 7927234560000 * t ^ 2 * k ^ 4 + 252539043840000 * t ^ 3 * k ^ 4 + 2132803584000 * k ^ 5 + 15458107392000 * t * k ^ 5 + 72704065536000 * t ^ 2 * k ^ 5 + 264656388096000 * t ^ 3 * k ^ 5 + 174587904000 * k ^ 6 + 3227516928000 * t * k ^ 6 + 16080961536000 * t ^ 2 * k ^ 6 + 73383542784000 * t ^ 3 * k ^ 6 + 674758656000 * k ^ 7 + 2208301056000 * t * k ^ 7 + 8833204224000 * t ^ 2 * k ^ 7 + 23894949888000 * t ^ 3 * k ^ 7) * (1))) * h_c + (1 * ((-(45185236992000) - 25593643008000 * k + 78479622144000 * k ^ 2 + 3397386240000 * k ^ 3 - 252539043840000 * k ^ 4 - 264656388096000 * k ^ 5 - 73383542784000 * k ^ 6 - 23894949888000 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 3 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) ^ 2 * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 3) + (-(558077313024000) - 33822867456000 * k + 258503344128000 * k ^ 2 + 314069483520000 * k ^ 3 - 24159191040000 * k ^ 4 + 1079915839488000 * k ^ 5 + 212600881152000 * k ^ 6 + 123211874304000 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (-(2101849620480000) - 362387865600000 * k + 1449551462400000 * k ^ 2 + 724775731200000 * k ^ 3 - 2899102924800000 * k ^ 4 - 507343011840000 * k ^ 5 - 362387865600000 * k ^ 6) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (-(4329327034368000) + 463856467968000 * k - 2164663517184000 * k ^ 2 - 1546188226560000 * k ^ 3 + 3092376453120000 * k ^ 4 - 2164663517184000 * k ^ 5 - 154618822656000 * k ^ 6 - 309237645312000 * k ^ 7) * (1))) * h_t + (-(535012835328000) + 11161546260480000 * l1 - 3796858463846400 * g2p * l1 - 11161546260480000 * l2 + 3796858463846400 * g2p * l2 + 4580582621184000 * c + 55469502627840000 * l1 * c - 9230743712563200 * g2p * l1 * c - 55469502627840000 * l2 * c + 9230743712563200 * g2p * l2 * c - 2156932576051200 * c ^ 2 - 132894878072832000 * l1 * c ^ 2 + 12926133574041600 * g2p * l1 * c ^ 2 + 132894878072832000 * l2 * c ^ 2 - 12926133574041600 * g2p * l2 * c ^ 2 - 78484514380185600 * c ^ 3 + 96482145337344000 * l1 * c ^ 3 - 96482145337344000 * l2 * c ^ 3 + 115500260524032000 * c ^ 4 + 1246614257664000 * t - 55469502627840000 * l1 * t + 9230743712563200 * g2p * l1 * t + 55469502627840000 * l2 * t - 9230743712563200 * g2p * l2 * t + 4313865152102400 * c * t + 265789756145664000 * l1 * c * t - 25852267148083200 * g2p * l1 * c * t - 265789756145664000 * l2 * c * t + 25852267148083200 * g2p * l2 * c * t + 235453543140556800 * c ^ 2 * t - 289446436012032000 * l1 * c ^ 2 * t + 289446436012032000 * l2 * c ^ 2 * t - 462001042096128000 * c ^ 3 * t - 13579398099763200 * t ^ 2 - 132894878072832000 * l1 * t ^ 2 + 12926133574041600 * g2p * l1 * t ^ 2 + 132894878072832000 * l2 * t ^ 2 - 12926133574041600 * g2p * l2 * t ^ 2 - 235453543140556800 * c * t ^ 2 + 289446436012032000 * l1 * c * t ^ 2 - 289446436012032000 * l2 * c * t ^ 2 + 693001563144192000 * c ^ 2 * t ^ 2 + 71526667360665600 * t ^ 3 - 96482145337344000 * l1 * t ^ 3 + 96482145337344000 * l2 * t ^ 3 - 462001042096128000 * c * t ^ 3 + 115500260524032000 * t ^ 4 - 21486089797632000 * k - 90609045995520000 * l1 * k + 22481576814182400 * g2p * l1 * k + 90609045995520000 * l2 * k - 22481576814182400 * g2p * l2 * k - 14882061680640000 * c * k + 104754252349440000 * l1 * c * k - 28295244546048000 * g2p * l1 * c * k - 104754252349440000 * l2 * c * k + 28295244546048000 * g2p * l2 * c * k + 122179793662771200 * c ^ 2 * k + 13915694039040000 * l1 * c ^ 2 * k - 5628125144678400 * g2p * l1 * c ^ 2 * k - 13915694039040000 * l2 * c ^ 2 * k + 5628125144678400 * g2p * l2 * c ^ 2 * k - 212446262329344000 * c ^ 3 * k - 42674795053056000 * l1 * c ^ 3 * k + 42674795053056000 * l2 * c ^ 3 * k - 118283399331840000 * c ^ 4 * k - 1091995435008000 * t * k - 104754252349440000 * l1 * t * k + 28295244546048000 * g2p * l1 * t * k + 104754252349440000 * l2 * t * k - 28295244546048000 * g2p * l2 * t * k - 244359587325542400 * c * t * k - 27831388078080000 * l1 * c * t * k + 11256250289356800 * g2p * l1 * c * t * k + 27831388078080000 * l2 * c * t * k - 11256250289356800 * g2p * l2 * c * t * k + 637338786988032000 * c ^ 2 * t * k + 128024385159168000 * l1 * c ^ 2 * t * k - 128024385159168000 * l2 * c ^ 2 * t * k + 473133597327360000 * c ^ 3 * t * k + 96261813515059200 * t ^ 2 * k + 13915694039040000 * l1 * t ^ 2 * k - 5628125144678400 * g2p * l1 * t ^ 2 * k - 13915694039040000 * l2 * t ^ 2 * k + 5628125144678400 * g2p * l2 * t ^ 2 * k - 637338786988032000 * c * t ^ 2 * k - 128024385159168000 * l1 * c * t ^ 2 * k + 128024385159168000 * l2 * c * t ^ 2 * k - 709700395991040000 * c ^ 2 * t ^ 2 * k + 114572547588096000 * t ^ 3 * k + 42674795053056000 * l1 * t ^ 3 * k - 42674795053056000 * l2 * t ^ 3 * k + 473133597327360000 * c * t ^ 3 * k - 118283399331840000 * t ^ 4 * k - 9845059092480000 * k ^ 2 + 229210324992000000 * l1 * k ^ 2 - 47599404554649600 * g2p * l1 * k ^ 2 - 229210324992000000 * l2 * k ^ 2 + 47599404554649600 * g2p * l2 * k ^ 2 - 10127532883968000 * c * k ^ 2 - 382295039016960000 * l1 * c * k ^ 2 + 118639022623948800 * g2p * l1 * c * k ^ 2 + 382295039016960000 * l2 * c * k ^ 2 - 118639022623948800 * g2p * l2 * c * k ^ 2 + 41816660587315200 * c ^ 2 * k ^ 2 + 159334696747008000 * l1 * c ^ 2 * k ^ 2 - 69825860311449600 * g2p * l1 * c ^ 2 * k ^ 2 - 159334696747008000 * l2 * c ^ 2 * k ^ 2 + 69825860311449600 * g2p * l2 * c ^ 2 * k ^ 2 - 130436438792601600 * c ^ 3 * k ^ 2 - 105759274696704000 * l1 * c ^ 3 * k ^ 2 + 105759274696704000 * l2 * c ^ 3 * k ^ 2 + 741706492280832000 * c ^ 4 * k ^ 2 + 38248831254528000 * t * k ^ 2 + 382295039016960000 * l1 * t * k ^ 2 - 118639022623948800 * g2p * l1 * t * k ^ 2 - 382295039016960000 * l2 * t * k ^ 2 + 118639022623948800 * g2p * l2 * t * k ^ 2 - 83633321174630400 * c * t * k ^ 2 - 318669393494016000 * l1 * c * t * k ^ 2 + 139651720622899200 * g2p * l1 * c * t * k ^ 2 + 318669393494016000 * l2 * c * t * k ^ 2 - 139651720622899200 * g2p * l2 * c * t * k ^ 2 + 391309316377804800 * c ^ 2 * t * k ^ 2 + 317277824090112000 * l1 * c ^ 2 * t * k ^ 2 - 317277824090112000 * l2 * c ^ 2 * t * k ^ 2 - 2966825969123328000 * c ^ 3 * t * k ^ 2 + 112612754010931200 * t ^ 2 * k ^ 2 + 159334696747008000 * l1 * t ^ 2 * k ^ 2 - 69825860311449600 * g2p * l1 * t ^ 2 * k ^ 2 - 159334696747008000 * l2 * t ^ 2 * k ^ 2 + 69825860311449600 * g2p * l2 * t ^ 2 * k ^ 2 - 391309316377804800 * c * t ^ 2 * k ^ 2 - 317277824090112000 * l1 * c * t ^ 2 * k ^ 2 + 317277824090112000 * l2 * c * t ^ 2 * k ^ 2 + 4450238953684992000 * c ^ 2 * t ^ 2 * k ^ 2 + 130436438792601600 * t ^ 3 * k ^ 2 + 105759274696704000 * l1 * t ^ 3 * k ^ 2 - 105759274696704000 * l2 * t ^ 3 * k ^ 2 - 2966825969123328000 * c * t ^ 3 * k ^ 2 + 741706492280832000 * t ^ 4 * k ^ 2 - 114447335030784000 * k ^ 3 - 427376089497600000 * l1 * k ^ 3 + 38855710133452800 * g2p * l1 * k ^ 3 + 427376089497600000 * l2 * k ^ 3 - 38855710133452800 * g2p * l2 * k ^ 3 + 9934259355648000 * c * k ^ 3 + 881327289139200000 * l1 * c * k ^ 3 - 112531579129036800 * g2p * l1 * c * k ^ 3 - 881327289139200000 * l2 * c * k ^ 3 + 112531579129036800 * g2p * l2 * c * k ^ 3 - 121623165901209600 * c ^ 2 * k ^ 3 - 427211806998528000 * l1 * c ^ 2 * k ^ 3 + 80092550135808000 * g2p * l1 * c ^ 2 * k ^ 3 + 427211806998528000 * l2 * c ^ 2 * k ^ 3 - 80092550135808000 * g2p * l2 * c ^ 2 * k ^ 3 + 56219403917721600 * c ^ 3 * k ^ 3 - 324699527577600000 * l1 * c ^ 3 * k ^ 3 + 324699527577600000 * l2 * c ^ 3 * k ^ 3 + 246307784491008000 * c ^ 4 * k ^ 3 - 46984794734592000 * t * k ^ 3 - 881327289139200000 * l1 * t * k ^ 3 + 112531579129036800 * g2p * l1 * t * k ^ 3 + 881327289139200000 * l2 * t * k ^ 3 - 112531579129036800 * g2p * l2 * t * k ^ 3 + 243246331802419200 * c * t * k ^ 3 + 854423613997056000 * l1 * c * t * k ^ 3 - 160185100271616000 * g2p * l1 * c * t * k ^ 3 - 854423613997056000 * l2 * c * t * k ^ 3 + 160185100271616000 * g2p * l2 * c * t * k ^ 3 - 168658211753164800 * c ^ 2 * t * k ^ 3 + 974098582732800000 * l1 * c ^ 2 * t * k ^ 3 - 974098582732800000 * l2 * c ^ 2 * t * k ^ 3 - 985231137964032000 * c ^ 3 * t * k ^ 3 - 158325808929177600 * t ^ 2 * k ^ 3 - 427211806998528000 * l1 * t ^ 2 * k ^ 3 + 80092550135808000 * g2p * l1 * t ^ 2 * k ^ 3 + 427211806998528000 * l2 * t ^ 2 * k ^ 3 - 80092550135808000 * g2p * l2 * t ^ 2 * k ^ 3 + 168658211753164800 * c * t ^ 2 * k ^ 3 - 974098582732800000 * l1 * c * t ^ 2 * k ^ 3 + 974098582732800000 * l2 * c * t ^ 2 * k ^ 3 + 1477846706946048000 * c ^ 2 * t ^ 2 * k ^ 3 - 56219403917721600 * t ^ 3 * k ^ 3 + 324699527577600000 * l1 * t ^ 3 * k ^ 3 - 324699527577600000 * l2 * t ^ 3 * k ^ 3 - 985231137964032000 * c * t ^ 3 * k ^ 3 + 246307784491008000 * t ^ 4 * k ^ 3 - 359880405811200000 * k ^ 4 + 510350831124480000 * l1 * k ^ 4 - 15601039205990400 * g2p * l1 * k ^ 4 - 510350831124480000 * l2 * k ^ 4 + 15601039205990400 * g2p * l2 * k ^ 4 + 4232690270208000 * c * k ^ 4 - 2075177873571840000 * l1 * c * k ^ 4 + 50034651011481600 * g2p * l1 * c * k ^ 4 + 2075177873571840000 * l2 * c * k ^ 4 - 50034651011481600 * g2p * l2 * c * k ^ 4 + 61507367652556800 * c ^ 2 * k ^ 4 + 2774789391384576000 * l1 * c ^ 2 * k ^ 4 - 41128606826496000 * g2p * l1 * c ^ 2 * k ^ 4 - 2774789391384576000 * l2 * c ^ 2 * k ^ 4 + 41128606826496000 * g2p * l2 * c ^ 2 * k ^ 4 + 203911303318732800 * c ^ 3 * k ^ 4 - 1679160414044160000 * l1 * c ^ 3 * k ^ 4 + 1679160414044160000 * l2 * c ^ 3 * k ^ 4 - 2809578626482176000 * c ^ 4 * k ^ 4 + 19800872976384000 * t * k ^ 4 + 2075177873571840000 * l1 * t * k ^ 4 - 50034651011481600 * g2p * l1 * t * k ^ 4 - 2075177873571840000 * l2 * t * k ^ 4 + 50034651011481600 * g2p * l2 * t * k ^ 4 - 123014735305113600 * c * t * k ^ 4 - 5549578782769152000 * l1 * c * t * k ^ 4 + 82257213652992000 * g2p * l1 * c * t * k ^ 4 + 5549578782769152000 * l2 * c * t * k ^ 4 - 82257213652992000 * g2p * l2 * c * t * k ^ 4 - 611733909956198400 * c ^ 2 * t * k ^ 4 + 5037481242132480000 * l1 * c ^ 2 * t * k ^ 4 - 5037481242132480000 * l2 * c ^ 2 * t * k ^ 4 + 11238314505928704000 * c ^ 3 * t * k ^ 4 + 61507367652556800 * t ^ 2 * k ^ 4 + 2774789391384576000 * l1 * t ^ 2 * k ^ 4 - 41128606826496000 * g2p * l1 * t ^ 2 * k ^ 4 - 2774789391384576000 * l2 * t ^ 2 * k ^ 4 + 41128606826496000 * g2p * l2 * t ^ 2 * k ^ 4 + 611733909956198400 * c * t ^ 2 * k ^ 4 - 5037481242132480000 * l1 * c * t ^ 2 * k ^ 4 + 5037481242132480000 * l2 * c * t ^ 2 * k ^ 4 - 16857471758893056000 * c ^ 2 * t ^ 2 * k ^ 4 - 203911303318732800 * t ^ 3 * k ^ 4 + 1679160414044160000 * l1 * t ^ 3 * k ^ 4 - 1679160414044160000 * l2 * t ^ 3 * k ^ 4 + 11238314505928704000 * c * t ^ 3 * k ^ 4 - 2809578626482176000 * t ^ 4 * k ^ 4 - 5944543392301056000 * k ^ 5 - 1509949440000000 * l1 * k ^ 5 + 1855425871872000 * g2p * l1 * k ^ 5 + 1509949440000000 * l2 * k ^ 5 - 1855425871872000 * g2p * l2 * k ^ 5 - 7499012898816000 * c * k ^ 5 - 280246616064000000 * l1 * c * k ^ 5 - 3092376453120000 * g2p * l1 * c * k ^ 5 + 280246616064000000 * l2 * c * k ^ 5 + 3092376453120000 * g2p * l2 * c * k ^ 5 + 6262062317568000 * c ^ 2 * k ^ 5 + 528796373483520000 * l1 * c ^ 2 * k ^ 5 - 528796373483520000 * l2 * c ^ 2 * k ^ 5 + 51024211476480000 * c ^ 3 * k ^ 5 - 371085174374400000 * l1 * c ^ 3 * k ^ 5 + 371085174374400000 * l2 * c ^ 3 * k ^ 5 - 598374843678720000 * c ^ 4 * k ^ 5 + 1381905727488000 * t * k ^ 5 + 280246616064000000 * l1 * t * k ^ 5 + 3092376453120000 * g2p * l1 * t * k ^ 5 - 280246616064000000 * l2 * t * k ^ 5 - 3092376453120000 * g2p * l2 * t * k ^ 5 - 12524124635136000 * c * t * k ^ 5 - 1057592746967040000 * l1 * c * t * k ^ 5 + 1057592746967040000 * l2 * c * t * k ^ 5 - 153072634429440000 * c ^ 2 * t * k ^ 5 + 1113255523123200000 * l1 * c ^ 2 * t * k ^ 5 - 1113255523123200000 * l2 * c ^ 2 * t * k ^ 5 + 2393499374714880000 * c ^ 3 * t * k ^ 5 + 6262062317568000 * t ^ 2 * k ^ 5 + 528796373483520000 * l1 * t ^ 2 * k ^ 5 - 528796373483520000 * l2 * t ^ 2 * k ^ 5 + 153072634429440000 * c * t ^ 2 * k ^ 5 - 1113255523123200000 * l1 * c * t ^ 2 * k ^ 5 + 1113255523123200000 * l2 * c * t ^ 2 * k ^ 5 - 3590249062072320000 * c ^ 2 * t ^ 2 * k ^ 5 - 51024211476480000 * t ^ 3 * k ^ 5 + 371085174374400000 * l1 * t ^ 3 * k ^ 5 - 371085174374400000 * l2 * t ^ 3 * k ^ 5 + 2393499374714880000 * c * t ^ 3 * k ^ 5 - 598374843678720000 * t ^ 4 * k ^ 5 + 8271099460583424000 * k ^ 6 + 48197586124800000 * l1 * k ^ 6 - 2226511046246400 * g2p * l1 * k ^ 6 - 48197586124800000 * l2 * k ^ 6 + 2226511046246400 * g2p * l2 * k ^ 6 - 1855425871872000 * c * k ^ 6 - 255121057382400000 * l1 * c * k ^ 6 + 7421703487488000 * g2p * l1 * c * k ^ 6 + 255121057382400000 * l2 * c * k ^ 6 - 7421703487488000 * g2p * l2 * c * k ^ 6 + 10019299708108800 * c ^ 2 * k ^ 6 + 333976656936960000 * l1 * c ^ 2 * k ^ 6 - 6184752906240000 * g2p * l1 * c ^ 2 * k ^ 6 - 333976656936960000 * l2 * c ^ 2 * k ^ 6 + 6184752906240000 * g2p * l2 * c ^ 2 * k ^ 6 + 22265110462464000 * c ^ 3 * k ^ 6 - 185542587187200000 * l1 * c ^ 3 * k ^ 6 + 185542587187200000 * l2 * c ^ 3 * k ^ 6 - 333976656936960000 * c ^ 4 * k ^ 6 + 1855425871872000 * t * k ^ 6 + 255121057382400000 * l1 * t * k ^ 6 - 7421703487488000 * g2p * l1 * t * k ^ 6 - 255121057382400000 * l2 * t * k ^ 6 + 7421703487488000 * g2p * l2 * t * k ^ 6 - 20038599416217600 * c * t * k ^ 6 - 667953313873920000 * l1 * c * t * k ^ 6 + 12369505812480000 * g2p * l1 * c * t * k ^ 6 + 667953313873920000 * l2 * c * t * k ^ 6 - 12369505812480000 * g2p * l2 * c * t * k ^ 6 - 66795331387392000 * c ^ 2 * t * k ^ 6 + 556627761561600000 * l1 * c ^ 2 * t * k ^ 6 - 556627761561600000 * l2 * c ^ 2 * t * k ^ 6 + 1335906627747840000 * c ^ 3 * t * k ^ 6 + 10019299708108800 * t ^ 2 * k ^ 6 + 333976656936960000 * l1 * t ^ 2 * k ^ 6 - 6184752906240000 * g2p * l1 * t ^ 2 * k ^ 6 - 333976656936960000 * l2 * t ^ 2 * k ^ 6 + 6184752906240000 * g2p * l2 * t ^ 2 * k ^ 6 + 66795331387392000 * c * t ^ 2 * k ^ 6 - 556627761561600000 * l1 * c * t ^ 2 * k ^ 6 + 556627761561600000 * l2 * c * t ^ 2 * k ^ 6 - 2003859941621760000 * c ^ 2 * t ^ 2 * k ^ 6 - 22265110462464000 * t ^ 3 * k ^ 6 + 185542587187200000 * l1 * t ^ 3 * k ^ 6 - 185542587187200000 * l2 * t ^ 3 * k ^ 6 + 1335906627747840000 * c * t ^ 3 * k ^ 6 - 333976656936960000 * t ^ 4 * k ^ 6 - 22539327133188096000 * k ^ 7 - 53743787301666816000 * k ^ 8 + 137064628365557760000 * k ^ 9 - 129769483630804992000 * k ^ 10 - 312963466317004800000 * k ^ 11 + 489760811988811776000 * k ^ 12 - 16319773402988544000 * k ^ 13 - 544075203446046720000 * k ^ 14 + 321228872173486080000 * k ^ 15 + 44264520935276544000 * k ^ 16 - 127178964543209472000 * k ^ 17 + 43963572081917952000 * k ^ 18 - 57206200420270080000 * k ^ 19 + 31789165137887232000 * k ^ 20 - 12483294054580224000 * k ^ 21 + 1568332805308416000 * k ^ 22 - 4114420573667328000 * k ^ 23 - 741862885294080000 * k ^ 24 - 488031702220800000 * k ^ 25 - 54825320448000000 * k ^ 26 - 14934343680000000 * k ^ 27) * hk
    exact sub_eq_zero.mp ((((hu2.pow 40).mul (hu3.pow 4)).mul (hu5.pow 4)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dunits5 {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b c t cp tp gB5 f5inv d15inv d25inv nm5inv xd5inv gb5inv : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_c : 2 ^ 2 * c = -(1) + 2 * k - k ^ 2) (h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) (h_gB5 : 2 ^ 3 * gB5 = -(3) - 4 * k + 11 * k ^ 2 - 2 * k ^ 3 - 42 * k ^ 4 - 53 * k ^ 5 - 14 * k ^ 6 - 5 * k ^ 7) (h_f5inv : 2 * f5inv = 137 + 18 * k - 91 * k ^ 2 - 74 * k ^ 3 + 106 * k ^ 4 - 145 * k ^ 5 - 20 * k ^ 6 - 19 * k ^ 7) (h_d15inv : 2 ^ 3 * d15inv = 23 + 62 * k + 31 * k ^ 2 - 14 * k ^ 3 - 10 * k ^ 4 + 57 * k ^ 5 + 12 * k ^ 6 + 7 * k ^ 7) (h_d25inv : 5 * d25inv = 17 - 34 * k - 38 * k ^ 2 + 45 * k ^ 4 - 24 * k ^ 5 - 2 * k ^ 6 - 4 * k ^ 7) (h_nm5inv : 2 ^ 2 * 5 * nm5inv = 186 + 3 * k - 69 * k ^ 2 - 120 * k ^ 3 - 90 * k ^ 4 - 522 * k ^ 5 - 111 * k ^ 6 - 57 * k ^ 7) (h_xd5inv : 2 ^ 3 * xd5inv = 49 + 14 * k - 63 * k ^ 2 - 42 * k ^ 3 + 98 * k ^ 4 - 41 * k ^ 5 - 7 * k ^ 7) (h_gb5inv : 2 ^ 3 * gb5inv = 11 - 38 * k + 175 * k ^ 2 + 122 * k ^ 3 - 258 * k ^ 4 + 149 * k ^ 5 + 8 * k ^ 6 + 23 * k ^ 7)
    (D1 D2 Nm : Polynomial R) (h_D1 : (1 : Polynomial R) * D1 = X) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) :
    ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * f5inv = 1 ∧
    Polynomial.eval (-c) D1 * d15inv = 1 ∧
    Polynomial.eval (-c) D2 * d25inv = 1 ∧
    Polynomial.eval (-c) Nm * nm5inv = 1 ∧
    ((tp - cp) - (-cp)) * xd5inv = 1 ∧
    gB5 * gb5inv = 1 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have he_u5D1 := congrArg (Polynomial.eval ((-c))) h_D1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_u5D1
  have he_u5D2 := congrArg (Polynomial.eval ((-c))) h_D2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_u5D2
  have he_u5Nm := congrArg (Polynomial.eval ((-c))) h_Nm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_u5Nm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 16 * 3 ^ 0 * 5 ^ 0) : R) * ((((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * f5inv) - (1)) = 0 := by
      linear_combination (32768 * ((-(b * c) + a * c ^ 2 - c ^ 3) * (1))) * h_f5inv + (1024 * ((137 * c ^ 2 + 18 * c ^ 2 * k - 91 * c ^ 2 * k ^ 2 - 74 * c ^ 2 * k ^ 3 + 106 * c ^ 2 * k ^ 4 - 145 * c ^ 2 * k ^ 5 - 20 * c ^ 2 * k ^ 6 - 19 * c ^ 2 * k ^ 7) * (1))) * h_a + (64 * ((-(4384 * c) - 576 * c * k + 2912 * c * k ^ 2 + 2368 * c * k ^ 3 - 3392 * c * k ^ 4 + 4640 * c * k ^ 5 + 640 * c * k ^ 6 + 608 * c * k ^ 7) * (1))) * h_b + (1 * ((-(70144) - 9216 * k + 46592 * k ^ 2 + 37888 * k ^ 3 - 54272 * k ^ 4 + 74240 * k ^ 5 + 10240 * k ^ 6 + 9728 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (15872 + 334848 * k + 288256 * k ^ 2 - 80896 * k ^ 3 - 259072 * k ^ 4 + 193024 * k ^ 5 + 26624 * k ^ 6 + 30208 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (49152 - 73728 * k - 90112 * k ^ 2 - 28672 * k ^ 3 + 114688 * k ^ 4 - 81920 * k ^ 5 - 8192 * k ^ 6 - 12288 * k ^ 7) * (1))) * h_c + (-(28672) + 4573184 * c + 8864768 * c ^ 2 + 3072 * k - 9095168 * c * k - 3712000 * c ^ 2 * k + 91648 * k ^ 2 + 8038400 * c * k ^ 2 - 10903552 * c ^ 2 * k ^ 2 - 118272 * k ^ 3 - 4360192 * c * k ^ 3 + 12843008 * c ^ 2 * k ^ 3 + 57856 * k ^ 4 + 720896 * c * k ^ 4 - 9322496 * c ^ 2 * k ^ 4 - 9728 * k ^ 5 - 462848 * c * k ^ 5 - 574464 * c ^ 2 * k ^ 5 + 77824 * c * k ^ 6 - 1303552 * c ^ 2 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 16).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 5 * 3 ^ 0 * 5 ^ 0) : R) * ((Polynomial.eval (-c) D1 * d15inv) - (1)) = 0 := by
      linear_combination (32 * ((d15inv) * (1))) * he_u5D1 + (4 * ((-(c)) * (1))) * h_d15inv + (1 * ((-(23) - 62 * k - 31 * k ^ 2 + 14 * k ^ 3 + 10 * k ^ 4 - 57 * k ^ 5 - 12 * k ^ 6 - 7 * k ^ 7) * (1))) * h_c + (-(9) + 7 * k) * hk
    exact sub_eq_zero.mp ((((hu2.pow 5).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 7 * 3 ^ 0 * 5 ^ 2) : R) * ((Polynomial.eval (-c) D2 * d25inv) - (1)) = 0 := by
      linear_combination (20 * ((d25inv) * (1))) * he_u5D2 + (4 * ((-(11) - 160 * c + 140 * k + 15 * k ^ 2 + 70 * k ^ 3 - 130 * k ^ 4 + 107 * k ^ 5 + 10 * k ^ 6 + 15 * k ^ 7) * (1))) * h_d25inv + (1 * ((-(2720) + 5440 * k + 6080 * k ^ 2 - 7200 * k ^ 4 + 3840 * k ^ 5 + 320 * k ^ 6 + 640 * k ^ 7) * (1))) * h_c + (-(1228) - 1092 * k - 1324 * k ^ 2 + 3076 * k ^ 3 - 1512 * k ^ 4 - 40 * k ^ 5 - 240 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 7).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 1 * 5 ^ 2) : R) * ((Polynomial.eval (-c) Nm * nm5inv) - (1)) = 0 := by
      linear_combination (320 * ((nm5inv) * (1))) * he_u5Nm + (16 * ((27 - 112 * c + 240 * c ^ 2 + 8 * k - 120 * c * k + 146 * k ^ 2 - 440 * c * k ^ 2 + 420 * k ^ 3 - 400 * c * k ^ 3 - 585 * k ^ 4 + 800 * c * k ^ 4 + 316 * k ^ 5 - 536 * c * k ^ 5 + 4 * k ^ 6 - 40 * c * k ^ 6 + 48 * k ^ 7 - 80 * c * k ^ 7) * (1))) * h_nm5inv + (1 * ((44640 + 720 * k - 16560 * k ^ 2 - 28800 * k ^ 3 - 21600 * k ^ 4 - 125280 * k ^ 5 - 26640 * k ^ 6 - 13680 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(47040) - 142080 * k - 93120 * k ^ 2 + 38400 * k ^ 3 + 57600 * k ^ 4 - 73920 * k ^ 5 - 13440 * k ^ 6 - 10560 * k ^ 7) * (1))) * h_c + (95232 - 145152 * c - 9504 * k + 60672 * c * k - 166656 * k ^ 2 + 257664 * c * k ^ 2 + 210144 * k ^ 3 - 168576 * c * k ^ 3 - 344640 * k ^ 4 + 611712 * c * k ^ 4 - 45120 * k ^ 5 + 105600 * c * k ^ 5 - 43776 * k ^ 6 + 72960 * c * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 1)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 0) : R) * ((((tp - cp) - (-cp)) * xd5inv) - (1)) = 0 := by
      linear_combination (8 * ((tp) * (1))) * h_xd5inv + (1 * ((49 + 14 * k - 63 * k ^ 2 - 42 * k ^ 3 + 98 * k ^ 4 - 41 * k ^ 5 - 7 * k ^ 7) * (1))) * h_tp + (-(15) - k - 8 * k ^ 2 - 50 * k ^ 3 + 48 * k ^ 4 + 7 * k ^ 5 + 7 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 0) : R) * ((gB5 * gb5inv) - (1)) = 0 := by
      linear_combination (8 * ((gB5) * (1))) * h_gb5inv + (1 * ((11 - 38 * k + 175 * k ^ 2 + 122 * k ^ 3 - 258 * k ^ 4 + 149 * k ^ 5 + 8 * k ^ 6 + 23 * k ^ 7) * (1))) * h_gB5 + (-(97) - 27 * k + 400 * k ^ 2 - 238 * k ^ 3 - 1024 * k ^ 4 - 247 * k ^ 5 - 115 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dunitsp {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (a b c t cp tp gBp fpinv d1pinv d2pinv nmpinv xdpinv gbpinv : R) (h_a : 2 ^ 5 * a = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7) (h_b : 2 ^ 4 * b = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7) (h_c : 2 ^ 2 * c = -(1) + 2 * k - k ^ 2) (h_t : 2 ^ 3 * t = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) (h_gBp : 2 ^ 3 * gBp = 43 - 100 * k + 233 * k ^ 2 - 134 * k ^ 3 - 1134 * k ^ 4 - 1715 * k ^ 5 - 434 * k ^ 6 - 167 * k ^ 7) (h_fpinv : 2 * fpinv = 2631 + 156 * k - 1279 * k ^ 2 - 1622 * k ^ 3 - 62 * k ^ 4 - 5791 * k ^ 5 - 1154 * k ^ 6 - 655 * k ^ 7) (h_d1pinv : 2 * d1pinv = -(3) + 28 * k + 44 * k ^ 2 + 14 * k ^ 3 - 30 * k ^ 4 - 7 * k ^ 5 - 4 * k ^ 6) (h_d2pinv : 5 * d2pinv = -(11) - 81 * k - 77 * k ^ 2 - 35 * k ^ 3 - 35 * k ^ 4 - 103 * k ^ 5 - 23 * k ^ 6 - 11 * k ^ 7) (h_nmpinv : 2 * 5 * nmpinv = 1149 + 114 * k - 672 * k ^ 2 - 660 * k ^ 3 + 480 * k ^ 4 - 1803 * k ^ 5 - 318 * k ^ 6 - 216 * k ^ 7) (h_xdpinv : 2 ^ 3 * xdpinv = -(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7) (h_gbpinv : 2 ^ 3 * gbpinv = 741 - 1118 * k + 5161 * k ^ 2 + 3614 * k ^ 3 - 7566 * k ^ 4 + 4499 * k ^ 5 + 260 * k ^ 6 + 689 * k ^ 7)
    (D1 D2 Nm : Polynomial R) (h_D1 : (1 : Polynomial R) * D1 = X) (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X) (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) :
    ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * fpinv = 1 ∧
    Polynomial.eval (t - c) D1 * d1pinv = 1 ∧
    Polynomial.eval (t - c) D2 * d2pinv = 1 ∧
    Polynomial.eval (t - c) Nm * nmpinv = 1 ∧
    ((-cp) - (tp - cp)) * xdpinv = 1 ∧
    gBp * gbpinv = 1 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have he_upD1 := congrArg (Polynomial.eval ((t - c))) h_D1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_upD1
  have he_upD2 := congrArg (Polynomial.eval ((t - c))) h_D2
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_upD2
  have he_upNm := congrArg (Polynomial.eval ((t - c))) h_Nm
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero] at he_upNm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 25 * 3 ^ 0 * 5 ^ 0) : R) * ((((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * fpinv) - (1)) = 0 := by
      linear_combination (16777216 * ((-(b * c) + a * c ^ 2 - c ^ 3 + b * t - 2 * a * c * t + 3 * c ^ 2 * t + a * t ^ 2 - 3 * c * t ^ 2 + t ^ 3) * (1))) * h_fpinv + (524288 * ((2631 * c ^ 2 - 5262 * c * t + 2631 * t ^ 2 + 156 * c ^ 2 * k - 312 * c * t * k + 156 * t ^ 2 * k - 1279 * c ^ 2 * k ^ 2 + 2558 * c * t * k ^ 2 - 1279 * t ^ 2 * k ^ 2 - 1622 * c ^ 2 * k ^ 3 + 3244 * c * t * k ^ 3 - 1622 * t ^ 2 * k ^ 3 - 62 * c ^ 2 * k ^ 4 + 124 * c * t * k ^ 4 - 62 * t ^ 2 * k ^ 4 - 5791 * c ^ 2 * k ^ 5 + 11582 * c * t * k ^ 5 - 5791 * t ^ 2 * k ^ 5 - 1154 * c ^ 2 * k ^ 6 + 2308 * c * t * k ^ 6 - 1154 * t ^ 2 * k ^ 6 - 655 * c ^ 2 * k ^ 7 + 1310 * c * t * k ^ 7 - 655 * t ^ 2 * k ^ 7) * (1))) * h_a + (32768 * ((-(84192 * c) + 84192 * t - 4992 * c * k + 4992 * t * k + 40928 * c * k ^ 2 - 40928 * t * k ^ 2 + 51904 * c * k ^ 3 - 51904 * t * k ^ 3 + 1984 * c * k ^ 4 - 1984 * t * k ^ 4 + 185312 * c * k ^ 5 - 185312 * t * k ^ 5 + 36928 * c * k ^ 6 - 36928 * t * k ^ 6 + 20960 * c * k ^ 7 - 20960 * t * k ^ 7) * (1))) * h_b + (512 * ((-(1347072) - 79872 * k + 654848 * k ^ 2 + 830464 * k ^ 3 + 31744 * k ^ 4 + 2964992 * k ^ 5 + 590848 * k ^ 6 + 335360 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) ^ 2 + (4 * c) * (-(1) + 2 * k - k ^ 2) + (4 * c) ^ 2) + (363520 + 16164864 * t + 6110208 * k + 958464 * t * k + 5771264 * k ^ 2 - 7858176 * t * k ^ 2 - 1599488 * k ^ 3 - 9965568 * t * k ^ 3 - 6373376 * k ^ 4 - 380928 * t * k ^ 4 + 766976 * k ^ 5 - 35579904 * t * k ^ 5 - 201728 * k ^ 6 - 7090176 * t * k ^ 6 + 278528 * k ^ 7 - 4024320 * t * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (876544 - 2908160 * t - 64659456 * t ^ 2 - 1298432 * k - 48881664 * t * k - 3833856 * t ^ 2 * k - 2080768 * k ^ 2 - 46170112 * t * k ^ 2 + 31432704 * t ^ 2 * k ^ 2 - 442368 * k ^ 3 + 12795904 * t * k ^ 3 + 39862272 * t ^ 2 * k ^ 3 + 1851392 * k ^ 4 + 50987008 * t * k ^ 4 + 1523712 * t ^ 2 * k ^ 4 - 1421312 * k ^ 5 - 6135808 * t * k ^ 5 + 142319616 * t ^ 2 * k ^ 5 - 155648 * k ^ 6 + 1613824 * t * k ^ 6 + 28360704 * t ^ 2 * k ^ 6 - 212992 * k ^ 7 - 2228224 * t * k ^ 7 + 16097280 * t ^ 2 * k ^ 7) * (1))) * h_c + (1 * ((86212608 + 5111808 * k - 41910272 * k ^ 2 - 53149696 * k ^ 3 - 2031616 * k ^ 4 - 189759488 * k ^ 5 - 37814272 * k ^ 6 - 21463040 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) ^ 2 + (8 * t) * (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t) ^ 2) + (404357120 + 66453504 * k - 301727744 * k ^ 2 - 204734464 * k ^ 3 + 459800576 * k ^ 4 - 218759168 * k ^ 5 - 5373952 * k ^ 6 - 35913728 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (738197504 + 165675008 * k - 660602880 * k ^ 2 - 327155712 * k ^ 3 + 1329594368 * k ^ 4 + 301989888 * k ^ 5 + 169869312 * k ^ 6 + 2097152 * k ^ 7) * (1))) * h_t + (-(14531330048) + 45104496640 * c + 86683156480 * c ^ 2 - 43039850496 * t - 173366312960 * c * t + 96887898112 * t ^ 2 + 47664431104 * k - 92913270784 * c * k - 40819490816 * c ^ 2 * k + 85746253824 * t * k + 81638981632 * c * t * k - 49061298176 * t ^ 2 * k - 222655217664 * k ^ 2 + 94001692672 * c * k ^ 2 - 88157978624 * c ^ 2 * k ^ 2 - 87329603584 * t * k ^ 2 + 176315957248 * c * t * k ^ 2 - 88157978624 * t ^ 2 * k ^ 2 + 200595210240 * k ^ 3 - 72029831168 * c * k ^ 3 + 110497890304 * c ^ 2 * k ^ 3 + 69969379328 * t * k ^ 3 - 220995780608 * c * t * k ^ 3 + 110497890304 * t ^ 2 * k ^ 3 + 35706208256 * k ^ 4 + 7566524416 * c * k ^ 4 - 182393503744 * c ^ 2 * k ^ 4 - 7566524416 * t * k ^ 4 + 364787007488 * c * t * k ^ 4 - 182393503744 * t ^ 2 * k ^ 4 - 1797154471936 * k ^ 5 - 7195328512 * c * k ^ 5 - 26457145344 * c ^ 2 * k ^ 5 + 7195328512 * t * k ^ 5 + 52914290688 * c * t * k ^ 5 - 26457145344 * t ^ 2 * k ^ 5 + 3237684609024 * k ^ 6 + 1373634560 * c * k ^ 6 - 23008378880 * c ^ 2 * k ^ 6 - 1373634560 * t * k ^ 6 + 46016757760 * c * t * k ^ 6 - 23008378880 * t ^ 2 * k ^ 6 + 213187952640 * k ^ 7 - 5130526064640 * k ^ 8 + 7016522547200 * k ^ 9 - 1927432044544 * k ^ 10 - 3626512121856 * k ^ 11 + 5350560825344 * k ^ 12 - 2766986412032 * k ^ 13 + 1428395687936 * k ^ 14 - 692517273600 * k ^ 15 + 357468962816 * k ^ 16 + 2499543040 * k ^ 17 + 59757363200 * k ^ 18 + 5263360000 * k ^ 19 + 2682880000 * k ^ 20) * hk
    exact sub_eq_zero.mp ((((hu2.pow 25).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 0) : R) * ((Polynomial.eval (t - c) D1 * d1pinv) - (1)) = 0 := by
      linear_combination (64 * ((d1pinv) * (1))) * he_upD1 + (32 * ((-(c) + t) * (1))) * h_d1pinv + (8 * ((3 - 28 * k - 44 * k ^ 2 - 14 * k ^ 3 + 30 * k ^ 4 + 7 * k ^ 5 + 4 * k ^ 6) * (1))) * h_c + (1 * ((-(12) + 112 * k + 176 * k ^ 2 + 56 * k ^ 3 - 120 * k ^ 4 - 28 * k ^ 5 - 16 * k ^ 6) * (1))) * h_t + (-(4) - 612 * k - 596 * k ^ 2 + 532 * k ^ 3 + 92 * k ^ 4 + 80 * k ^ 5) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 2) : R) * ((Polynomial.eval (t - c) D2 * d2pinv) - (1)) = 0 := by
      linear_combination (160 * ((d2pinv) * (1))) * he_upD2 + (32 * ((-(11) - 160 * c + 160 * t + 140 * k + 15 * k ^ 2 + 70 * k ^ 3 - 130 * k ^ 4 + 107 * k ^ 5 + 10 * k ^ 6 + 15 * k ^ 7) * (1))) * h_d2pinv + (8 * ((1760 + 12960 * k + 12320 * k ^ 2 + 5600 * k ^ 3 + 5600 * k ^ 4 + 16480 * k ^ 5 + 3680 * k ^ 6 + 1760 * k ^ 7) * (1))) * h_c + (1 * ((-(7040) - 51840 * k - 49280 * k ^ 2 - 22400 * k ^ 3 - 22400 * k ^ 4 - 65920 * k ^ 5 - 14720 * k ^ 6 - 7040 * k ^ 7) * (1))) * h_t + (13472 + 223744 * k + 73824 * k ^ 2 - 70528 * k ^ 3 + 244256 * k ^ 4 + 43200 * k ^ 5 + 29920 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 15 * 3 ^ 1 * 5 ^ 2) : R) * ((Polynomial.eval (t - c) Nm * nmpinv) - (1)) = 0 := by
      linear_combination (10240 * ((nmpinv) * (1))) * he_upNm + (1024 * ((27 - 112 * c + 240 * c ^ 2 + 112 * t - 480 * c * t + 240 * t ^ 2 + 8 * k - 120 * c * k + 120 * t * k + 146 * k ^ 2 - 440 * c * k ^ 2 + 440 * t * k ^ 2 + 420 * k ^ 3 - 400 * c * k ^ 3 + 400 * t * k ^ 3 - 585 * k ^ 4 + 800 * c * k ^ 4 - 800 * t * k ^ 4 + 316 * k ^ 5 - 536 * c * k ^ 5 + 536 * t * k ^ 5 + 4 * k ^ 6 - 40 * c * k ^ 6 + 40 * t * k ^ 6 + 48 * k ^ 7 - 80 * c * k ^ 7 + 80 * t * k ^ 7) * (1))) * h_nmpinv + (64 * ((275760 + 27360 * k - 161280 * k ^ 2 - 158400 * k ^ 3 + 115200 * k ^ 4 - 432720 * k ^ 5 - 76320 * k ^ 6 - 51840 * k ^ 7) * ((-(1) + 2 * k - k ^ 2) + (4 * c)) + (-(289920) - 2206080 * t - 920640 * k - 218880 * t * k - 528960 * k ^ 2 + 1290240 * t * k ^ 2 + 321600 * k ^ 3 + 1267200 * t * k ^ 3 + 244800 * k ^ 4 - 921600 * t * k ^ 4 - 519360 * k ^ 5 + 3461760 * t * k ^ 5 - 107520 * k ^ 6 + 610560 * t * k ^ 6 - 70080 * k ^ 7 + 414720 * t * k ^ 7) * (1))) * h_c + (1 * ((4412160 + 437760 * k - 2580480 * k ^ 2 - 2534400 * k ^ 3 + 1843200 * k ^ 4 - 6923520 * k ^ 5 - 1221120 * k ^ 6 - 829440 * k ^ 7) * ((-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7) + (8 * t)) + (21857280 + 4300800 * k - 18048000 * k ^ 2 - 10291200 * k ^ 3 + 32716800 * k ^ 4 - 476160 * k ^ 5 + 2611200 * k ^ 6 - 844800 * k ^ 7) * (1))) * h_t + (128708352 - 57556992 * c + 98107392 * t - 233718528 * k + 23863296 * c * k - 50405376 * t * k + 787017216 * k ^ 2 + 107544576 * c * k ^ 2 - 107544576 * t * k ^ 2 + 565102080 * k ^ 3 - 102653952 * c * k ^ 3 + 102653952 * t * k ^ 3 - 2917254144 * k ^ 4 + 138215424 * c * k ^ 4 - 138215424 * t * k ^ 4 + 1977231360 * k ^ 5 + 17203200 * c * k ^ 5 - 17203200 * t * k ^ 5 + 519725568 * k ^ 6 + 17694720 * c * k ^ 6 - 17694720 * t * k ^ 6 - 3129246720 * k ^ 7 + 2288678400 * k ^ 8 - 1024773120 * k ^ 9 + 180691200 * k ^ 10 - 303010560 * k ^ 11 - 26380800 * k ^ 12 - 20736000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 15).mul (hu3.pow 1)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 0) : R) * ((((-cp) - (tp - cp)) * xdpinv) - (1)) = 0 := by
      linear_combination (8 * ((-(tp)) * (1))) * h_xdpinv + (1 * ((49 + 14 * k - 63 * k ^ 2 - 42 * k ^ 3 + 98 * k ^ 4 - 41 * k ^ 5 - 7 * k ^ 7) * (1))) * h_tp + (-(15) - k - 8 * k ^ 2 - 50 * k ^ 3 + 48 * k ^ 4 + 7 * k ^ 5 + 7 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 0) : R) * ((gBp * gbpinv) - (1)) = 0 := by
      linear_combination (8 * ((gBp) * (1))) * h_gbpinv + (1 * ((741 - 1118 * k + 5161 * k ^ 2 + 3614 * k ^ 3 - 7566 * k ^ 4 + 4499 * k ^ 5 + 260 * k ^ 6 + 689 * k ^ 7) * (1))) * h_gBp + (31799 - 90375 * k + 193408 * k ^ 2 - 117046 * k ^ 3 - 1012984 * k ^ 4 - 227383 * k ^ 5 - 115063 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Droot {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (t10 : R) (h_t10 : 10 * t10 = 1) (tsrc : R) (h_tsrc : tsrc = -(t10 ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7))) :
    2 ^ 3 * tsrc = -(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have key : ((2 ^ 3 * 3 ^ 0 * 5 ^ 3) : R) * ((2 ^ 3 * tsrc) - (-(7) + 8 * k - 37 * k ^ 2 - 26 * k ^ 3 + 54 * k ^ 4 - 33 * k ^ 5 - 2 * k ^ 6 - 5 * k ^ 7)) = 0 := by
    linear_combination (1000 * ((8) * (1))) * h_tsrc + (1 * ((-(7000) + 8000 * k - 37000 * k ^ 2 - 26000 * k ^ 3 + 54000 * k ^ 4 - 33000 * k ^ 5 - 2000 * k ^ 6 - 5000 * k ^ 7) * ((1) ^ 2 + (10 * t10) * (1) + (10 * t10) ^ 2))) * h_t10 + (0) * hk
  exact sub_eq_zero.mp ((((hu2.pow 3).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Droot8 {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (t10 : R) (h_t10 : 10 * t10 = 1) (kp : R) (h_kp : 10 * kp = -(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) (tsrc : R) (h_tsrc : tsrc = -(t10 ^ 3 * (875 - 1000 * kp + 4625 * kp ^ 2 + 3250 * kp ^ 3 - 6750 * kp ^ 4 + 4125 * kp ^ 5 + 250 * kp ^ 6 + 625 * kp ^ 7))) :
    2 ^ 3 * tsrc = -(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 10) : R) * ((2 ^ 3 * tsrc) - (-(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7)) = 0 := by
    linear_combination (10000000000 * ((8) * (1))) * h_tsrc + (10000000 * ((-(7000) + 8000 * kp - 37000 * kp ^ 2 - 26000 * kp ^ 3 + 54000 * kp ^ 4 - 33000 * kp ^ 5 - 2000 * kp ^ 6 - 5000 * kp ^ 7) * ((1) ^ 2 + (10 * t10) * (1) + (10 * t10) ^ 2))) * h_t10 + (1 * ((-(5000)) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 6 + (10 * kp) * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 5 + (10 * kp) ^ 2 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 4 + (10 * kp) ^ 3 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 3 + (10 * kp) ^ 4 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 2 + (10 * kp) ^ 5 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp) ^ 6) + (-(20000)) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 5 + (10 * kp) * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 4 + (10 * kp) ^ 2 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 3 + (10 * kp) ^ 3 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 2 + (10 * kp) ^ 4 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp) ^ 5) + (-(3300000)) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 4 + (10 * kp) * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 3 + (10 * kp) ^ 2 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 2 + (10 * kp) ^ 3 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp) ^ 4) + (54000000) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 3 + (10 * kp) * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 2 + (10 * kp) ^ 2 * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp) ^ 3) + (-(260000000)) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) ^ 2 + (10 * kp) * (-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp) ^ 2) + (-(3700000000)) * ((-(5) - 17 * k + 6 * k ^ 2 - 20 * k ^ 3 + 20 * k ^ 4 - 15 * k ^ 5 - k ^ 6 - 2 * k ^ 7) + (10 * kp)) + (8000000000) * (1))) * h_kp + (364140625000 + 707875000000 * k + 1088450000000 * k ^ 2 + 1768995000000 * k ^ 3 - 37947875000 * k ^ 4 + 3143692650000 * k ^ 5 + 734453470000 * k ^ 6 - 584798400000 * k ^ 7 + 11173433170000 * k ^ 8 - 13766814560000 * k ^ 9 + 17859534725000 * k ^ 10 + 1301236670000 * k ^ 11 - 39899454280000 * k ^ 12 + 116910429530000 * k ^ 13 - 216092109475000 * k ^ 14 + 335769206650000 * k ^ 15 - 443544893960000 * k ^ 16 + 525808008280000 * k ^ 17 - 558019501540000 * k ^ 18 + 541496423880000 * k ^ 19 - 478110865325000 * k ^ 20 + 389009064020000 * k ^ 21 - 289497145040000 * k ^ 22 + 198985942020000 * k ^ 23 - 125331063065000 * k ^ 24 + 73142567150000 * k ^ 25 - 39041235810000 * k ^ 26 + 19500807920000 * k ^ 27 - 8934174110000 * k ^ 28 + 3872680920000 * k ^ 29 - 1504502025000 * k ^ 30 + 579640790000 * k ^ 31 - 189455960000 * k ^ 32 + 65911690000 * k ^ 33 - 16337665000 * k ^ 34 + 6497550000 * k ^ 35 - 592980000 * k ^ 36 + 567640000 * k ^ 37 + 21200000 * k ^ 38 + 30880000 * k ^ 39 + 1600000 * k ^ 40 + 640000 * k ^ 41) * hk
  exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 10)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12h_Dtate8 {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (ap bp cp tp l1 l2 xhp e8 c8 tp8 l1e l2e : R) (h_ap : 2 ^ 5 * 5 * ap = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7) (h_bp : 2 ^ 4 * 5 * bp = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7) (h_cp : 2 ^ 2 * 5 * cp = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5) (h_tp : 2 ^ 3 * tp = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) (h_xhp : 2 ^ 3 * xhp = -(1) + k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7) (h_e8 : 2 ^ 3 * e8 = 391 + 44 * k - 191 * k ^ 2 - 118 * k ^ 3 + 322 * k ^ 4 - 63 * k ^ 5 + 14 * k ^ 6 - 15 * k ^ 7) (h_c8 : 2 ^ 2 * 5 * c8 = -(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5) (h_tp8 : 2 ^ 3 * tp8 = -(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7) (h_l1e : 2 ^ 3 * l1e = -(1) + 2 * k + 7 * k ^ 2 - 14 * k ^ 3 + 14 * k ^ 4 - 7 * k ^ 5 - k ^ 7) (h_l2e : 2 ^ 2 * 5 * l2e = 7 - 2 * k + 51 * k ^ 2 - 10 * k ^ 3 - 10 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7) :
    e8 * xhp ^ 2 = 1 ∧
    l1e = xhp * l1 ∧
    l2e = xhp * l2 ∧
    4 * ap * e8 = 12 * c8 + (tp8 ^ 2 - 6 * tp8 + 1) ∧
    4 * bp * e8 ^ 2 = 12 * c8 ^ 2 + 2 * (tp8 ^ 2 - 6 * tp8 + 1) * c8 + 2 * -(tp8 * (1 - tp8)) ∧
    4 * c8 ^ 3 + (tp8 ^ 2 - 6 * tp8 + 1) * c8 ^ 2 + 2 * -(tp8 * (1 - tp8)) * c8 + tp8 ^ 2 = 0 ∧
    e8 * (tp - cp) + c8 = 0 ∧
    e8 * -cp + c8 = tp8 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have key : ((2 ^ 9 * 3 ^ 0 * 5 ^ 0) : R) * ((e8 * xhp ^ 2) - (1)) = 0 := by
      linear_combination (64 * ((xhp ^ 2) * (1))) * h_e8 + (1 * ((391 + 44 * k - 191 * k ^ 2 - 118 * k ^ 3 + 322 * k ^ 4 - 63 * k ^ 5 + 14 * k ^ 6 - 15 * k ^ 7) * ((-(1) + k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7) + (8 * xhp)))) * h_xhp + (-(121) - 77 * k - 203 * k ^ 2 - 587 * k ^ 3 + 728 * k ^ 4 + 742 * k ^ 5 + 1426 * k ^ 6 + 1786 * k ^ 7 + 2526 * k ^ 8 + 48 * k ^ 9 + 91 * k ^ 10 - 201 * k ^ 11 - 31 * k ^ 12 - 15 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 9).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 8 * 3 ^ 0 * 5 ^ 0) : R) * ((l1e) - (xhp * l1)) = 0 := by
      linear_combination (32 * ((1) * (1))) * h_l1e + (4 * ((-(8 * l1)) * (1))) * h_xhp + (1 * ((8 - 8 * k ^ 2 - 16 * k ^ 3 - 16 * k ^ 4 - 72 * k ^ 5 - 16 * k ^ 6 - 8 * k ^ 7) * (1))) * h_l1 + (-(8) - 48 * k + 144 * k ^ 2 - 128 * k ^ 3 + 256 * k ^ 4 + 40 * k ^ 5 + 32 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 8).mul (hu3.pow 0)).mul (hu5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 6 * 3 ^ 0 * 5 ^ 2) : R) * ((l2e) - (xhp * l2)) = 0 := by
      linear_combination (80 * ((1) * (1))) * h_l2e + (10 * ((-(20 * l2)) * (1))) * h_xhp + (1 * ((20 - 20 * k ^ 2 - 40 * k ^ 3 - 40 * k ^ 4 - 180 * k ^ 5 - 40 * k ^ 6 - 20 * k ^ 7) * (1))) * h_l2 + (620 - 600 * k + 560 * k ^ 2 + 160 * k ^ 3 - 240 * k ^ 4 - 60 * k ^ 5 - 40 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 6).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 16 * 3 ^ 0 * 5 ^ 2) : R) * ((4 * ap * e8) - (12 * c8 + (tp8 ^ 2 - 6 * tp8 + 1))) = 0 := by
      linear_combination (10240 * ((4 * e8) * (1))) * h_ap + (1280 * ((156 - 40 * k - 740 * k ^ 2 - 1720 * k ^ 3 - 680 * k ^ 4 + 228 * k ^ 5 + 80 * k ^ 6 + 60 * k ^ 7) * (1))) * h_e8 + (64 * ((-(15360)) * (1))) * h_c8 + (1 * ((-(25600)) * ((-(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7) + (8 * tp8)) + (1228800) * (1))) * h_tp8 + (-(39342080) - 68495360 * k - 12718080 * k ^ 2 + 47656960 * k ^ 3 - 7577600 * k ^ 4 + 1945600 * k ^ 5 - 2406400 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 16).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 20 * 3 ^ 0 * 5 ^ 3) : R) * ((4 * bp * e8 ^ 2) - (12 * c8 ^ 2 + 2 * (tp8 ^ 2 - 6 * tp8 + 1) * c8 + 2 * -(tp8 * (1 - tp8)))) = 0 := by
      linear_combination (1638400 * ((4 * e8 ^ 2) * (1))) * h_bp + (25600 * ((-(88) + 68 * k - 564 * k ^ 2 - 700 * k ^ 3 + 200 * k ^ 4 + 1316 * k ^ 5 + 324 * k ^ 6 + 148 * k ^ 7) * ((391 + 44 * k - 191 * k ^ 2 - 118 * k ^ 3 + 322 * k ^ 4 - 63 * k ^ 5 + 14 * k ^ 6 - 15 * k ^ 7) + (8 * e8)))) * h_e8 + (64 * ((-(61440)) * ((-(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5) + (20 * c8)) + (-(204800) + 1228800 * tp8 - 204800 * tp8 ^ 2) * (1))) * h_c8 + (1 * ((-(2867200) + 7168000 * k - 8192000 * k ^ 2 + 4096000 * k ^ 3 + 614400 * k ^ 5) * ((-(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7) + (8 * tp8)) + (-(26214400) - 344064000 * k + 393216000 * k ^ 2 - 196608000 * k ^ 3 - 29491200 * k ^ 5) * (1))) * h_tp8 + (-(350072872960) - 132142018560 * k + 490779484160 * k ^ 2 + 583249100800 * k ^ 3 - 467661107200 * k ^ 4 - 316550246400 * k ^ 5 + 164966912000 * k ^ 6 + 311044300800 * k ^ 7 - 106429132800 * k ^ 8 + 17586688000 * k ^ 9 - 35608883200 * k ^ 10 + 6640230400 * k ^ 11 - 577536000 * k ^ 12 + 852480000 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 20).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 12 * 3 ^ 0 * 5 ^ 3) : R) * ((4 * c8 ^ 3 + (tp8 ^ 2 - 6 * tp8 + 1) * c8 ^ 2 + 2 * -(tp8 * (1 - tp8)) * c8 + tp8 ^ 2) - (0)) = 0 := by
      linear_combination (64 * ((4) * ((-(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5) ^ 2 + (20 * c8) * (-(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5) + (20 * c8) ^ 2) + (20 - 120 * tp8 + 20 * tp8 ^ 2) * ((-(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5) + (20 * c8)) + (-(800 * tp8) + 800 * tp8 ^ 2) * (1))) * h_c8 + (1 * ((2600 - 18100 * k + 37300 * k ^ 2 - 75000 * k ^ 3 + 60000 * k ^ 4 - 25700 * k ^ 5 + 1700 * k ^ 6 - 3600 * k ^ 7) * ((-(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7) + (8 * tp8)) + (67200 - 251200 * k - 510400 * k ^ 2 + 2960000 * k ^ 3 - 2880000 * k ^ 4 + 1137600 * k ^ 5 - 81600 * k ^ 6 + 172800 * k ^ 7) * (1))) * h_tp8 + (2940584 - 506880 * tp8 + 84480 * tp8 ^ 2 - 26012396 * k + 69120 * tp8 * k - 11520 * tp8 ^ 2 * k + 31759536 * k ^ 2 - 69120 * tp8 * k ^ 2 + 11520 * tp8 ^ 2 * k ^ 2 + 4475660 * k ^ 3 - 876720 * k ^ 4 - 77780068 * k ^ 5 + 132710812 * k ^ 6 - 102518612 * k ^ 7 + 47658500 * k ^ 8 - 18808400 * k ^ 9 + 8152900 * k ^ 10 - 2350600 * k ^ 11 + 259700 * k ^ 12 - 176400 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((hu2.pow 12).mul (hu3.pow 0)).mul (hu5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 2) : R) * ((e8 * (tp - cp) + c8) - (0)) = 0 := by
      linear_combination (3200 * ((tp - cp) * (1))) * h_e8 + (160 * ((8) * (1))) * h_c8 + (20 * ((7820 + 880 * k - 3820 * k ^ 2 - 2360 * k ^ 3 + 6440 * k ^ 4 - 1260 * k ^ 5 + 280 * k ^ 6 - 300 * k ^ 7) * (1))) * h_tp + (1 * ((-(62560) - 7040 * k + 30560 * k ^ 2 + 18880 * k ^ 3 - 51520 * k ^ 4 + 10080 * k ^ 5 - 2240 * k ^ 6 + 2400 * k ^ 7) * (1))) * h_cp + (86160 + 51920 * k - 76640 * k ^ 2 - 105920 * k ^ 3 + 20800 * k ^ 4 + 400 * k ^ 5 + 6000 * k ^ 6) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 2) : R) * ((e8 * -cp + c8) - (tp8)) = 0 := by
      linear_combination (3200 * ((-(cp)) * (1))) * h_e8 + (160 * ((8) * (1))) * h_c8 + (8 * ((-(7820) - 880 * k + 3820 * k ^ 2 + 2360 * k ^ 3 - 6440 * k ^ 4 + 1260 * k ^ 5 - 280 * k ^ 6 + 300 * k ^ 7) * (1))) * h_cp + (1 * ((-(3200)) * (1))) * h_tp8 + (86560 + 79520 * k - 20640 * k ^ 2 - 2720 * k ^ 3 - 4800 * k ^ 4) * hk
    exact sub_eq_zero.mp ((((hu2.pow 10).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
end
section
open Finset
theorem b12hgA1_ne5 {G : Type*} [AddCommGroup G] (P : G) (hP : P ≠ 0) (h5 : (5 : ℤ) • P = 0)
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
theorem b12h_ord5 {G : Type*} [AddCommGroup G] (P : G) (hP : P ≠ 0) (h5 : (5 : ℤ) • P = 0)
    (m n : ℤ) (hm : m % 5 = 1 ∨ m % 5 = 4) (hn : n % 5 = 2 ∨ n % 5 = 3) :
    m • P ≠ 0 ∧ n • P ≠ 0 ∧ m • P ≠ n • P ∧ m • P ≠ -(n • P) := by
  have ne := b12hgA1_ne5 P hP h5
  refine ⟨ne m (by omega), ne n (by omega), ?_, ?_⟩
  · intro e
    apply ne (m - n) (by omega)
    rw [sub_smul, e, sub_self]
  · intro e
    apply ne (m + n) (by omega)
    rw [add_smul, e, neg_add_cancel]
end
section
open Finset
theorem b12h_dgl_base {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (N Den Wp : K[X]) (hDen : Den ≠ 0)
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
end
section
open Finset
theorem b12h_eval_transfer {O : Type*} [CommRing O] {K : Type*} [Field K] (φ : O →+* K)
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
end
section
open Finset
theorem b12hgC1_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩
theorem b12hgC1_cubic_ne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this
theorem b12hgC1_mapf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X : R[X]).map f = X ^ 3 + C (f a) * X ^ 2 + C (f b) * X := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
theorem b12hgC1_unit {O : Type*} [CommRing O] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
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
theorem b12h_consts {O : Type u} [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O)) :
    IsUnit (2 : O) ∧ IsUnit (3 : O) ∧ IsUnit (5 : O) := by
  have hp' : p.Prime := Fact.out
  have u2 := b12hgC1_unit (O := O) p 2 hp' Nat.prime_two (by omega) hloc hnu
  have u3 := b12hgC1_unit (O := O) p 3 hp' Nat.prime_three (by omega) hloc hnu
  have u5 := b12hgC1_unit (O := O) p 5 hp' (by norm_num) (by omega) hloc hnu
  exact ⟨by exact_mod_cast u2, by exact_mod_cast u3, by exact_mod_cast u5⟩
theorem b12h_resfield {O : Type u} [CommRing O] [IsDomain O] (p : ℕ) [Fact p.Prime]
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
theorem b12h_Lr_exists {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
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
theorem b12h_rel_neg {L : Type*} [CommRing L] {E1 E2 : Type*} [Field E1] [Field E2]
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
      exact b12hgC1_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, ha1, ha3, map_neg]; ring)
    · rw [WeierstrassCurve.Affine.Point.neg_some]
      exact b12hgC1_some_eq _ rfl (by simp only [WeierstrassCurve.Affine.negY, hb1, hb3, map_neg]; ring)
theorem b12h_rel_add {L : Type*} [CommRing L] {E1 E2 : Type*} [Field E1] [Field E2]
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
    apply b12hgC1_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addX, ha1, ha2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hxQ, ← hιℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, ha1, ha2, ha3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring
  · rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    apply b12hgC1_some_eq
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hrdℓ]
      simp only [WeierstrassCurve.Affine.addX, hb1, hb2, map_sub, map_pow]
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← hrdℓ]
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, hb1, hb2, hb3,
        map_sub, map_pow, map_neg, map_add, map_mul]
      ring
theorem b12h_red_x {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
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
  have hιf : ι (j (X ^ 3 + C a * X ^ 2 + C b * X)) = FQ := by rw [hιj, hFQ, b12hgC1_mapf]
  have hrdf : rd (j (X ^ 3 + C a * X ^ 2 + C b * X)) = Fb := by rw [hrdj, hFb, b12hgC1_mapf]
  have hFQ0 : FQ ≠ 0 := hFQ ▸ b12hgC1_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ b12hgC1_cubic_ne _ _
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
end
section
open Finset
end
section
open Finset
theorem b12h_Ls_exists {K : Type u} [Field K] (ρ : K) :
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
theorem b12h_twE_mk {E : Type*} [Field E] (a b F : E) (W : WeierstrassCurve.Affine E)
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
end
section
open Finset
theorem b12hA3_eq {K : Type*} [Field K] (a b : K) (F : RatFunc K) (hF0 : F ≠ 0)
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
theorem b12hA3_unique {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P : W.Point) (x g x' g' : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h))
    (hP' : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x')) (F ^ 2 * (g')) h)) : x = x' ∧ g = g' := by
  obtain ⟨h, rfl⟩ := hP
  obtain ⟨h', e⟩ := hP'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact ⟨mul_left_cancel₀ hF0 e.1, mul_left_cancel₀ (pow_ne_zero 2 hF0) e.2⟩
theorem b12hA3_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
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
theorem b12hA3_xeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (P1 P2 : W.Point) (x g1 g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g1)) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g2)) h)) : P1 = P2 ∨ P1 = -P2 := by
  obtain ⟨h1, rfl⟩ := hP1
  obtain ⟨h2, rfl⟩ := hP2
  exact WeierstrassCurve.Affine.Point.X_eq_iff.mp rfl
theorem b12hA3_two {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (P : W.Point) (x : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (0)) h)) : P + P = 0 := by
  obtain ⟨h, rfl⟩ := hP
  apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
  subst hW
  simp only [WeierstrassCurve.Affine.negY]
  ring
theorem b12hA3_exists {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF0 : F ≠ 0)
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
theorem b12hA3_dmul {K : Type*} [Field K] (d : Derivation K (RatFunc K) (RatFunc K)) (u v : RatFunc K) :
    d (u * v) = u * d v + v * d u := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
theorem b12hA3_lagrange {K : Type*} [Field K] (F a b lam ν x1 x2 x3 : RatFunc K) (d : Derivation K (RatFunc K) (RatFunc K))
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
theorem b12hA3_chain (S : ℤ × ℤ → Prop) (h0 : S 0) (h10 : S (1, 0)) (h01 : S (0, 1))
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
theorem b12hA3_omega_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
    (hF0 : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K))
    (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (d : Derivation K (RatFunc K) (RatFunc K)) (P1 P2 : W.Point) (x1 g1 x2 g2 x3 g3 : RatFunc K)
    (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hP3 : (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h))
    (h12 : x1 ≠ x2) (h13 : x3 ≠ x1) (h23 : x3 ≠ x2) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    d x3 / g3 = d x1 / g1 + d x2 / g2 := by
  have E1 := b12hA3_eq a b F hF0 W hW x1 g1 hP1.1
  have E2 := b12hA3_eq a b F hF0 W hW x2 g2 hP2.1
  have E3 := b12hA3_eq a b F hF0 W hW x3 g3 hP3.1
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
    simp only [b12hA3_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D2 : d F * ((lam * x2 + ν) * (lam * x2 + ν)) + F * (2 * (lam * x2 + ν) * (d lam * x2 + lam * d x2 + d ν))
      = (3 * x2 ^ 2 + 2 * algebraMap K (RatFunc K) a * x2 + algebraMap K (RatFunc K) b) * d x2 := by
    have h := congrArg d C2
    simp only [b12hA3_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have D3 : d F * ((lam * x3 + ν) * (lam * x3 + ν)) + F * (2 * (lam * x3 + ν) * (d lam * x3 + lam * d x3 + d ν))
      = (3 * x3 ^ 2 + 2 * algebraMap K (RatFunc K) a * x3 + algebraMap K (RatFunc K) b) * d x3 := by
    have h := congrArg d C3
    simp only [b12hA3_dmul, map_add, Derivation.map_algebraMap] at h
    linear_combination h
  have L := b12hA3_lagrange F (algebraMap K (RatFunc K) a) (algebraMap K (RatFunc K) b) lam ν x1 x2 x3 d
    h12 h13 h23 (by rw [q1]; exact hg1) (by rw [q2]; exact hg2) (by rw [q3]; exact neg_ne_zero.mpr hg3)
    hx3 hα D1 D2 D3
  rw [q1, q2, q3, div_neg] at L
  linear_combination -L
theorem b12hA3_st (S : ℤ × ℤ → Prop)
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → ((v.1 - v.2) % 5 = 1 ∨ (v.1 - v.2) % 5 = 4) →
      ((w.1 - w.2) % 5 = 2 ∨ (w.1 - w.2) % 5 = 3) → S (v + w))
    (a b c d m n : ℤ) (h1 : S (a, b)) (h2 : S (c, d))
    (hj : (((a - b) % 5 = 1 ∨ (a - b) % 5 = 4) ∧ ((c - d) % 5 = 2 ∨ (c - d) % 5 = 3)) ∨
      (((c - d) % 5 = 1 ∨ (c - d) % 5 = 4) ∧ ((a - b) % 5 = 2 ∨ (a - b) % 5 = 3)))
    (hm : a + c = m) (hn : b + d = n) : S (m, n) := by
  subst hm hn
  rcases hj with ⟨ha, hc⟩ | ⟨hc, ha⟩
  · have := hstep (a, b) (c, d) h1 h2 ha hc
    rw [Prod.mk_add_mk] at this
    exact this
  · have := hstep (c, d) (a, b) h2 h1 hc ha
    rw [Prod.mk_add_mk, add_comm c a, add_comm d b] at this
    exact this
theorem b12h_chain3 (S : ℤ × ℤ → Prop) (h10 : S (1, 0)) (h01 : S (0, 1)) (h1m : S (1, -1))
    (hneg : ∀ v, S v → S (-v))
    (hstep : ∀ v w : ℤ × ℤ, S v → S w → ((v.1 - v.2) % 5 = 1 ∨ (v.1 - v.2) % 5 = 4) →
      ((w.1 - w.2) % 5 = 2 ∨ (w.1 - w.2) % 5 = 3) → S (v + w)) :
    ∀ v : ℤ × ℤ, (v.1 - v.2) % 5 ≠ 0 → S v := by
  have st := b12hA3_st S hstep
  have hm10 : S (-1, 0) := by simpa using hneg _ h10
  have h0m1 : S (0, -1) := by simpa using hneg _ h01
  have hm11 : S (-1, 1) := by simpa using hneg _ h1m
  have hm21 : S (-2, 1) := st (-1) 0 (-1) 1 (-2) 1 hm10 hm11 (by omega) (by omega) (by omega)
  have hm12 : S (-1, 2) := st (-1) 1 0 1 (-1) 2 hm11 h01 (by omega) (by omega) (by omega)
  have hm20 : S (-2, 0) := st 0 (-1) (-2) 1 (-2) 0 h0m1 hm21 (by omega) (by omega) (by omega)
  have h1m2 : S (1, -2) := st 0 (-1) 1 (-1) 1 (-2) h0m1 h1m (by omega) (by omega) (by omega)
  have h2m1 : S (2, -1) := st 1 (-1) 1 0 2 (-1) h1m h10 (by omega) (by omega) (by omega)
  have h02 : S (0, 2) := st 1 0 (-1) 2 0 2 h10 hm12 (by omega) (by omega) (by omega)
  have h0m2 : S (0, -2) := st (-1) 0 1 (-2) 0 (-2) hm10 h1m2 (by omega) (by omega) (by omega)
  have h20 : S (2, 0) := st 0 1 2 (-1) 2 0 h01 h2m1 (by omega) (by omega) (by omega)
  have main : ∀ N : ℕ, ∀ m n : ℤ, 2 * m ^ 2 + m * n + 2 * n ^ 2 ≤ (N : ℤ) → (m - n) % 5 ≠ 0 →
      S (m, n) := by
    intro N
    induction N with
    | zero =>
      intro m n hN hj
      push_cast at hN
      have hn2 : n ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (4 * m + n)]) (sq_nonneg n)
      have hn0 : n = 0 := (pow_eq_zero_iff two_ne_zero).mp hn2
      subst hn0
      have hm2 : m ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg m]) (sq_nonneg m)
      have hm0 : m = 0 := (pow_eq_zero_iff two_ne_zero).mp hm2
      subst hm0
      exact (hj (by norm_num)).elim
    | succ N ih =>
      have key : ∀ m n : ℤ, 2 * m ^ 2 + m * n + 2 * n ^ 2 ≤ (N : ℤ) + 1 →
          ((m - n) % 5 = 1 ∨ (m - n) % 5 = 2) → S (m, n) := by
        intro m n hN hc
        rcases hc with hc | hc
        · by_cases c1 : 8 < -7 * m + 2 * n
          · have hu := ih (m + 2) (n - 1) (by linarith) (by omega)
            exact st (-2) 1 (m + 2) (n - 1) m n hm21 hu (by omega) (by ring) (by ring)
          by_cases c2 : 2 < -4 * m - n
          · have hu := ih (m + 1) n (by linarith) (by omega)
            exact st (-1) 0 (m + 1) n m n hm10 hu (by omega) (by ring) (by ring)
          by_cases c3 : 8 < -2 * m + 7 * n
          · have hu := ih (m + 1) (n - 2) (by linarith) (by omega)
            exact st (-1) 2 (m + 1) (n - 2) m n hm12 hu (by omega) (by ring) (by ring)
          by_cases c4 : 8 < -2 * m - 8 * n
          · have hu := ih m (n + 2) (by linarith) (by omega)
            exact st 0 (-2) m (n + 2) m n h0m2 hu (by omega) (by ring) (by ring)
          by_cases c5 : 2 < m + 4 * n
          · have hu := ih m (n - 1) (by linarith) (by omega)
            exact st 0 1 m (n - 1) m n h01 hu (by omega) (by ring) (by ring)
          by_cases c6 : 3 < 3 * m - 3 * n
          · have hu := ih (m - 1) (n + 1) (by linarith) (by omega)
            exact st 1 (-1) (m - 1) (n + 1) m n h1m hu (by omega) (by ring) (by ring)
          by_cases c7 : 8 < 8 * m + 2 * n
          · have hu := ih (m - 2) n (by linarith) (by omega)
            exact st 2 0 (m - 2) n m n h20 hu (by omega) (by ring) (by ring)
          have b1 : m ≤ 1 := by linarith
          have b2 : -2 ≤ 3 * m := by linarith
          have b3 : 3 * n ≤ 2 := by linarith
          have b4 : -1 ≤ n := by linarith
          obtain ⟨hm | hm, hn | hn⟩ : (m = 0 ∨ m = 1) ∧ (n = -1 ∨ n = 0) := by
            clear c1 c2 c3 c4 c5 c6 c7 hN hc
            omega
          all_goals subst hm hn
          all_goals first | exact h10 | exact h0m1 | (exfalso; clear hN; omega)
        · by_cases c1 : 8 < -8 * m - 2 * n
          · have hu := ih (m + 2) n (by linarith) (by omega)
            exact st (-2) 0 (m + 2) n m n hm20 hu (by omega) (by ring) (by ring)
          by_cases c2 : 2 < -4 * m - n
          · have hu := ih (m + 1) n (by linarith) (by omega)
            exact st (-1) 0 (m + 1) n m n hm10 hu (by omega) (by ring) (by ring)
          by_cases c3 : 3 < -3 * m + 3 * n
          · have hu := ih (m + 1) (n - 1) (by linarith) (by omega)
            exact st (-1) 1 (m + 1) (n - 1) m n hm11 hu (by omega) (by ring) (by ring)
          by_cases c4 : 2 < m + 4 * n
          · have hu := ih m (n - 1) (by linarith) (by omega)
            exact st 0 1 m (n - 1) m n h01 hu (by omega) (by ring) (by ring)
          by_cases c5 : 8 < 2 * m + 8 * n
          · have hu := ih m (n - 2) (by linarith) (by omega)
            exact st 0 2 m (n - 2) m n h02 hu (by omega) (by ring) (by ring)
          by_cases c6 : 8 < 2 * m - 7 * n
          · have hu := ih (m - 1) (n + 2) (by linarith) (by omega)
            exact st 1 (-2) (m - 1) (n + 2) m n h1m2 hu (by omega) (by ring) (by ring)
          by_cases c7 : 8 < 7 * m - 2 * n
          · have hu := ih (m - 2) (n + 1) (by linarith) (by omega)
            exact st 2 (-1) (m - 2) (n + 1) m n h2m1 hu (by omega) (by ring) (by ring)
          have b1 : 5 * m ≤ 6 := by linarith
          have b2 : -3 ≤ 5 * m := by linarith
          have b3 : 5 * n ≤ 3 := by linarith
          have b4 : -6 ≤ 5 * n := by linarith
          obtain ⟨hm | hm, hn | hn⟩ : (m = 0 ∨ m = 1) ∧ (n = -1 ∨ n = 0) := by
            clear c1 c2 c3 c4 c5 c6 c7 hN hc
            omega
          all_goals subst hm hn
          all_goals (exfalso; clear hN; omega)
      intro m n hN hj
      push_cast at hN
      rcases (show ((m - n) % 5 = 1 ∨ (m - n) % 5 = 2) ∨
          ((m - n) % 5 = 3 ∨ (m - n) % 5 = 4) by omega) with hc | hc
      · exact key m n hN hc
      · have h' := key (-m) (-n) (by linarith) (by omega)
        simpa using hneg _ h'
  intro v hv
  exact main (2 * v.1 ^ 2 + v.1 * v.2 + 2 * v.2 ^ 2).toNat v.1 v.2 (Int.self_le_toNat _) hv
theorem b12h_dx_chain3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) a * F) 0
      (algebraMap K (RatFunc K) b * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 - 4 * b ≠ 0) (l1 l2 : K)
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) (A)) = algebraMap K[X] (RatFunc K) (derivative A))
    (P1 P2 : W.Point) (x1 g1 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x1)) (F ^ 2 * (g1)) h)) (x2 g2 : RatFunc K) (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h))
    (hb1 : d x1 = algebraMap K (RatFunc K) (l1) * g1) (hb2 : d x2 = algebraMap K (RatFunc K) (l2) * g2)
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w) :
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) * l1 + (v.2 : K) * l2) * g := by
  have hF0 : F ≠ 0 := hF
  have hQadd : ∀ v w : ℤ × ℤ, (v + w).1 • P1 + (v + w).2 • P2 = (v.1 • P1 + v.2 • P2) + (w.1 • P1 + w.2 • P2) := by
    intro v w
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
  have hQneg : ∀ v : ℤ × ℤ, (-v).1 • P1 + (-v).2 • P2 = -(v.1 • P1 + v.2 • P2) := by
    intro v
    simp only [Prod.fst_neg, Prod.snd_neg, neg_zsmul]
    abel
  have hQ0 : ∀ v : ℤ × ℤ, v ≠ 0 → v.1 • P1 + v.2 • P2 ≠ 0 := by
    intro v hv h
    apply hv
    apply hQinj v 0
    rw [h]
    simp
  have hgne : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K,
      (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) → g ≠ 0 := by
    intro v hv x g h hg
    subst hg
    have hz := b12hA3_two a b F W hW _ x h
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
      (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) * l1 + (v.2 : K) * l2) * g := by
    refine b12hA3_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) * l1 + (v.2 : K) * l2) * g) ?_ ?_ ?_ ?_ ?_
    · intro x g h
      exfalso
      obtain ⟨h', e⟩ := h
      have e' : (0 : W.Point) = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) h' := by
        rw [← e]; simp
      cases e'
    · intro x g h
      have h' : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨ex, eg⟩ := b12hA3_unique F hF0 W P1 _ _ x g hP1 h'
      rw [← ex, ← eg, hb1]
      simp
    · intro x g h
      have h' : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨ex, eg⟩ := b12hA3_unique F hF0 W P2 _ _ x g hP2 h'
      rw [← ex, ← eg, hb2]
      simp
    · intro v hv x g h
      have h' := b12hA3_neg a b F W hW _ x g h
      rw [hQneg, neg_neg] at h'
      rw [hv x (-g) h']
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_add, map_mul, map_neg]
      ring
    · intro v w hv hw hv0 hw0 hvw0 hvw hvnw c1 c2 c3 c4 x3 g3 h3
      obtain ⟨y1, k1, hy1⟩ := b12hA3_exists F hF0 W _ (hQ0 v hv0)
      obtain ⟨y2, k2, hy2⟩ := b12hA3_exists F hF0 W _ (hQ0 w hw0)
      have hk1 := hgne v hv0 y1 k1 hy1
      have hk2 := hgne w hw0 y2 k2 hy2
      have hg3 := hgne (v + w) hvw0 x3 g3 h3
      have h3' : (∃ h, (v.1 • P1 + v.2 • P2) + (w.1 • P1 + w.2 • P2) =
          WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
        rw [← hQadd]; exact h3
      have h12 : y1 ≠ y2 := by
        intro e
        subst e
        rcases b12hA3_xeq F W _ _ y1 k1 k2 hy1 hy2 with e | e
        · exact hvw (hQinj v w e)
        · exact hvnw (hQinj v (-w) (by rw [e, hQneg]))
      have h13 : x3 ≠ y1 := by
        intro e
        subst e
        rcases b12hA3_xeq F W _ _ x3 g3 k1 h3 hy1 with e | e
        · exact c1 (hQinj (v + w) v e)
        · exact c2 (hQinj (v + w) (-v) (by rw [e, hQneg]))
      have h23 : x3 ≠ y2 := by
        intro e
        subst e
        rcases b12hA3_xeq F W _ _ x3 g3 k2 h3 hy2 with e | e
        · exact c3 (hQinj (v + w) w e)
        · exact c4 (hQinj (v + w) (-w) (by rw [e, hQneg]))
      have om := b12hA3_omega_chord a b F hF0 W hW d _ _ y1 k1 y2 k2 x3 g3 hy1 hy2 h3' h12 h13 h23 hk1 hk2 hg3
      rw [hv y1 k1 hy1, hw y2 k2 hy2, mul_div_cancel_right₀ _ hk1, mul_div_cancel_right₀ _ hk2,
        div_eq_iff hg3] at om
      rw [om]
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add, map_mul]
      ring
  intro v _ x g hQ
  exact hS v x g hQ
theorem b12h_inf_base3 {K : Type*} [Field K] (γ : K) (hγ : γ ≠ 0) (N Den Wp : K[X]) (hDen : Den ≠ 0)
    (hNd : N.natDegree = 2) (hDd : Den.natDegree = 1) (hlc : N.leadingCoeff * γ ^ 2 = Den.leadingCoeff)
    (hDlc : Den.leadingCoeff = 1) (hWd : Wp.natDegree = 2) (hWlc : Wp.leadingCoeff * γ ^ 2 = 1) :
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
section
open Finset
theorem b12hB_deg {R : Type*} [CommRing R] (c : R) (hc : IsUnit c) (P Q : R[X]) (h : C c * P = Q)
    (n : ℕ) (hQ : Q.natDegree ≤ n) : P.natDegree ≤ n := by
  obtain ⟨u, hu⟩ := hc.exists_left_inv
  have e : P = C u * Q := by rw [← h, ← mul_assoc, ← C_mul, hu, C_1, one_mul]
  rw [e]
  exact (natDegree_C_mul_le _ _).trans hQ
theorem b12hB_coeff {R : Type*} [CommRing R] (c : R) (P Q : R[X]) (h : C c * P = Q) (m : ℕ) :
    c * P.coeff m = Q.coeff m := by
  rw [← h, coeff_C_mul]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12hB_Dlead_aux {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (l1 l2 : R) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (N1 D1 N2 D2 Zp Np Zm Nm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2)
    (h_D1 : (1 : Polynomial R) * D1 = X)
    (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2)
    (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X)
    (h_Zp : (2 ^ 8 * 5 ^ 2 : Polynomial R) * Zp = 800 * X - 9550 * C k * X + 30650 * C k ^ 2 * X - 91225 * C k ^ 3 * X + 85800 * C k ^ 4 * X - 37500 * C k ^ 5 * X + 3550 * C k ^ 6 * X - 4525 * C k ^ 7 * X - 7360 * X ^ 2 + 13840 * C k * X ^ 2 - 60240 * C k ^ 2 * X ^ 2 - 10800 * C k ^ 3 * X ^ 2 + 55200 * C k ^ 4 * X ^ 2 - 38480 * C k ^ 5 * X ^ 2 - 1680 * C k ^ 6 * X ^ 2 - 5520 * C k ^ 7 * X ^ 2 - 320 * X ^ 3 + 640 * C k * X ^ 3 - 6400 * C k ^ 2 * X ^ 3 + 8640 * C k ^ 3 * X ^ 3 - 2720 * C k ^ 4 * X ^ 3 - 800 * C k ^ 5 * X ^ 3 - 160 * C k ^ 6 * X ^ 3 - 160 * C k ^ 7 * X ^ 3 - 320 * X ^ 4 - 1920 * C k * X ^ 4 - 320 * C k ^ 2 * X ^ 4 + 5760 * C k ^ 3 * X ^ 4 + 5760 * C k ^ 4 * X ^ 4 - 960 * C k ^ 5 * X ^ 4 - 320 * C k ^ 7 * X ^ 4 - 1248 * X ^ 5 + 128 * C k * X ^ 5 + 96 * C k ^ 2 * X ^ 5 + 960 * C k ^ 3 * X ^ 5 + 2240 * C k ^ 4 * X ^ 5 + 5856 * C k ^ 5 * X ^ 5 + 1344 * C k ^ 6 * X ^ 5 + 608 * C k ^ 7 * X ^ 5)
    (h_Np : (2 ^ 8 : Polynomial R) * Np = 608 - 1423 * C k + 5781 * C k ^ 2 - 2359 * C k ^ 3 - 1210 * C k ^ 4 + 1591 * C k ^ 5 + 309 * C k ^ 6 + 271 * C k ^ 7 - 1616 * X + 3008 * C k * X - 13104 * C k ^ 2 * X - 2560 * C k ^ 3 * X + 11792 * C k ^ 4 * X - 7936 * C k ^ 5 * X - 656 * C k ^ 6 * X - 1216 * C k ^ 7 * X + 384 * X ^ 2 - 384 * C k * X ^ 2 + 1952 * C k ^ 2 * X ^ 2 + 5824 * C k ^ 3 * X ^ 2 - 7904 * C k ^ 4 * X ^ 2 + 4064 * C k ^ 5 * X ^ 2 + 64 * C k ^ 6 * X ^ 2 + 608 * C k ^ 7 * X ^ 2 + 192 * X ^ 3 + 2112 * C k ^ 2 * X ^ 3 + 1664 * C k ^ 3 * X ^ 3 - 3456 * C k ^ 4 * X ^ 3 + 2112 * C k ^ 5 * X ^ 3 + 128 * C k ^ 6 * X ^ 3 + 320 * C k ^ 7 * X ^ 3 + 256 * X ^ 4)
    (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3)
    (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) :
    N1.natDegree ≤ 2 ∧ N1.coeff 2 * l1 ^ 2 = 1 ∧ D1.natDegree ≤ 1 ∧ D1.coeff 1 = 1 ∧
    N2.natDegree ≤ 2 ∧ N2.coeff 2 * l2 ^ 2 = 1 ∧ D2.natDegree ≤ 1 ∧ D2.coeff 1 = 1 ∧
    Zp.natDegree ≤ 5 ∧ Np.natDegree ≤ 4 ∧ Np.coeff 4 = 1 ∧ Zm.natDegree ≤ 3 ∧ Nm.natDegree ≤ 2 ∧
    Nm.coeff 2 = 1 := by
  have hu2 := h2
  have hu3 := h3
  have hu5 := h5
  have e_N1 : C (2 ^ 6 * 5 : R) * N1 = C (5 - 30 * k + 35 * k ^ 2 + 20 * k ^ 3 - 45 * k ^ 4 + 10 * k ^ 5 + 5 * k ^ 6) * X ^ 0 + C (-(56) + 80 * k ^ 2 + 160 * k ^ 3 + 40 * k ^ 4 + 32 * k ^ 5) * X ^ 1 + C (-(120) + 400 * k - 120 * k ^ 2 - 880 * k ^ 3 - 720 * k ^ 4 + 840 * k ^ 5 + 160 * k ^ 6 + 120 * k ^ 7) * X ^ 2 := by
    rw [show C (2 ^ 6 * 5 : R) = (2 ^ 6 * 5 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_N1]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_N1 : N1.natDegree ≤ 2 := b12hB_deg _ ((h2.pow 6).mul h5) _ _ e_N1 _ (by compute_degree)
  have e_N2 : C (2 ^ 5 * 5 : R) * N2 = C (0) * X ^ 0 + C (20 - 16 * k + 36 * k ^ 2 + 200 * k ^ 3 + 160 * k ^ 4 - 60 * k ^ 5 - 8 * k ^ 6 - 12 * k ^ 7) * X ^ 1 + C (21 - 196 * k + 63 * k ^ 2 + 470 * k ^ 3 + 430 * k ^ 4 - 237 * k ^ 5 - 38 * k ^ 6 - 41 * k ^ 7) * X ^ 2 := by
    rw [show C (2 ^ 5 * 5 : R) = (2 ^ 5 * 5 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_N2]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_N2 : N2.natDegree ≤ 2 := b12hB_deg _ ((h2.pow 5).mul h5) _ _ e_N2 _ (by compute_degree)
  have e_D2 : C (2 ^ 5 * 5 : R) * D2 = C (-(11) + 140 * k + 15 * k ^ 2 + 70 * k ^ 3 - 130 * k ^ 4 + 107 * k ^ 5 + 10 * k ^ 6 + 15 * k ^ 7) * X ^ 0 + C (160) * X ^ 1 := by
    rw [show C (2 ^ 5 * 5 : R) = (2 ^ 5 * 5 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_D2]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_D2 : D2.natDegree ≤ 1 := b12hB_deg _ ((h2.pow 5).mul h5) _ _ e_D2 _ (by compute_degree)
  have e_Zp : C (2 ^ 8 * 5 ^ 2 : R) * Zp = C (0) * X ^ 0 + C (800 - 9550 * k + 30650 * k ^ 2 - 91225 * k ^ 3 + 85800 * k ^ 4 - 37500 * k ^ 5 + 3550 * k ^ 6 - 4525 * k ^ 7) * X ^ 1 + C (-(7360) + 13840 * k - 60240 * k ^ 2 - 10800 * k ^ 3 + 55200 * k ^ 4 - 38480 * k ^ 5 - 1680 * k ^ 6 - 5520 * k ^ 7) * X ^ 2 + C (-(320) + 640 * k - 6400 * k ^ 2 + 8640 * k ^ 3 - 2720 * k ^ 4 - 800 * k ^ 5 - 160 * k ^ 6 - 160 * k ^ 7) * X ^ 3 + C (-(320) - 1920 * k - 320 * k ^ 2 + 5760 * k ^ 3 + 5760 * k ^ 4 - 960 * k ^ 5 - 320 * k ^ 7) * X ^ 4 + C (-(1248) + 128 * k + 96 * k ^ 2 + 960 * k ^ 3 + 2240 * k ^ 4 + 5856 * k ^ 5 + 1344 * k ^ 6 + 608 * k ^ 7) * X ^ 5 := by
    rw [show C (2 ^ 8 * 5 ^ 2 : R) = (2 ^ 8 * 5 ^ 2 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_Zp]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_Zp : Zp.natDegree ≤ 5 := b12hB_deg _ ((h2.pow 8).mul (h5.pow 2)) _ _ e_Zp _ (by compute_degree)
  have e_Np : C (2 ^ 8 : R) * Np = C (608 - 1423 * k + 5781 * k ^ 2 - 2359 * k ^ 3 - 1210 * k ^ 4 + 1591 * k ^ 5 + 309 * k ^ 6 + 271 * k ^ 7) * X ^ 0 + C (-(1616) + 3008 * k - 13104 * k ^ 2 - 2560 * k ^ 3 + 11792 * k ^ 4 - 7936 * k ^ 5 - 656 * k ^ 6 - 1216 * k ^ 7) * X ^ 1 + C (384 - 384 * k + 1952 * k ^ 2 + 5824 * k ^ 3 - 7904 * k ^ 4 + 4064 * k ^ 5 + 64 * k ^ 6 + 608 * k ^ 7) * X ^ 2 + C (192 + 2112 * k ^ 2 + 1664 * k ^ 3 - 3456 * k ^ 4 + 2112 * k ^ 5 + 128 * k ^ 6 + 320 * k ^ 7) * X ^ 3 + C (256) * X ^ 4 := by
    rw [show C (2 ^ 8 : R) = (2 ^ 8 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_Np]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_Np : Np.natDegree ≤ 4 := b12hB_deg _ (h2.pow 8) _ _ e_Np _ (by compute_degree)
  have e_Zm : C (2 ^ 4 * 3 * 5 : R) * Zm = C (0) * X ^ 0 + C (-(27) + 42 * k - 201 * k ^ 2 + 165 * k ^ 4 - 96 * k ^ 5 - 9 * k ^ 6 - 18 * k ^ 7) * X ^ 1 + C (4 + 88 * k + 172 * k ^ 2 + 200 * k ^ 3 - 28 * k ^ 5 - 16 * k ^ 6 - 4 * k ^ 7) * X ^ 2 + C (78 - 8 * k - 6 * k ^ 2 - 60 * k ^ 3 - 140 * k ^ 4 - 366 * k ^ 5 - 84 * k ^ 6 - 38 * k ^ 7) * X ^ 3 := by
    rw [show C (2 ^ 4 * 3 * 5 : R) = (2 ^ 4 * 3 * 5 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_Zm]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_Zm : Zm.natDegree ≤ 3 := b12hB_deg _ (((h2.pow 4).mul h3).mul h5) _ _ e_Zm _ (by compute_degree)
  have e_Nm : C (2 ^ 4 * 3 * 5 : R) * Nm = C (27 + 8 * k + 146 * k ^ 2 + 420 * k ^ 3 - 585 * k ^ 4 + 316 * k ^ 5 + 4 * k ^ 6 + 48 * k ^ 7) * X ^ 0 + C (112 + 120 * k + 440 * k ^ 2 + 400 * k ^ 3 - 800 * k ^ 4 + 536 * k ^ 5 + 40 * k ^ 6 + 80 * k ^ 7) * X ^ 1 + C (240) * X ^ 2 := by
    rw [show C (2 ^ 4 * 3 * 5 : R) = (2 ^ 4 * 3 * 5 : Polynomial R) by simp only [map_mul, map_pow, map_ofNat], h_Nm]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    ring
  have d_Nm : Nm.natDegree ≤ 2 := b12hB_deg _ (((h2.pow 4).mul h3).mul h5) _ _ e_Nm _ (by compute_degree)
  have c_N1 := b12hB_coeff _ _ _ e_N1 2
  simp +decide only [coeff_add, coeff_C_mul_X_pow, if_true, if_false, add_zero, zero_add] at c_N1
  have c_N2 := b12hB_coeff _ _ _ e_N2 2
  simp +decide only [coeff_add, coeff_C_mul_X_pow, if_true, if_false, add_zero, zero_add] at c_N2
  have c_D2 := b12hB_coeff _ _ _ e_D2 1
  simp +decide only [coeff_add, coeff_C_mul_X_pow, if_true, if_false, add_zero, zero_add] at c_D2
  have c_Np := b12hB_coeff _ _ _ e_Np 4
  simp +decide only [coeff_add, coeff_C_mul_X_pow, if_true, if_false, add_zero, zero_add] at c_Np
  have c_Nm := b12hB_coeff _ _ _ e_Nm 2
  simp +decide only [coeff_add, coeff_C_mul_X_pow, if_true, if_false, add_zero, zero_add] at c_Nm
  have eD1 : D1 = X := by rw [← h_D1, one_mul]
  refine ⟨d_N1, ?_, by rw [eD1]; exact natDegree_X_le, by rw [eD1, coeff_X_one], d_N2, ?_, d_D2, ?_, d_Zp, d_Np, ?_, d_Zm, d_Nm, ?_⟩
  · have key : ((2 ^ 10 * 3 ^ 0 * 5 ^ 1) : R) * ((N1.coeff 2 * l1 ^ 2) - (1)) = 0 := by
      linear_combination (16 * ((l1 ^ 2) * (1))) * c_N1 + (1 * ((-(120) + 400 * k - 120 * k ^ 2 - 880 * k ^ 3 - 720 * k ^ 4 + 840 * k ^ 5 + 160 * k ^ 6 + 120 * k ^ 7) * ((3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) + (4 * l1)))) * h_l1 + (-(6200) + 6760 * k + 3360 * k ^ 2 + 48800 * k ^ 3 - 121120 * k ^ 4 + 25440 * k ^ 5 - 157120 * k ^ 6 + 371840 * k ^ 7 - 276640 * k ^ 8 + 82560 * k ^ 9 - 33160 * k ^ 10 + 25720 * k ^ 11 + 1600 * k ^ 12 + 1920 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((h2.pow 10).mul (h3.pow 0)).mul (h5.pow 1)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 7 * 3 ^ 0 * 5 ^ 3) : R) * ((N2.coeff 2 * l2 ^ 2) - (1)) = 0 := by
      linear_combination (100 * ((l2 ^ 2) * (1))) * c_N2 + (1 * ((21 - 196 * k + 63 * k ^ 2 + 470 * k ^ 3 + 430 * k ^ 4 - 237 * k ^ 5 - 38 * k ^ 6 - 41 * k ^ 7) * ((3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7) + (10 * l2)))) * h_l2 + (-(15811) - 24253 * k + 217632 * k ^ 2 - 322556 * k ^ 3 + 101080 * k ^ 4 + 131374 * k ^ 5 - 95278 * k ^ 6 - 2648 * k ^ 7 + 4624 * k ^ 8 + 3800 * k ^ 9 + 3141 * k ^ 10 - 1317 * k ^ 11 - 152 * k ^ 12 - 164 * k ^ 13) * hk
    exact sub_eq_zero.mp ((((h2.pow 7).mul (h3.pow 0)).mul (h5.pow 3)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 5 * 3 ^ 0 * 5 ^ 1) : R) * ((D2.coeff 1) - (1)) = 0 := by
      linear_combination (1 * ((1) * (1))) * c_D2 + (0) * hk
    exact sub_eq_zero.mp ((((h2.pow 5).mul (h3.pow 0)).mul (h5.pow 1)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 8 * 3 ^ 0 * 5 ^ 0) : R) * ((Np.coeff 4) - (1)) = 0 := by
      linear_combination (1 * ((1) * (1))) * c_Np + (0) * hk
    exact sub_eq_zero.mp ((((h2.pow 8).mul (h3.pow 0)).mul (h5.pow 0)).mul_right_eq_zero.mp key)
  · have key : ((2 ^ 4 * 3 ^ 1 * 5 ^ 1) : R) * ((Nm.coeff 2) - (1)) = 0 := by
      linear_combination (1 * ((1) * (1))) * c_Nm + (0) * hk
    exact sub_eq_zero.mp ((((h2.pow 4).mul (h3.pow 1)).mul (h5.pow 1)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12h_Dlead {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (l1 l2 : R) (h_l1 : 2 ^ 2 * l1 = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7) (h_l2 : 2 * 5 * l2 = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7)
    (N1 D1 N2 D2 Zp Np Zm Nm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2)
    (h_D1 : (1 : Polynomial R) * D1 = X)
    (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2)
    (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X)
    (h_Zp : (2 ^ 8 * 5 ^ 2 : Polynomial R) * Zp = 800 * X - 9550 * C k * X + 30650 * C k ^ 2 * X - 91225 * C k ^ 3 * X + 85800 * C k ^ 4 * X - 37500 * C k ^ 5 * X + 3550 * C k ^ 6 * X - 4525 * C k ^ 7 * X - 7360 * X ^ 2 + 13840 * C k * X ^ 2 - 60240 * C k ^ 2 * X ^ 2 - 10800 * C k ^ 3 * X ^ 2 + 55200 * C k ^ 4 * X ^ 2 - 38480 * C k ^ 5 * X ^ 2 - 1680 * C k ^ 6 * X ^ 2 - 5520 * C k ^ 7 * X ^ 2 - 320 * X ^ 3 + 640 * C k * X ^ 3 - 6400 * C k ^ 2 * X ^ 3 + 8640 * C k ^ 3 * X ^ 3 - 2720 * C k ^ 4 * X ^ 3 - 800 * C k ^ 5 * X ^ 3 - 160 * C k ^ 6 * X ^ 3 - 160 * C k ^ 7 * X ^ 3 - 320 * X ^ 4 - 1920 * C k * X ^ 4 - 320 * C k ^ 2 * X ^ 4 + 5760 * C k ^ 3 * X ^ 4 + 5760 * C k ^ 4 * X ^ 4 - 960 * C k ^ 5 * X ^ 4 - 320 * C k ^ 7 * X ^ 4 - 1248 * X ^ 5 + 128 * C k * X ^ 5 + 96 * C k ^ 2 * X ^ 5 + 960 * C k ^ 3 * X ^ 5 + 2240 * C k ^ 4 * X ^ 5 + 5856 * C k ^ 5 * X ^ 5 + 1344 * C k ^ 6 * X ^ 5 + 608 * C k ^ 7 * X ^ 5)
    (h_Np : (2 ^ 8 : Polynomial R) * Np = 608 - 1423 * C k + 5781 * C k ^ 2 - 2359 * C k ^ 3 - 1210 * C k ^ 4 + 1591 * C k ^ 5 + 309 * C k ^ 6 + 271 * C k ^ 7 - 1616 * X + 3008 * C k * X - 13104 * C k ^ 2 * X - 2560 * C k ^ 3 * X + 11792 * C k ^ 4 * X - 7936 * C k ^ 5 * X - 656 * C k ^ 6 * X - 1216 * C k ^ 7 * X + 384 * X ^ 2 - 384 * C k * X ^ 2 + 1952 * C k ^ 2 * X ^ 2 + 5824 * C k ^ 3 * X ^ 2 - 7904 * C k ^ 4 * X ^ 2 + 4064 * C k ^ 5 * X ^ 2 + 64 * C k ^ 6 * X ^ 2 + 608 * C k ^ 7 * X ^ 2 + 192 * X ^ 3 + 2112 * C k ^ 2 * X ^ 3 + 1664 * C k ^ 3 * X ^ 3 - 3456 * C k ^ 4 * X ^ 3 + 2112 * C k ^ 5 * X ^ 3 + 128 * C k ^ 6 * X ^ 3 + 320 * C k ^ 7 * X ^ 3 + 256 * X ^ 4)
    (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3)
    (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2) :
    N1.natDegree ≤ 2 ∧ N1.coeff 2 * l1 ^ 2 = 1 ∧ D1.natDegree ≤ 1 ∧ D1.coeff 1 = 1 ∧
    N2.natDegree ≤ 2 ∧ N2.coeff 2 * l2 ^ 2 = 1 ∧ D2.natDegree ≤ 1 ∧ D2.coeff 1 = 1 ∧
    Zp.natDegree ≤ 5 ∧ Np.natDegree ≤ 4 ∧ Np.coeff 4 = 1 ∧ Zm.natDegree ≤ 3 ∧ Nm.natDegree ≤ 2 ∧
    Nm.coeff 2 = 1 := by
  exact b12hB_Dlead_aux k hk h2 h3 h5 l1 l2 h_l1 h_l2 N1 D1 N2 D2 Zp Np Zm Nm h_N1 h_D1 h_N2 h_D2 h_Zp h_Np h_Zm h_Nm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12hB_DW1_gen {S : Type*} [CommRing S] (k x dN1 dD1 N1 D1 W1 : S)
    (hP8 : (((((((((1) * k + 1) * k + 7) * k + (-7)) * k + 0) * k + 7) * k + 7) * k + (-1)) * k + 1) = 0)
    (hu2 : IsUnit (2 : S)) (hu3 : IsUnit (3 : S)) (hu5 : IsUnit (5 : S))
    (hH_dN1 : (2 ^ 6 * 5 : S) * dN1 = (((((((((240) * k + 320) * k + 1680) * k + (-1440)) * k + (-1760)) * k + (-240)) * k + 800) * k + (-240))) * x + ((((((32) * k + 40) * k + 160) * k + 80) * k + 0) * k + (-56)))
    (hH_dD1 : (1 : S) * dD1 = (1))
    (hH_N1 : (2 ^ 6 * 5 : S) * N1 = ((((((((((120) * k + 160) * k + 840) * k + (-720)) * k + (-880)) * k + (-120)) * k + 400) * k + (-120))) * x + ((((((32) * k + 40) * k + 160) * k + 80) * k + 0) * k + (-56))) * x + (((((((5) * k + 10) * k + (-45)) * k + 20) * k + 35) * k + (-30)) * k + 5))
    (hH_D1 : (1 : S) * D1 = ((1)) * x + (0))
    (hH_W1 : (2 ^ 6 : S) * W1 = ((((((((((24) * k + 32) * k + 168) * k + (-144)) * k + (-176)) * k + (-24)) * k + 80) * k + (-24))) * x + (0)) * x + ((((((((-1)) * k + (-2)) * k + 9) * k + (-4)) * k + (-7)) * k + 6) * k + (-1))) :
    W1 = dN1 * D1 - N1 * dD1 := by
  have key : ((2 ^ 18 * 3 ^ 0 * 5 ^ 2) : S) * (W1 - (dN1 * D1 - N1 * dD1)) = 0 := by
    linear_combination ((((-20480))) * D1) * hH_dN1 + (((6553600)) * N1) * hH_dD1 + (((20480))) * hH_N1 + ((((((((((((-4915200)) * k + (-6553600)) * k + (-34406400)) * k + 29491200) * k + 36044800) * k + 4915200) * k + (-16384000)) * k + 4915200)) * x + (((((((-655360)) * k + (-819200)) * k + (-3276800)) * k + (-1638400)) * k + 0) * k + 1146880))) * hH_D1 + (((102400))) * hH_W1 + (0) * hP8
  exact sub_eq_zero.mp ((((hu2.pow 18).mul (hu3.pow 0)).mul (hu5.pow 2)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12hB_DW2_gen {S : Type*} [CommRing S] (k x dN2 dD2 N2 D2 W2 : S)
    (hP8 : (((((((((1) * k + 1) * k + 7) * k + (-7)) * k + 0) * k + 7) * k + 7) * k + (-1)) * k + 1) = 0)
    (hu2 : IsUnit (2 : S)) (hu3 : IsUnit (3 : S)) (hu5 : IsUnit (5 : S))
    (hH_dN2 : (2 ^ 5 * 5 : S) * dN2 = ((((((((((-82)) * k + (-76)) * k + (-474)) * k + 860) * k + 940) * k + 126) * k + (-392)) * k + 42)) * x + (((((((((-12)) * k + (-8)) * k + (-60)) * k + 160) * k + 200) * k + 36) * k + (-16)) * k + 20))
    (hH_dD2 : (2 ^ 5 * 5 : S) * dD2 = (160))
    (hH_N2 : (2 ^ 5 * 5 : S) * N2 = (((((((((((-41)) * k + (-38)) * k + (-237)) * k + 430) * k + 470) * k + 63) * k + (-196)) * k + 21)) * x + (((((((((-12)) * k + (-8)) * k + (-60)) * k + 160) * k + 200) * k + 36) * k + (-16)) * k + 20)) * x + (0))
    (hH_D2 : (2 ^ 5 * 5 : S) * D2 = ((160)) * x + ((((((((15) * k + 10) * k + 107) * k + (-130)) * k + 70) * k + 15) * k + 140) * k + (-11)))
    (hH_W2 : (2 ^ 6 * 5 : S) * W2 = (((((((((((-82)) * k + (-76)) * k + (-474)) * k + 860) * k + 940) * k + 126) * k + (-392)) * k + 42)) * x + (((((((((-9)) * k + 4) * k + (-63)) * k + 150) * k + (-30)) * k + (-113)) * k + (-42)) * k + 79)) * x + (((((((-20)) * k + 60) * k + (-40)) * k + (-20)) * k + 20) * k + 0)) :
    W2 = dN2 * D2 - N2 * dD2 := by
  have key : ((2 ^ 26 * 3 ^ 0 * 5 ^ 5) : S) * (W2 - (dN2 * D2 - N2 * dD2)) = 0 := by
    linear_combination ((((-1310720000))) * D2) * hH_dN2 + (((1310720000)) * N2) * hH_dD2 + (((1310720000))) * hH_N2 + (((((((((((671744000) * k + 622592000) * k + 3883008000) * k + (-7045120000)) * k + (-7700480000)) * k + (-1032192000)) * k + 3211264000) * k + (-344064000))) * x + ((((((((98304000) * k + 65536000) * k + 491520000) * k + (-1310720000)) * k + (-1638400000)) * k + (-294912000)) * k + 131072000) * k + (-163840000)))) * hH_D2 + (((655360000))) * hH_W2 + ((((((((((10076160000) * k + 5980160000) * k + 59834368000) * k + (-118718464000)) * k + (-62652416000)) * k + (-55459840000)) * k + 55558144000)) * x + (((((((1474560000) * k + 491520000) * k + 7733248000) * k + (-21364736000)) * k + (-16056320000)) * k + (-9469952000)) * k + 1802240000))) * hP8
  exact sub_eq_zero.mp ((((hu2.pow 26).mul (hu3.pow 0)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12hB_DWm_gen {S : Type*} [CommRing S] (k x dZm dNm Zm Nm Wm : S)
    (hP8 : (((((((((1) * k + 1) * k + 7) * k + (-7)) * k + 0) * k + 7) * k + 7) * k + (-1)) * k + 1) = 0)
    (hu2 : IsUnit (2 : S)) (hu3 : IsUnit (3 : S)) (hu5 : IsUnit (5 : S))
    (hH_dZm : (2 ^ 4 * 3 * 5 : S) * dZm = (((((((((((-114)) * k + (-252)) * k + (-1098)) * k + (-420)) * k + (-180)) * k + (-18)) * k + (-24)) * k + 234)) * x + (((((((((-8)) * k + (-32)) * k + (-56)) * k + 0) * k + 400) * k + 344) * k + 176) * k + 8)) * x + (((((((((-18)) * k + (-9)) * k + (-96)) * k + 165) * k + 0) * k + (-201)) * k + 42) * k + (-27)))
    (hH_dNm : (2 ^ 4 * 3 * 5 : S) * dNm = ((480)) * x + ((((((((80) * k + 40) * k + 536) * k + (-800)) * k + 400) * k + 440) * k + 120) * k + 112))
    (hH_Zm : (2 ^ 4 * 3 * 5 : S) * Zm = ((((((((((((-38)) * k + (-84)) * k + (-366)) * k + (-140)) * k + (-60)) * k + (-6)) * k + (-8)) * k + 78)) * x + (((((((((-4)) * k + (-16)) * k + (-28)) * k + 0) * k + 200) * k + 172) * k + 88) * k + 4)) * x + (((((((((-18)) * k + (-9)) * k + (-96)) * k + 165) * k + 0) * k + (-201)) * k + 42) * k + (-27))) * x + (0))
    (hH_Nm : (2 ^ 4 * 3 * 5 : S) * Nm = (((240)) * x + ((((((((80) * k + 40) * k + 536) * k + (-800)) * k + 400) * k + 440) * k + 120) * k + 112)) * x + ((((((((48) * k + 4) * k + 316) * k + (-585)) * k + 420) * k + 146) * k + 8) * k + 27))
    (hH_Wm : (2 ^ 8 * 3 ^ 2 * 5 : S) * Wm = (((((((((((((-1824)) * k + (-4032)) * k + (-17568)) * k + (-6720)) * k + (-2880)) * k + (-288)) * k + (-384)) * k + 3744)) * x + ((((((((384) * k + 256) * k + 1920) * k + (-2560)) * k + (-1280)) * k + 3968) * k + 5632) * k + 1920)) * x + ((((((((1152) * k + (-864)) * k + 8064) * k + (-12000)) * k + 3840) * k + 7584) * k + 1152) * k + 288)) * x + (((((((((-1328)) * k + (-1552)) * k + 1168) * k + (-1120)) * k + 2480) * k + (-8336)) * k + 1776) * k + (-1024))) * x + (((((((((-2265)) * k + 3030) * k + (-17460)) * k + 23520) * k + (-9765)) * k + (-12750)) * k + 2850) * k + (-1800))) :
    Wm = dZm * Nm - Zm * dNm := by
  have key : ((2 ^ 24 * 3 ^ 6 * 5 ^ 5) : S) * (Wm - (dZm * Nm - Zm * dNm)) = 0 := by
    linear_combination ((((-159252480000))) * Nm) * hH_dZm + (((159252480000)) * Zm) * hH_dNm + ((((318504960000)) * x + ((((((((53084160000) * k + 26542080000) * k + 355663872000) * k + (-530841600000)) * k + 265420800000) * k + 291962880000) * k + 79626240000) * k + 74317824000))) * hH_Zm + ((((((((((((75644928000) * k + 167215104000) * k + 728580096000) * k + 278691840000) * k + 119439360000) * k + 11943936000) * k + 15925248000) * k + (-155271168000))) * x + ((((((((5308416000) * k + 21233664000) * k + 37158912000) * k + 0) * k + (-265420800000)) * k + (-228261888000)) * k + (-116785152000)) * k + (-5308416000))) * x + ((((((((11943936000) * k + 5971968000) * k + 63700992000) * k + (-109486080000)) * k + 0) * k + 133373952000) * k + (-27869184000)) * k + 17915904000))) * hH_Nm + (((3317760000))) * hH_Wm + ((((((((((((4034396160000) * k + 6900940800000) * k + 35205414912000) * k + (-1571291136000)) * k + 8578400256000) * k + 2229534720000) * k + (-5223481344000))) * x + (((((((3843293184000) * k + 5441126400000) * k + 30534008832000) * k + (-12529188864000)) * k + (-181813248000)) * k + (-4993892352000)) * k + (-7833894912000))) * x + (((((((254803968000) * k + 785645568000) * k + 976748544000) * k + (-939589632000)) * k + (-11588272128000)) * k + (-844038144000)) * k + (-3540713472000))) * x + (((((((573308928000) * k + (-238878720000)) * k + 3081535488000) * k + (-7496810496000)) * k + 5468332032000) * k + 3358236672000) * k + (-5488238592000)))) * hP8
  exact sub_eq_zero.mp ((((hu2.pow 24).mul (hu3.pow 6)).mul (hu5.pow 5)).mul_right_eq_zero.mp key)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem b12hB_DW_aux {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N1 D1 W1 N2 D2 W2 Zm Nm Wm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2)
    (h_D1 : (1 : Polynomial R) * D1 = X)
    (h_W1 : (2 ^ 6 : Polynomial R) * W1 = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2)
    (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2)
    (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X)
    (h_W2 : (2 ^ 6 * 5 : Polynomial R) * W2 = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2)
    (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3)
    (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2)
    (h_Wm : (2 ^ 8 * 3 ^ 2 * 5 : Polynomial R) * Wm = -(1800) + 2850 * C k - 12750 * C k ^ 2 - 9765 * C k ^ 3 + 23520 * C k ^ 4 - 17460 * C k ^ 5 + 3030 * C k ^ 6 - 2265 * C k ^ 7 - 1024 * X + 1776 * C k * X - 8336 * C k ^ 2 * X + 2480 * C k ^ 3 * X - 1120 * C k ^ 4 * X + 1168 * C k ^ 5 * X - 1552 * C k ^ 6 * X - 1328 * C k ^ 7 * X + 288 * X ^ 2 + 1152 * C k * X ^ 2 + 7584 * C k ^ 2 * X ^ 2 + 3840 * C k ^ 3 * X ^ 2 - 12000 * C k ^ 4 * X ^ 2 + 8064 * C k ^ 5 * X ^ 2 - 864 * C k ^ 6 * X ^ 2 + 1152 * C k ^ 7 * X ^ 2 + 1920 * X ^ 3 + 5632 * C k * X ^ 3 + 3968 * C k ^ 2 * X ^ 3 - 1280 * C k ^ 3 * X ^ 3 - 2560 * C k ^ 4 * X ^ 3 + 1920 * C k ^ 5 * X ^ 3 + 256 * C k ^ 6 * X ^ 3 + 384 * C k ^ 7 * X ^ 3 + 3744 * X ^ 4 - 384 * C k * X ^ 4 - 288 * C k ^ 2 * X ^ 4 - 2880 * C k ^ 3 * X ^ 4 - 6720 * C k ^ 4 * X ^ 4 - 17568 * C k ^ 5 * X ^ 4 - 4032 * C k ^ 6 * X ^ 4 - 1824 * C k ^ 7 * X ^ 4) :
    W1 = Polynomial.derivative N1 * D1 - N1 * Polynomial.derivative D1 ∧
    W2 = Polynomial.derivative N2 * D2 - N2 * Polynomial.derivative D2 ∧
    Wm = Polynomial.derivative Zm * Nm - Zm * Polynomial.derivative Nm := by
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
  have hP8 : (((((((((1) * C k + 1) * C k + 7) * C k + (-7)) * C k + 0) * C k + 7) * C k + 7) * C k + (-1)) * C k + 1) = 0 := by linear_combination hkk
  have hdN1 : (2 ^ 6 * 5 : Polynomial R) * Polynomial.derivative N1 = (((((((((240) * C k + 320) * C k + 1680) * C k + (-1440)) * C k + (-1760)) * C k + (-240)) * C k + 800) * C k + (-240))) * X + ((((((32) * C k + 40) * C k + 160) * C k + 80) * C k + 0) * C k + (-56)) := by
    have h := congrArg Polynomial.derivative h_N1
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have hdD1 : (1 : Polynomial R) * Polynomial.derivative D1 = (1) := by
    have h := congrArg Polynomial.derivative h_D1
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have g1 := b12hB_DW1_gen (C k) X (Polynomial.derivative N1) (Polynomial.derivative D1) N1 D1 W1 (by linear_combination hP8) hu2 hu3 hu5 (by linear_combination hdN1) (by linear_combination hdD1) (by linear_combination h_N1) (by linear_combination h_D1) (by linear_combination h_W1)
  have hdN2 : (2 ^ 5 * 5 : Polynomial R) * Polynomial.derivative N2 = ((((((((((-82)) * C k + (-76)) * C k + (-474)) * C k + 860) * C k + 940) * C k + 126) * C k + (-392)) * C k + 42)) * X + (((((((((-12)) * C k + (-8)) * C k + (-60)) * C k + 160) * C k + 200) * C k + 36) * C k + (-16)) * C k + 20) := by
    have h := congrArg Polynomial.derivative h_N2
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have hdD2 : (2 ^ 5 * 5 : Polynomial R) * Polynomial.derivative D2 = (160) := by
    have h := congrArg Polynomial.derivative h_D2
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have g2 := b12hB_DW2_gen (C k) X (Polynomial.derivative N2) (Polynomial.derivative D2) N2 D2 W2 (by linear_combination hP8) hu2 hu3 hu5 (by linear_combination hdN2) (by linear_combination hdD2) (by linear_combination h_N2) (by linear_combination h_D2) (by linear_combination h_W2)
  have hdZm : (2 ^ 4 * 3 * 5 : Polynomial R) * Polynomial.derivative Zm = (((((((((((-114)) * C k + (-252)) * C k + (-1098)) * C k + (-420)) * C k + (-180)) * C k + (-18)) * C k + (-24)) * C k + 234)) * X + (((((((((-8)) * C k + (-32)) * C k + (-56)) * C k + 0) * C k + 400) * C k + 344) * C k + 176) * C k + 8)) * X + (((((((((-18)) * C k + (-9)) * C k + (-96)) * C k + 165) * C k + 0) * C k + (-201)) * C k + 42) * C k + (-27)) := by
    have h := congrArg Polynomial.derivative h_Zm
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have hdNm : (2 ^ 4 * 3 * 5 : Polynomial R) * Polynomial.derivative Nm = ((480)) * X + ((((((((80) * C k + 40) * C k + 536) * C k + (-800)) * C k + 400) * C k + 440) * C k + 120) * C k + 112) := by
    have h := congrArg Polynomial.derivative h_Nm
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_X, derivative_X_pow, derivative_pow, derivative_ofNat, derivative_one, map_natCast, Nat.cast_ofNat, Nat.cast_one, map_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, mul_one, one_mul, pow_zero, pow_one] at h
    linear_combination h
  have gm := b12hB_DWm_gen (C k) X (Polynomial.derivative Zm) (Polynomial.derivative Nm) Zm Nm Wm (by linear_combination hP8) hu2 hu3 hu5 (by linear_combination hdZm) (by linear_combination hdNm) (by linear_combination h_Zm) (by linear_combination h_Nm) (by linear_combination h_Wm)
  exact ⟨by linear_combination g1, by linear_combination g2, by linear_combination gm⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem b12h_DW {R : Type*} [CommRing R] (k : R)
    (hk : 1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8 = 0)
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (h5 : IsUnit (5 : R))
    (N1 D1 W1 N2 D2 W2 Zm Nm Wm : Polynomial R) (h_N1 : (2 ^ 6 * 5 : Polynomial R) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2)
    (h_D1 : (1 : Polynomial R) * D1 = X)
    (h_W1 : (2 ^ 6 : Polynomial R) * W1 = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2)
    (h_N2 : (2 ^ 5 * 5 : Polynomial R) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2)
    (h_D2 : (2 ^ 5 * 5 : Polynomial R) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X)
    (h_W2 : (2 ^ 6 * 5 : Polynomial R) * W2 = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2)
    (h_Zm : (2 ^ 4 * 3 * 5 : Polynomial R) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3)
    (h_Nm : (2 ^ 4 * 3 * 5 : Polynomial R) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2)
    (h_Wm : (2 ^ 8 * 3 ^ 2 * 5 : Polynomial R) * Wm = -(1800) + 2850 * C k - 12750 * C k ^ 2 - 9765 * C k ^ 3 + 23520 * C k ^ 4 - 17460 * C k ^ 5 + 3030 * C k ^ 6 - 2265 * C k ^ 7 - 1024 * X + 1776 * C k * X - 8336 * C k ^ 2 * X + 2480 * C k ^ 3 * X - 1120 * C k ^ 4 * X + 1168 * C k ^ 5 * X - 1552 * C k ^ 6 * X - 1328 * C k ^ 7 * X + 288 * X ^ 2 + 1152 * C k * X ^ 2 + 7584 * C k ^ 2 * X ^ 2 + 3840 * C k ^ 3 * X ^ 2 - 12000 * C k ^ 4 * X ^ 2 + 8064 * C k ^ 5 * X ^ 2 - 864 * C k ^ 6 * X ^ 2 + 1152 * C k ^ 7 * X ^ 2 + 1920 * X ^ 3 + 5632 * C k * X ^ 3 + 3968 * C k ^ 2 * X ^ 3 - 1280 * C k ^ 3 * X ^ 3 - 2560 * C k ^ 4 * X ^ 3 + 1920 * C k ^ 5 * X ^ 3 + 256 * C k ^ 6 * X ^ 3 + 384 * C k ^ 7 * X ^ 3 + 3744 * X ^ 4 - 384 * C k * X ^ 4 - 288 * C k ^ 2 * X ^ 4 - 2880 * C k ^ 3 * X ^ 4 - 6720 * C k ^ 4 * X ^ 4 - 17568 * C k ^ 5 * X ^ 4 - 4032 * C k ^ 6 * X ^ 4 - 1824 * C k ^ 7 * X ^ 4) :
    W1 = Polynomial.derivative N1 * D1 - N1 * Polynomial.derivative D1 ∧
    W2 = Polynomial.derivative N2 * D2 - N2 * Polynomial.derivative D2 ∧
    Wm = Polynomial.derivative Zm * Nm - Zm * Polynomial.derivative Nm := by
  exact b12hB_DW_aux k hk h2 h3 h5 N1 D1 W1 N2 D2 W2 Zm Nm Wm h_N1 h_D1 h_W1 h_N2 h_D2 h_W2 h_Zm h_Nm h_Wm
theorem b12hB_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
theorem b12hB_ptalg {L : Type*} [Field L] (F A B n d w κ : L) (hd : d ≠ 0) (hκ : κ ≠ 0)
    (h : F * w ^ 2 - κ ^ 2 * d * (n ^ 3 + A * n ^ 2 * d + B * n * d ^ 2) = 0) :
    F * (w / (κ * d ^ 2)) ^ 2 = (n / d) ^ 3 + A * (n / d) ^ 2 + B * (n / d) := by
  have key : F * (w / (κ * d ^ 2)) ^ 2 - ((n / d) ^ 3 + A * (n / d) ^ 2 + B * (n / d)) =
      (F * w ^ 2 - κ ^ 2 * d * (n ^ 3 + A * n ^ 2 * d + B * n * d ^ 2)) / (κ ^ 2 * d ^ 4) := by
    field_simp
  rw [h, zero_div] at key
  exact sub_eq_zero.mp key
set_option maxHeartbeats 2000000 in
theorem b12hB_mapD1 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E) (a b ap bp l : R) (N D W : R[X])
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * W ^ 2 = C l ^ 2 * D * (N ^ 3 + C ap * N ^ 2 * D + C bp * N * D ^ 2)) :
    (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (W.map φ) ^ 2 = C (φ l) ^ 2 * (D.map φ) * ((N.map φ) ^ 3 + C (φ ap) * (N.map φ) ^ 2 * (D.map φ) + C (φ bp) * (N.map φ) * (D.map φ) ^ 2) := by
  have h := congrArg (Polynomial.map φ) hD1
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] at h
  exact h
set_option maxHeartbeats 2000000 in
theorem b12hB_mapD6 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b ap l1 l2 : R) (N1 D1 W1 N2 D2 W2s Z Nn : R[X])
    (hD6 : Nn * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * W2s * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Z * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2)) :
    (Nn.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (C (φ l1) * (W2s.map φ) * (D1.map φ) ^ 2 - C (φ l2) * (W1.map φ) * (D2.map φ) ^ 2) ^ 2 - C (φ l1) ^ 2 * C (φ l2) ^ 2 * (D1.map φ) * (D2.map φ) * ((N2.map φ) * (D1.map φ) - (N1.map φ) * (D2.map φ)) ^ 2 * (C (φ ap) * (D1.map φ) * (D2.map φ) + (N1.map φ) * (D2.map φ) + (N2.map φ) * (D1.map φ))) = (Z.map φ) * (C (φ l1) ^ 2 * C (φ l2) ^ 2 * (D1.map φ) ^ 2 * (D2.map φ) ^ 2 * ((N2.map φ) * (D1.map φ) - (N1.map φ) * (D2.map φ)) ^ 2) := by
  have h := congrArg (Polynomial.map φ) hD6
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] at h
  exact h
theorem b12h_dataF_s {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (ap bp gt l1 l2 : R) (h2 : IsUnit (2 : R)) (hbu : IsUnit bp) (habu : IsUnit (ap ^ 2 - 4 * bp))
    (hl1 : IsUnit l1) (hl2 : IsUnit l2) (hl3 : IsUnit (l1 - l2))
    (hgam : gt ^ 2 - gt + 4 = 0) (hl12 : 2 * l1 = gt * l2) :
    (2 : E) ≠ 0 ∧ φ bp ≠ 0 ∧ φ ap ^ 2 - 4 * φ bp ≠ 0 ∧ φ l1 ≠ 0 ∧ φ l2 ≠ 0 ∧ φ l1 - φ l2 ≠ 0 ∧
      φ gt ^ 2 - φ gt + 4 = 0 ∧ 2 * φ l1 = φ gt * φ l2 := by
  have hu : ∀ r : R, IsUnit r → φ r ≠ 0 := fun r hr => (hr.map φ).ne_zero
  refine ⟨?_, hu _ hbu, ?_, hu _ hl1, hu _ hl2, ?_, ?_, ?_⟩
  · have h := hu 2 h2
    rwa [map_ofNat] at h
  · have h := hu _ habu
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h
    exact h
  · have h := hu _ hl3
    rwa [map_sub] at h
  · have h := congrArg φ hgam
    simp only [map_add, map_sub, map_pow, map_ofNat, map_zero] at h
    exact h
  · have h := congrArg φ hl12
    simp only [map_mul, map_ofNat] at h
    exact h
theorem b12h_dataF_W {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E) (N D W : R[X])
    (hW : W = derivative N * D - N * derivative D) :
    W.map φ = derivative (N.map φ) * D.map φ - N.map φ * derivative (D.map φ) := by
  simp only [hW, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]
theorem b12h_dataF_phi {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b ap bp l : R) (N D W U V : R[X]) (hW : W = derivative N * D - N * derivative D)
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * W ^ 2 = C l ^ 2 * D * (N ^ 3 + C ap * N ^ 2 * D + C bp * N * D ^ 2)) (hD2 : U * N + V * D = 1)
    (hNd : N.natDegree ≤ 2) (hNc : N.coeff 2 * l ^ 2 = 1) (hDd : D.natDegree ≤ 1) (hDc : D.coeff 1 = 1) :
    (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (W.map φ) ^ 2 = C (φ l) ^ 2 * (D.map φ) * ((N.map φ) ^ 3 + C (φ ap) * (N.map φ) ^ 2 * (D.map φ) + C (φ bp) * (N.map φ) * (D.map φ) ^ 2) ∧
    IsCoprime (N.map φ) (D.map φ) ∧ (N.map φ).natDegree = 2 ∧ (D.map φ).natDegree = 1 ∧ D.map φ ≠ 0 ∧
    (N.map φ).leadingCoeff * φ l ^ 2 = (D.map φ).leadingCoeff ∧ (D.map φ).leadingCoeff = 1 ∧
    (W.map φ).natDegree = 2 ∧ (W.map φ).leadingCoeff * φ l ^ 2 = 1 := by
  have hu : ∀ r : R, IsUnit r → φ r ≠ 0 := fun r hr => (hr.map φ).ne_zero
  have hn2u : IsUnit (N.coeff 2) := IsUnit.of_mul_eq_one (l ^ 2) hNc
  have hNcE : φ (N.coeff 2) * φ l ^ 2 = 1 := by rw [← map_pow, ← map_mul, hNc, map_one]
  have hDcE : (D.map φ).coeff 1 = 1 := by rw [coeff_map, hDc, map_one]
  have hNdeg : (N.map φ).natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hNd) (by rw [coeff_map]; exact hu _ hn2u)
  have hDdeg : (D.map φ).natDegree = 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hDd) (by rw [hDcE]; exact one_ne_zero)
  have hDlc : (D.map φ).leadingCoeff = 1 := by rw [leadingCoeff, hDdeg, hDcE]
  have hNlc : (N.map φ).leadingCoeff = φ (N.coeff 2) := by rw [leadingCoeff, hNdeg, coeff_map]
  have hD0 : D.map φ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hDdeg
    exact absurd hDdeg (by norm_num)
  have hdN1 : (derivative N).natDegree ≤ 1 := (natDegree_derivative_le N).trans (by omega)
  have hdD0 : (derivative D).natDegree ≤ 0 := (natDegree_derivative_le D).trans (by omega)
  have hWd : W.natDegree ≤ 2 := by
    rw [hW]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  have hWc : W.coeff 2 = N.coeff 2 * D.coeff 1 := by
    have c1 : (derivative N * D).coeff (1 + 1) = (derivative N).coeff 1 * D.coeff 1 :=
      coeff_mul_add_eq_of_natDegree_le hdN1 hDd
    have c2 : (N * derivative D).coeff (2 + 0) = N.coeff 2 * (derivative D).coeff 0 :=
      coeff_mul_add_eq_of_natDegree_le hNd hdD0
    rw [coeff_derivative] at c1 c2
    norm_num at c1 c2
    rw [hW, coeff_sub]
    linear_combination c1 - c2
  have hWdeg : (W.map φ).natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans hWd)
      (by rw [coeff_map, hWc, hDc, mul_one]; exact hu _ hn2u)
  refine ⟨b12hB_mapD1 φ a b ap bp l N D W hD1, ?_, hNdeg, hDdeg, hD0, ?_, hDlc, hWdeg, ?_⟩
  · exact ⟨U.map φ, V.map φ, by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hD2, Polynomial.map_one]⟩
  · rw [hNlc, hDlc, hNcE]
  · rw [leadingCoeff, hWdeg, coeff_map, hWc, hDc, mul_one, hNcE]
theorem b12h_dataF_D6 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b ap bp l1 l2 : R) (N1 D1 W1 N2 D2 W2s Z Nn : R[X])
    (hD6 : Nn * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * W2s * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Z * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2))
    (dZ dN : ℕ) (hZ : Z.natDegree ≤ dZ) (hN : Nn.natDegree ≤ dN) (hNc : Nn.coeff dN = 1) :
    (Nn.map φ) * ((X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) * (C (φ l1) * (W2s.map φ) * (D1.map φ) ^ 2 - C (φ l2) * (W1.map φ) * (D2.map φ) ^ 2) ^ 2 - C (φ l1) ^ 2 * C (φ l2) ^ 2 * (D1.map φ) * (D2.map φ) * ((N2.map φ) * (D1.map φ) - (N1.map φ) * (D2.map φ)) ^ 2 * (C (φ ap) * (D1.map φ) * (D2.map φ) + (N1.map φ) * (D2.map φ) + (N2.map φ) * (D1.map φ))) = (Z.map φ) * (C (φ l1) ^ 2 * C (φ l2) ^ 2 * (D1.map φ) ^ 2 * (D2.map φ) ^ 2 * ((N2.map φ) * (D1.map φ) - (N1.map φ) * (D2.map φ)) ^ 2) ∧
    (Z.map φ).natDegree ≤ dZ ∧ (Nn.map φ).natDegree ≤ dN ∧ Nn.map φ ≠ 0 := by
  refine ⟨b12hB_mapD6 φ a b ap l1 l2 N1 D1 W1 N2 D2 W2s Z Nn hD6, natDegree_map_le.trans hZ,
    natDegree_map_le.trans hN, ?_⟩
  intro h
  have hc := congrArg (fun p => Polynomial.coeff p dN) h
  simp only [coeff_map, hNc, map_one, coeff_zero] at hc
  exact one_ne_zero hc
theorem b12h_dataF_M {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E) (N1 D1 N2 D2 : R[X])
    (hM : IsUnit (Polynomial.eval 0 N2 * Polynomial.eval 0 D1 - Polynomial.eval 0 N1 * Polynomial.eval 0 D2)) :
    N2.map φ * D1.map φ - N1.map φ * D2.map φ ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_zero,
    Polynomial.eval_zero_map, Polynomial.eval_zero_map, Polynomial.eval_zero_map, Polynomial.eval_zero_map,
    ← map_mul, ← map_mul, ← map_sub] at h0
  exact (hM.map φ).ne_zero h0
theorem b12h_point {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b ap bp l : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0)
    (h2 : (2 : K) ≠ 0) (hb : bp ≠ 0) (hab : ap ^ 2 - 4 * bp ≠ 0) (N D Wp : K[X])
    (hD1 : (X ^ 3 + C a * X ^ 2 + C b * X) * Wp ^ 2 = C l ^ 2 * D * (N ^ 3 + C ap * N ^ 2 * D + C bp * N * D ^ 2)) (hD : D ≠ 0) (hl : l ≠ 0) :
    ∃ P : W.Point, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (D)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (l) * algebraMap K[X] (RatFunc K) (D) ^ 2)))) h) := by
  have hF0 : F ≠ 0 := b12h_F_ne a b F hF
  have hdr : algebraMap K[X] (RatFunc K) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hκr : algebraMap K (RatFunc K) l ≠ 0 := (_root_.map_ne_zero _).mpr hl
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hD1
  rw [map_mul, ← hF] at h1
  simp only [map_add, map_mul, map_pow, b12hB_amC] at h1
  exact b12h_tw_mk3 ap bp F hF0 W hW h2 hb hab _ _
    (b12hB_ptalg _ _ _ _ _ _ _ hdr hκr (by linear_combination h1))
theorem b12h_P_height {K : Type*} [Field K] [DecidableEq (RatFunc K)] (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (N D : K[X]) (hcop : IsCoprime N D)
    (hNd : N.natDegree = 2) (hDd : D.natDegree = 1) (Dp : W.Point → ℕ)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) (g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (D)))) (F ^ 2 * (g)) h)) :
    Dp P = 2 := by
  obtain ⟨h, rfl⟩ := hP
  rw [hDps, mul_div_cancel_left₀ _ hF]
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hDd
    exact absurd hDd (by norm_num)
  rw [b12h_ht_coprime N D hD0 hcop, hNd, hDd]
  norm_num
end
section
open Finset
theorem b12hC_amC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
theorem b12hC_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12hC_alg {L : Type*} [Field L] (F ap x1 x2 g1 g2 n1 n2 w1 w2 d1 d2 l1 l2 Z Nn lam : L)
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hNn : Nn ≠ 0) (hu : x2 - x1 ≠ 0)
    (hn1 : n1 = x1 * d1) (hn2 : n2 = x2 * d2) (hw1 : w1 = g1 * (l1 * d1 ^ 2)) (hw2 : w2 = g2 * (l2 * d2 ^ 2))
    (hlam : lam * (x2 - x1) = g2 - g1)
    (h6 : Nn * (F * (l1 * w2 * d1 ^ 2 - l2 * w1 * d2 ^ 2) ^ 2 - l1 ^ 2 * l2 ^ 2 * d1 * d2 * (n2 * d1 - n1 * d2) ^ 2 * (ap * d1 * d2 + n1 * d2 + n2 * d1)) = Z * (l1 ^ 2 * l2 ^ 2 * d1 ^ 2 * d2 ^ 2 * (n2 * d1 - n1 * d2) ^ 2)) :
    Z / Nn = F * lam ^ 2 - ap - x1 - x2 := by
  subst hn1 hn2 hw1 hw2
  have hc : l1 ^ 2 * l2 ^ 2 * d1 ^ 4 * d2 ^ 4 * (x2 - x1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hl1) (pow_ne_zero 2 hl2))
      (pow_ne_zero 4 hd1)) (pow_ne_zero 4 hd2)) (pow_ne_zero 2 hu)
  have key : (l1 ^ 2 * l2 ^ 2 * d1 ^ 4 * d2 ^ 4 * (x2 - x1) ^ 2) * (Nn * (F * lam ^ 2 - ap - x1 - x2) - Z) = 0 := by
    linear_combination h6 + Nn * F * (l1 ^ 2 * l2 ^ 2 * d1 ^ 4 * d2 ^ 4) * (lam * (x2 - x1) + (g2 - g1)) * hlam
  have k2 := (mul_eq_zero.mp key).resolve_left hc
  rw [div_eq_iff hNn]
  linear_combination (-1 : L) * k2
theorem b12h_pm_x {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b ap bp l1 l2 : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0) (h2 : (2 : K) ≠ 0) (hb : bp ≠ 0) (hab : ap ^ 2 - 4 * bp ≠ 0)
    (N1 D1 W1 N2 D2 W2s Z Nn : K[X]) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0)
    (hM : N2 * D1 - N1 * D2 ≠ 0) (hNn : Nn ≠ 0)
    (hD6 : Nn * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * W2s * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Z * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2))
    (P1 P2 : W.Point) (g2 : RatFunc K) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N1) / algebraMap K[X] (RatFunc K) (D1)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (W1) / (algebraMap K (RatFunc K) (l1) * algebraMap K[X] (RatFunc K) (D1) ^ 2)))) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N2) / algebraMap K[X] (RatFunc K) (D2)))) (F ^ 2 * (g2)) h)) (hg2 : g2 = (algebraMap K[X] (RatFunc K) (W2s) / (algebraMap K (RatFunc K) (l2) * algebraMap K[X] (RatFunc K) (D2) ^ 2))) :
    ∀ x g : RatFunc K, (∃ h, P1 + P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) → x = algebraMap K[X] (RatFunc K) (Z) / algebraMap K[X] (RatFunc K) (Nn) := by
  intro x g hx
  subst hg2
  have hF0 : F ≠ 0 := b12h_F_ne a b F hF
  have hd1 : algebraMap K[X] (RatFunc K) D1 ≠ 0 := RatFunc.algebraMap_ne_zero hD1
  have hd2 : algebraMap K[X] (RatFunc K) D2 ≠ 0 := RatFunc.algebraMap_ne_zero hD2
  have hl1r : algebraMap K (RatFunc K) l1 ≠ 0 := (_root_.map_ne_zero _).mpr hl1
  have hl2r : algebraMap K (RatFunc K) l2 ≠ 0 := (_root_.map_ne_zero _).mpr hl2
  have hNr : algebraMap K[X] (RatFunc K) Nn ≠ 0 := RatFunc.algebraMap_ne_zero hNn
  have hMr := RatFunc.algebraMap_ne_zero hM
  have hx12 : algebraMap K[X] (RatFunc K) N2 / algebraMap K[X] (RatFunc K) D2 -
      algebraMap K[X] (RatFunc K) N1 / algebraMap K[X] (RatFunc K) D1 ≠ 0 := by
    rw [div_sub_div _ _ hd2 hd1]
    refine div_ne_zero ?_ (mul_ne_zero hd2 hd1)
    intro h0
    apply hMr
    rw [map_sub, map_mul, map_mul]
    linear_combination h0
  have hne : algebraMap K[X] (RatFunc K) N1 / algebraMap K[X] (RatFunc K) D1 ≠
      algebraMap K[X] (RatFunc K) N2 / algebraMap K[X] (RatFunc K) D2 := by
    intro e
    apply hx12
    rw [e, sub_self]
  obtain ⟨hh, hsum⟩ := b12h_chord3 ap bp F hF0 W hW P1 P2 _ _ _ _ _ _ _ hP1 hP2 hne
    (div_mul_cancel₀ _ hx12) rfl rfl
  rw [(b12h_tw_unique3 ap bp F hF0 W hW (P1 + P2) x g _ _ hx ⟨hh, hsum⟩).1]
  have h := congrArg (algebraMap K[X] (RatFunc K)) hD6
  simp only [map_mul, map_sub, map_pow] at h
  rw [← hF] at h
  simp only [map_add, map_mul, map_pow, b12hC_amC] at h
  refine (b12hC_alg F (algebraMap K (RatFunc K) ap) (algebraMap K[X] (RatFunc K) N1 / algebraMap K[X] (RatFunc K) D1) (algebraMap K[X] (RatFunc K) N2 / algebraMap K[X] (RatFunc K) D2)
    (algebraMap K[X] (RatFunc K) W1 / (algebraMap K (RatFunc K) l1 * algebraMap K[X] (RatFunc K) D1 ^ 2)) (algebraMap K[X] (RatFunc K) W2s / (algebraMap K (RatFunc K) l2 * algebraMap K[X] (RatFunc K) D2 ^ 2))
    (algebraMap K[X] (RatFunc K) N1) (algebraMap K[X] (RatFunc K) N2) (algebraMap K[X] (RatFunc K) W1) (algebraMap K[X] (RatFunc K) W2s) (algebraMap K[X] (RatFunc K) D1) (algebraMap K[X] (RatFunc K) D2) (algebraMap K (RatFunc K) l1) (algebraMap K (RatFunc K) l2) (algebraMap K[X] (RatFunc K) Z) (algebraMap K[X] (RatFunc K) Nn) _ hd1 hd2 hl1r hl2r hNr hx12
    (div_mul_cancel₀ _ hd1).symm (div_mul_cancel₀ _ hd2).symm
    (div_mul_cancel₀ _ (mul_ne_zero hl1r (pow_ne_zero 2 hd1))).symm
    (div_mul_cancel₀ _ (mul_ne_zero hl2r (pow_ne_zero 2 hd2))).symm (div_mul_cancel₀ _ hx12)
    (by linear_combination h)).symm
theorem b12h_ht_bound {K : Type*} [Field K] [DecidableEq (RatFunc K)] (ap bp : K) (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0)
    (Dp : W.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree))
    (P : W.Point) (Z Nn : K[X]) (hNn : Nn ≠ 0) (d : ℕ) (hZd : Z.natDegree ≤ d) (hNd : Nn.natDegree ≤ d)
    (hx : ∀ x g : RatFunc K, (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) → x = algebraMap K[X] (RatFunc K) (Z) / algebraMap K[X] (RatFunc K) (Nn)) :
    Dp P ≤ d := by
  by_cases hP : P = 0
  · rw [hP, hDp0]
    exact Nat.zero_le _
  · obtain ⟨x, g, hh, e⟩ := b12h_tw_exists3 ap bp F hF W hW P hP
    have hx' := hx x g ⟨hh, e⟩
    rw [e, hDps, mul_div_cancel_left₀ _ hF, hx']
    exact (b12h_ht_le Z Nn hNn).trans (max_le hZd hNd)
theorem b12h_ne_pts {K : Type*} [Field K] [DecidableEq (RatFunc K)] (ap bp : K) (F : RatFunc K) (hF : F ≠ 0)
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0)
    (P P' : W.Point) (N1 D1 N2 D2 : K[X]) (g g' : RatFunc K) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0)
    (hM : N2 * D1 - N1 * D2 ≠ 0) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N1) / algebraMap K[X] (RatFunc K) (D1)))) (F ^ 2 * (g)) h)) (hP' : (∃ h, P' = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N2) / algebraMap K[X] (RatFunc K) (D2)))) (F ^ 2 * (g')) h)) :
    P ≠ P' ∧ P ≠ -P' := by
  have hd1 : algebraMap K[X] (RatFunc K) D1 ≠ 0 := RatFunc.algebraMap_ne_zero hD1
  have hd2 : algebraMap K[X] (RatFunc K) D2 ≠ 0 := RatFunc.algebraMap_ne_zero hD2
  have hne : algebraMap K[X] (RatFunc K) N1 / algebraMap K[X] (RatFunc K) D1 ≠
      algebraMap K[X] (RatFunc K) N2 / algebraMap K[X] (RatFunc K) D2 := by
    intro e
    rw [div_eq_div_iff hd1 hd2] at e
    apply hM
    apply RatFunc.algebraMap_injective K
    rw [map_sub, map_mul, map_mul, map_zero]
    linear_combination -e
  obtain ⟨hh', e'⟩ := hP'
  constructor
  · intro e
    exact hne (b12h_tw_unique3 ap bp F hF W hW P _ g _ g' hP ⟨hh', e.trans e'⟩).1
  · intro e
    obtain ⟨hn, en⟩ := b12h_tw_neg3 ap bp F hF W hW P' _ _ ⟨hh', e'⟩
    exact hne (b12h_tw_unique3 ap bp F hF W hW P _ g _ (-g') hP ⟨hn, e.trans en⟩).1
theorem b12h_diff_pt {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b ap bp l1 l2 : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0) (h2 : (2 : K) ≠ 0) (hb : bp ≠ 0) (hab : ap ^ 2 - 4 * bp ≠ 0)
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l1 - l2 ≠ 0)
    (N1 D1 W1 N2 D2 W2 W2s Zm Nm Wm : K[X]) (hD1 : D1 ≠ 0) (hD2 : D2 ≠ 0) (hM : N2 * D1 - N1 * D2 ≠ 0)
    (hNm : Nm ≠ 0) (hW2s : W2s = -W2)
    (hD6 : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * W2s * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Zm * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2))
    (hWm : Wm = derivative Zm * Nm - Zm * derivative Nm)
    (d : Derivation K (RatFunc K) (RatFunc K))
    (hd : ∀ A : K[X], d (algebraMap K[X] (RatFunc K) (A)) = algebraMap K[X] (RatFunc K) (derivative A))
    (P1 P2 : W.Point) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N1) / algebraMap K[X] (RatFunc K) (D1)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (W1) / (algebraMap K (RatFunc K) (l1) * algebraMap K[X] (RatFunc K) (D1) ^ 2)))) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N2) / algebraMap K[X] (RatFunc K) (D2)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (W2) / (algebraMap K (RatFunc K) (l2) * algebraMap K[X] (RatFunc K) (D2) ^ 2)))) h))
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w)
    (hdx : ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      d x = algebraMap K (RatFunc K) ((v.1 : K) * l1 + (v.2 : K) * l2) * g) :
    (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (Zm) / algebraMap K[X] (RatFunc K) (Nm)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wm) / (algebraMap K (RatFunc K) ((l1 - l2)) * algebraMap K[X] (RatFunc K) (Nm) ^ 2)))) h) := by
  have hF0 : F ≠ 0 := b12h_F_ne a b F hF
  have hl3r : algebraMap K (RatFunc K) (l1 - l2) ≠ 0 := (_root_.map_ne_zero _).mpr hl3
  obtain ⟨hn2, en2⟩ := b12h_tw_neg3 ap bp F hF0 W hW P2 _ _ hP2
  have hP2' := b12hC_of _ hn2 en2 rfl
    (show F ^ 2 * -(algebraMap K[X] (RatFunc K) W2 / (algebraMap K (RatFunc K) l2 * algebraMap K[X] (RatFunc K) D2 ^ 2)) =
      F ^ 2 * (algebraMap K[X] (RatFunc K) W2s / (algebraMap K (RatFunc K) l2 * algebraMap K[X] (RatFunc K) D2 ^ 2)) by
      rw [hW2s, map_neg]
      ring)
  have hsub : (1 : ℤ) • P1 + (-1 : ℤ) • P2 = P1 - P2 := by
    rw [one_zsmul, neg_zsmul, one_zsmul, ← sub_eq_add_neg]
  have hne : P1 - P2 ≠ 0 := by
    intro h0
    have h10 := hQinj (1, -1) (0, 0) (by
      show (1 : ℤ) • P1 + (-1 : ℤ) • P2 = (0 : ℤ) • P1 + (0 : ℤ) • P2
      rw [hsub, h0, zero_zsmul, zero_zsmul, add_zero])
    exact one_ne_zero (congrArg Prod.fst h10)
  obtain ⟨x, g, hh, e⟩ := b12h_tw_exists3 ap bp F hF0 W hW (P1 - P2) hne
  have e' : P1 + -P2 = WeierstrassCurve.Affine.Point.some (F * x) (F ^ 2 * g) hh := by
    rw [← sub_eq_add_neg]
    exact e
  have hx := b12h_pm_x a b ap bp l1 l2 F hF W hW h2 hb hab N1 D1 W1 N2 D2 W2s Zm Nm hl1 hl2 hD1 hD2 hM hNm hD6
    P1 (-P2) _ hP1 hP2' rfl x g ⟨hh, e'⟩
  have hdv := hdx (1, -1) (fun h0 => one_ne_zero (congrArg Prod.fst h0)) x g ⟨hh, (show (1 : ℤ) • P1 + (-1 : ℤ) • P2 = _ from by rw [hsub]; exact e)⟩
  have hc : ((1 : ℤ) : K) * l1 + ((-1 : ℤ) : K) * l2 = l1 - l2 := by
    push_cast
    ring
  have hdv' : d x = algebraMap K (RatFunc K) (l1 - l2) * g := by
    rw [← hc]
    exact hdv
  have hdz := b12h_dgl_base (l1 - l2) hl3 Zm Nm Wm hNm hWm d hd
  rw [hx, hdz] at hdv'
  have hg := (mul_left_cancel₀ hl3r hdv').symm
  exact b12hC_of _ hh e (by rw [hx]) (by rw [hg])
end
section
open Finset
theorem b12hD_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩
theorem b12hD_ht_le {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
    (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B))).natDegree) ≤
      max A.natDegree B.natDegree := by
  have h1 : (RatFunc.num (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ A.natDegree := by
    by_cases hA : A = 0
    · subst hA; simp
    · exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd A hB) hA
  have h2 : (RatFunc.denom (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B)).natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd ((RatFunc.denom_dvd hB).mpr ⟨A, rfl⟩) hB
  exact max_le_max h1 h2
theorem b12hD_cubic_ne {K : Type*} [Field K] (a b : K) :
    algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X) ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at this
theorem b12hD_algC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
theorem b12hD_mapf {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X : R[X]).map f = X ^ 3 + C (f a) * X ^ 2 + C (f b) * X := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
theorem b12hD_clear {O : Type*} [CommRing O] [IsDomain O] {K : Type*} [Field K] (φ : O →+* K)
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
theorem b12hD_mapne {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
    (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A : O[X]) (i : ℕ) (hi : ¬ (p : O) ∣ A.coeff i) :
    A.map red ≠ 0 := by
  intro h0
  apply hi
  have := congrArg (fun R => R.coeff i) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  exact (hker _).mp this
theorem b12hD_desc {O : Type*} [CommRing O] {κ : Type*} [Field κ] (red : O →+* κ) (p : ℕ)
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
      exact Or.inl (b12hD_mapne red p hker A i h)
    · rw [zero_add, pow_one] at h
      exact Or.inr (b12hD_mapne red p hker B i h)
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
        exact Or.inl (b12hD_mapne red p hker A i hi)
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        exact Or.inr (b12hD_mapne red p hker B i hi)
theorem b12hD_red_x {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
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
  have hιf : ι (j (X ^ 3 + C a * X ^ 2 + C b * X)) = FQ := by rw [hιj, hFQ, b12hD_mapf]
  have hrdf : rd (j (X ^ 3 + C a * X ^ 2 + C b * X)) = Fb := by rw [hrdj, hFb, b12hD_mapf]
  have hFQ0 : FQ ≠ 0 := hFQ ▸ b12hD_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ b12hD_cubic_ne _ _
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
theorem b12hD_primitive {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A B : K[X]) (hAB : ¬(A = 0 ∧ B = 0)) :
    ∃ c : K, c ≠ 0 ∧ ∃ A' B' : O[X], A'.map φ = C c * A ∧ B'.map φ = C c * B ∧
      (A'.map red ≠ 0 ∨ B'.map red ≠ 0) := by
  classical
  obtain ⟨dA, hdA, lA⟩ := b12hD_clear φ hfrac A
  obtain ⟨dB, hdB, lB⟩ := b12hD_clear φ hfrac B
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
  obtain ⟨k, A2, B2, e1, e2, hr⟩ := b12hD_desc red p hker n _ _ ⟨i, hn⟩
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
theorem b12hD_red_height {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (A2 B2 : O[X]) (hB2 : B2.map red ≠ 0) :
    (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree) ≤ (max (RatFunc.num (algebraMap K[X] (RatFunc K) (A2.map φ) / algebraMap K[X] (RatFunc K) (B2.map φ))).natDegree (RatFunc.denom (algebraMap K[X] (RatFunc K) (A2.map φ) / algebraMap K[X] (RatFunc K) (B2.map φ))).natDegree) := by
  set z := algebraMap K[X] (RatFunc K) (A2.map φ) /
    algebraMap K[X] (RatFunc K) (B2.map φ) with hz
  have hB2' : B2 ≠ 0 := by intro h; apply hB2; rw [h, Polynomial.map_zero]
  have hB2Q : B2.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hB2'
  have hden : RatFunc.denom z ≠ 0 := RatFunc.denom_ne_zero z
  obtain ⟨c, hc, N', D', hN', hD', hred⟩ := b12hD_primitive φ hφ red p hloc hnu hsep hfrac hker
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
  refine (b12hD_ht_le _ _ hDb).trans (max_le_max ?_ ?_)
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hN'
    rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_C_mul hc] at this
    rw [this]
  · refine (Polynomial.natDegree_map_le).trans ?_
    have := congrArg Polynomial.natDegree hD'
    rw [Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.natDegree_C_mul hc] at this
    rw [this]
theorem b12hD_wronski {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (A B : κ[X]) (hB : B ≠ 0)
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
theorem b12hD_fne {κ : Type*} [Field κ] (a b : κ) : (X ^ 3 + C a * X ^ 2 + C b * X : κ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff 3) h
  simp [coeff_C_mul, coeff_X_pow] at this
theorem b12hD_hle {K : Type*} [Field K] (A B : K[X]) (hB : B ≠ 0) :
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
theorem b12hD_evdvd {O : Type*} [CommRing O] (q : O) (g : O[X]) (h : ∀ i, q ∣ g.coeff i) (r : O) :
    q ∣ g.eval r := by
  rw [eval_eq_sum_range]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (h i) _
theorem b12hD_unit {O : Type*} [CommRing O] (p : ℕ) (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x)
    (hnu : ¬ IsUnit (p : O)) (u y : O) (hu : IsUnit u) (hd : (p : O) ∣ y - u) : IsUnit y := by
  rcases hloc y with h | h
  · exact h
  · exfalso
    apply hnu
    have h2 : (p : O) ∣ u := by
      have := dvd_sub h hd
      rwa [sub_sub_cancel] at this
    exact isUnit_of_dvd_unit h2 hu
theorem b12hD_shiftA {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime] (AL : O[X]) (r : O)
    (hd : AL.natDegree ≤ p) (hA : ∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) (n : ℕ) (hn0 : 0 < n)
    (hnp : n < p) : (p : O) ∣ (taylor r AL).coeff n := by
  have hpp : p.Prime := Fact.out
  rw [taylor_coeff]
  apply b12hD_evdvd
  intro k
  rw [hasseDeriv_coeff]
  rcases lt_trichotomy (k + n) p with h | h | h
  · exact dvd_mul_of_dvd_right (hA _ (by omega) h) _
  · apply dvd_mul_of_dvd_left
    rw [h]
    exact Nat.cast_dvd_cast (hpp.dvd_choose_self (by omega) hnp)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact dvd_zero _
theorem b12hD_shiftB {O : Type*} [CommRing O] (p : ℕ) (BL : O[X]) (r : O)
    (hB : ∀ i, 0 < i → (p : O) ∣ BL.coeff i) (n : ℕ) (hn0 : 0 < n) :
    (p : O) ∣ (taylor r BL).coeff n := by
  rw [taylor_coeff]
  apply b12hD_evdvd
  intro k
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (hB _ (by omega)) _
theorem b12h_red_curve3 {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (a b ap bp : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X)) :
    ∃ a2 a4 : L, ι a2 = algebraMap K (RatFunc K) (φ ap) * FQ ∧ ι a4 = algebraMap K (RatFunc K) (φ bp) * FQ ^ 2 ∧
      rd a2 = algebraMap κ (RatFunc κ) (red ap) * Fb ∧ rd a4 = algebraMap κ (RatFunc κ) (red bp) * Fb ^ 2 := by
  refine ⟨j (C ap * (X ^ 3 + C a * X ^ 2 + C b * X)), j (C bp * (X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    ?_, ?_, ?_, ?_⟩
  · rw [hιj, Polynomial.map_mul, Polynomial.map_C, map_mul, b12hD_algC, b12hD_mapf, hFQ]
  · rw [hιj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow, b12hD_algC,
      b12hD_mapf, hFQ]
  · rw [hrdj, Polynomial.map_mul, Polynomial.map_C, map_mul, b12hD_algC, b12hD_mapf, hFb]
  · rw [hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_mul, map_pow, b12hD_algC,
      b12hD_mapf, hFb]
theorem b12h_red_one {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (l : O) (N Den Wp : O[X]) (hDen : Den.map red ≠ 0) (hl : red l ≠ 0)
    (a b ap bp : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc K)) (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ ap) * FQ) 0
      (algebraMap K (RatFunc K) (φ bp) * FQ ^ 2) 0) (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X))
    (Wb : WeierstrassCurve.Affine (RatFunc κ)) (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red ap) * Fb) 0
      (algebraMap κ (RatFunc κ) (red bp) * Fb ^ 2) 0)
    (P : WQ.Point) (Pb : Wb.Point)
    (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (FQ * ((algebraMap K[X] (RatFunc K) (N.map φ) / algebraMap K[X] (RatFunc K) (Den.map φ)))) (FQ ^ 2 * ((algebraMap K[X] (RatFunc K) (Wp.map φ) / (algebraMap K (RatFunc K) (φ l) * algebraMap K[X] (RatFunc K) (Den.map φ) ^ 2)))) h))
    (hPb : (∃ h, Pb = WeierstrassCurve.Affine.Point.some (Fb * ((algebraMap κ[X] (RatFunc κ) (N.map red) / algebraMap κ[X] (RatFunc κ) (Den.map red)))) (Fb ^ 2 * ((algebraMap κ[X] (RatFunc κ) (Wp.map red) / (algebraMap κ (RatFunc κ) (red l) * algebraMap κ[X] (RatFunc κ) (Den.map red) ^ 2)))) h)) :
    ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) := by
  have hfQ : algebraMap K[X] (RatFunc K) ((X ^ 3 + C a * X ^ 2 + C b * X : O[X]).map φ) = FQ := by
    rw [hFQ, b12hD_mapf]
  have hfb : algebraMap κ[X] (RatFunc κ) ((X ^ 3 + C a * X ^ 2 + C b * X : O[X]).map red) = Fb := by
    rw [hFb, b12hD_mapf]
  have hD1 : rd (j Den) ≠ 0 := by
    rw [hrdj]; exact RatFunc.algebraMap_ne_zero hDen
  have hD2 : rd (j (C l * Den ^ 2)) ≠ 0 := by
    rw [hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    exact RatFunc.algebraMap_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hl) (pow_ne_zero _ hDen))
  obtain ⟨w1, hw1⟩ := (hunit _ hD1).exists_right_inv
  obtain ⟨w2, hw2⟩ := (hunit _ hD2).exists_right_inv
  have hιw1 : ι w1 = (algebraMap K[X] (RatFunc K) (Den.map φ))⁻¹ := by
    have h : ι (j Den) * ι w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj]
  have hrdw1 : rd w1 = (algebraMap κ[X] (RatFunc κ) (Den.map red))⁻¹ := by
    have h : rd (j Den) * rd w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hrdj]
  have hιw2 : ι w2 = (algebraMap K (RatFunc K) (φ l) *
      algebraMap K[X] (RatFunc K) (Den.map φ) ^ 2)⁻¹ := by
    have h : ι (j (C l * Den ^ 2)) * ι w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, b12hD_algC]
  have hrdw2 : rd w2 = (algebraMap κ (RatFunc κ) (red l) *
      algebraMap κ[X] (RatFunc κ) (Den.map red) ^ 2)⁻¹ := by
    have h : rd (j (C l * Den ^ 2)) * rd w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hrdj, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_mul, map_pow, b12hD_algC]
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨hb1, rfl⟩ := hPb
  refine Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * N) * w1,
      j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2 * Wp) * w2,
    b12hD_some_eq _ ?_ ?_, b12hD_some_eq _ ?_ ?_⟩
  · rw [map_mul, hιw1, hιj, Polynomial.map_mul, map_mul, hfQ, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hιw2, hιj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfQ,
      div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hrdw1, hrdj, Polynomial.map_mul, map_mul, hfb, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hrdw2, hrdj, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, hfb,
      div_eq_mul_inv, mul_assoc]
theorem b12h_red_Dp3 {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x) (L : Type u) [CommRing L] (j : O[X] →+* L) (ι : L →+* RatFunc K) (rd : L →+* RatFunc κ)
    (hιj : ∀ A : O[X], ι (j A) = algebraMap K[X] (RatFunc K) (A.map φ))
    (hrdj : ∀ A : O[X], rd (j A) = algebraMap κ[X] (RatFunc κ) (A.map red))
    (hunit : ∀ o : L, rd o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : O[X], B.map red ≠ 0 ∧ o * j B = j A) (a b ap bp : O)
    (FQ : RatFunc K) (hFQ : FQ = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X))
    (WQ : WeierstrassCurve.Affine (RatFunc K)) (hWQ : WQ = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ ap) * FQ) 0
      (algebraMap K (RatFunc K) (φ bp) * FQ ^ 2) 0) (Fb : RatFunc κ) (hFb : Fb = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X))
    (Wb : WeierstrassCurve.Affine (RatFunc κ)) (hWb : Wb = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red ap) * Fb) 0
      (algebraMap κ (RatFunc κ) (red bp) * Fb ^ 2) 0)
    (Dp : WQ.Point → ℕ) (hDp0 : Dp 0 = 0)
    (hDps : ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / FQ)).natDegree (RatFunc.denom (u / FQ)).natDegree))
    (Dpb : Wb.Point → ℕ) (hDpb0 : Dpb 0 = 0)
    (hDpbs : ∀ u v h, Dpb (WeierstrassCurve.Affine.Point.some u v h) = (max (RatFunc.num (u / Fb)).natDegree (RatFunc.denom (u / Fb)).natDegree)) :
    ∀ (P : WQ.Point) (Pb : Wb.Point), ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h) → Dpb Pb ≤ Dp P := by
  have hFQ0 : FQ ≠ 0 := hFQ ▸ b12hD_cubic_ne _ _
  have hFb0 : Fb ≠ 0 := hFb ▸ b12hD_cubic_ne _ _
  rintro P Pb (⟨rfl, rfl⟩ | ⟨u, v, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩)
  · rw [hDpb0]; exact Nat.zero_le _
  · rw [hDpbs, hDps]
    have hu : ι u = FQ * (ι u / FQ) := by rw [mul_div_cancel₀ _ hFQ0]
    obtain ⟨A2, B2, hB2, hcross, hred⟩ := b12hD_red_x φ hφ red L j ι rd hιj hrdj hunit hrep a b FQ hFQ Fb hFb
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
    exact b12hD_red_height φ hφ red p hloc hnu hsep hfrac hker A2 B2 hB2
theorem b12h_shape3 {O : Type u} [CommRing O] [IsDomain O] {K : Type u} [Field K] (φ : O →+* K)
    (hφ : Function.Injective φ) {κ : Type u} [Field κ] (red : O →+* κ) [CharZero O] (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hp : 13 ≤ p) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a) (hker : ∀ x : O, red x = 0 ↔ (p : O) ∣ x)
    (a b ap bp la : O) (hla : (p : O) ∣ la)
    (A0 B0 : K[X]) (hB0 : B0 ≠ 0) (hcop : IsCoprime A0 B0) (hAd : A0.natDegree = p)
    (hBd : B0.natDegree + 1 = p)
    (hdgl : (derivative A0 * B0 - A0 * derivative B0) ^ 2 * (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) = C ((φ la) ^ 2) * A0 * B0 * (A0 ^ 2 + C (φ ap) * A0 * B0 + C (φ bp) * B0 ^ 2))
    (hiv : ∃ A2 B2 : O[X], B2.map red ≠ 0 ∧ A2.map φ * B0 = A0 * B2.map φ ∧
      (max (RatFunc.num (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree (RatFunc.denom (algebraMap κ[X] (RatFunc κ) (A2.map red) / algebraMap κ[X] (RatFunc κ) (B2.map red))).natDegree) = p) :
    ∃ A B : O[X], (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * A * B * (A ^ 2 + C ap * A * B + C bp * B ^ 2) ∧ A.map φ * B0 = A0 * B.map φ := by
  have hpp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hpp.ne_zero
  have hinjP : Function.Injective (Polynomial.map φ) := Polynomial.map_injective _ hφ
  obtain ⟨c, hc, A', B', hA', hB', hprim⟩ :=
    b12hD_primitive φ hφ red p hloc hnu hsep hfrac hker A0 B0 (fun h => hB0 h.2)
  have hA'd : A'.natDegree = p := by
    rw [← natDegree_map_eq_of_injective hφ A', hA', natDegree_C_mul hc, hAd]
  have hB'd : B'.natDegree + 1 = p := by
    rw [← natDegree_map_eq_of_injective hφ B', hB', natDegree_C_mul hc]
    exact hBd
  have hdglO : (derivative A' * B' - A' * derivative B') ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) =
      C (la ^ 2) * A' * B' * (A' ^ 2 + C ap * A' * B' + C bp * B' ^ 2) := by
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
    · exact absurd h (b12hD_fne _ _)
  haveI : CharP κ p := by
    rw [CharP.charP_iff_prime_eq_zero hpp]
    have h1 : red (p : O) = 0 := (hker _).2 dvd_rfl
    rwa [map_natCast] at h1
  have hw := b12hD_wronski p _ _ hB'b hWF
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
    have hle := b12hD_hle (A'.map red) (B'.map red) hB'b
    rw [hH'] at hle
    rw [hAc, hBc, natDegree_C, natDegree_C, max_self] at hle
    omega
  refine ⟨A', B', ⟨le_of_eq hA'd, hAp, hAi, by omega, hB0u, hBi⟩, hdglO, ?_⟩
  rw [hA', hB']
  ring
theorem b12h_tate3 {O : Type*} [CommRing O] (p : ℕ) [Fact p.Prime]
    (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (a b c b2 b4 b6 ap bp e cp b2p b4p b6p la laT t : O) (he : IsUnit e)
    (hr1 : 4 * a = 12 * c + b2) (hr2 : 4 * b = 12 * c ^ 2 + 2 * b2 * c + 2 * b4)
    (hr3 : 4 * c ^ 3 + b2 * c ^ 2 + 2 * b4 * c + b6 = 0)
    (hs1 : 4 * ap * e = 12 * cp + b2p) (hs2 : 4 * bp * e ^ 2 = 12 * cp ^ 2 + 2 * b2p * cp + 2 * b4p)
    (hs3 : 4 * cp ^ 3 + b2p * cp ^ 2 + 2 * b4p * cp + b6p = 0) (hlT : laT ^ 2 * e = la ^ 2)
    (AL BL : O[X]) (hsh : (AL.natDegree ≤ p ∧ IsUnit (AL.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) ∧ BL.natDegree ≤ p - 1 ∧ IsUnit (BL.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ BL.coeff i))) (hdgl : (derivative AL * BL - AL * derivative BL) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * AL * BL * (AL ^ 2 + C ap * AL * BL + C bp * BL ^ 2)) :
    ∃ A B : O[X], (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (laT ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      A.coeff 0 = e * AL.eval (-c) + cp * BL.eval (-c) ∧ B.coeff 0 = BL.eval (-c) ∧
      A.eval t = e * AL.eval (t - c) + cp * BL.eval (t - c) ∧ B.eval t = BL.eval (t - c) := by
  have hpp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpp.two_le
  obtain ⟨hAd, hAu, hAi, hBd, hBu, hBi⟩ := hsh
  have hnt : Nontrivial O := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact hnu (isUnit_of_subsingleton _)
  have hAn : AL.natDegree = p := le_antisymm hAd (le_natDegree_of_ne_zero hAu.ne_zero)
  refine ⟨C e * taylor (-c) AL + C cp * taylor (-c) BL, taylor (-c) BL,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans ?_)
      ((natDegree_C_mul_le _ _).trans ?_)
    · rw [natDegree_taylor]; exact hAd
    · rw [natDegree_taylor]; omega
  · have h1 : (taylor (-c) AL).coeff p = AL.coeff p := by
      have := leadingCoeff_taylor (r := -c) (f := AL)
      rwa [leadingCoeff, leadingCoeff, natDegree_taylor, hAn] at this
    have h2 : (taylor (-c) BL).coeff p = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
    rw [coeff_add, coeff_C_mul, coeff_C_mul, h1, h2, mul_zero, add_zero]
    exact he.mul hAu
  · intro i hi0 hip
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    exact dvd_add (dvd_mul_of_dvd_right (b12hD_shiftA p AL (-c) hAd hAi i hi0 hip) _)
      (dvd_mul_of_dvd_right (b12hD_shiftB p BL (-c) hBi i hi0) _)
  · rw [natDegree_taylor]; exact hBd
  · rw [taylor_coeff_zero]
    apply b12hD_unit p hloc hnu (BL.coeff 0) _ hBu
    have : BL.eval (-c) - BL.coeff 0 = (BL - C (BL.coeff 0)).eval (-c) := by
      rw [eval_sub, eval_C]
    rw [this]
    apply b12hD_evdvd
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, coeff_sub, coeff_C_zero, sub_self]; exact dvd_zero _
    · rw [coeff_sub, coeff_C, if_neg (by omega), sub_zero]; exact hBi i h
  · intro i hi0
    exact b12hD_shiftB p BL (-c) hBi i hi0
  · have hcomp := congrArg (fun q => q.comp (X + C (-c))) hdgl
    simp only [mul_comp, sub_comp, pow_comp, add_comp, X_comp, C_comp] at hcomp
    have hb2 : b2 = 4 * a - 12 * c := by linear_combination -hr1
    have h2b4 : 2 * b4 = 4 * b - 12 * c ^ 2 - 2 * b2 * c := by linear_combination -hr2
    have hb6 : b6 = -4 * c ^ 3 - b2 * c ^ 2 - 2 * b4 * c := by linear_combination hr3
    have hb2p : b2p = 4 * ap * e - 12 * cp := by linear_combination -hs1
    have h2b4p : 2 * b4p = 4 * bp * e ^ 2 - 12 * cp ^ 2 - 2 * b2p * cp := by linear_combination -hs2
    have hb6p : b6p = -4 * cp ^ 3 - b2p * cp ^ 2 - 2 * b4p * cp := by linear_combination hs3
    have hlTC : (C laT : O[X]) ^ 2 * C e = C la ^ 2 := by
      rw [← C_pow, ← C_mul, ← C_pow, hlT]
    rw [hb6, h2b4, hb2, hb6p, h2b4p, hb2p]
    simp only [taylor_apply, derivative_add, derivative_C_mul, derivative_comp, derivative_X,
      derivative_C, add_zero, one_mul]
    simp only [map_sub, map_mul, map_add, map_neg, map_pow, map_ofNat] at hcomp ⊢
    set A1 := AL.comp (X + -C c) with hA1
    set B1 := BL.comp (X + -C c) with hB1
    linear_combination 4 * C e ^ 2 * hcomp -
      4 * C e ^ 2 * (A1 * B1 * (A1 ^ 2 + C ap * A1 * B1 + C bp * B1 ^ 2)) * hlTC
  · rw [coeff_add, coeff_C_mul, coeff_C_mul, taylor_coeff_zero, taylor_coeff_zero]
  · rw [taylor_coeff_zero]
  · rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, taylor_eval, taylor_eval, sub_eq_add_neg]
  · rw [taylor_eval, sub_eq_add_neg]
end
section
open Finset
theorem b12hE_some_eq {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x y x' y' : R}
    (h : W.Nonsingular x y) (hx : x = x') (hy : y = y') :
    ∃ h', WeierstrassCurve.Affine.Point.some x y h = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩
theorem b12hE_algC {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K), Polynomial.algebraMap_eq]
theorem b12hE_evf {K : Type*} [Field K] (a b ρ : K) :
    Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = ρ ^ 3 + a * ρ ^ 2 + b * ρ := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
theorem b12hE_core {K : Type u} [Field K] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L)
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
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, b12hE_evf, ← hFr, ← e2] at e4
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
theorem b12h_spec_curve3 {K : Type u} [Field K] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A) (a b ap bp : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) :
    ∃ a2 a4 : L, ι a2 = algebraMap K (RatFunc K) (ap) * F ∧ ι a4 = algebraMap K (RatFunc K) (bp) * F ^ 2 ∧ ev a2 = ap * Fr ∧ ev a4 = bp * Fr ^ 2 := by
  have hev : Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = Fr := by rw [hFr, b12hE_evf]
  refine ⟨j (C ap * (X ^ 3 + C a * X ^ 2 + C b * X)), j (C bp * (X ^ 3 + C a * X ^ 2 + C b * X) ^ 2),
    ?_, ?_, ?_, ?_⟩
  · rw [hιj, map_mul, b12hE_algC, ← hF]
  · rw [hιj, map_mul, map_pow, b12hE_algC, ← hF]
  · rw [hevj, Polynomial.eval_mul, Polynomial.eval_C, hev]
  · rw [hevj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hev]
theorem b12h_spec_map3 {R : Type*} [CommRing R] {E : Type*} [Field E] (φ : R →+* E)
    (a b ap bp l1 l2 ρ xB gB x2 g2 lT lS : R) (N1 D1 W1 N2 D2 W2 Zm Nm Wm : R[X])
    (hB : (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * gB ^ 2 = xB ^ 3 + ap * xB ^ 2 + bp * xB)
    (hT1 : 2 * (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * gB * lT = 3 * xB ^ 2 + 2 * ap * xB + bp)
    (hT2 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lT ^ 2 - ap - 2 * xB)
    (hT3 : g2 = -(lT * (x2 - xB) + gB))
    (hT5 : lS * (x2 - xB) = g2 - gB)
    (hT6 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lS ^ 2 - ap - xB - x2)
    (e1 : Polynomial.eval ρ N1 = xB * Polynomial.eval ρ D1)
    (e2 : Polynomial.eval ρ W1 = gB * l1 * Polynomial.eval ρ D1 ^ 2)
    (e3 : Polynomial.eval ρ N2 = xB * Polynomial.eval ρ D2)
    (e4 : Polynomial.eval ρ W2 = -gB * l2 * Polynomial.eval ρ D2 ^ 2)
    (e5 : Polynomial.eval ρ Zm = x2 * Polynomial.eval ρ Nm)
    (e6 : Polynomial.eval ρ Wm = g2 * (l1 - l2) * Polynomial.eval ρ Nm ^ 2)
    (hFu : IsUnit (ρ ^ 3 + a * ρ ^ 2 + b * ρ)) (hD1u : IsUnit (Polynomial.eval ρ D1)) (hD2u : IsUnit (Polynomial.eval ρ D2))
    (hNmu : IsUnit (Polynomial.eval ρ Nm)) (hxu : IsUnit (x2 - xB)) (hgu : IsUnit gB) :
    (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ gB ^ 2 = φ xB ^ 3 + φ ap * φ xB ^ 2 + φ bp * φ xB ∧
    2 * (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ gB * φ lT = 3 * φ xB ^ 2 + 2 * φ ap * φ xB + φ bp ∧
    φ x2 = (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ lT ^ 2 - φ ap - 2 * φ xB ∧
    φ g2 = -(φ lT * (φ x2 - φ xB) + φ gB) ∧
    φ lS * (φ x2 - φ xB) = φ g2 - φ gB ∧
    φ x2 = (φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ) * φ lS ^ 2 - φ ap - φ xB - φ x2 ∧
    Polynomial.eval (φ ρ) (N1.map φ) = φ xB * Polynomial.eval (φ ρ) (D1.map φ) ∧
    Polynomial.eval (φ ρ) (W1.map φ) = φ gB * φ l1 * Polynomial.eval (φ ρ) (D1.map φ) ^ 2 ∧
    Polynomial.eval (φ ρ) (N2.map φ) = φ xB * Polynomial.eval (φ ρ) (D2.map φ) ∧
    Polynomial.eval (φ ρ) (W2.map φ) = -φ gB * φ l2 * Polynomial.eval (φ ρ) (D2.map φ) ^ 2 ∧
    Polynomial.eval (φ ρ) (Zm.map φ) = φ x2 * Polynomial.eval (φ ρ) (Nm.map φ) ∧
    Polynomial.eval (φ ρ) (Wm.map φ) = φ g2 * (φ l1 - φ l2) * Polynomial.eval (φ ρ) (Nm.map φ) ^ 2 ∧
    φ ρ ^ 3 + φ a * φ ρ ^ 2 + φ b * φ ρ ≠ 0 ∧ Polynomial.eval (φ ρ) (D1.map φ) ≠ 0 ∧ Polynomial.eval (φ ρ) (D2.map φ) ≠ 0 ∧
    Polynomial.eval (φ ρ) (Nm.map φ) ≠ 0 ∧ φ x2 - φ xB ≠ 0 ∧ φ gB ≠ 0 := by
  have hev : ∀ P : R[X], Polynomial.eval (φ ρ) (P.map φ) = φ (Polynomial.eval ρ P) := fun P => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg φ hB
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat] at h
    exact h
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
  · rw [hev, hev, e1, map_mul]
  · rw [hev, hev, e2, map_mul, map_mul, map_pow]
  · rw [hev, hev, e3, map_mul]
  · rw [hev, hev, e4, map_mul, map_mul, map_neg, map_pow]
  · rw [hev, hev, e5, map_mul]
  · rw [hev, hev, e6, map_mul, map_mul, map_sub, map_pow]
  · have h := (hFu.map φ).ne_zero
    simp only [map_add, map_mul, map_pow] at h
    exact h
  · rw [hev]
    exact (hD1u.map φ).ne_zero
  · rw [hev]
    exact (hD2u.map φ).ne_zero
  · rw [hev]
    exact (hNmu.map φ).ne_zero
  · have h := (hxu.map φ).ne_zero
    rwa [map_sub] at h
  · exact (hgu.map φ).ne_zero
theorem b12h_spec_pts3 {E : Type*} [Field E] [DecidableEq E] (a b F : E) (W : WeierstrassCurve.Affine E)
    (hW : W = WeierstrassCurve.mk 0 (a * F) 0 (b * F ^ 2) 0) (hF : F ≠ 0) (h2 : (2 : E) ≠ 0)
    (xB gB x2 g2 lT lS : E) (hB : F * gB ^ 2 = xB ^ 3 + a * xB ^ 2 + b * xB) (hg : gB ≠ 0)
    (P : W.Point) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * (xB)) (F ^ 2 * (gB)) h))
    (hT1 : 2 * F * gB * lT = 3 * xB ^ 2 + 2 * a * xB + b)
    (hT2 : x2 = F * lT ^ 2 - a - 2 * xB)
    (hT3 : g2 = -(lT * (x2 - xB) + gB))
    (hT5 : lS * (x2 - xB) = g2 - gB)
    (hT6 : x2 = F * lS ^ 2 - a - xB - x2)
    (hne : x2 - xB ≠ 0) :
    (∃ h, (2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (g2)) h) ∧ (∃ h, (-2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * (x2)) (F ^ 2 * (-g2)) h) ∧ (∃ h, -P = WeierstrassCurve.Affine.Point.some (F * (xB)) (F ^ 2 * (-gB)) h) ∧ (5 : ℤ) • P = 0 ∧ P ≠ 0 := by
  have ha1 : W.a₁ = 0 := by subst hW; rfl
  have ha2 : W.a₂ = a * F := by subst hW; rfl
  have ha3 : W.a₃ = 0 := by subst hW; rfl
  have ha4 : W.a₄ = b * F ^ 2 := by subst hW; rfl
  obtain ⟨h, hPe⟩ := hP
  have h2F : (2 : E) * F ^ 2 * gB ≠ 0 := mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hF)) hg
  have hy : F ^ 2 * gB ≠ W.negY (F * xB) (F ^ 2 * gB) := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, ha1, ha3] at e
    exact h2F (by linear_combination e)
  have hden : F ^ 2 * gB - W.negY (F * xB) (F ^ 2 * gB) ≠ 0 := sub_ne_zero.mpr hy
  have hsl : W.slope (F * xB) (F * xB) (F ^ 2 * gB) (F ^ 2 * gB) = F * lT := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_eq_iff hden]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3, ha4]
    linear_combination (-F ^ 2) * hT1
  have hA : ∃ hA, (2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * g2) hA := by
    rw [two_zsmul, hPe, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
    refine b12hE_some_eq _ ?_ ?_
    · rw [WeierstrassCurve.Affine.addX, hsl, ha1, ha2]
      linear_combination (-F) * hT2
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, hsl]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
      linear_combination (F ^ 2 * lT) * hT2 + (-F ^ 2) * hT3
  have hB : ∃ hB, (-2 : ℤ) • P = WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * (-g2)) hB := by
    obtain ⟨hA', eA⟩ := hA
    have en : (-2 : ℤ) • P = -((2 : ℤ) • P) := by
      exact neg_zsmul P 2
    rw [en, eA, WeierstrassCurve.Affine.Point.neg_some]
    refine b12hE_some_eq _ rfl ?_
    simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
    ring
  have hN : ∃ hN, -P = WeierstrassCurve.Affine.Point.some (F * xB) (F ^ 2 * (-gB)) hN := by
    rw [hPe, WeierstrassCurve.Affine.Point.neg_some]
    refine b12hE_some_eq _ rfl ?_
    simp only [WeierstrassCurve.Affine.negY, ha1, ha3]
    ring
  have hFx : F * xB ≠ F * x2 := fun e => hne (sub_eq_zero.mpr (mul_left_cancel₀ hF e).symm)
  have hC : ∃ hC, P + (2 : ℤ) • P =
      WeierstrassCurve.Affine.Point.some (F * x2) (F ^ 2 * (-g2)) hC := by
    obtain ⟨hA', eA⟩ := hA
    rw [eA, hPe, WeierstrassCurve.Affine.Point.add_of_X_ne hFx]
    have hdiv : (F ^ 2 * gB - F ^ 2 * g2) / (F * xB - F * x2) = F * lS := by
      rw [div_eq_iff (sub_ne_zero.mpr hFx)]
      linear_combination F ^ 2 * hT5
    refine b12hE_some_eq _ ?_ ?_
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2]
      linear_combination (-F) * hT6
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
      simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
      linear_combination (-F ^ 2) * hT5 + (F ^ 2 * lS) * hT6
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
  exact ⟨hA, hB, hN, h5, hP0⟩
theorem b12h_spec_one {K : Type u} [Field K] [DecidableEq K] [DecidableEq (RatFunc K)] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A)
    (a b ap bp l : K) (N Den Wp : K[X]) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0)
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ)
    (Wr : WeierstrassCurve.Affine K) (hWr : Wr = WeierstrassCurve.mk 0 (ap * Fr) 0 (bp * Fr ^ 2) 0)
    (hDρ : Polynomial.eval ρ Den ≠ 0) (hl : l ≠ 0) (xφ gφ : K)
    (hNρ : Polynomial.eval ρ N = xφ * Polynomial.eval ρ Den)
    (hWρ : Polynomial.eval ρ Wp = gφ * l * Polynomial.eval ρ Den ^ 2)
    (P : W.Point) (g : RatFunc K) (hP : (∃ h, P = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N) / algebraMap K[X] (RatFunc K) (Den)))) (F ^ 2 * (g)) h)) (hg : g = (algebraMap K[X] (RatFunc K) (Wp) / (algebraMap K (RatFunc K) (l) * algebraMap K[X] (RatFunc K) (Den) ^ 2)))
    (Pφ : Wr.Point) (hPφ : (∃ h, Pφ = WeierstrassCurve.Affine.Point.some (Fr * (xφ)) (Fr ^ 2 * (gφ)) h)) :
    ((P = 0 ∧ Pφ = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pφ = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h) := by
  have hev : Polynomial.eval ρ (X ^ 3 + C a * X ^ 2 + C b * X) = Fr := by rw [hFr, b12hE_evf]
  have hD1 : ev (j Den) ≠ 0 := by
    rw [hevj]; exact hDρ
  have hD2 : ev (j (C l * Den ^ 2)) ≠ 0 := by
    rw [hevj, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact mul_ne_zero hl (pow_ne_zero _ hDρ)
  obtain ⟨w1, hw1⟩ := (hunit _ hD1).exists_right_inv
  obtain ⟨w2, hw2⟩ := (hunit _ hD2).exists_right_inv
  have hιw1 : ι w1 = (algebraMap K[X] (RatFunc K) Den)⁻¹ := by
    have h : ι (j Den) * ι w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj]
  have hevw1 : ev w1 = (Polynomial.eval ρ Den)⁻¹ := by
    have h : ev (j Den) * ev w1 = 1 := by rw [← map_mul, hw1, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hevj]
  have hιw2 : ι w2 = (algebraMap K (RatFunc K) l * algebraMap K[X] (RatFunc K) Den ^ 2)⁻¹ := by
    have h : ι (j (C l * Den ^ 2)) * ι w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hιj, map_mul, map_pow, b12hE_algC]
  have hevw2 : ev w2 = (l * Polynomial.eval ρ Den ^ 2)⁻¹ := by
    have h : ev (j (C l * Den ^ 2)) * ev w2 = 1 := by rw [← map_mul, hw2, map_one]
    rw [eq_inv_of_mul_eq_one_right h, hevj, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C]
  subst hg
  obtain ⟨h1, rfl⟩ := hP
  obtain ⟨hb1, rfl⟩ := hPφ
  refine Or.inr ⟨j ((X ^ 3 + C a * X ^ 2 + C b * X) * N) * w1,
      j ((X ^ 3 + C a * X ^ 2 + C b * X) ^ 2 * Wp) * w2,
    b12hE_some_eq _ ?_ ?_, b12hE_some_eq _ ?_ ?_⟩
  · rw [map_mul, hιw1, hιj, map_mul, ← hF, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hιw2, hιj, map_mul, map_pow, ← hF, div_eq_mul_inv, mul_assoc]
  · rw [map_mul, hevw1, hevj, Polynomial.eval_mul, hev, hNρ]
    rw [← mul_assoc Fr xφ, mul_inv_cancel_right₀ hDρ]
  · rw [map_mul, hevw2, hevj, Polynomial.eval_mul, Polynomial.eval_pow, hev, hWρ]
    rw [mul_assoc gφ l, ← mul_assoc (Fr ^ 2) gφ, mul_inv_cancel_right₀ (mul_ne_zero hl (pow_ne_zero 2 hDρ))]
theorem b12h_spec_val3 {K : Type u} [Field K] [DecidableEq K] [DecidableEq (RatFunc K)] (ρ : K) (L : Type u) [CommRing L] (j : K[X] →+* L) (ι : L →+* RatFunc K) (ev : L →+* K)
    (hιj : ∀ A : K[X], ι (j A) = algebraMap K[X] (RatFunc K) A)
    (hevj : ∀ A : K[X], ev (j A) = A.eval ρ) (hunit : ∀ o : L, ev o ≠ 0 → IsUnit o)
    (hrep : ∀ o : L, ∃ A B : K[X], B.eval ρ ≠ 0 ∧ o * j B = j A)
    (a b ap bp : K) (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0)
    (Fr : K) (hFr : Fr = ρ ^ 3 + a * ρ ^ 2 + b * ρ) (hFr0 : Fr ≠ 0)
    (Wr : WeierstrassCurve.Affine K) (hWr : Wr = WeierstrassCurve.mk 0 (ap * Fr) 0 (bp * Fr ^ 2) 0)
    (xB gB x2 g2 : K) (Pb : Wr.Point) (hPb : (∃ h, Pb = WeierstrassCurve.Affine.Point.some (Fr * (xB)) (Fr ^ 2 * (gB)) h)) (h2P : (∃ h, (2 : ℤ) • Pb = WeierstrassCurve.Affine.Point.some (Fr * (x2)) (Fr ^ 2 * (g2)) h))
    (h5 : (5 : ℤ) • Pb = 0) (Q : W.Point) (R g : RatFunc K) (hQ : (∃ h, Q = WeierstrassCurve.Affine.Point.some (F * (R)) (F ^ 2 * (g)) h)) (j0 : ℤ)
    (hrel : ((Q = 0 ∧ j0 • Pb = 0) ∨ ∃ u v : L, (∃ h, Q = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, j0 • Pb = WeierstrassCurve.Affine.Point.some (ev u) (ev v) h)) :
    ((j0 % 5 = 1 ∨ j0 % 5 = 4) → Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = xB * Polynomial.eval ρ (RatFunc.denom R)) ∧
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
  have hc := b12hE_core ρ L j ι ev hιj hevj hrep a b F hF Fr hFr hFr0 u R
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases hm with hm | hm
    · rw [hm, one_zsmul] at hred
      exact hc xB hιu (hX Pb xB gB hPb (Or.inl ⟨hv, hred.symm.trans ev'⟩))
    · have h5' := h5
      rw [show (5 : ℤ) = 4 + 1 by norm_num, add_zsmul, one_zsmul] at h5'
      rw [hm, eq_neg_of_add_eq_zero_left h5'] at hred
      exact hc xB hιu (hX Pb xB gB hPb (Or.inr ⟨hv, hred.symm.trans ev'⟩))
  · rcases hm with hm | hm
    · rw [hm] at hred
      exact hc x2 hιu (hX _ x2 g2 h2P (Or.inl ⟨hv, hred.symm.trans ev'⟩))
    · have h5' := h5
      rw [show (5 : ℤ) = 3 + 2 by norm_num, add_zsmul] at h5'
      rw [hm, eq_neg_of_add_eq_zero_left h5'] at hred
      exact hc x2 hιu (hX _ x2 g2 h2P (Or.inr ⟨hv, hred.symm.trans ev'⟩))
end
theorem b12h_exdiv {S : Type*} [CommRing S] (e : S) (he : IsUnit e) (E : S) : ∃ x : S, e * x = E := by
  obtain ⟨w, rfl⟩ := he
  exact ⟨↑w⁻¹ * E, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
theorem b12h_Dp_ex {K : Type*} [Field K] (W : WeierstrassCurve.Affine (RatFunc K)) (F : RatFunc K) :
    ∃ Dp : W.Point → ℕ, Dp 0 = 0 ∧ ∀ u v h, Dp (WeierstrassCurve.Affine.Point.some u v h) =
      max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree :=
  ⟨fun P => match P with
    | .zero => 0
    | .some u _ _ => max (RatFunc.num (u / F)).natDegree (RatFunc.denom (u / F)).natDegree,
    rfl, fun _ _ _ => rfl⟩
theorem b12h_chain_rel {G Gb : Type*} [AddCommGroup G] [AddCommGroup Gb] (REL : G → Gb → Prop)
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
  refine b12h_chain (fun v => REL (v.1 • P0 + v.2 • P1) (v.1 • Pb0 + v.2 • Pb1)) ?_ ?_ ?_ ?_ ?_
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
theorem b12h_spec_chain3 {G Gb : Type*} [AddCommGroup G] [AddCommGroup Gb] (REL : G → Gb → Prop)
    (hneg : ∀ P Pb, REL P Pb → REL (-P) (-Pb))
    (hadd : ∀ P Pb P' Pb', REL P Pb → REL P' Pb' → Pb ≠ 0 → Pb' ≠ 0 → Pb ≠ Pb' → Pb ≠ -Pb' →
      REL (P + P') (Pb + Pb'))
    (P1 P2 : G) (Pb : Gb) (hPb : Pb ≠ 0) (h5 : (5 : ℤ) • Pb = 0) (hr1 : REL P1 Pb)
    (hr2 : REL P2 (-Pb)) (hr3 : REL (P1 - P2) ((2 : ℤ) • Pb)) :
    ∀ v : ℤ × ℤ, (v.1 - v.2) % 5 ≠ 0 → REL (v.1 • P1 + v.2 • P2) ((v.1 - v.2) • Pb) := by
  refine b12h_chain3 (fun v => REL (v.1 • P1 + v.2 • P2) ((v.1 - v.2) • Pb)) ?_ ?_ ?_ ?_ ?_
  · show REL ((1 : ℤ) • P1 + (0 : ℤ) • P2) (((1 : ℤ) - 0) • Pb)
    rw [one_zsmul, zero_zsmul, add_zero, sub_zero, one_zsmul]
    exact hr1
  · show REL ((0 : ℤ) • P1 + (1 : ℤ) • P2) (((0 : ℤ) - 1) • Pb)
    rw [one_zsmul, zero_zsmul, zero_add, zero_sub, neg_zsmul, one_zsmul]
    exact hr2
  · show REL ((1 : ℤ) • P1 + (-1 : ℤ) • P2) (((1 : ℤ) - (-1)) • Pb)
    rw [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, show ((1 : ℤ) - (-1)) = 2 by norm_num]
    exact hr3
  · intro v hv
    have e1 : (-v).1 • P1 + (-v).2 • P2 = -(v.1 • P1 + v.2 • P2) := by
      rw [Prod.fst_neg, Prod.snd_neg, neg_zsmul, neg_zsmul]; abel
    have e2 : ((-v).1 - (-v).2) • Pb = -((v.1 - v.2) • Pb) := by
      rw [← neg_zsmul, Prod.fst_neg, Prod.snd_neg]
      congr 1
      ring
    show REL ((-v).1 • P1 + (-v).2 • P2) (((-v).1 - (-v).2) • Pb)
    rw [e1, e2]
    exact hneg _ _ hv
  · intro v w hv hw hjv hjw
    obtain ⟨n1, n2, n3, n4⟩ := b12h_ord5 Pb hPb h5 _ _ hjv hjw
    have e1 : (v + w).1 • P1 + (v + w).2 • P2 = (v.1 • P1 + v.2 • P2) + (w.1 • P1 + w.2 • P2) := by
      rw [Prod.fst_add, Prod.snd_add, add_zsmul, add_zsmul]; abel
    have e2 : ((v + w).1 - (v + w).2) • Pb = (v.1 - v.2) • Pb + (w.1 - w.2) • Pb := by
      rw [← add_zsmul, Prod.fst_add, Prod.snd_add]
      congr 1
      ring
    show REL ((v + w).1 • P1 + (v + w).2 • P2) (((v + w).1 - (v + w).2) • Pb)
    rw [e1, e2]
    exact hadd _ _ _ _ hv hw n1 n2 n3 n4
theorem b12h_spec_at {K : Type u} [Field K] [DecidableEq K] [DecidableEq (RatFunc K)] (a b ap bp l1 l2 : K)
    (F : RatFunc K) (hF : F = algebraMap K[X] (RatFunc K) (X ^ 3 + C a * X ^ 2 + C b * X))
    (W : WeierstrassCurve.Affine (RatFunc K)) (hW : W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) ap * F) 0
      (algebraMap K (RatFunc K) bp * F ^ 2) 0) (h2 : (2 : K) ≠ 0) (hb : bp ≠ 0) (hab : ap ^ 2 - 4 * bp ≠ 0)
    (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l1 - l2 ≠ 0) (N1 D1 W1 N2 D2 W2 Zm Nm Wm : K[X])
    (P1 P2 : W.Point) (hP1 : (∃ h, P1 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N1) / algebraMap K[X] (RatFunc K) (D1)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (W1) / (algebraMap K (RatFunc K) (l1) * algebraMap K[X] (RatFunc K) (D1) ^ 2)))) h))
    (hP2 : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (N2) / algebraMap K[X] (RatFunc K) (D2)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (W2) / (algebraMap K (RatFunc K) (l2) * algebraMap K[X] (RatFunc K) (D2) ^ 2)))) h))
    (hPm : (∃ h, P1 - P2 = WeierstrassCurve.Affine.Point.some (F * ((algebraMap K[X] (RatFunc K) (Zm) / algebraMap K[X] (RatFunc K) (Nm)))) (F ^ 2 * ((algebraMap K[X] (RatFunc K) (Wm) / (algebraMap K (RatFunc K) ((l1 - l2)) * algebraMap K[X] (RatFunc K) (Nm) ^ 2)))) h))
    (ρ xB gB x2 g2 lT lS : K)
    (hB : (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * gB ^ 2 = xB ^ 3 + ap * xB ^ 2 + bp * xB)
    (hT1 : 2 * (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * gB * lT = 3 * xB ^ 2 + 2 * ap * xB + bp)
    (hT2 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lT ^ 2 - ap - 2 * xB)
    (hT3 : g2 = -(lT * (x2 - xB) + gB))
    (hT5 : lS * (x2 - xB) = g2 - gB)
    (hT6 : x2 = (ρ ^ 3 + a * ρ ^ 2 + b * ρ) * lS ^ 2 - ap - xB - x2)
    (e1 : Polynomial.eval ρ N1 = xB * Polynomial.eval ρ D1)
    (e2 : Polynomial.eval ρ W1 = gB * l1 * Polynomial.eval ρ D1 ^ 2)
    (e3 : Polynomial.eval ρ N2 = xB * Polynomial.eval ρ D2)
    (e4 : Polynomial.eval ρ W2 = -gB * l2 * Polynomial.eval ρ D2 ^ 2)
    (e5 : Polynomial.eval ρ Zm = x2 * Polynomial.eval ρ Nm)
    (e6 : Polynomial.eval ρ Wm = g2 * (l1 - l2) * Polynomial.eval ρ Nm ^ 2)
    (hFr0 : ρ ^ 3 + a * ρ ^ 2 + b * ρ ≠ 0) (hD1ρ : Polynomial.eval ρ D1 ≠ 0) (hD2ρ : Polynomial.eval ρ D2 ≠ 0)
    (hNmρ : Polynomial.eval ρ Nm ≠ 0) (hne : x2 - xB ≠ 0) (hgB : gB ≠ 0)
    (Q : W.Point) (R g : RatFunc K) (hQ : (∃ h, Q = WeierstrassCurve.Affine.Point.some (F * (R)) (F ^ 2 * (g)) h)) (w0 : ℤ × ℤ) (hQv : Q = w0.1 • P1 + w0.2 • P2)
    (hj : (w0.1 - w0.2) % 5 ≠ 0) :
    (((w0.1 - w0.2) % 5 = 1 ∨ (w0.1 - w0.2) % 5 = 4) → Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = xB * Polynomial.eval ρ (RatFunc.denom R)) ∧
    (((w0.1 - w0.2) % 5 = 2 ∨ (w0.1 - w0.2) % 5 = 3) → Polynomial.eval ρ (RatFunc.denom R) ≠ 0 ∧
      Polynomial.eval ρ (RatFunc.num R) = x2 * Polynomial.eval ρ (RatFunc.denom R)) := by
  obtain ⟨Ls, _, js, ιs, evs, hιjs, hevjs, hunits, hreps⟩ := b12h_Ls_exists ρ
  obtain ⟨Fr, hFr⟩ : ∃ y : K, y = ρ ^ 3 + a * ρ ^ 2 + b * ρ := ⟨_, rfl⟩
  obtain ⟨Wr, hWr⟩ : ∃ W : WeierstrassCurve.Affine K,
      W = WeierstrassCurve.mk 0 (ap * Fr) 0 (bp * Fr ^ 2) 0 := ⟨_, rfl⟩
  have hFr0' : Fr ≠ 0 := by rw [hFr]; exact hFr0
  have hBr : Fr * gB ^ 2 = xB ^ 3 + ap * xB ^ 2 + bp * xB := by rw [hFr]; exact hB
  obtain ⟨Pb, hPb⟩ := b12h_twE_mk ap bp Fr Wr hWr h2 hb hab hFr0' xB gB hBr
  obtain ⟨h2P, -, -, h5P, hPbne⟩ := b12h_spec_pts3 ap bp Fr Wr hWr hFr0' h2 xB gB x2 g2 lT lS hBr hgB Pb hPb
    (by rw [hFr]; exact hT1) (by rw [hFr]; exact hT2) hT3 hT5 (by rw [hFr]; exact hT6) hne
  obtain ⟨a2s, a4s, ha2s, ha4s, hb2s, hb4s⟩ := b12h_spec_curve3 ρ Ls js ιs evs hιjs hevjs hunits hreps
    a b ap bp F hF Fr hFr
  have hFne : F ≠ 0 := b12h_F_ne a b F hF
  have hr1 := b12h_spec_one ρ Ls js ιs evs hιjs hevjs hunits hreps a b ap bp l1 N1 D1 W1 F hF W hW Fr hFr Wr
    hWr hD1ρ hl1 xB gB e1 e2 P1 _ hP1 rfl Pb hPb
  have e4' : Polynomial.eval ρ (-W2) = gB * l2 * Polynomial.eval ρ D2 ^ 2 := by
    rw [Polynomial.eval_neg, e4]; ring
  have hP2n := b12h_tw_neg3 ap bp F hFne W hW P2 _ _ hP2
  have hr2n := b12h_spec_one ρ Ls js ιs evs hιjs hevjs hunits hreps a b ap bp l2 N2 D2 (-W2) F hF W hW Fr hFr Wr
    hWr hD2ρ hl2 xB gB e3 e4' (-P2) _ hP2n (by rw [map_neg, neg_div]) Pb hPb
  have hr3 := b12h_spec_one ρ Ls js ιs evs hιjs hevjs hunits hreps a b ap bp (l1 - l2) Zm Nm Wm F hF W hW Fr
    hFr Wr hWr hNmρ hl3 x2 g2 e5 e6 (P1 - P2) _ hPm rfl ((2 : ℤ) • Pb) h2P
  have hnegs := b12h_rel_neg ιs evs a2s a4s W _ _ hW ha2s ha4s Wr _ _ hWr hb2s hb4s
  have hadds := b12h_rel_add ιs evs hunits a2s a4s W _ _ hW ha2s ha4s Wr _ _ hWr hb2s hb4s
  have hr2 := hnegs _ _ hr2n
  rw [neg_neg] at hr2
  have hrs := b12h_spec_chain3 (fun (P : W.Point) (Pb : Wr.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : Ls, (∃ h, P = WeierstrassCurve.Affine.Point.some (ιs u) (ιs v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (evs u) (evs v) h))
    hnegs hadds P1 P2 Pb hPbne h5P hr1 hr2 hr3 w0 hj
  have hrs' : ((Q = 0 ∧ (w0.1 - w0.2) • Pb = 0) ∨ ∃ u v : Ls, (∃ h, Q = WeierstrassCurve.Affine.Point.some (ιs u) (ιs v) h) ∧ ∃ h, (w0.1 - w0.2) • Pb = WeierstrassCurve.Affine.Point.some (evs u) (evs v) h) := by
    rw [hQv]
    exact hrs
  exact b12h_spec_val3 ρ Ls js ιs evs hιjs hevjs hunits hreps a b ap bp F hF W hW Fr hFr hFr0' Wr hWr
    xB gB x2 g2 Pb hPb h2P h5P Q R g hQ _ hrs'
set_option maxHeartbeats 8000000 in
theorem b12h_core3 (hS3 : H1) (hInf : H2) {O : Type} [CommRing O] [IsDomain O] [CharZero O] {K : Type} [Field K] [CharZero K]
    (φ : O →+* K) (hφ : Function.Injective φ) (p : ℕ) [Fact p.Prime] (hloc : ∀ x : O, IsUnit x ∨ (p : O) ∣ x) (hnu : ¬ IsUnit (p : O))
    (hsep : ∀ x : O, x ≠ 0 → ∃ n : ℕ, ¬ (p : O) ^ (n + 1) ∣ x) (hp : 13 ≤ p) (hfrac : ∀ x : K, ∃ a b : O, b ≠ 0 ∧ x * φ b = φ a)
    (h2 : IsUnit (2 : O))
    (a b c t ap bp cp tp gt l1 l2 gB5 lT5 g25 lS5 gBp lTp g2p lSp : O)
    (N1 D1 W1 U1 V1 N2 D2 W2 U2 V2 Zp Np Zm Nm Wm : O[X])
    (hbu : IsUnit bp) (habu : IsUnit (ap ^ 2 - 4 * bp)) (hl1u : IsUnit l1) (hl2u : IsUnit l2)
    (hl3u : IsUnit (l1 - l2))
    (hgam : gt ^ 2 - gt + 4 = 0) (hl12 : 2 * l1 = gt * l2)
    (hW1 : W1 = derivative N1 * D1 - N1 * derivative D1) (hW2 : W2 = derivative N2 * D2 - N2 * derivative D2)
    (hWm : Wm = derivative Zm * Nm - Zm * derivative Nm)
    (hD1a : (X ^ 3 + C a * X ^ 2 + C b * X) * W1 ^ 2 = C l1 ^ 2 * D1 * (N1 ^ 3 + C ap * N1 ^ 2 * D1 + C bp * N1 * D1 ^ 2)) (hD1b : (X ^ 3 + C a * X ^ 2 + C b * X) * W2 ^ 2 = C l2 ^ 2 * D2 * (N2 ^ 3 + C ap * N2 ^ 2 * D2 + C bp * N2 * D2 ^ 2))
    (hD2a : U1 * N1 + V1 * D1 = 1) (hD2b : U2 * N2 + V2 * D2 = 1)
    (hD6p : Np * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * W2 * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Zp * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2))
    (hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1 * (-W2) * D1 ^ 2 - C l2 * W1 * D2 ^ 2) ^ 2 - C l1 ^ 2 * C l2 ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Zm * (C l1 ^ 2 * C l2 ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2))
    (hlead : (N1.natDegree ≤ 2 ∧ N1.coeff 2 * l1 ^ 2 = 1 ∧ D1.natDegree ≤ 1 ∧ D1.coeff 1 = 1 ∧ N2.natDegree ≤ 2 ∧ N2.coeff 2 * l2 ^ 2 = 1 ∧ D2.natDegree ≤ 1 ∧ D2.coeff 1 = 1 ∧ Zp.natDegree ≤ 5 ∧ Np.natDegree ≤ 4 ∧ Np.coeff 4 = 1 ∧ Zm.natDegree ≤ 3 ∧ Nm.natDegree ≤ 2 ∧ Nm.coeff 2 = 1))
    (hMu : IsUnit (Polynomial.eval 0 N2 * Polynomial.eval 0 D1 - Polynomial.eval 0 N1 * Polynomial.eval 0 D2))
    (hS5_1 : ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 ^ 2 = (-cp) ^ 3 + ap * (-cp) ^ 2 + bp * (-cp))
    (hS5_2 : 2 * ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * gB5 * lT5 = 3 * (-cp) ^ 2 + 2 * ap * (-cp) + bp)
    (hS5_3 : (tp - cp) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lT5 ^ 2 - ap - 2 * (-cp))
    (hS5_4 : g25 = -(lT5 * ((tp - cp) - (-cp)) + gB5))
    (hS5_5 : lS5 * ((tp - cp) - (-cp)) = g25 - gB5)
    (hS5_6 : (tp - cp) = ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c)) * lS5 ^ 2 - ap - (-cp) - (tp - cp))
    (hS5_7 : Polynomial.eval (-c) N1 = (-cp) * Polynomial.eval (-c) D1)
    (hS5_8 : Polynomial.eval (-c) W1 = gB5 * l1 * Polynomial.eval (-c) D1 ^ 2)
    (hS5_9 : Polynomial.eval (-c) N2 = (-cp) * Polynomial.eval (-c) D2)
    (hS5_10 : Polynomial.eval (-c) W2 = -gB5 * l2 * Polynomial.eval (-c) D2 ^ 2)
    (hS5_11 : Polynomial.eval (-c) Zm = (tp - cp) * Polynomial.eval (-c) Nm)
    (hS5_12 : Polynomial.eval (-c) Wm = g25 * (l1 - l2) * Polynomial.eval (-c) Nm ^ 2)
    (hSp_1 : ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp ^ 2 = (tp - cp) ^ 3 + ap * (tp - cp) ^ 2 + bp * (tp - cp))
    (hSp_2 : 2 * ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * gBp * lTp = 3 * (tp - cp) ^ 2 + 2 * ap * (tp - cp) + bp)
    (hSp_3 : (-cp) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lTp ^ 2 - ap - 2 * (tp - cp))
    (hSp_4 : g2p = -(lTp * ((-cp) - (tp - cp)) + gBp))
    (hSp_5 : lSp * ((-cp) - (tp - cp)) = g2p - gBp)
    (hSp_6 : (-cp) = ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c)) * lSp ^ 2 - ap - (tp - cp) - (-cp))
    (hSp_7 : Polynomial.eval (t - c) N1 = (tp - cp) * Polynomial.eval (t - c) D1)
    (hSp_8 : Polynomial.eval (t - c) W1 = gBp * l1 * Polynomial.eval (t - c) D1 ^ 2)
    (hSp_9 : Polynomial.eval (t - c) N2 = (tp - cp) * Polynomial.eval (t - c) D2)
    (hSp_10 : Polynomial.eval (t - c) W2 = -gBp * l2 * Polynomial.eval (t - c) D2 ^ 2)
    (hSp_11 : Polynomial.eval (t - c) Zm = (-cp) * Polynomial.eval (t - c) Nm)
    (hSp_12 : Polynomial.eval (t - c) Wm = g2p * (l1 - l2) * Polynomial.eval (t - c) Nm ^ 2)
    (hf5 : IsUnit ((-c) ^ 3 + a * (-c) ^ 2 + b * (-c))) (hd15 : IsUnit (Polynomial.eval (-c) D1))
    (hd25 : IsUnit (Polynomial.eval (-c) D2)) (hnm5 : IsUnit (Polynomial.eval (-c) Nm))
    (hx5 : IsUnit ((tp - cp) - (-cp))) (hg5 : IsUnit gB5)
    (hfp : IsUnit ((t - c) ^ 3 + a * (t - c) ^ 2 + b * (t - c))) (hd1p : IsUnit (Polynomial.eval (t - c) D1))
    (hd2p : IsUnit (Polynomial.eval (t - c) D2)) (hnmp : IsUnit (Polynomial.eval (t - c) Nm))
    (hxp : IsUnit ((-cp) - (tp - cp))) (hgp : IsUnit gBp)
    (m0 n0 : ℤ) (hmn : 2 * m0 ^ 2 + m0 * n0 + 2 * n0 ^ 2 = (p : ℤ)) (la : O)
    (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hpla : (p : O) ∣ la) :
    ∃ AL BL : O[X], (AL.natDegree ≤ p ∧ IsUnit (AL.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ AL.coeff i) ∧ BL.natDegree ≤ p - 1 ∧ IsUnit (BL.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ BL.coeff i)) ∧ (derivative AL * BL - AL * derivative BL) ^ 2 * (X ^ 3 + C a * X ^ 2 + C b * X) = C (la ^ 2) * AL * BL * (AL ^ 2 + C ap * AL * BL + C bp * BL ^ 2) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) →
        AL.eval (-c) = (-cp) * BL.eval (-c) ∧ AL.eval (t - c) = (tp - cp) * BL.eval (t - c)) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) →
        AL.eval (-c) = (tp - cp) * BL.eval (-c) ∧ AL.eval (t - c) = (-cp) * BL.eval (t - c)) := by
  classical
  obtain ⟨κ, _, red, hker⟩ := b12h_resfield p hloc hnu
  obtain ⟨hN1d, hN1c, hD1d, hD1c, hN2d, hN2c, hD2d, hD2c, hZpd, hNpd, hNpc, hZmd, hNmd, hNmc⟩ := hlead
  obtain ⟨hK2, hKb, hKab, hKl1, hKl2, hKl3, hKgam, hKl12⟩ :=
    b12h_dataF_s φ ap bp gt l1 l2 h2 hbu habu hl1u hl2u hl3u hgam hl12
  obtain ⟨hk2, hkb, hkab, hkl1, hkl2, -, -, -⟩ :=
    b12h_dataF_s red ap bp gt l1 l2 h2 hbu habu hl1u hl2u hl3u hgam hl12
  obtain ⟨hKD1a, hKcop1, hKN1d, hKD1d, hKD10, hKlc1, hKDlc1, hKW1d, hKW1lc⟩ :=
    b12h_dataF_phi φ a b ap bp l1 N1 D1 W1 U1 V1 hW1 hD1a hD2a hN1d hN1c hD1d hD1c
  obtain ⟨hKD1b, hKcop2, hKN2d, hKD2d, hKD20, hKlc2, hKDlc2, hKW2d, hKW2lc⟩ :=
    b12h_dataF_phi φ a b ap bp l2 N2 D2 W2 U2 V2 hW2 hD1b hD2b hN2d hN2c hD2d hD2c
  obtain ⟨hkD1a, hkcop1, hkN1d, hkD1d, hkD10, -, -, -, -⟩ :=
    b12h_dataF_phi red a b ap bp l1 N1 D1 W1 U1 V1 hW1 hD1a hD2a hN1d hN1c hD1d hD1c
  obtain ⟨hkD1b, hkcop2, hkN2d, hkD2d, hkD20, -, -, -, -⟩ :=
    b12h_dataF_phi red a b ap bp l2 N2 D2 W2 U2 V2 hW2 hD1b hD2b hN2d hN2c hD2d hD2c
  obtain ⟨hKD6p, hKZp, hKNp, hKNp0⟩ := b12h_dataF_D6 φ a b ap bp l1 l2 N1 D1 W1 N2 D2 W2 Zp Np hD6p 5 4
    hZpd hNpd hNpc
  obtain ⟨hKD6m, hKZm, hKNm, hKNm0⟩ := b12h_dataF_D6 φ a b ap bp l1 l2 N1 D1 W1 N2 D2 (-W2) Zm Nm hD6m 3 2
    hZmd hNmd hNmc
  have hKM := b12h_dataF_M φ N1 D1 N2 D2 hMu
  have hkM := b12h_dataF_M red N1 D1 N2 D2 hMu
  have hKW1 := b12h_dataF_W φ N1 D1 W1 hW1
  have hKW2 := b12h_dataF_W φ N2 D2 W2 hW2
  have hKWm := b12h_dataF_W φ Zm Nm Wm hWm
  obtain ⟨FQ, hFQ⟩ : ∃ F : RatFunc K, F = algebraMap K[X] (RatFunc K) (X ^ 3 + C (φ a) * X ^ 2 + C (φ b) * X) := ⟨_, rfl⟩
  obtain ⟨WQ, hWQ⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc K),
      W = WeierstrassCurve.mk 0 (algebraMap K (RatFunc K) (φ ap) * FQ) 0 (algebraMap K (RatFunc K) (φ bp) * FQ ^ 2) 0 := ⟨_, rfl⟩
  obtain ⟨Fb, hFb⟩ : ∃ F : RatFunc κ, F = algebraMap κ[X] (RatFunc κ) (X ^ 3 + C (red a) * X ^ 2 + C (red b) * X) := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ W : WeierstrassCurve.Affine (RatFunc κ),
      W = WeierstrassCurve.mk 0 (algebraMap κ (RatFunc κ) (red ap) * Fb) 0 (algebraMap κ (RatFunc κ) (red bp) * Fb ^ 2) 0 := ⟨_, rfl⟩
  have hFQ0 := b12h_F_ne (φ a) (φ b) FQ hFQ
  have hFb0 := b12h_F_ne (red a) (red b) Fb hFb
  obtain ⟨P1, hP1⟩ := b12h_point (φ a) (φ b) (φ ap) (φ bp) (φ l1) FQ hFQ WQ hWQ hK2 hKb hKab
    (N1.map φ) (D1.map φ) (W1.map φ) hKD1a hKD10 hKl1
  obtain ⟨P2, hP2⟩ := b12h_point (φ a) (φ b) (φ ap) (φ bp) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab
    (N2.map φ) (D2.map φ) (W2.map φ) hKD1b hKD20 hKl2
  obtain ⟨Pb1, hPb1⟩ := b12h_point (red a) (red b) (red ap) (red bp) (red l1) Fb hFb Wb hWb hk2 hkb hkab
    (N1.map red) (D1.map red) (W1.map red) hkD1a hkD10 hkl1
  obtain ⟨Pb2, hPb2⟩ := b12h_point (red a) (red b) (red ap) (red bp) (red l2) Fb hFb Wb hWb hk2 hkb hkab
    (N2.map red) (D2.map red) (W2.map red) hkD1b hkD20 hkl2
  obtain ⟨Dp, hDp0, hDps⟩ := b12h_Dp_ex WQ FQ
  obtain ⟨Dpb, hDpb0, hDpbs⟩ := b12h_Dp_ex Wb Fb
  have h1Q := b12h_P_height FQ hFQ0 WQ (N1.map φ) (D1.map φ) hKcop1 hKN1d hKD1d Dp hDps P1 _ hP1
  have h2Q := b12h_P_height FQ hFQ0 WQ (N2.map φ) (D2.map φ) hKcop2 hKN2d hKD2d Dp hDps P2 _ hP2
  have hxpl := b12h_pm_x (φ a) (φ b) (φ ap) (φ bp) (φ l1) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab
    (N1.map φ) (D1.map φ) (W1.map φ) (N2.map φ) (D2.map φ) (W2.map φ) (Zp.map φ) (Np.map φ)
    hKl1 hKl2 hKD10 hKD20 hKM hKNp0 hKD6p P1 P2 _ hP1 hP2 rfl
  have hP2n := b12h_tw_neg3 (φ ap) (φ bp) FQ hFQ0 WQ hWQ P2 _ _ hP2
  have hxmn := b12h_pm_x (φ a) (φ b) (φ ap) (φ bp) (φ l1) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab
    (N1.map φ) (D1.map φ) (W1.map φ) (N2.map φ) (D2.map φ) ((-W2).map φ) (Zm.map φ) (Nm.map φ)
    hKl1 hKl2 hKD10 hKD20 hKM hKNm0 hKD6m P1 (-P2) _ hP1 hP2n (by rw [Polynomial.map_neg, map_neg, neg_div])
  have hpmQ : Dp (P1 + P2) ≤ 5 := b12h_ht_bound (φ ap) (φ bp) FQ hFQ0 WQ hWQ Dp hDp0 hDps (P1 + P2)
    (Zp.map φ) (Np.map φ) hKNp0 5 hKZp (hKNp.trans (by norm_num)) hxpl
  have hmmQ : Dp (P1 - P2) ≤ 3 := by
    rw [sub_eq_add_neg]
    exact b12h_ht_bound (φ ap) (φ bp) FQ hFQ0 WQ hWQ Dp hDp0 hDps (P1 + -P2)
      (Zm.map φ) (Nm.map φ) hKNm0 3 hKZm (hKNm.trans (by norm_num)) hxmn
  obtain ⟨hQinj, hQht⟩ := hS3 _ (φ ap) (φ bp) FQ hFQ0 WQ hWQ hK2 hKb hKab Dp hDp0 hDps P1 P2 h1Q h2Q
    hpmQ hmmQ
  obtain ⟨L, _, j, ι, rd, hιj, hrdj, hunit, hrep⟩ := b12h_Lr_exists φ hφ red
  obtain ⟨a2, a4, ha2, ha4, hb2, hb4⟩ := b12h_red_curve3 φ hφ red L j ι rd hιj hrdj hunit hrep a b ap bp
    FQ hFQ Fb hFb
  have hr1 := b12h_red_one φ hφ red L j ι rd hιj hrdj hunit hrep l1 N1 D1 W1 hkD10 hkl1 a b ap bp
    FQ hFQ WQ hWQ Fb hFb Wb hWb P1 Pb1 hP1 hPb1
  have hr2 := b12h_red_one φ hφ red L j ι rd hιj hrdj hunit hrep l2 N2 D2 W2 hkD20 hkl2 a b ap bp
    FQ hFQ WQ hWQ Fb hFb Wb hWb P2 Pb2 hP2 hPb2
  have hneg := b12h_rel_neg ι rd a2 a4 WQ _ _ hWQ ha2 ha4 Wb _ _ hWb hb2 hb4
  have hadd := b12h_rel_add ι rd hunit a2 a4 WQ _ _ hWQ ha2 ha4 Wb _ _ hWb hb2 hb4
  have hDle := b12h_red_Dp3 φ hφ red p hloc hnu hsep hfrac hker L j ι rd hιj hrdj hunit hrep a b ap bp
    FQ hFQ WQ hWQ Fb hFb Wb hWb Dp hDp0 hDps Dpb hDpb0 hDpbs
  have h1b := b12h_P_height Fb hFb0 Wb (N1.map red) (D1.map red) hkcop1 hkN1d hkD1d Dpb hDpbs Pb1 _ hPb1
  have h2b := b12h_P_height Fb hFb0 Wb (N2.map red) (D2.map red) hkcop2 hkN2d hkD2d Dpb hDpbs Pb2 _ hPb2
  have hb1ne : Pb1 ≠ 0 := by
    intro h; rw [h, hDpb0] at h1b; exact absurd h1b (by norm_num)
  have hb2ne : Pb2 ≠ 0 := by
    intro h; rw [h, hDpb0] at h2b; exact absurd h2b (by norm_num)
  obtain ⟨hne1, hne2⟩ := b12h_ne_pts (red ap) (red bp) Fb hFb0 Wb hWb Pb1 Pb2 (N1.map red) (D1.map red)
    (N2.map red) (D2.map red) _ _ hkD10 hkD20 hkM hPb1 hPb2
  have hrp := hadd P1 Pb1 P2 Pb2 hr1 hr2 hb1ne hb2ne hne1 hne2
  have hrm := hadd P1 Pb1 (-P2) (-Pb2) hr1 (hneg P2 Pb2 hr2) hb1ne (neg_ne_zero.mpr hb2ne) hne2
    (by rw [neg_neg]; exact hne1)
  have hpmb : Dpb (Pb1 + Pb2) ≤ 5 := (hDle _ _ hrp).trans hpmQ
  have hmmb : Dpb (Pb1 - Pb2) ≤ 3 := by
    have e1 : Pb1 - Pb2 = Pb1 + -Pb2 := sub_eq_add_neg _ _
    have e2 : P1 - P2 = P1 + -P2 := sub_eq_add_neg _ _
    rw [e1]
    rw [e2] at hmmQ
    exact (hDle _ _ hrm).trans hmmQ
  obtain ⟨hQbinj, hQbht⟩ := hS3 _ (red ap) (red bp) Fb hFb0 Wb hWb hk2 hkb hkab
    Dpb hDpb0 hDpbs Pb1 Pb2 h1b h2b hpmb hmmb
  have hrel := b12h_chain_rel (fun (P : WQ.Point) (Pb : Wb.Point) => ((P = 0 ∧ Pb = 0) ∨ ∃ u v : L, (∃ h, P = WeierstrassCurve.Affine.Point.some (ι u) (ι v) h) ∧ ∃ h, Pb = WeierstrassCurve.Affine.Point.some (rd u) (rd v) h))
    (Or.inl ⟨rfl, rfl⟩) hneg hadd P1 P2 Pb1 Pb2 hr1 hr2 hQbinj (m0, n0)
  have hv0 : ((m0, n0) : ℤ × ℤ) ≠ 0 := by
    intro h
    have hx0 : m0 = 0 := congrArg Prod.fst h
    have hy0 : n0 = 0 := congrArg Prod.snd h
    have h' : (p : ℤ) = 0 := by rw [← hmn, hx0, hy0]; ring
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h')
  have hQne : (m0, n0).1 • P1 + (m0, n0).2 • P2 ≠ 0 := by
    intro h
    apply hv0
    apply hQinj (m0, n0) 0
    rw [h]
    simp
  obtain ⟨R, g, hRg⟩ := b12h_tw_exists3 (φ ap) (φ bp) FQ hFQ0 WQ hWQ _ hQne
  have hRg' := hRg
  have hRht := hQht (m0, n0) R g hRg
  dsimp only at hRht
  have hRp : max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree = p := by
    have h1 : ((max (RatFunc.num R).natDegree (RatFunc.denom R).natDegree : ℕ) : ℤ) = (p : ℤ) := by
      rw [hRht, hmn]
    exact_mod_cast h1
  obtain ⟨d, hd⟩ := b12h_deriv_exists (K := K)
  have hbase1 := b12h_dgl_base (φ l1) hKl1 (N1.map φ) (D1.map φ) (W1.map φ) hKD10 hKW1 d hd
  have hbase2 := b12h_dgl_base (φ l2) hKl2 (N2.map φ) (D2.map φ) (W2.map φ) hKD20 hKW2 d hd
  have hdx := b12h_dx_chain3 (φ ap) (φ bp) FQ hFQ0 WQ hWQ hK2 hKb hKab (φ l1) (φ l2) d hd P1 P2 _ _ hP1 _ _ hP2
    hbase1 hbase2 hQinj
  have hdx0 := hdx (m0, n0) hv0 R g hRg
  have hπ : ((((m0, n0) : ℤ × ℤ).1 : ℤ) : K) * φ l1 + ((((m0, n0) : ℤ × ℤ).2 : ℤ) : K) * φ l2 = φ la := by
    rw [hla]
    simp
  rw [hπ] at hdx0
  have hdgl := b12h_dgl_poly3 (φ a) (φ b) (φ ap) (φ bp) (φ la) FQ hFQ d hd R g hdx0
    (b12h_tw_eq3 (φ ap) (φ bp) FQ hFQ0 WQ hWQ _ R g hRg) (RatFunc.num R) (RatFunc.denom R)
    (RatFunc.denom_ne_zero R) (RatFunc.num_div_denom R).symm
  obtain ⟨hx1, hg1⟩ := b12h_inf_base3 (φ l1) hKl1 (N1.map φ) (D1.map φ) (W1.map φ) hKD10 hKN1d hKD1d hKlc1
    hKDlc1 hKW1d hKW1lc
  obtain ⟨hx2, hg2⟩ := b12h_inf_base3 (φ l2) hKl2 (N2.map φ) (D2.map φ) (W2.map φ) hKD20 hKN2d hKD2d hKlc2
    hKDlc2 hKW2d hKW2lc
  have hinf := hInf _ (φ ap) (φ bp) FQ hFQ0 WQ hWQ hK2 hKb hKab (φ gt) (φ l1) (φ l2) hKgam hKl2
    hKl12 P1 P2 _ _ hP1 _ _ hP2 hx1 hg1 hx2 hg2 hQinj (m0, n0) hv0 R g hRg
  rw [hinf, max_eq_left (Nat.le_add_right _ 1)] at hRp
  have hAd : (RatFunc.num R).natDegree = p := by rw [hinf]; exact hRp
  rcases hrel with ⟨h0, -⟩ | ⟨u, v, ⟨hu1, hQu⟩, hub, hQbu⟩
  · exact absurd h0 hQne
  obtain ⟨hR1, hQR⟩ := hRg
  have huR : ι u = FQ * R := by
    have h := hQu.symm.trans hQR
    injection h with h1 h2
  obtain ⟨A2, B2, hB2, hcross, hredu⟩ := b12h_red_x φ hφ red L j ι rd hιj hrdj hunit hrep a b
    FQ hFQ Fb hFb u R huR (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R)
    (RatFunc.num_div_denom R).symm
  have hQbne : (m0, n0).1 • Pb1 + (m0, n0).2 • Pb2 ≠ 0 := by
    rw [hQbu]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  obtain ⟨xb, gb, hxbg⟩ := b12h_tw_exists3 (red ap) (red bp) Fb hFb0 Wb hWb _ hQbne
  have hxbH := hQbht (m0, n0) xb gb hxbg
  dsimp only at hxbH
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
  obtain ⟨AL, BL, ⟨hALd, hALp, hALi, hBLd, hBL0, hBLi⟩, hdglL, hxL⟩ := b12h_shape3 φ hφ red p hloc hnu hsep hp
    hfrac hker a b ap bp la hpla (RatFunc.num R) (RatFunc.denom R) (RatFunc.denom_ne_zero R)
    (RatFunc.isCoprime_num_denom R) hAd hRp hdgl hiv
  have hj0 : (((m0, n0) : ℤ × ℤ).1 - ((m0, n0) : ℤ × ℤ).2) % 5 ≠ 0 := by
    dsimp only
    intro h
    have h5 : (5 : ℤ) ∣ m0 - n0 := Int.dvd_of_emod_eq_zero h
    obtain ⟨e, he⟩ := h5
    have h5p : (5 : ℤ) ∣ (p : ℤ) := by
      rw [← hmn]
      exact ⟨n0 ^ 2 + 5 * e * n0 + 10 * e ^ 2, by linear_combination (2 * m0 + 10 * e + 3 * n0) * he⟩
    have h5n : 5 ∣ p := by exact_mod_cast h5p
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) (Fact.out : p.Prime)).mp h5n
    omega
  have hPm := b12h_diff_pt (φ a) (φ b) (φ ap) (φ bp) (φ l1) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab hKl1 hKl2 hKl3
    (N1.map φ) (D1.map φ) (W1.map φ) (N2.map φ) (D2.map φ) (W2.map φ) ((-W2).map φ) (Zm.map φ) (Nm.map φ)
    (Wm.map φ) hKD10 hKD20 hKM hKNm0 (by rw [Polynomial.map_neg]) hKD6m hKWm d hd P1 P2 hP1 hP2 hQinj hdx
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, sF, sD1, sD2, sNm, sx, sg⟩ :=
    b12h_spec_map3 φ a b ap bp l1 l2 (-c) (-cp) gB5 (tp - cp) g25 lT5 lS5 N1 D1 W1 N2 D2 W2 Zm Nm Wm
      hS5_1 hS5_2 hS5_3 hS5_4 hS5_5 hS5_6 hS5_7 hS5_8 hS5_9 hS5_10 hS5_11 hS5_12 hf5 hd15 hd25 hnm5 hx5 hg5
  obtain ⟨hv5a, hv5b⟩ := b12h_spec_at (φ a) (φ b) (φ ap) (φ bp) (φ l1) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab
    hKl1 hKl2 hKl3 (N1.map φ) (D1.map φ) (W1.map φ) (N2.map φ) (D2.map φ) (W2.map φ) (Zm.map φ) (Nm.map φ)
    (Wm.map φ) P1 P2 hP1 hP2 hPm (φ (-c)) (φ (-cp)) (φ gB5) (φ (tp - cp)) (φ g25) (φ lT5) (φ lS5)
    s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 sF sD1 sD2 sNm sx sg _ R g hRg' (m0, n0) rfl hj0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, qF, qD1, qD2, qNm, qx, qg⟩ :=
    b12h_spec_map3 φ a b ap bp l1 l2 (t - c) (tp - cp) gBp (-cp) g2p lTp lSp N1 D1 W1 N2 D2 W2 Zm Nm Wm
      hSp_1 hSp_2 hSp_3 hSp_4 hSp_5 hSp_6 hSp_7 hSp_8 hSp_9 hSp_10 hSp_11 hSp_12 hfp hd1p hd2p hnmp hxp hgp
  obtain ⟨hvpa, hvpb⟩ := b12h_spec_at (φ a) (φ b) (φ ap) (φ bp) (φ l1) (φ l2) FQ hFQ WQ hWQ hK2 hKb hKab
    hKl1 hKl2 hKl3 (N1.map φ) (D1.map φ) (W1.map φ) (N2.map φ) (D2.map φ) (W2.map φ) (Zm.map φ) (Nm.map φ)
    (Wm.map φ) P1 P2 hP1 hP2 hPm (φ (t - c)) (φ (tp - cp)) (φ gBp) (φ (-cp)) (φ g2p) (φ lTp) (φ lSp)
    q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 qF qD1 qD2 qNm qx qg _ R g hRg' (m0, n0) rfl hj0
  dsimp only at hv5a hv5b hvpa hvpb
  refine ⟨AL, BL, ⟨hALd, hALp, hALi, hBLd, hBL0, hBLi⟩, hdglL, fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨hB5, hA5⟩ := hv5a hj
    obtain ⟨hBp, hAp⟩ := hvpa hj
    exact ⟨b12h_eval_transfer φ hφ AL BL _ _ hxL (-c) (-cp) hB5 hA5,
      b12h_eval_transfer φ hφ AL BL _ _ hxL (t - c) (tp - cp) hBp hAp⟩
  · obtain ⟨hB5, hA5⟩ := hv5b hj
    obtain ⟨hBp, hAp⟩ := hvpb hj
    exact ⟨b12h_eval_transfer φ hφ AL BL _ _ hxL (-c) (tp - cp) hB5 hA5,
      b12h_eval_transfer φ hφ AL BL _ _ hxL (t - c) (-cp) hBp hAp⟩
theorem b12h_bridge_N1 {O : Type*} [CommRing O] (k : O) (N1 : O[X]) :
    ((2 ^ 6 * 5 : O[X]) * N1 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![5, -30, 35, 20, -45, 10, 5, 0], ![-56, 0, 80, 160, 40, 32, 0, 0], ![-120, 400, -120, -880, -720, 840, 160, 120]] i j : O) * k ^ j.1) * X ^ i.1) ↔ (2 ^ 6 * 5 : Polynomial O) * N1 = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2 := by
  have e : (∑ i : Fin 3, ∑ j : Fin 8, C ((![![5, -30, 35, 20, -45, 10, 5, 0], ![-56, 0, 80, 160, 40, 32, 0, 0], ![-120, 400, -120, -880, -720, 840, 160, 120]] i j : O) * k ^ j.1) * X ^ i.1) = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat, map_zero, map_one, zero_add, add_zero]
    ring
  rw [e]
theorem b12h_bridge_N2 {O : Type*} [CommRing O] (k : O) (N2 : O[X]) :
    ((2 ^ 5 * 5 : O[X]) * N2 = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![20, -16, 36, 200, 160, -60, -8, -12], ![21, -196, 63, 470, 430, -237, -38, -41]] i j : O) * k ^ j.1) * X ^ i.1) ↔ (2 ^ 5 * 5 : Polynomial O) * N2 = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2 := by
  have e : (∑ i : Fin 3, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![20, -16, 36, 200, 160, -60, -8, -12], ![21, -196, 63, 470, 430, -237, -38, -41]] i j : O) * k ^ j.1) * X ^ i.1) = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat, map_zero, map_one, zero_add, add_zero]
    ring
  rw [e]
theorem b12h_bridge_D2 {O : Type*} [CommRing O] (k : O) (D2 : O[X]) :
    ((2 ^ 5 * 5 : O[X]) * D2 = ∑ i : Fin 2, ∑ j : Fin 8, C ((![![-11, 140, 15, 70, -130, 107, 10, 15], ![160, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1) ↔ (2 ^ 5 * 5 : Polynomial O) * D2 = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X := by
  have e : (∑ i : Fin 2, ∑ j : Fin 8, C ((![![-11, 140, 15, 70, -130, 107, 10, 15], ![160, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1) = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat, map_zero, map_one, zero_add, add_zero]
    ring
  rw [e]
theorem b12h_bridge_Zm {O : Type*} [CommRing O] (k : O) (Zm : O[X]) :
    ((2 ^ 4 * 3 * 5 : O[X]) * Zm = ∑ i : Fin 4, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![-27, 42, -201, 0, 165, -96, -9, -18], ![4, 88, 172, 200, 0, -28, -16, -4], ![78, -8, -6, -60, -140, -366, -84, -38]] i j : O) * k ^ j.1) * X ^ i.1) ↔ (2 ^ 4 * 3 * 5 : Polynomial O) * Zm = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3 := by
  have e : (∑ i : Fin 4, ∑ j : Fin 8, C ((![![0, 0, 0, 0, 0, 0, 0, 0], ![-27, 42, -201, 0, 165, -96, -9, -18], ![4, 88, 172, 200, 0, -28, -16, -4], ![78, -8, -6, -60, -140, -366, -84, -38]] i j : O) * k ^ j.1) * X ^ i.1) = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat, map_zero, map_one, zero_add, add_zero]
    ring
  rw [e]
theorem b12h_bridge_Nm {O : Type*} [CommRing O] (k : O) (Nm : O[X]) :
    ((2 ^ 4 * 3 * 5 : O[X]) * Nm = ∑ i : Fin 3, ∑ j : Fin 8, C ((![![27, 8, 146, 420, -585, 316, 4, 48], ![112, 120, 440, 400, -800, 536, 40, 80], ![240, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1) ↔ (2 ^ 4 * 3 * 5 : Polynomial O) * Nm = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2 := by
  have e : (∑ i : Fin 3, ∑ j : Fin 8, C ((![![27, 8, 146, 420, -585, 316, 4, 48], ![112, 120, 440, 400, -800, 536, 40, 80], ![240, 0, 0, 0, 0, 0, 0, 0]] i j : O) * k ^ j.1) * X ^ i.1) = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_one, Matrix.head_cons, map_mul, map_pow, map_intCast, Int.cast_zero,
      Int.cast_ofNat, Int.cast_neg, map_neg, map_ofNat, map_zero, map_one, zero_add, add_zero]
    ring
  rw [e]
set_option maxHeartbeats 8000000 in
theorem b12h_satzG3e (hS : H1) (hI : H2) (hDm : H3) (hDp : H4) {O : Type} [CommRing O] [IsDomain O] [CharZero O]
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
    (la lb : O) (hla : la = (m0 : O) * l1 + (n0 : O) * l2) (hll : la * lb = p) (hlb : IsUnit lb) :
    ∃ A B : Polynomial O, (A.natDegree ≤ p ∧ IsUnit (A.coeff p) ∧ (∀ i, 0 < i → i < p → (p : O) ∣ A.coeff i) ∧ B.natDegree ≤ p - 1 ∧ IsUnit (B.coeff 0) ∧ (∀ i, 0 < i → (p : O) ∣ B.coeff i)) ∧ (derivative A * B - A * derivative B) ^ 2 * (4 * X ^ 3 + C b2 * X ^ 2 + C (2 * b4) * X + C b6) = C (la ^ 2) * (4 * A ^ 3 * B + C b2p * A ^ 2 * B ^ 2 + C (2 * b4p) * A * B ^ 3 + C b6p * B ^ 4) ∧
      (((m0 - n0) % 5 = 2 ∨ (m0 - n0) % 5 = 3) → A.coeff 0 = 0 ∧ A.eval t = tp * B.eval t) ∧
      (((m0 - n0) % 5 = 1 ∨ (m0 - n0) % 5 = 4) → A.coeff 0 = tp * B.coeff 0 ∧ A.eval t = 0) := by
  obtain ⟨u2, u3, u5⟩ := b12h_consts p hp hloc hnu
  have hk' : (1 - k + 7 * k ^ 2 + 7 * k ^ 3 - 7 * k ^ 5 + 7 * k ^ 6 + k ^ 7 + k ^ 8) = 0 := by linear_combination hk
  have h_t := b12h_Droot (k := k) (hk := hk') (h2 := u2) (h3 := u3) (h5 := u5) (t10 := t10) (h_t10 := ht10)
    (tsrc := t) (h_tsrc := by rw [ht, hz])
  have h_tp8 := b12h_Droot8 (k := k) (hk := hk') (h2 := u2) (h3 := u3) (h5 := u5) (t10 := t10) (h_t10 := ht10)
    (kp := kp) (h_kp := by linear_combination hkp) (tsrc := tp) (h_tsrc := by rw [htp, hzp])
  obtain ⟨gt, hgt⟩ : ∃ x : O, 5 * x = 2 + 23 * k + 26 * k ^ 2 - 15 * k ^ 3 - 15 * k ^ 4 + 21 * k ^ 5 + 4 * k ^ 6 + 3 * k ^ 7 := b12h_exdiv _ u5 _
  obtain ⟨tq, htq⟩ : ∃ x : O, 2 ^ 3 * x = 1 - k ^ 2 - 2 * k ^ 3 - 2 * k ^ 4 - 9 * k ^ 5 - 2 * k ^ 6 - k ^ 7 := b12h_exdiv _ (u2.pow 3) _
  obtain ⟨l1q, hl1q⟩ : ∃ x : O, 2 ^ 2 * x = 3 - 13 * k - 8 * k ^ 2 - 34 * k ^ 3 + 48 * k ^ 4 - 27 * k ^ 5 - k ^ 6 - 4 * k ^ 7 := b12h_exdiv _ (u2.pow 2) _
  obtain ⟨l2q, hl2q⟩ : ∃ x : O, 2 * 5 * x = 3 - 53 * k + 74 * k ^ 2 - 20 * k ^ 3 - 20 * k ^ 4 + 9 * k ^ 5 + k ^ 6 + 2 * k ^ 7 := b12h_exdiv _ (u2.mul u5) _
  obtain ⟨xhp, hxhp⟩ : ∃ x : O, 2 ^ 3 * x = -(1) + k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7 := b12h_exdiv _ (u2.pow 3) _
  obtain ⟨e8, he8⟩ : ∃ x : O, 2 ^ 3 * x = 391 + 44 * k - 191 * k ^ 2 - 118 * k ^ 3 + 322 * k ^ 4 - 63 * k ^ 5 + 14 * k ^ 6 - 15 * k ^ 7 := b12h_exdiv _ (u2.pow 3) _
  obtain ⟨c8, hc8⟩ : ∃ x : O, 2 ^ 2 * 5 * x = -(6) - 35 * k + 40 * k ^ 2 - 20 * k ^ 3 - 3 * k ^ 5 := b12h_exdiv _ ((u2.pow 2).mul u5) _
  have h2 := u2
  have h3 := u3
  have h5 := u5
  have hu2 : IsUnit (2 : Polynomial O) := by
    have h := h2.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  have hu3 : IsUnit (3 : Polynomial O) := by
    have h := h3.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  have hu5 : IsUnit (5 : Polynomial O) := by
    have h := h5.map (Polynomial.C (R := O))
    rwa [map_ofNat] at h
  obtain ⟨a, h_a⟩ : ∃ x : O, 2 ^ 5 * x = 65 - 60 * k + 475 * k ^ 2 + 350 * k ^ 3 - 730 * k ^ 4 + 439 * k ^ 5 + 26 * k ^ 6 + 67 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 5) _
  obtain ⟨b, h_b⟩ : ∃ x : O, 2 ^ 4 * x = -(17) + 52 * k - 192 * k ^ 2 + 208 * k ^ 3 - 107 * k ^ 4 + 18 * k ^ 5 - 12 * k ^ 6 + 2 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 4) _
  obtain ⟨c, h_c⟩ : ∃ x : O, 2 ^ 2 * x = -(1) + 2 * k - k ^ 2 :=
    b12h_exdiv _ (h2.pow 2) _
  obtain ⟨ap, h_ap⟩ : ∃ x : O, 2 ^ 5 * 5 * x = 39 - 10 * k - 185 * k ^ 2 - 430 * k ^ 3 - 170 * k ^ 4 + 57 * k ^ 5 + 20 * k ^ 6 + 15 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 5).mul h5) _
  obtain ⟨bp, h_bp⟩ : ∃ x : O, 2 ^ 4 * 5 * x = -(22) + 17 * k - 141 * k ^ 2 - 175 * k ^ 3 + 50 * k ^ 4 + 329 * k ^ 5 + 81 * k ^ 6 + 37 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 4).mul h5) _
  obtain ⟨cp, h_cp⟩ : ∃ x : O, 2 ^ 2 * 5 * x = 1 - 10 * k ^ 2 - 20 * k ^ 3 - 5 * k ^ 4 - 2 * k ^ 5 :=
    b12h_exdiv _ ((h2.pow 2).mul h5) _
  obtain ⟨gB5, h_gB5⟩ : ∃ x : O, 2 ^ 3 * x = -(3) - 4 * k + 11 * k ^ 2 - 2 * k ^ 3 - 42 * k ^ 4 - 53 * k ^ 5 - 14 * k ^ 6 - 5 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨lT5, h_lT5⟩ : ∃ x : O, 2 ^ 2 * x = 14 + k - 7 * k ^ 2 - 8 * k ^ 3 + 2 * k ^ 4 - 26 * k ^ 5 - 5 * k ^ 6 - 3 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 2) _
  obtain ⟨g25, h_g25⟩ : ∃ x : O, 2 ^ 3 * x = -(5) + 14 * k - 33 * k ^ 2 + 18 * k ^ 3 + 158 * k ^ 4 + 237 * k ^ 5 + 60 * k ^ 6 + 23 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨lS5, h_lS5⟩ : ∃ x : O, 2 ^ 2 * x = 17 + 5 * k - 18 * k ^ 2 - 6 * k ^ 3 + 44 * k ^ 4 + 27 * k ^ 5 + 9 * k ^ 6 + 2 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 2) _
  obtain ⟨gBp, h_gBp⟩ : ∃ x : O, 2 ^ 3 * x = 43 - 100 * k + 233 * k ^ 2 - 134 * k ^ 3 - 1134 * k ^ 4 - 1715 * k ^ 5 - 434 * k ^ 6 - 167 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨lTp, h_lTp⟩ : ∃ x : O, 2 ^ 3 * x = 165 - 2 * k - 51 * k ^ 2 - 114 * k ^ 3 - 134 * k ^ 4 - 549 * k ^ 5 - 120 * k ^ 6 - 59 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨g2p, h_g2p⟩ : ∃ x : O, 2 * x = 7 - 5 * k + 10 * k ^ 2 - 10 * k ^ 3 - 60 * k ^ 4 - 101 * k ^ 5 - 25 * k ^ 6 - 10 * k ^ 7 :=
    b12h_exdiv _ h2 _
  obtain ⟨lSp, h_lSp⟩ : ∃ x : O, 2 ^ 3 * x = -(109) - 38 * k + 131 * k ^ 2 + 34 * k ^ 3 - 346 * k ^ 4 - 259 * k ^ 5 - 80 * k ^ 6 - 21 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨bpinv, h_bpinv⟩ : ∃ x : O, 2 ^ 3 * 5 * x = -(693) + 15548 * k + 12517 * k ^ 2 - 3254 * k ^ 3 - 10222 * k ^ 4 + 12501 * k ^ 5 + 2086 * k ^ 6 + 1757 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 3).mul h5) _
  obtain ⟨abpinv, h_abpinv⟩ : ∃ x : O, 2 ^ 4 * 5 * x = 414 - 217 * k + 421 * k ^ 2 - 2630 * k ^ 3 + 2768 * k ^ 4 - 1125 * k ^ 5 + 61 * k ^ 6 - 172 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 4).mul h5) _
  obtain ⟨l1inv, h_l1inv⟩ : ∃ x : O, 2 ^ 3 * x = 3 + 12 * k + 9 * k ^ 2 + 2 * k ^ 3 + 2 * k ^ 4 + 9 * k ^ 5 + 2 * k ^ 6 + k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨l2inv, h_l2inv⟩ : ∃ x : O, 2 ^ 4 * 5 * x = -(29) + 104 * k + 153 * k ^ 2 + 50 * k ^ 3 - 110 * k ^ 4 + 53 * k ^ 5 + 2 * k ^ 6 + 9 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 4).mul h5) _
  obtain ⟨l12inv, h_l12inv⟩ : ∃ x : O, 2 ^ 3 * 3 * 5 * x = 59 + 16 * k - 63 * k ^ 2 - 30 * k ^ 3 + 130 * k ^ 4 + 37 * k ^ 5 + 18 * k ^ 6 + k ^ 7 :=
    b12h_exdiv _ (((h2.pow 3).mul h3).mul h5) _
  obtain ⟨minv, h_minv⟩ : ∃ x : O, 2 * 5 ^ 2 * x = -(5193) - 6516 * k + 7101 * k ^ 2 + 18290 * k ^ 3 + 6090 * k ^ 4 - 4959 * k ^ 5 - 1338 * k ^ 6 - 827 * k ^ 7 :=
    b12h_exdiv _ (h2.mul (h5.pow 2)) _
  obtain ⟨f5inv, h_f5inv⟩ : ∃ x : O, 2 * x = 137 + 18 * k - 91 * k ^ 2 - 74 * k ^ 3 + 106 * k ^ 4 - 145 * k ^ 5 - 20 * k ^ 6 - 19 * k ^ 7 :=
    b12h_exdiv _ h2 _
  obtain ⟨d15inv, h_d15inv⟩ : ∃ x : O, 2 ^ 3 * x = 23 + 62 * k + 31 * k ^ 2 - 14 * k ^ 3 - 10 * k ^ 4 + 57 * k ^ 5 + 12 * k ^ 6 + 7 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨d25inv, h_d25inv⟩ : ∃ x : O, 5 * x = 17 - 34 * k - 38 * k ^ 2 + 45 * k ^ 4 - 24 * k ^ 5 - 2 * k ^ 6 - 4 * k ^ 7 :=
    b12h_exdiv _ h5 _
  obtain ⟨nm5inv, h_nm5inv⟩ : ∃ x : O, 2 ^ 2 * 5 * x = 186 + 3 * k - 69 * k ^ 2 - 120 * k ^ 3 - 90 * k ^ 4 - 522 * k ^ 5 - 111 * k ^ 6 - 57 * k ^ 7 :=
    b12h_exdiv _ ((h2.pow 2).mul h5) _
  obtain ⟨xd5inv, h_xd5inv⟩ : ∃ x : O, 2 ^ 3 * x = 49 + 14 * k - 63 * k ^ 2 - 42 * k ^ 3 + 98 * k ^ 4 - 41 * k ^ 5 - 7 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨gb5inv, h_gb5inv⟩ : ∃ x : O, 2 ^ 3 * x = 11 - 38 * k + 175 * k ^ 2 + 122 * k ^ 3 - 258 * k ^ 4 + 149 * k ^ 5 + 8 * k ^ 6 + 23 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨fpinv, h_fpinv⟩ : ∃ x : O, 2 * x = 2631 + 156 * k - 1279 * k ^ 2 - 1622 * k ^ 3 - 62 * k ^ 4 - 5791 * k ^ 5 - 1154 * k ^ 6 - 655 * k ^ 7 :=
    b12h_exdiv _ h2 _
  obtain ⟨d1pinv, h_d1pinv⟩ : ∃ x : O, 2 * x = -(3) + 28 * k + 44 * k ^ 2 + 14 * k ^ 3 - 30 * k ^ 4 - 7 * k ^ 5 - 4 * k ^ 6 :=
    b12h_exdiv _ h2 _
  obtain ⟨d2pinv, h_d2pinv⟩ : ∃ x : O, 5 * x = -(11) - 81 * k - 77 * k ^ 2 - 35 * k ^ 3 - 35 * k ^ 4 - 103 * k ^ 5 - 23 * k ^ 6 - 11 * k ^ 7 :=
    b12h_exdiv _ h5 _
  obtain ⟨nmpinv, h_nmpinv⟩ : ∃ x : O, 2 * 5 * x = 1149 + 114 * k - 672 * k ^ 2 - 660 * k ^ 3 + 480 * k ^ 4 - 1803 * k ^ 5 - 318 * k ^ 6 - 216 * k ^ 7 :=
    b12h_exdiv _ (h2.mul h5) _
  obtain ⟨xdpinv, h_xdpinv⟩ : ∃ x : O, 2 ^ 3 * x = -(49) - 14 * k + 63 * k ^ 2 + 42 * k ^ 3 - 98 * k ^ 4 + 41 * k ^ 5 + 7 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨gbpinv, h_gbpinv⟩ : ∃ x : O, 2 ^ 3 * x = 741 - 1118 * k + 5161 * k ^ 2 + 3614 * k ^ 3 - 7566 * k ^ 4 + 4499 * k ^ 5 + 260 * k ^ 6 + 689 * k ^ 7 :=
    b12h_exdiv _ (h2.pow 3) _
  obtain ⟨N1, h_N1⟩ : ∃ x : Polynomial O, (2 ^ 6 * 5 : Polynomial O) * x = 5 - 30 * C k + 35 * C k ^ 2 + 20 * C k ^ 3 - 45 * C k ^ 4 + 10 * C k ^ 5 + 5 * C k ^ 6 - 56 * X + 80 * C k ^ 2 * X + 160 * C k ^ 3 * X + 40 * C k ^ 4 * X + 32 * C k ^ 5 * X - 120 * X ^ 2 + 400 * C k * X ^ 2 - 120 * C k ^ 2 * X ^ 2 - 880 * C k ^ 3 * X ^ 2 - 720 * C k ^ 4 * X ^ 2 + 840 * C k ^ 5 * X ^ 2 + 160 * C k ^ 6 * X ^ 2 + 120 * C k ^ 7 * X ^ 2 :=
    b12h_exdiv _ ((hu2.pow 6).mul hu5) _
  obtain ⟨D1, h_D1⟩ : ∃ x : Polynomial O, (1 : Polynomial O) * x = X :=
    b12h_exdiv _ isUnit_one _
  obtain ⟨W1, h_W1⟩ : ∃ x : Polynomial O, (2 ^ 6 : Polynomial O) * x = -(1) + 6 * C k - 7 * C k ^ 2 - 4 * C k ^ 3 + 9 * C k ^ 4 - 2 * C k ^ 5 - C k ^ 6 - 24 * X ^ 2 + 80 * C k * X ^ 2 - 24 * C k ^ 2 * X ^ 2 - 176 * C k ^ 3 * X ^ 2 - 144 * C k ^ 4 * X ^ 2 + 168 * C k ^ 5 * X ^ 2 + 32 * C k ^ 6 * X ^ 2 + 24 * C k ^ 7 * X ^ 2 :=
    b12h_exdiv _ (hu2.pow 6) _
  obtain ⟨U1, h_U1⟩ : ∃ x : Polynomial O, (2 ^ 3 * 5 ^ 2 : Polynomial O) * x = -(2761) + 20286 * C k + 20287 * C k ^ 2 - 2510 * C k ^ 3 - 18570 * C k ^ 4 + 18137 * C k ^ 5 + 2668 * C k ^ 6 + 2631 * C k ^ 7 :=
    b12h_exdiv _ ((hu2.pow 3).mul (hu5.pow 2)) _
  obtain ⟨V1, h_V1⟩ : ∃ x : Polynomial O, (2 ^ 3 * 5 ^ 2 : Polynomial O) * x = -(638) + 4332 * C k + 3818 * C k ^ 2 - 1780 * C k ^ 3 - 4780 * C k ^ 4 + 3566 * C k ^ 5 + 496 * C k ^ 6 + 554 * C k ^ 7 + 3711 * X + 5814 * C k * X + 6763 * C k ^ 2 * X + 5610 * C k ^ 3 * X + 5470 * C k ^ 4 * X - 287 * C k ^ 5 * X + 132 * C k ^ 6 * X - 181 * C k ^ 7 * X :=
    b12h_exdiv _ ((hu2.pow 3).mul (hu5.pow 2)) _
  obtain ⟨N2, h_N2⟩ : ∃ x : Polynomial O, (2 ^ 5 * 5 : Polynomial O) * x = 20 * X - 16 * C k * X + 36 * C k ^ 2 * X + 200 * C k ^ 3 * X + 160 * C k ^ 4 * X - 60 * C k ^ 5 * X - 8 * C k ^ 6 * X - 12 * C k ^ 7 * X + 21 * X ^ 2 - 196 * C k * X ^ 2 + 63 * C k ^ 2 * X ^ 2 + 470 * C k ^ 3 * X ^ 2 + 430 * C k ^ 4 * X ^ 2 - 237 * C k ^ 5 * X ^ 2 - 38 * C k ^ 6 * X ^ 2 - 41 * C k ^ 7 * X ^ 2 :=
    b12h_exdiv _ ((hu2.pow 5).mul hu5) _
  obtain ⟨D2, h_D2⟩ : ∃ x : Polynomial O, (2 ^ 5 * 5 : Polynomial O) * x = -(11) + 140 * C k + 15 * C k ^ 2 + 70 * C k ^ 3 - 130 * C k ^ 4 + 107 * C k ^ 5 + 10 * C k ^ 6 + 15 * C k ^ 7 + 160 * X :=
    b12h_exdiv _ ((hu2.pow 5).mul hu5) _
  obtain ⟨W2, h_W2⟩ : ∃ x : Polynomial O, (2 ^ 6 * 5 : Polynomial O) * x = 20 * C k - 20 * C k ^ 2 - 40 * C k ^ 3 + 60 * C k ^ 4 - 20 * C k ^ 5 + 79 * X - 42 * C k * X - 113 * C k ^ 2 * X - 30 * C k ^ 3 * X + 150 * C k ^ 4 * X - 63 * C k ^ 5 * X + 4 * C k ^ 6 * X - 9 * C k ^ 7 * X + 42 * X ^ 2 - 392 * C k * X ^ 2 + 126 * C k ^ 2 * X ^ 2 + 940 * C k ^ 3 * X ^ 2 + 860 * C k ^ 4 * X ^ 2 - 474 * C k ^ 5 * X ^ 2 - 76 * C k ^ 6 * X ^ 2 - 82 * C k ^ 7 * X ^ 2 :=
    b12h_exdiv _ ((hu2.pow 6).mul hu5) _
  obtain ⟨U2, h_U2⟩ : ∃ x : Polynomial O, (5 : Polynomial O) * x = -(35) - 536 * C k - 382 * C k ^ 2 + 140 * C k ^ 3 + 253 * C k ^ 4 - 412 * C k ^ 5 - 76 * C k ^ 6 - 56 * C k ^ 7 :=
    b12h_exdiv _ hu5 _
  obtain ⟨V2, h_V2⟩ : ∃ x : Polynomial O, (5 ^ 2 : Polynomial O) * x = -(28) - 218 * C k - 412 * C k ^ 2 - 420 * C k ^ 3 - 120 * C k ^ 4 - 4 * C k ^ 5 + 6 * C k ^ 6 + 4 * C k ^ 7 + 335 * X - 590 * C k * X - 1455 * C k ^ 2 * X - 1100 * C k ^ 3 * X + 285 * C k ^ 4 * X - 310 * C k ^ 5 * X - 5 * C k ^ 6 * X - 40 * C k ^ 7 * X :=
    b12h_exdiv _ (hu5.pow 2) _
  obtain ⟨Zp, h_Zp⟩ : ∃ x : Polynomial O, (2 ^ 8 * 5 ^ 2 : Polynomial O) * x = 800 * X - 9550 * C k * X + 30650 * C k ^ 2 * X - 91225 * C k ^ 3 * X + 85800 * C k ^ 4 * X - 37500 * C k ^ 5 * X + 3550 * C k ^ 6 * X - 4525 * C k ^ 7 * X - 7360 * X ^ 2 + 13840 * C k * X ^ 2 - 60240 * C k ^ 2 * X ^ 2 - 10800 * C k ^ 3 * X ^ 2 + 55200 * C k ^ 4 * X ^ 2 - 38480 * C k ^ 5 * X ^ 2 - 1680 * C k ^ 6 * X ^ 2 - 5520 * C k ^ 7 * X ^ 2 - 320 * X ^ 3 + 640 * C k * X ^ 3 - 6400 * C k ^ 2 * X ^ 3 + 8640 * C k ^ 3 * X ^ 3 - 2720 * C k ^ 4 * X ^ 3 - 800 * C k ^ 5 * X ^ 3 - 160 * C k ^ 6 * X ^ 3 - 160 * C k ^ 7 * X ^ 3 - 320 * X ^ 4 - 1920 * C k * X ^ 4 - 320 * C k ^ 2 * X ^ 4 + 5760 * C k ^ 3 * X ^ 4 + 5760 * C k ^ 4 * X ^ 4 - 960 * C k ^ 5 * X ^ 4 - 320 * C k ^ 7 * X ^ 4 - 1248 * X ^ 5 + 128 * C k * X ^ 5 + 96 * C k ^ 2 * X ^ 5 + 960 * C k ^ 3 * X ^ 5 + 2240 * C k ^ 4 * X ^ 5 + 5856 * C k ^ 5 * X ^ 5 + 1344 * C k ^ 6 * X ^ 5 + 608 * C k ^ 7 * X ^ 5 :=
    b12h_exdiv _ ((hu2.pow 8).mul (hu5.pow 2)) _
  obtain ⟨Np, h_Np⟩ : ∃ x : Polynomial O, (2 ^ 8 : Polynomial O) * x = 608 - 1423 * C k + 5781 * C k ^ 2 - 2359 * C k ^ 3 - 1210 * C k ^ 4 + 1591 * C k ^ 5 + 309 * C k ^ 6 + 271 * C k ^ 7 - 1616 * X + 3008 * C k * X - 13104 * C k ^ 2 * X - 2560 * C k ^ 3 * X + 11792 * C k ^ 4 * X - 7936 * C k ^ 5 * X - 656 * C k ^ 6 * X - 1216 * C k ^ 7 * X + 384 * X ^ 2 - 384 * C k * X ^ 2 + 1952 * C k ^ 2 * X ^ 2 + 5824 * C k ^ 3 * X ^ 2 - 7904 * C k ^ 4 * X ^ 2 + 4064 * C k ^ 5 * X ^ 2 + 64 * C k ^ 6 * X ^ 2 + 608 * C k ^ 7 * X ^ 2 + 192 * X ^ 3 + 2112 * C k ^ 2 * X ^ 3 + 1664 * C k ^ 3 * X ^ 3 - 3456 * C k ^ 4 * X ^ 3 + 2112 * C k ^ 5 * X ^ 3 + 128 * C k ^ 6 * X ^ 3 + 320 * C k ^ 7 * X ^ 3 + 256 * X ^ 4 :=
    b12h_exdiv _ (hu2.pow 8) _
  obtain ⟨Zm, h_Zm⟩ : ∃ x : Polynomial O, (2 ^ 4 * 3 * 5 : Polynomial O) * x = -(27 * X) + 42 * C k * X - 201 * C k ^ 2 * X + 165 * C k ^ 4 * X - 96 * C k ^ 5 * X - 9 * C k ^ 6 * X - 18 * C k ^ 7 * X + 4 * X ^ 2 + 88 * C k * X ^ 2 + 172 * C k ^ 2 * X ^ 2 + 200 * C k ^ 3 * X ^ 2 - 28 * C k ^ 5 * X ^ 2 - 16 * C k ^ 6 * X ^ 2 - 4 * C k ^ 7 * X ^ 2 + 78 * X ^ 3 - 8 * C k * X ^ 3 - 6 * C k ^ 2 * X ^ 3 - 60 * C k ^ 3 * X ^ 3 - 140 * C k ^ 4 * X ^ 3 - 366 * C k ^ 5 * X ^ 3 - 84 * C k ^ 6 * X ^ 3 - 38 * C k ^ 7 * X ^ 3 :=
    b12h_exdiv _ (((hu2.pow 4).mul hu3).mul hu5) _
  obtain ⟨Nm, h_Nm⟩ : ∃ x : Polynomial O, (2 ^ 4 * 3 * 5 : Polynomial O) * x = 27 + 8 * C k + 146 * C k ^ 2 + 420 * C k ^ 3 - 585 * C k ^ 4 + 316 * C k ^ 5 + 4 * C k ^ 6 + 48 * C k ^ 7 + 112 * X + 120 * C k * X + 440 * C k ^ 2 * X + 400 * C k ^ 3 * X - 800 * C k ^ 4 * X + 536 * C k ^ 5 * X + 40 * C k ^ 6 * X + 80 * C k ^ 7 * X + 240 * X ^ 2 :=
    b12h_exdiv _ (((hu2.pow 4).mul hu3).mul hu5) _
  obtain ⟨Wm, h_Wm⟩ : ∃ x : Polynomial O, (2 ^ 8 * 3 ^ 2 * 5 : Polynomial O) * x = -(1800) + 2850 * C k - 12750 * C k ^ 2 - 9765 * C k ^ 3 + 23520 * C k ^ 4 - 17460 * C k ^ 5 + 3030 * C k ^ 6 - 2265 * C k ^ 7 - 1024 * X + 1776 * C k * X - 8336 * C k ^ 2 * X + 2480 * C k ^ 3 * X - 1120 * C k ^ 4 * X + 1168 * C k ^ 5 * X - 1552 * C k ^ 6 * X - 1328 * C k ^ 7 * X + 288 * X ^ 2 + 1152 * C k * X ^ 2 + 7584 * C k ^ 2 * X ^ 2 + 3840 * C k ^ 3 * X ^ 2 - 12000 * C k ^ 4 * X ^ 2 + 8064 * C k ^ 5 * X ^ 2 - 864 * C k ^ 6 * X ^ 2 + 1152 * C k ^ 7 * X ^ 2 + 1920 * X ^ 3 + 5632 * C k * X ^ 3 + 3968 * C k ^ 2 * X ^ 3 - 1280 * C k ^ 3 * X ^ 3 - 2560 * C k ^ 4 * X ^ 3 + 1920 * C k ^ 5 * X ^ 3 + 256 * C k ^ 6 * X ^ 3 + 384 * C k ^ 7 * X ^ 3 + 3744 * X ^ 4 - 384 * C k * X ^ 4 - 288 * C k ^ 2 * X ^ 4 - 2880 * C k ^ 3 * X ^ 4 - 6720 * C k ^ 4 * X ^ 4 - 17568 * C k ^ 5 * X ^ 4 - 4032 * C k ^ 6 * X ^ 4 - 1824 * C k ^ 7 * X ^ 4 :=
    b12h_exdiv _ (((hu2.pow 8).mul (hu3.pow 2)).mul hu5) _
  obtain ⟨hgam, hl12⟩ := b12h_Dgam (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (gt := gt) (h_gt := hgt) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q)
  obtain ⟨hW1, hW2, hWm⟩ := b12h_DW (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (W1 := W1) (h_W1 := h_W1) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (W2 := W2) (h_W2 := h_W2) (Zm := Zm) (h_Zm := h_Zm) (Nm := Nm) (h_Nm := h_Nm) (Wm := Wm) (h_Wm := h_Wm)
  have hD1a := b12h_D1a (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (l1 := l1q) (h_l1 := hl1q) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (W1 := W1) (h_W1 := h_W1)
  have hD1b := b12h_D1b (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (l2 := l2q) (h_l2 := hl2q) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (W2 := W2) (h_W2 := h_W2)
  have hD2a := b12h_D2a (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (U1 := U1) (h_U1 := h_U1) (V1 := V1) (h_V1 := h_V1)
  have hD2b := b12h_D2b (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (U2 := U2) (h_U2 := h_U2) (V2 := V2) (h_V2 := h_V2)
  have hD1X : D1 = X := by rw [← h_D1, one_mul]
  have hW1X : W1 = derivative N1 * X - N1 := by rw [hW1, hD1X, derivative_X, mul_one]
  have u30 : IsUnit (30 : O) := by
    have h := (h2.mul h3).mul h5
    rwa [show (2 : O) * 3 * 5 = 30 by norm_num] at h
  obtain ⟨Zp', Np', hD6p0, hZp5, hNp4, hNp1⟩ := hDp O k a b ap l1q l2q N1 N2 D2 hk u30
    (by linear_combination h_a) (by linear_combination h_b) (by linear_combination h_ap) (by linear_combination hl1q) (by linear_combination hl2q)
    ((b12h_bridge_N1 k N1).2 h_N1) ((b12h_bridge_N2 k N2).2 h_N2) ((b12h_bridge_D2 k D2).2 h_D2)
  have hD6p : Np' * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1q * W2 * D1 ^ 2 - C l2q * W1 * D2 ^ 2) ^ 2 - C l1q ^ 2 * C l2q ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Zp' * (C l1q ^ 2 * C l2q ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2) := by rw [hD1X, hW1X, hW2]; exact hD6p0
  have hD6m0 := hDm O k a b ap l1q l2q N1 N2 D2 Zm Nm hk u30
    (by linear_combination h_a) (by linear_combination h_b) (by linear_combination h_ap) (by linear_combination hl1q) (by linear_combination hl2q)
    ((b12h_bridge_N1 k N1).2 h_N1) ((b12h_bridge_N2 k N2).2 h_N2) ((b12h_bridge_D2 k D2).2 h_D2) ((b12h_bridge_Zm k Zm).2 h_Zm) ((b12h_bridge_Nm k Nm).2 h_Nm)
  have hD6m : Nm * ((X ^ 3 + C a * X ^ 2 + C b * X) * (C l1q * (-W2) * D1 ^ 2 - C l2q * W1 * D2 ^ 2) ^ 2 - C l1q ^ 2 * C l2q ^ 2 * D1 * D2 * (N2 * D1 - N1 * D2) ^ 2 * (C ap * D1 * D2 + N1 * D2 + N2 * D1)) = Zm * (C l1q ^ 2 * C l2q ^ 2 * D1 ^ 2 * D2 ^ 2 * (N2 * D1 - N1 * D2) ^ 2) := by rw [hD1X, hW1X, hW2]; exact hD6m0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, -, -, -, q12, q13, q14⟩ := b12h_Dlead (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (Zp := Zp) (h_Zp := h_Zp) (Np := Np) (h_Np := h_Np) (Zm := Zm) (h_Zm := h_Zm) (Nm := Nm) (h_Nm := h_Nm)
  have hlead := And.intro q1 (And.intro q2 (And.intro q3 (And.intro q4 (And.intro q5 (And.intro q6 (And.intro q7 (And.intro q8 (And.intro hZp5 (And.intro hNp4 (And.intro hNp1 (And.intro q12 (And.intro q13 (q14)))))))))))))
  obtain ⟨hr1, hr2, hr3⟩ := b12h_Dtate (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (c := c) (h_c := h_c) (t := t) (h_t := h_t)
  obtain ⟨hrp1, hrp2, hrp3⟩ := b12h_Dtatep (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq)
  obtain ⟨hubp, huabp, hul1, hul2, hum⟩ := b12h_Dunits (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (bpinv := bpinv) (h_bpinv := h_bpinv) (abpinv := abpinv) (h_abpinv := h_abpinv) (l1inv := l1inv) (h_l1inv := h_l1inv) (l2inv := l2inv) (h_l2inv := h_l2inv) (minv := minv) (h_minv := h_minv) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2)
  have hul12 := b12h_Dl12 (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (l12inv := l12inv) (h_l12inv := h_l12inv)
  obtain ⟨huf5, hud15, hud25, hunm5, hux5, hug5⟩ := b12h_Dunits5 (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (c := c) (h_c := h_c) (t := t) (h_t := h_t) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq) (gB5 := gB5) (h_gB5 := h_gB5) (f5inv := f5inv) (h_f5inv := h_f5inv) (d15inv := d15inv) (h_d15inv := h_d15inv) (d25inv := d25inv) (h_d25inv := h_d25inv) (nm5inv := nm5inv) (h_nm5inv := h_nm5inv) (xd5inv := xd5inv) (h_xd5inv := h_xd5inv) (gb5inv := gb5inv) (h_gb5inv := h_gb5inv) (D1 := D1) (h_D1 := h_D1) (D2 := D2) (h_D2 := h_D2) (Nm := Nm) (h_Nm := h_Nm)
  obtain ⟨hufp, hud1p, hud2p, hunmp, huxp, hugp⟩ := b12h_Dunitsp (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (c := c) (h_c := h_c) (t := t) (h_t := h_t) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq) (gBp := gBp) (h_gBp := h_gBp) (fpinv := fpinv) (h_fpinv := h_fpinv) (d1pinv := d1pinv) (h_d1pinv := h_d1pinv) (d2pinv := d2pinv) (h_d2pinv := h_d2pinv) (nmpinv := nmpinv) (h_nmpinv := h_nmpinv) (xdpinv := xdpinv) (h_xdpinv := h_xdpinv) (gbpinv := gbpinv) (h_gbpinv := h_gbpinv) (D1 := D1) (h_D1 := h_D1) (D2 := D2) (h_D2 := h_D2) (Nm := Nm) (h_Nm := h_Nm)
  obtain ⟨hS5_1, hS5_2, hS5_3, hS5_4, hS5_5, hS5_6, hS5_7, hS5_8, hS5_9, hS5_10, hS5_11, hS5_12⟩ := b12h_Dspec5 (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (c := c) (h_c := h_c) (t := t) (h_t := h_t) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (gB5 := gB5) (h_gB5 := h_gB5) (g25 := g25) (h_g25 := h_g25) (lT5 := lT5) (h_lT5 := h_lT5) (lS5 := lS5) (h_lS5 := h_lS5) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (W1 := W1) (h_W1 := h_W1) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (W2 := W2) (h_W2 := h_W2) (Zm := Zm) (h_Zm := h_Zm) (Nm := Nm) (h_Nm := h_Nm) (Wm := Wm) (h_Wm := h_Wm)
  obtain ⟨hSp_1, hSp_2, hSp_3, hSp_4, hSp_5, hSp_6, hSp_7, hSp_8, hSp_9, hSp_10, hSp_11, hSp_12⟩ := b12h_Dspecp (k := k) (hk := hk') (h2 := h2) (h3 := h3) (h5 := h5) (a := a) (h_a := h_a) (b := b) (h_b := h_b) (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (c := c) (h_c := h_c) (t := t) (h_t := h_t) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq) (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (gBp := gBp) (h_gBp := h_gBp) (g2p := g2p) (h_g2p := h_g2p) (lTp := lTp) (h_lTp := h_lTp) (lSp := lSp) (h_lSp := h_lSp) (N1 := N1) (h_N1 := h_N1) (D1 := D1) (h_D1 := h_D1) (W1 := W1) (h_W1 := h_W1) (N2 := N2) (h_N2 := h_N2) (D2 := D2) (h_D2 := h_D2) (W2 := W2) (h_W2 := h_W2) (Zm := Zm) (h_Zm := h_Zm) (Nm := Nm) (h_Nm := h_Nm) (Wm := Wm) (h_Wm := h_Wm)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := b12h_Dtate8 (k := k) (hk := hk') (h2 := u2) (h3 := u3) (h5 := u5)
    (ap := ap) (h_ap := h_ap) (bp := bp) (h_bp := h_bp) (cp := cp) (h_cp := h_cp) (tp := tq) (h_tp := htq)
    (l1 := l1q) (h_l1 := hl1q) (l2 := l2q) (h_l2 := hl2q) (xhp := xhp) (h_xhp := hxhp) (e8 := e8) (h_e8 := he8)
    (c8 := c8) (h_c8 := hc8) (tp8 := tp) (h_tp8 := h_tp8) (l1e := l1) (h_l1e := by linear_combination hl1)
    (l2e := l2) (h_l2e := by linear_combination hl2)
  have hla' : la = xhp * ((m0 : O) * l1q + (n0 : O) * l2q) := by rw [hla, g2, g3]; ring
  have hpla : (p : O) ∣ la := by
    obtain ⟨w, rfl⟩ := hlb
    exact ⟨↑w⁻¹, by rw [← hll, mul_assoc, Units.mul_inv, mul_one]⟩
  have hpla2 : (p : O) ∣ (m0 : O) * l1q + (n0 : O) * l2q := by
    have e : (m0 : O) * l1q + (n0 : O) * l2q = (e8 * xhp) * la := by
      rw [hla']
      linear_combination (-((m0 : O) * l1q + (n0 : O) * l2q)) * g1
    rw [e]
    exact Dvd.dvd.mul_left hpla _
  have hfrac : ∀ x : FractionRing O, ∃ a b : O, b ≠ 0 ∧
      x * algebraMap O (FractionRing O) b = algebraMap O (FractionRing O) a := by
    intro x
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) x
    exact ⟨a, b, nonZeroDivisors.ne_zero b.2, h⟩
  have : CharZero (FractionRing O) :=
    (RingHom.charZero_iff (IsFractionRing.injective O (FractionRing O))).mp inferInstance
  obtain ⟨AL, BL, hsh, hdglL, hv14, hv23⟩ := b12h_core3 hS hI (algebraMap O (FractionRing O))
    (IsFractionRing.injective O (FractionRing O)) p hloc hnu hsep hp hfrac u2 a b c t ap bp cp tq gt l1q l2q
    gB5 lT5 g25 lS5 gBp lTp g2p lSp N1 D1 W1 U1 V1 N2 D2 W2 U2 V2 Zp' Np' Zm Nm Wm
    (IsUnit.of_mul_eq_one _ hubp) (IsUnit.of_mul_eq_one _ huabp) (IsUnit.of_mul_eq_one _ hul1)
    (IsUnit.of_mul_eq_one _ hul2) (IsUnit.of_mul_eq_one _ hul12) hgam hl12 hW1 hW2 hWm hD1a hD1b hD2a hD2b
    hD6p hD6m hlead (IsUnit.of_mul_eq_one _ hum)
    hS5_1 hS5_2 hS5_3 hS5_4 hS5_5 hS5_6 hS5_7 hS5_8 hS5_9 hS5_10 hS5_11 hS5_12
      hSp_1 hSp_2 hSp_3 hSp_4 hSp_5 hSp_6 hSp_7 hSp_8 hSp_9 hSp_10 hSp_11 hSp_12
    (IsUnit.of_mul_eq_one _ huf5) (IsUnit.of_mul_eq_one _ hud15) (IsUnit.of_mul_eq_one _ hud25)
    (IsUnit.of_mul_eq_one _ hunm5) (IsUnit.of_mul_eq_one _ hux5) (IsUnit.of_mul_eq_one _ hug5)
    (IsUnit.of_mul_eq_one _ hufp) (IsUnit.of_mul_eq_one _ hud1p) (IsUnit.of_mul_eq_one _ hud2p)
    (IsUnit.of_mul_eq_one _ hunmp) (IsUnit.of_mul_eq_one _ huxp) (IsUnit.of_mul_eq_one _ hugp)
    m0 n0 hmn _ rfl hpla2
  obtain ⟨A, B, ⟨hAd, hAp, hAi, hBd, hB0, hBi⟩, hdgl, hA0, hB0e, hAt, hBt⟩ :=
    b12h_tate3 p hloc hnu a b c b2 b4 b6 ap bp e8 c8 b2p b4p b6p _ la t (IsUnit.of_mul_eq_one _ g1)
      (by rw [hb2]; linear_combination hr1) (by rw [hb2, hb4]; linear_combination hr2)
      (by rw [hb2, hb4, hb6]; linear_combination hr3)
      (by rw [hb2p]; linear_combination g4) (by rw [hb2p, hb4p]; linear_combination g5)
      (by rw [hb2p, hb4p, hb6p]; linear_combination g6)
      (by rw [hla']; linear_combination ((m0 : O) * l1q + (n0 : O) * l2q) ^ 2 * g1) AL BL hsh hdglL
  refine ⟨A, B, ⟨hAd, hAp, hAi, hBd, hB0, hBi⟩, hdgl, fun hj => ?_, fun hj => ?_⟩
  · obtain ⟨e1, e2⟩ := hv23 hj
    refine ⟨?_, ?_⟩
    · rw [hA0, e1]; linear_combination BL.eval (-c) * g7
    · rw [hAt, hBt, e2]; linear_combination BL.eval (t - c) * g8
  · obtain ⟨e1, e2⟩ := hv14 hj
    refine ⟨?_, ?_⟩
    · rw [hA0, hB0e, e1]; linear_combination BL.eval (-c) * g8
    · rw [hAt, e2]; linear_combination BL.eval (t - c) * g7

end G3

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a329478_R1_H3_R1_H2_R1.H3 := by
  intro hS hI hDm hDp O _ _ _ p _
  exact G3.b12h_satzG3e hS hI hDm hDp (O := O) p

end OMA.R_oeis_a329478_R1_H3_R1_H2_R1_H3_R1
