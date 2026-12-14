import OMAReductions.R_oeis_a329478_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a329478.R1.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a329478.R1.H3.R1.H2.R1.H2.R1 (b12h_inf_chain3 with the lemmas it needs (valuation at infinity along the lattice)),
-- from b12/glob3 (G3_full.lean; comments stripped, unused declarations dropped). Credit: @MK-Henry

universe u

namespace OMA.B12glob3

open Polynomial

section
open Finset
section
open Finset
open Polynomial
end
section
open Finset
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
end
section
open Finset
open Polynomial
end
section
open Finset
open Polynomial
end
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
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
theorem b12hA3_of {L : Type*} [CommRing L] {W : WeierstrassCurve.Affine L} (P : W.Point)
    {x y x' y' : L} (h : W.Nonsingular x y) (hP : P = WeierstrassCurve.Affine.Point.some x y h)
    (hx : x = x') (hy : y = y') : ∃ h', P = WeierstrassCurve.Affine.Point.some x' y' h' := by
  subst hx hy
  exact ⟨h, hP⟩
theorem b12hA3_chord {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F : RatFunc K)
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
  refine b12hA3_of _ _ rfl ?_ ?_
  · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv, ha1, ha2,
      hx3]
    ring
  · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hFx, hdiv]
    simp only [WeierstrassCurve.Affine.negY, ha1, ha2, ha3]
    rw [hg3, hx3]
    ring
theorem b12hA3_vle {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {a b : ℤ}
    (h : RatFunc.inftyValuation K (z) ≤ WithZero.exp a) (hab : a ≤ b) : RatFunc.inftyValuation K (z) ≤ WithZero.exp b :=
  h.trans (WithZero.exp_le_exp.mpr hab)
theorem b12hA3_vmul {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z w : RatFunc K} {a b c : ℤ}
    (hz : RatFunc.inftyValuation K (z) ≤ WithZero.exp a) (hw : RatFunc.inftyValuation K (w) ≤ WithZero.exp b) (h : a + b = c) :
    RatFunc.inftyValuation K (z * w) ≤ WithZero.exp c := by
  rw [map_mul, ← h, WithZero.exp_add]
  exact mul_le_mul' hz hw
theorem b12hA3_vCeq {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) (hc : c ≠ 0) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c) = WithZero.exp 0 := by
  rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C (F := K) hc, WithZero.exp_zero]
theorem b12hA3_vC {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c) ≤ WithZero.exp 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, map_zero]
    exact zero_le
  · exact le_of_eq (b12hA3_vCeq c hc)
theorem b12hA3_vT {K : Type*} [Field K] [DecidableEq (RatFunc K)] (k : ℤ) :
    RatFunc.inftyValuation K ((RatFunc.X : RatFunc K) ^ k) ≤ WithZero.exp k :=
  le_of_eq (RatFunc.inftyValuation.X_zpow (F := K) k)
theorem b12hA3_vcT {K : Type*} [Field K] [DecidableEq (RatFunc K)] (c : K) (k : ℤ) :
    RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) ≤ WithZero.exp k :=
  b12hA3_vmul (b12hA3_vC c) (b12hA3_vT k) (zero_add k)
theorem b12hA3_apx_congr {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (e : c = c') : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  rw [← e]
  exact h
theorem b12hA3_apx_small {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z) ≤ WithZero.exp (k - 1)) : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (0) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  rw [map_zero, zero_mul, sub_zero]
  exact h
theorem b12hA3_apx_le {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) : RatFunc.inftyValuation K (z) ≤ WithZero.exp k := by
  have e : z = (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) + algebraMap K (RatFunc K) c * RatFunc.X ^ k := by
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_add_le (b12hA3_vle h (by omega)) (b12hA3_vcT c k)
theorem b12hA3_apx_v {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c ≠ 0) : RatFunc.inftyValuation K (z) = WithZero.exp k := by
  have e : z = (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) + algebraMap K (RatFunc K) c * RatFunc.X ^ k := by
    ring
  have hv : RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) = WithZero.exp k := by
    rw [map_mul, b12hA3_vCeq c hc, RatFunc.inftyValuation.X_zpow (F := K) k, ← WithZero.exp_add, zero_add]
  have hlt : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) < RatFunc.inftyValuation K (algebraMap K (RatFunc K) c * RatFunc.X ^ k) := by
    rw [hv]
    exact lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr (by omega))
  rw [e, (RatFunc.inftyValuation K).map_add_eq_of_lt_right hlt, hv]
theorem b12hA3_apx_add {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K} {k : ℤ}
    (h1 : RatFunc.inftyValuation K (z1 - algebraMap K (RatFunc K) (c1) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (h2 : RatFunc.inftyValuation K (z2 - algebraMap K (RatFunc K) (c2) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c1 + c2 = c) : RatFunc.inftyValuation K (z1 + z2 - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : z1 + z2 - algebraMap K (RatFunc K) c * RatFunc.X ^ k =
      (z1 - algebraMap K (RatFunc K) c1 * RatFunc.X ^ k) + (z2 - algebraMap K (RatFunc K) c2 * RatFunc.X ^ k) := by
    rw [← hc, map_add]
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_add_le h1 h2
theorem b12hA3_apx_sub {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K} {k : ℤ}
    (h1 : RatFunc.inftyValuation K (z1 - algebraMap K (RatFunc K) (c1) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (h2 : RatFunc.inftyValuation K (z2 - algebraMap K (RatFunc K) (c2) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : c1 - c2 = c) : RatFunc.inftyValuation K (z1 - z2 - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : z1 - z2 - algebraMap K (RatFunc K) c * RatFunc.X ^ k =
      (z1 - algebraMap K (RatFunc K) c1 * RatFunc.X ^ k) - (z2 - algebraMap K (RatFunc K) c2 * RatFunc.X ^ k) := by
    rw [← hc, map_sub]
    ring
  rw [e]
  exact (RatFunc.inftyValuation K).map_sub_le h1 h2
theorem b12hA3_apx_neg {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K} {k : ℤ}
    (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc : -c = c') : RatFunc.inftyValuation K (-z - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have e : -z - algebraMap K (RatFunc K) c' * RatFunc.X ^ k =
      -(z - algebraMap K (RatFunc K) c * RatFunc.X ^ k) := by
    rw [← hc, map_neg]
    ring
  rw [e, Valuation.map_neg]
  exact h
theorem b12hA3_apx_mul {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z1 z2 : RatFunc K} {c1 c2 c : K}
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
  · exact b12hA3_vmul h1 (b12hA3_apx_le h2) (by omega)
  · exact b12hA3_vmul (b12hA3_vcT c1 k1) h2 (by omega)
theorem b12hA3_apx_inv {K : Type*} [Field K] [DecidableEq (RatFunc K)] {z : RatFunc K} {c c' : K}
    {k k' : ℤ} (h : RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1)) (hc0 : c ≠ 0) (hc : c * c' = 1) (hk : k + k' = 0) :
    RatFunc.inftyValuation K (z⁻¹ - algebraMap K (RatFunc K) (c') * RatFunc.X ^ (k' : ℤ)) ≤ WithZero.exp ((k' : ℤ) - 1) := by
  have hT : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hv := b12hA3_apx_v h hc0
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
  exact b12hA3_vmul (b12hA3_vmul hn hzi rfl) (b12hA3_vcT c' k') (by omega)
theorem b12hA3_vpoly {K : Type*} [Field K] [DecidableEq (RatFunc K)] (q : K[X]) (n : ℤ)
    (hq : q = 0 ∨ (q.natDegree : ℤ) ≤ n) : RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) q) ≤ WithZero.exp n := by
  rcases eq_or_ne q 0 with rfl | h0
  · rw [map_zero, map_zero]
    exact zero_le
  · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial (F := K) h0]
    exact WithZero.exp_le_exp.mpr (hq.resolve_left h0)
theorem b12hA3_apx_poly {K : Type*} [Field K] [DecidableEq (RatFunc K)] (p : K[X]) :
    RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) p - algebraMap K (RatFunc K) (p.leadingCoeff) * RatFunc.X ^ ((p.natDegree : ℤ) : ℤ)) ≤ WithZero.exp (((p.natDegree : ℤ) : ℤ) - 1) := by
  have e0 := p.eraseLead_add_C_mul_X_pow
  have e1 : algebraMap K[X] (RatFunc K) p = algebraMap K[X] (RatFunc K) p.eraseLead +
      algebraMap K (RatFunc K) p.leadingCoeff * RatFunc.X ^ (p.natDegree : ℤ) := by
    conv_lhs => rw [← e0]
    rw [map_add, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, zpow_natCast,
      RatFunc.algebraMap_eq_C]
  rw [e1, add_sub_cancel_right]
  apply b12hA3_vpoly
  rcases p.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
  · right
    omega
  · left
    exact h
theorem b12hA3_apx_pair {K : Type*} [Field K] [DecidableEq (RatFunc K)] (A B : K[X]) (hB : B ≠ 0) (k : ℤ)
    (hk : (A.natDegree : ℤ) - B.natDegree = k) (c : K) (hc : A.leadingCoeff * (B.leadingCoeff)⁻¹ = c) :
    RatFunc.inftyValuation K (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (k : ℤ)) ≤ WithZero.exp ((k : ℤ) - 1) := by
  have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  rw [div_eq_mul_inv]
  exact b12hA3_apx_mul (b12hA3_apx_poly A)
    (b12hA3_apx_inv (b12hA3_apx_poly B) hBl (mul_inv_cancel₀ hBl) (add_neg_cancel _)) hc (by omega)
theorem b12hA3_step {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a : K) (F : RatFunc K)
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
  have hd : RatFunc.inftyValuation K (x2 - x1 - algebraMap K (RatFunc K) (u2 ^ 2 - u1 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12hA3_apx_sub hx2 hx1 rfl
  have he : RatFunc.inftyValuation K (g2 - g1 - algebraMap K (RatFunc K) (u2 ^ 3 - u1 ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := b12hA3_apx_sub hg2 hg1 rfl
  have hdi : RatFunc.inftyValuation K ((x2 - x1)⁻¹ - algebraMap K (RatFunc K) ((u2 ^ 2 - u1 ^ 2)⁻¹) * RatFunc.X ^ (-1 : ℤ)) ≤ WithZero.exp ((-1 : ℤ) - 1) :=
    b12hA3_apx_inv hd hD0 (mul_inv_cancel₀ hD0) (by norm_num)
  have hsub : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hlam' : lam = (g2 - g1) * (x2 - x1)⁻¹ := by
    rw [← hlam, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
  obtain ⟨c, hc⟩ : ∃ c : K, (u2 ^ 3 - u1 ^ 3) * (u2 ^ 2 - u1 ^ 2)⁻¹ = c := ⟨_, rfl⟩
  have hl : RatFunc.inftyValuation K (lam - algebraMap K (RatFunc K) (c) * RatFunc.X ^ (-1 : ℤ)) ≤ WithZero.exp ((-1 : ℤ) - 1) := by
    rw [hlam']
    exact b12hA3_apx_mul he hdi hc (by norm_num)
  have hcD : c * (u2 ^ 2 - u1 ^ 2) = u2 ^ 3 - u1 ^ 3 := by
    rw [← hc, mul_assoc, inv_mul_cancel₀ hD0, mul_one]
  have hl2 : RatFunc.inftyValuation K (lam ^ 2 - algebraMap K (RatFunc K) (c ^ 2) * RatFunc.X ^ (-2 : ℤ)) ≤ WithZero.exp ((-2 : ℤ) - 1) := by
    rw [sq, sq]
    exact b12hA3_apx_mul hl hl rfl (by norm_num)
  have hFl : RatFunc.inftyValuation K (F * lam ^ 2 - algebraMap K (RatFunc K) (c ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12hA3_apx_mul hF hl2 (one_mul _) (by norm_num)
  have ha : RatFunc.inftyValuation K (algebraMap K (RatFunc K) a - algebraMap K (RatFunc K) (0) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12hA3_apx_small (b12hA3_vle (b12hA3_vC a) (by norm_num))
  have hx3' : RatFunc.inftyValuation K (x3 - algebraMap K (RatFunc K) (c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := by
    rw [hx3]
    exact b12hA3_apx_sub (b12hA3_apx_sub (b12hA3_apx_sub hFl ha rfl) hx1 rfl) hx2 rfl
  have id1 : c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2 = u3 ^ 2 := by
    have key : (c ^ 2 - 0 - u1 ^ 2 - u2 ^ 2 - u3 ^ 2) * ((u2 ^ 2 - u1 ^ 2) ^ 2 * (u1 + u2) ^ 2) = 0 := by
      linear_combination (c * (u2 ^ 2 - u1 ^ 2) + (u2 ^ 3 - u1 ^ 3)) * (u1 + u2) ^ 2 * hcD
        - (u3 * (u1 + u2) + u1 * u2) * (u2 ^ 2 - u1 ^ 2) ^ 2 * hu3
    have hne : (u2 ^ 2 - u1 ^ 2) ^ 2 * (u1 + u2) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD0) (pow_ne_zero 2 hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)
  have hX3 : RatFunc.inftyValuation K (x3 - algebraMap K (RatFunc K) (u3 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12hA3_apx_congr hx3' id1
  refine ⟨hX3, ?_⟩
  have h31 : RatFunc.inftyValuation K (x3 - x1 - algebraMap K (RatFunc K) (u3 ^ 2 - u1 ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := b12hA3_apx_sub hX3 hx1 rfl
  have hp : RatFunc.inftyValuation K (lam * (x3 - x1) - algebraMap K (RatFunc K) (c * (u3 ^ 2 - u1 ^ 2)) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := b12hA3_apx_mul hl h31 rfl (by norm_num)
  have hg3' : RatFunc.inftyValuation K (g3 - algebraMap K (RatFunc K) (-(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3)) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
    rw [hg3]
    exact b12hA3_apx_neg (b12hA3_apx_add hp hg1 rfl) rfl
  have id2 : -(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3) = u3 ^ 3 := by
    have key : (-(c * (u3 ^ 2 - u1 ^ 2) + u1 ^ 3) - u3 ^ 3) * ((u2 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3) = 0 := by
      linear_combination (-(u3 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3) * hcD
        + (-(u2 ^ 3 - u1 ^ 3) * (u1 + u2) * (u3 * (u1 + u2) + u1 * u2)
          - (u2 ^ 2 - u1 ^ 2) * ((u3 * (u1 + u2)) ^ 2 + u3 * (u1 + u2) * (u1 * u2) + (u1 * u2) ^ 2)) * hu3
    have hne : (u2 ^ 2 - u1 ^ 2) * (u1 + u2) ^ 3 ≠ 0 := mul_ne_zero hD0 (pow_ne_zero 3 hs)
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)
  exact b12hA3_apx_congr hg3' id2
theorem b12hA3_lam_ne {K : Type*} [Field K] [CharZero K] (γ l1 l2 : K) (hγ : γ ^ 2 - γ + 4 = 0)
    (hl2 : l2 ≠ 0) (hl12 : 2 * l1 = γ * l2) (m n : ℤ) (h : (m : K) * l1 + (n : K) * l2 = 0) :
    m = 0 ∧ n = 0 := by
  have h0 : (m : K) * γ + 2 * (n : K) = 0 := by
    apply mul_left_cancel₀ hl2
    linear_combination 2 * h - (m : K) * hl12
  have h1 : ((4 * m ^ 2 + 2 * m * n + 4 * n ^ 2 : ℤ) : K) = 0 := by
    push_cast
    linear_combination ((m : K) * (1 - γ) + 2 * (n : K)) * h0 + (m : K) ^ 2 * hγ
  have h2 : 4 * m ^ 2 + 2 * m * n + 4 * n ^ 2 = 0 := by exact_mod_cast h1
  have h3 : n ^ 2 = 0 := by nlinarith [sq_nonneg (4 * m + n), sq_nonneg n]
  have hn : n = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  subst hn
  have h4 : m ^ 2 = 0 := by nlinarith [sq_nonneg m]
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp h4, rfl⟩
theorem b12hA3_base_x {K : Type*} [Field K] [DecidableEq (RatFunc K)] (l : K) (z : RatFunc K)
    (hz : ∃ A B : K[X], B ≠ 0 ∧ z = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree + 1 ∧ A.leadingCoeff * l ^ 2 = B.leadingCoeff) :
    RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (l⁻¹ ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) := by
  obtain ⟨A, B, hB, hAB, hdeg, hlc⟩ := hz
  have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hAl : A.leadingCoeff ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlc
    exact hBl hlc.symm
  rw [hAB]
  refine b12hA3_apx_pair A B hB 1 (by omega) _ ?_
  rw [← hlc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hAl, one_mul, inv_pow]
theorem b12hA3_base_g {K : Type*} [Field K] [DecidableEq (RatFunc K)] (l : K) (z : RatFunc K)
    (hz : ∃ A B : K[X], B ≠ 0 ∧ z = algebraMap K[X] (RatFunc K) (A) / algebraMap K[X] (RatFunc K) (B) ∧
      A.natDegree = B.natDegree ∧ A.leadingCoeff * l ^ 3 = B.leadingCoeff) :
    RatFunc.inftyValuation K (z - algebraMap K (RatFunc K) (l⁻¹ ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
  obtain ⟨A, B, hB, hAB, hdeg, hlc⟩ := hz
  have hBl : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hAl : A.leadingCoeff ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlc
    exact hBl hlc.symm
  rw [hAB]
  refine b12hA3_apx_pair A B hB 0 (by omega) _ ?_
  rw [← hlc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hAl, one_mul, inv_pow]
theorem b12hA3_apx_F3 {K : Type*} [Field K] [DecidableEq (RatFunc K)] (a b : K) (F x g : RatFunc K)
    (c : K) (hc : c ≠ 0)
    (E : F * g ^ 2 = x ^ 3 + algebraMap K (RatFunc K) a * x ^ 2 + algebraMap K (RatFunc K) b * x)
    (hx : RatFunc.inftyValuation K (x - algebraMap K (RatFunc K) (c ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1)) (hg : RatFunc.inftyValuation K (g - algebraMap K (RatFunc K) (c ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1)) : RatFunc.inftyValuation K (F - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1) := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  have hc6 : c ^ 3 * c ^ 3 ≠ 0 := mul_ne_zero hc3 hc3
  have hgg : RatFunc.inftyValuation K (g * g - algebraMap K (RatFunc K) (c ^ 3 * c ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := b12hA3_apx_mul hg hg rfl (by norm_num)
  have hgv := b12hA3_apx_v hgg hc6
  have hg0 : g * g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hgv
    exact WithZero.exp_ne_zero hgv.symm
  have hgi : RatFunc.inftyValuation K ((g * g)⁻¹ - algebraMap K (RatFunc K) ((c ^ 3 * c ^ 3)⁻¹) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) :=
    b12hA3_apx_inv hgg hc6 (mul_inv_cancel₀ hc6) (by norm_num)
  have hxx : RatFunc.inftyValuation K (x * x - algebraMap K (RatFunc K) (c ^ 2 * c ^ 2) * RatFunc.X ^ (2 : ℤ)) ≤ WithZero.exp ((2 : ℤ) - 1) := b12hA3_apx_mul hx hx rfl (by norm_num)
  have hx3 : RatFunc.inftyValuation K (x * x * x - algebraMap K (RatFunc K) (c ^ 2 * c ^ 2 * c ^ 2) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1) := b12hA3_apx_mul hxx hx rfl (by norm_num)
  have hav : RatFunc.inftyValuation K (algebraMap K (RatFunc K) a * (x * x)) ≤ WithZero.exp ((3 : ℤ) - 1) :=
    b12hA3_vle (b12hA3_vmul (b12hA3_vC a) (b12hA3_apx_le hxx) rfl) (by norm_num)
  have hbv : RatFunc.inftyValuation K (algebraMap K (RatFunc K) b * x) ≤ WithZero.exp ((3 : ℤ) - 1) :=
    b12hA3_vle (b12hA3_vmul (b12hA3_vC b) (b12hA3_apx_le hx) rfl) (by norm_num)
  have hpoly : RatFunc.inftyValuation K (x * x * x + algebraMap K (RatFunc K) a * (x * x) + algebraMap K (RatFunc K) b * x - algebraMap K (RatFunc K) (c ^ 2 * c ^ 2 * c ^ 2 + 0 + 0) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1) :=
    b12hA3_apx_add (b12hA3_apx_add hx3 (b12hA3_apx_small hav) rfl) (b12hA3_apx_small hbv) rfl
  have eF : F = (x * x * x + algebraMap K (RatFunc K) a * (x * x) + algebraMap K (RatFunc K) b * x) * (g * g)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hg0]
    linear_combination E
  rw [eF]
  refine b12hA3_apx_mul hpoly hgi ?_ (by norm_num)
  rw [add_zero, add_zero, show c ^ 2 * c ^ 2 * c ^ 2 = c ^ 3 * c ^ 3 by ring]
  exact mul_inv_cancel₀ hc6
theorem b12h_inf_chain3 {K : Type*} [Field K] [CharZero K] [DecidableEq (RatFunc K)] (a b : K)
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
    (hQinj : ∀ v w : ℤ × ℤ, (v.1 • P1 + v.2 • P2) = (w.1 • P1 + w.2 • P2) → v = w) :
    ∀ v : ℤ × ℤ, v ≠ 0 → ∀ x g : RatFunc K, (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      (RatFunc.num x).natDegree = (RatFunc.denom x).natDegree + 1 := by
  have hF0 : F ≠ 0 := hF
  have hlam := b12hA3_lam_ne γ l1 l2 hγ hl2 hl12
  have hl1 : l1 ≠ 0 := by
    intro h0
    have h' := hlam 1 0 (by rw [h0]; simp)
    exact one_ne_zero h'.1
  have hx1a := b12hA3_base_x l1 x1 hx1
  have hg1a := b12hA3_base_g l1 g1 hg1
  have hx2a := b12hA3_base_x l2 x2 hx2
  have hg2a := b12hA3_base_g l2 g2 hg2
  have E1 := b12hA3_eq a b F hF0 W hW x1 g1 hP1.1
  have hFa : RatFunc.inftyValuation K (F - algebraMap K (RatFunc K) (1) * RatFunc.X ^ (3 : ℤ)) ≤ WithZero.exp ((3 : ℤ) - 1) :=
    b12hA3_apx_F3 a b F x1 g1 l1⁻¹ (inv_ne_zero hl1) E1 hx1a hg1a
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
  have hL0 : ∀ v : ℤ × ℤ, v ≠ 0 → (v.1 : K) * l1 + (v.2 : K) * l2 ≠ 0 :=
    fun v hv h => hv (Prod.ext (hlam _ _ h).1 (hlam _ _ h).2)
  have hS : ∀ v : ℤ × ℤ, ∀ x g : RatFunc K,
      (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      RatFunc.inftyValuation K (x - algebraMap K (RatFunc K) (((v.1 : K) * l1 + (v.2 : K) * l2)⁻¹ ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) ∧ RatFunc.inftyValuation K (g - algebraMap K (RatFunc K) (((v.1 : K) * l1 + (v.2 : K) * l2)⁻¹ ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1) := by
    refine b12hA3_chain (fun v => ∀ x g : RatFunc K,
      (∃ h, (v.1 • P1 + v.2 • P2) = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) →
      RatFunc.inftyValuation K (x - algebraMap K (RatFunc K) (((v.1 : K) * l1 + (v.2 : K) * l2)⁻¹ ^ 2) * RatFunc.X ^ (1 : ℤ)) ≤ WithZero.exp ((1 : ℤ) - 1) ∧ RatFunc.inftyValuation K (g - algebraMap K (RatFunc K) (((v.1 : K) * l1 + (v.2 : K) * l2)⁻¹ ^ 3) * RatFunc.X ^ (0 : ℤ)) ≤ WithZero.exp ((0 : ℤ) - 1)) ?_ ?_ ?_ ?_ ?_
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
      rw [← ex, ← eg]
      have e10 : (((1, 0) : ℤ × ℤ).1 : K) * l1 + (((1, 0) : ℤ × ℤ).2 : K) * l2 = l1 := by simp
      rw [e10]
      exact ⟨hx1a, hg1a⟩
    · intro x g h
      have h' : (∃ h, P2 = WeierstrassCurve.Affine.Point.some (F * (x)) (F ^ 2 * (g)) h) := by
        simpa using h
      obtain ⟨ex, eg⟩ := b12hA3_unique F hF0 W P2 _ _ x g hP2 h'
      rw [← ex, ← eg]
      have e01 : (((0, 1) : ℤ × ℤ).1 : K) * l1 + (((0, 1) : ℤ × ℤ).2 : K) * l2 = l2 := by simp
      rw [e01]
      exact ⟨hx2a, hg2a⟩
    · intro v hv x g h
      have h' := b12hA3_neg a b F W hW _ x g h
      rw [hQneg, neg_neg] at h'
      obtain ⟨hx, hg⟩ := hv x (-g) h'
      have eL : (((-v).1 : ℤ) : K) * l1 + (((-v).2 : ℤ) : K) * l2 = -((v.1 : K) * l1 + (v.2 : K) * l2) := by
        simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
        ring
      rw [eL]
      have hg' := b12hA3_apx_neg hg rfl
      rw [neg_neg] at hg'
      exact ⟨b12hA3_apx_congr hx (by rw [inv_neg]; ring), b12hA3_apx_congr hg' (by rw [inv_neg]; ring)⟩
    · intro v w hv hw hv0 hw0 hvw0 hvw hvnw c1 c2 c3 c4 x3 g3 h3
      obtain ⟨xa, ga, hxa⟩ := b12hA3_exists F hF0 W _ (hQ0 v hv0)
      obtain ⟨xb, gb, hxb⟩ := b12hA3_exists F hF0 W _ (hQ0 w hw0)
      have h3' : (∃ h, (v.1 • P1 + v.2 • P2) + (w.1 • P1 + w.2 • P2) =
          WeierstrassCurve.Affine.Point.some (F * (x3)) (F ^ 2 * (g3)) h) := by
        rw [← hQadd]; exact h3
      have hab' : xa ≠ xb := by
        intro e
        subst e
        rcases b12hA3_xeq F W _ _ xa ga gb hxa hxb with e | e
        · exact hvw (hQinj v w e)
        · exact hvnw (hQinj v (-w) (by rw [e, hQneg]))
      have hsub : xb - xa ≠ 0 := sub_ne_zero.mpr (Ne.symm hab')
      have hl : (gb - ga) / (xb - xa) * (xb - xa) = gb - ga := div_mul_cancel₀ _ hsub
      have hch := b12hA3_chord a b F hF0 W hW _ _ xa ga xb gb ((gb - ga) / (xb - xa)) _ _ hxa hxb hab' hl
        rfl rfl
      obtain ⟨ex, eg⟩ := b12hA3_unique F hF0 W _ x3 g3 _ _ h3' hch
      have eg' : g3 = -((gb - ga) / (xb - xa) * (x3 - xa) + ga) := by rw [eg, ex]
      obtain ⟨hxa1, hga1⟩ := hv xa ga hxa
      obtain ⟨hxb1, hgb1⟩ := hw xb gb hxb
      have eL : (((v + w).1 : ℤ) : K) * l1 + (((v + w).2 : ℤ) : K) * l2 =
          ((v.1 : K) * l1 + (v.2 : K) * l2) + ((w.1 : K) * l1 + (w.2 : K) * l2) := by
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
        ring
      rw [eL]
      have hLv := hL0 v hv0
      have hLw := hL0 w hw0
      have hsum : ((v.1 : K) * l1 + (v.2 : K) * l2) + ((w.1 : K) * l1 + (w.2 : K) * l2) ≠ 0 := by
        rw [← eL]
        exact hL0 (v + w) hvw0
      have hdiff : ((v.1 : K) * l1 + (v.2 : K) * l2) - ((w.1 : K) * l1 + (w.2 : K) * l2) ≠ 0 := by
        intro h
        have h' := hlam (v.1 - w.1) (v.2 - w.2) (by push_cast; linear_combination h)
        exact hvw (Prod.ext (by omega) (by omega))
      generalize ((v.1 : K) * l1 + (v.2 : K) * l2) = Lv at hxa1 hga1 hLv hsum hdiff ⊢
      generalize ((w.1 : K) * l1 + (w.2 : K) * l2) = Lw at hxb1 hgb1 hLw hsum hdiff ⊢
      have h12 : Lv⁻¹ - Lw⁻¹ ≠ 0 := by
        intro h
        apply hdiff
        rw [inv_inj.mp (sub_eq_zero.mp h), sub_self]
      have hs : Lv⁻¹ + Lw⁻¹ ≠ 0 := by
        rw [inv_add_inv hLv hLw]
        exact div_ne_zero hsum (mul_ne_zero hLv hLw)
      have hu3 : (Lv + Lw)⁻¹ * (Lv⁻¹ + Lw⁻¹) = Lv⁻¹ * Lw⁻¹ := by
        rw [inv_add_inv hLv hLw, ← mul_div_assoc, inv_mul_cancel₀ hsum, one_div, mul_inv]
      exact b12hA3_step a F hFa xa ga xb gb _ x3 g3 _ _ _ h12 hs hu3 hxa1 hga1 hxb1 hgb1 hab' hl ex eg'
  intro v hv x g hQ
  obtain ⟨hx, -⟩ := hS v x g hQ
  have hc : ((v.1 : K) * l1 + (v.2 : K) * l2)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (hL0 v hv))
  have hval := b12hA3_apx_v hx hc
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := K) hx0, WithZero.exp_inj,
    RatFunc.intDegree] at hval
  omega
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset
end


end OMA.B12glob3

theorem OMA.solution : OMA.R_oeis_a329478_R1_H3_R1_H2_R1_H2_R1.H2 := fun K _ _ _ => @OMA.B12glob3.b12h_inf_chain3 K _ _ _
