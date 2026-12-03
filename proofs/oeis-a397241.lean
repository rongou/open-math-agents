import OMAStatements.S_oeis_a397241
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.P_oeis_a397241

open PowerSeries OMA.S_oeis_a397241

private lemma coeff_pow_diff {R : Type*} [CommRing R] (f g : PowerSeries R) (n m : ℕ)
    (h0 : constantCoeff f = 1) (hagree : ∀ k < n, coeff k f = coeff k g) (hn : 0 < n) :
    coeff n (f ^ m) - coeff n (g ^ m) = (m : R) * (coeff n f - coeff n g) := by
  have hg0 : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff, ← hagree 0 hn, coeff_zero_eq_constantCoeff, h0]
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ n ∣ f - g := X_pow_dvd_iff.mpr fun k hk => by simp [hagree k hk]
  have shift : ∀ U : PowerSeries R, coeff n (X ^ n * U) = constantCoeff U := fun U => by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  have hfac : f ^ m - g ^ m = X ^ n * (T * ∑ i ∈ Finset.range m, f ^ i * g ^ (m - 1 - i)) := by
    rw [← (Commute.all f g).mul_geom_sum₂ m, hT, mul_assoc]
  rw [← map_sub, hfac, shift, map_mul,
    show constantCoeff T = coeff n f - coeff n g by rw [← map_sub, hT, shift], mul_comm]
  simp [h0, hg0]

private lemma coeff_U_pow (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, coeff k ((mk fun _ => (1 : ZMod 2)) ^ m) = (Nat.choose (k + m - 1) k : ZMod 2) := by
  induction m with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => intro k; simp
    | succ i =>
      intro k
      rw [pow_succ, coeff_mul]
      have h1 : ∀ p ∈ Finset.antidiagonal k,
          coeff p.1 ((mk fun _ => (1 : ZMod 2)) ^ (i + 1)) * coeff p.2 (mk fun _ => (1 : ZMod 2)) =
            (Nat.choose (p.1 + i) p.1 : ZMod 2) := fun p _ => by
        rw [ih (by omega) p.1, coeff_mk, mul_one, show p.1 + (i + 1) - 1 = p.1 + i by omega]
      rw [Finset.sum_congr rfl h1, ← Nat.cast_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x _ => Nat.choose (x + i) x),
        show k + (i + 1 + 1) - 1 = k + i + 1 by omega]
      congr 1; clear h1 ih
      induction k with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, iht, show t + 1 + i = t + i + 1 by omega]
        exact (Nat.choose_succ_succ (t + i + 1) t).symm

private lemma even_central (m : ℕ) (hm : 1 ≤ m) : 2 ∣ Nat.choose (2 * m) m := by
  have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
  rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at h
  exact ⟨Nat.choose (2 * m - 1) (m - 1), Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by linarith)⟩

theorem solution : type_of% @OMA.S_oeis_a397241.main := by
  intro A hA0 hA1 hEq n
  rw [← ZMod.intCast_eq_one_iff_odd]
  let a : PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2)) A
  let U : PowerSeries (ZMod 2) := mk fun _ => 1
  suffices h : ∀ k : ℕ, coeff k a = 1 by
    simpa [a, coeff_map] using h n
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · change (Int.castRingHom (ZMod 2)) (coeff 0 A) = 1
      rw [coeff_zero_eq_constantCoeff, hA0, map_one]
    · change (Int.castRingHom (ZMod 2)) (coeff 1 A) = 1
      rw [hA1, map_one]
    · set r := j + 2
      have hagree : ∀ t < r, coeff t a = coeff t U := fun t ht => by rw [ih t ht, coeff_mk]
      have ha0 : constantCoeff a = 1 := by rw [← coeff_zero_eq_constantCoeff]; exact ih 0 (by omega)
      have hd1 := coeff_pow_diff a U r r ha0 hagree (by omega)
      have hd2 := coeff_pow_diff a U r (r + 1) ha0 hagree (by omega)
      have hrel := congrArg (Int.castRingHom (ZMod 2)) (hEq r (by omega))
      simp only [map_mul, map_sub, map_one, map_natCast, ← coeff_map, map_pow] at hrel
      have hU1 : (r : ZMod 2) * coeff r (U ^ r) = 0 := by
        rw [coeff_U_pow r (by omega) r, show r + r - 1 = 2 * r - 1 by omega, ← Nat.cast_mul,
          ZMod.natCast_eq_zero_iff]
        rcases Nat.even_or_odd' r with ⟨m, hm | hm⟩
        · exact dvd_mul_of_dvd_left ⟨m, hm⟩ _
        · have h := Nat.add_one_mul_choose_eq (4 * m) (2 * m)
          rw [hm, show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega,
            show (2 * m + 1) * Nat.choose (4 * m + 1) (2 * m + 1) = (4 * m + 1) * Nat.choose (4 * m) (2 * m) by linarith]
          exact dvd_mul_of_dvd_right (by simpa [show 2 * (2 * m) = 4 * m by ring] using even_central (2 * m) (by omega)) _
      have hU2 : coeff r (U ^ (r + 1)) = 0 := by
        rw [coeff_U_pow (r + 1) (by omega) r, show r + (r + 1) - 1 = 2 * r by omega,
          ZMod.natCast_eq_zero_iff]
        exact even_central r (by omega)
      rw [coeff_mk] at hd1 hd2
      change (r : ZMod 2) * coeff r (a ^ r) = ((r : ZMod 2) - 1) * coeff r (a ^ (r + 1)) at hrel
      have hcoef : (r : ZMod 2) * r - ((r : ZMod 2) - 1) * ((r + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast; ring
      have hzero : coeff r a - 1 = 0 := by
        linear_combination (coeff r a - 1) * (-hcoef) - (r : ZMod 2) * hd1 + ((r : ZMod 2) - 1) * hd2 -
          hU1 + ((r : ZMod 2) - 1) * hU2 + hrel
      exact sub_eq_zero.mp hzero

end OMA.P_oeis_a397241

theorem OMA.solution : type_of% @OMA.S_oeis_a397241.main := OMA.P_oeis_a397241.solution
