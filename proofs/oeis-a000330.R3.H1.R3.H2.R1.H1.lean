import OMAReductions.R_oeis_a000330_R3_H1_R3_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


namespace OMA.A000330Local

open Finset Polynomial
open scoped Pointwise BigOperators

def cubic {R : Type*} [Ring R] (x : R) : R := x ^ 3 - x

private theorem fiber_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] (y : F) :
    ((Finset.univ : Finset F).filter (fun x => cubic x = y)).card ≤ 3 := by
  let P : F[X] := X ^ 3 - X - C y
  have hP : P ≠ 0 := by
    intro h
    have hc := congrArg (fun q : F[X] => q.coeff 3) h
    simp [P, coeff_sub, coeff_X_pow, coeff_X] at hc
  have hd : P.natDegree ≤ 3 := by
    dsimp [P]
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have hs : (Finset.univ.filter (fun x : F => cubic x = y)) ⊆ P.roots.toFinset := by
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    simpa [P, Polynomial.IsRoot, cubic] using sub_eq_zero.mpr he
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))

set_option maxHeartbeats 2000000 in
/-- Three values of `x³ - x` represent every residue modulo every prime
at least five. -/
theorem three_cubics {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (z : ZMod p) :
    ∃ a b c : ZMod p, cubic a + cubic b + cubic c = z := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let A := (Finset.univ : Finset (ZMod p)).image cubic
  have hzero : (0 : ZMod p) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [cubic]⟩
  have hA : A.Nonempty := ⟨0, hzero⟩
  have hAA : (A+A).Nonempty := ⟨0+0, Finset.add_mem_add hzero hzero⟩
  have hfiber : p ≤ 3 * A.card := by
    calc
      p = (Finset.univ : Finset (ZMod p)).card := by simp
      _ = ∑ y ∈ A, ((Finset.univ : Finset (ZMod p)).filter (fun x => cubic x = y)).card :=
        Finset.card_eq_sum_card_image (f := cubic) Finset.univ
      _ ≤ ∑ _ ∈ A, 3 := Finset.sum_le_sum fun y _ => fiber_bound (F := ZMod p) y
      _ = _ := by simp [Nat.mul_comm]
  have hndvd : ¬ 3 ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have hstrict : p < 3 * A.card := by
    by_contra h
    have he : p = 3 * A.card := by omega
    exact hndvd ⟨A.card, he⟩
  have h2 := ZMod.cauchy_davenport hp hA hA
  have h3 := ZMod.cauchy_davenport hp hAA hA
  let S := (A+A)+A
  have hS : p-1 ≤ S.card := by
    apply le_trans (le_min (by omega) ?_) h3
    rcases le_total p (A.card + A.card - 1) with h | h
    · rw [min_eq_left h] at h2
      omega
    · rw [min_eq_right h] at h2
      omega
  have h0S : (0 : ZMod p) ∈ S := by
    convert Finset.add_mem_add (Finset.add_mem_add hzero hzero) hzero using 1
    norm_num
  have hneg_A {x : ZMod p} (hx : x ∈ A) : -x ∈ A := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨-a, Finset.mem_univ _, by unfold cubic; ring⟩
  have hneg_S {x : ZMod p} (hx : x ∈ S) : -x ∈ S := by
    obtain ⟨y, hy, c, hc, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hy
    rw [neg_add, neg_add]
    exact Finset.add_mem_add (Finset.add_mem_add (hneg_A ha) (hneg_A hb)) (hneg_A hc)
  have hz : z ∈ S := by
    by_contra hn
    have hn' : -z ∉ S := fun hz => hn (by simpa only [neg_neg] using hneg_S hz)
    have hzn : z ≠ -z := by
      intro he
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro h
        have h' := (ZMod.natCast_eq_zero_iff 2 p).mp h
        exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h')
      have hm : (2 : ZMod p) * z = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he
      exact hn (by rwa [(mul_eq_zero.mp hm).resolve_left htwo])
    have hc : (insert z (insert (-z) S)).card ≤ p := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert z (insert (-z) S)))
    rw [Finset.card_insert_of_notMem (by simp [hzn, hn]), Finset.card_insert_of_notMem hn'] at hc
    omega
  obtain ⟨y, hy, c, hc, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨x₁, h₁, x₂, h₂, rfl⟩ := Finset.mem_add.mp hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h₂
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨a, b, d, rfl⟩

/-- Even a critical value has a preimage at which the derivative is nonzero. -/
theorem regular_preimage {p : ℕ} (hp5 : 5 ≤ p) (x : ZMod p) :
    ∃ y : ZMod p, cubic y = cubic x ∧ 3 * y ^ 2 ≠ 1 := by
  by_cases h : 3 * x ^ 2 = 1
  · refine ⟨-2*x, ?_, ?_⟩
    · calc
        _ = cubic x - 3*x*(3*x^2 - 1) := by unfold cubic; ring
        _ = _ := by rw [h, sub_self, mul_zero, sub_zero]
    · have hfour : 3 * (-2*x)^2 = 4 := by
        calc
          _ = 4 * (3*x^2) := by ring
          _ = _ := by rw [h, mul_one]
      rw [hfour]
      intro he
      have hthree : (3 : ZMod p) = 0 := calc
        (3 : ZMod p) = (4 : ZMod p) - 1 := by ring
        _ = 0 := sub_eq_zero.mpr he
      have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
      exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) hdiv)
  · exact ⟨x, rfl, h⟩

/-- A solution modulo a prime with one coordinate available for lifting. -/
theorem regular_cubics_mod_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℤ) :
    ∃ a b c : ℤ, (p : ℤ) ∣ (a^3-a + (b^3-b) + (c^3-c) - m) ∧
      ¬ (p : ℤ) ∣ (3*a^2-1) := by
  obtain ⟨a, b, c, he⟩ := three_cubics hp hp5 (m : ZMod p)
  obtain ⟨x, hx, hr⟩ := regular_preimage hp5 a
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
  refine ⟨i, j, k, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr (by simpa only [cubic] using (show
      cubic (i : ZMod p) + cubic (j : ZMod p) + cubic (k : ZMod p) = (m : ZMod p) by rw [hx, he]))
  · intro hn
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    push_cast at h
    exact hr (sub_eq_zero.mp h)

end OMA.A000330Local


namespace OMA.A000330Local

/-- Lift a regular solution once by changing the first coordinate by a multiple
of the current modulus. -/
theorem lift_three_cubics_succ {p k : ℕ} (hp : p.Prime) (hk : 0 < k) {s t u m : ℤ}
    (h : (p : ℤ) ^ k ∣ s ^ 3 - s + (t ^ 3 - t) + (u ^ 3 - u) - m)
    (hs : ¬ (p : ℤ) ∣ 3 * s ^ 2 - 1) :
    ∃ a : ℤ, (p : ℤ) ^ k ∣ a - s ∧
      (p : ℤ) ^ (k + 1) ∣ a ^ 3 - a + (t ^ 3 - t) + (u ^ 3 - u) - m ∧
      ¬ (p : ℤ) ∣ 3 * a ^ 2 - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨q, hq⟩ := h
  let A : ZMod p := ((3 * s ^ 2 - 1 : ℤ) : ZMod p)
  have hA : A ≠ 0 := fun hA => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA)
  let D : ZMod p := -(q : ZMod p) / A
  let d : ℤ := D.val
  have hd : (d : ZMod p) = D := by
    simpa only [d, Int.cast_natCast] using ZMod.natCast_zmod_val D
  have hlinear : (p : ℤ) ∣ q + (3 * s ^ 2 - 1) * d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add, Int.cast_mul]
    change (q : ZMod p) + A * (d : ZMod p) = 0
    rw [hd, show D = -(q : ZMod p) * A⁻¹ by exact div_eq_mul_inv ..,
      mul_left_comm A, mul_inv_cancel₀ hA, mul_one, add_neg_cancel]
  let a := s + (p : ℤ) ^ k * d
  have ha : (p : ℤ) ^ k ∣ a - s := ⟨d, by dsimp [a]; ring⟩
  have hpK : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ hk.ne'
  have hquad : (p : ℤ) ∣ (p : ℤ) ^ k * (3 * s * d ^ 2 + (p : ℤ) ^ k * d ^ 3) :=
    dvd_mul_of_dvd_left hpK _
  obtain ⟨q', hq'⟩ := dvd_add hlinear hquad
  refine ⟨a, ha, ⟨q', ?_⟩, ?_⟩
  · calc
      a ^ 3 - a + (t ^ 3 - t) + (u ^ 3 - u) - m =
          (s ^ 3 - s + (t ^ 3 - t) + (u ^ 3 - u) - m) + (p : ℤ) ^ k *
            ((3 * s ^ 2 - 1) * d + (p : ℤ) ^ k * (3 * s * d ^ 2 + (p : ℤ) ^ k * d ^ 3)) := by
        dsimp [a]
        ring
      _ = (p : ℤ) ^ k *
          (q + (3 * s ^ 2 - 1) * d + (p : ℤ) ^ k * (3 * s * d ^ 2 + (p : ℤ) ^ k * d ^ 3)) := by
        rw [hq]
        ring
      _ = (p : ℤ) ^ (k + 1) * q' := by rw [hq', pow_succ]; ring
  · intro hn
    have hdiff : (p : ℤ) ∣ (3 * a ^ 2 - 1) - (3 * s ^ 2 - 1) := by
      rw [show (3 * a ^ 2 - 1) - (3 * s ^ 2 - 1) = (a - s) * (3 * (a + s)) by ring]
      exact dvd_mul_of_dvd_left (hpK.trans ha) _
    apply hs
    rw [show 3 * s ^ 2 - 1 = (3 * a ^ 2 - 1) - ((3 * a ^ 2 - 1) - (3 * s ^ 2 - 1)) by ring]
    exact dvd_sub hn hdiff

/-- A solution modulo a prime with one regular coordinate lifts to every power
of that prime, with the other two coordinates unchanged. -/
theorem lift_three_cubics {p : ℕ} (hp : p.Prime) {s t u m : ℤ}
    (h : (p : ℤ) ∣ s ^ 3 - s + (t ^ 3 - t) + (u ^ 3 - u) - m)
    (hs : ¬ (p : ℤ) ∣ 3 * s ^ 2 - 1) (k : ℕ) :
    ∃ a : ℤ, (p : ℤ) ∣ a - s ∧
      (p : ℤ) ^ k ∣ a ^ 3 - a + (t ^ 3 - t) + (u ^ 3 - u) - m ∧
      ¬ (p : ℤ) ∣ 3 * a ^ 2 - 1 := by
  cases k with
  | zero => exact ⟨s, by simp, by simp, hs⟩
  | succ k =>
    induction k with
    | zero => exact ⟨s, by simp, by simpa using h, hs⟩
    | succ k ih =>
      obtain ⟨a, ha, hsol, hreg⟩ := ih
      obtain ⟨b, hb, hsol', hreg'⟩ := lift_three_cubics_succ hp (Nat.succ_pos _) hsol hreg
      have hba := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans hb
      refine ⟨b, ?_, hsol', hreg'⟩
      rw [show b - s = (b - a) + (a - s) by ring]
      exact dvd_add hba ha

end OMA.A000330Local


namespace OMA.A000330Local

/-- The generalized square pyramidal number at an integer index. -/
def squarePyr (a : ℤ) : ℤ := a * (a + 1) * (2*a + 1) / 6

private theorem product_dvd_six (a : ℤ) : 6 ∣ a * (a + 1) * (2*a + 1) := by
  let r := a % 6
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr6 : r < 6 := Int.emod_lt_of_pos _ (by decide)
  have hc : a ≡ r [ZMOD 6] := (Int.mod_modEq _ _).symm
  have hp := (hc.mul (hc.add_right 1)).mul ((hc.mul_left 2).add_right 1)
  have hz : r * (r + 1) * (2*r + 1) ≡ 0 [ZMOD 6] := by
    generalize he : r = t at hr0 hr6 ⊢
    interval_cases t <;> decide
  exact Int.modEq_zero_iff_dvd.mp (hp.trans hz)

theorem squarePyr_cubic (a : ℤ) : 24 * squarePyr a = cubic (2*a+1) := by
  have h6 : 6 * squarePyr a = a * (a + 1) * (2*a + 1) := by
    unfold squarePyr
    rw [mul_comm]
    exact Int.ediv_mul_cancel (product_dvd_six a)
  calc
    _ = 4 * (6 * squarePyr a) := by ring
    _ = _ := by rw [h6]; unfold cubic; ring

/-- A two-parameter family of actual integer representations. In particular,
`b = -1` yields the negatives of squares and `b = 1` yields one less than each square. -/
theorem squarePyr_product_family (a b : ℤ) :
    a*b*(a+b+1) = squarePyr (-a-1) + squarePyr (-b-1) + squarePyr (a+b) := by
  apply mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0)
  calc
    _ = cubic (2*(-a-1)+1) + cubic (2*(-b-1)+1) + cubic (2*(a+b)+1) := by unfold cubic; ring
    _ = _ := by
      rw [← squarePyr_cubic, ← squarePyr_cubic, ← squarePyr_cubic]
      ring

private theorem odd_representative {u m : ℤ} (hm : Odd m) :
    ∃ a : ℤ, (2*a + 1) ≡ u [ZMOD m] := by
  obtain ⟨q, hq⟩ := hm
  refine ⟨(q + 1)*u + q, Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨-(u+1), ?_⟩
  rw [hq]
  ring

/-- Every target is represented modulo each power of a prime at least five. -/
theorem pyramidal_mod_large_prime_power {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) (m : ℤ) :
    ∃ a b c : ℤ, (p : ℤ)^k ∣ squarePyr a + squarePyr b + squarePyr c - m := by
  obtain ⟨x, y, z, hxyz, hxreg⟩ := regular_cubics_mod_prime hp hp5 (24*m)
  obtain ⟨w, _, hw, _⟩ := lift_three_cubics hp hxyz hxreg k
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hodd : Odd ((p : ℤ)^k) := (show Odd (p : ℤ) from ⟨r, by exact_mod_cast hr⟩).pow
  obtain ⟨a, ha⟩ := odd_representative (u := w) hodd
  obtain ⟨b, hb⟩ := odd_representative (u := y) hodd
  obtain ⟨c, hc⟩ := odd_representative (u := z) hodd
  let N := p^k
  have hp2 := show ¬ p ∣ 2 from fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have hp3 := show ¬ p ∣ 3 from fun h => (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h)
  have hcop : Nat.Coprime p 24 := hp.coprime_iff_not_dvd.mpr (by
    change ¬ p ∣ 2^3 * 3
    exact hp.not_dvd_mul (fun h => hp2 (hp.dvd_of_dvd_pow h)) hp3)
  have hunit : IsUnit (24 : ZMod N) := (ZMod.isUnit_iff_coprime 24 N).mpr (hcop.symm.pow_right k)
  have hcub : cubic w + cubic y + cubic z ≡ 24*m [ZMOD (p : ℤ)^k] :=
    (Int.modEq_iff_dvd.mpr hw).symm
  have hmod : 24*(squarePyr a + squarePyr b + squarePyr c) ≡ 24*m [ZMOD (N : ℤ)] := by
    rw [Nat.cast_pow, mul_add, mul_add, squarePyr_cubic, squarePyr_cubic, squarePyr_cubic]
    have hmap (x y : ℤ) (h : x ≡ y [ZMOD (p : ℤ)^k]) : cubic x ≡ cubic y [ZMOD (p : ℤ)^k] :=
      (h.pow 3).sub h
    exact (((hmap _ _ ha).add (hmap _ _ hb)).add (hmap _ _ hc)).trans hcub
  have he := (ZMod.intCast_eq_intCast_iff _ _ N).2 hmod
  push_cast at he
  have hsum := hunit.mul_left_cancel he
  have hcast : (m : ZMod N) = ((squarePyr a + squarePyr b + squarePyr c : ℤ) : ZMod N) := by
    push_cast
    exact hsum.symm
  exact ⟨a, b, c, by simpa only [N, Nat.cast_pow] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub m (squarePyr a + squarePyr b + squarePyr c) N).mp hcast⟩

end OMA.A000330Local


namespace OMA.A000330Local

private theorem squarePyr_product (a : ℤ) : 6 * squarePyr a = a * (a + 1) * (2 * a + 1) := by
  have h := squarePyr_cubic a
  change 24 * squarePyr a = (2 * a + 1) ^ 3 - (2 * a + 1) at h
  rw [show (2 * a + 1) ^ 3 - (2 * a + 1) = 4 * (a * (a + 1) * (2 * a + 1)) by ring] at h
  omega

/-- The compressed pyramidal polynomial permutes a finite ring when its
parameter is nilpotent. -/
theorem compressedPyr_surjective_of_nilpotent {R : Type*} [CommRing R] [Finite R]
    (P : R) (hP : IsNilpotent P) :
    Function.Surjective (fun a : R => a * (P * a + 1) * (2 * P * a + 1)) := by
  apply Finite.surjective_of_injective
  intro a b hab
  let A := 2 * P * (a ^ 2 + a * b + b ^ 2) + 3 * (a + b)
  have hunit : IsUnit (1 + P * A) :=
    ((Commute.all _ _).isNilpotent_mul_right hP).isUnit_one_add
  have hprod : (a - b) * (1 + P * A) = 0 * (1 + P * A) := by
    rw [zero_mul, show (a - b) * (1 + P * A) =
      a * (P * a + 1) * (2 * P * a + 1) - b * (P * b + 1) * (2 * P * b + 1) by
        dsimp [A]
        ring, sub_eq_zero.mpr hab]
  exact sub_eq_zero.mp (hunit.mul_right_cancel hprod)

theorem compressedPyr_surjective_zmod_pow (p D k : ℕ) (hp : 0 < p) (hD : p ∣ D) :
    Function.Surjective (fun a : ZMod (p ^ k) =>
      a * ((D : ZMod (p ^ k)) * a + 1) * (2 * (D : ZMod (p ^ k)) * a + 1)) := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  apply compressedPyr_surjective_of_nilpotent
  obtain ⟨d, rfl⟩ := hD
  rw [Nat.cast_mul]
  exact (Commute.all _ _).isNilpotent_mul_right ⟨k, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩

theorem compressedPyr_six_surjective (p k : ℕ) (hp : 0 < p) (hdiv : p ∣ 6) :
    Function.Surjective (fun a : ZMod (p ^ k) => a * (6 * a + 1) * (12 * a + 1)) := by
  simpa only [Nat.cast_ofNat, show (2 : ZMod (p ^ k)) * 6 = 12 by ring] using
    compressedPyr_surjective_zmod_pow p 6 k hp hdiv

/-- When `p` is coprime to `6 / p`, a single pyramidal number represents every
class modulo `p^k` using an index divisible by `p`. -/
theorem squarePyr_surjective_power_of_factor (p c k : ℕ) (hp : 0 < p)
    (hpc : p * c = 6) (hcop : c.Coprime p) (m : ℤ) :
    ∃ a : ℤ, (p : ℤ) ^ k ∣ squarePyr a - m := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne'⟩
  have hmul (b : ℤ) : (c : ℤ) * squarePyr ((p : ℤ) * b) =
      b * ((p : ℤ) * b + 1) * (2 * (p : ℤ) * b + 1) := by
    have hpcI : (p : ℤ) * (c : ℤ) = 6 := by exact_mod_cast hpc
    apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne')
    calc
      _ = 6 * squarePyr ((p : ℤ) * b) := by rw [← mul_assoc, hpcI]
      _ = _ := by rw [squarePyr_product]; ring
  obtain ⟨b, hb⟩ := compressedPyr_surjective_zmod_pow p p k hp (dvd_refl p)
    ((c : ZMod (p ^ k)) * (m : ZMod (p ^ k)))
  let a : ℤ := (p : ℤ) * (b.val : ℤ)
  have hEq : (c : ZMod (p ^ k)) * (squarePyr a : ZMod (p ^ k)) =
      b * ((p : ZMod (p ^ k)) * b + 1) * (2 * (p : ZMod (p ^ k)) * b + 1) := by
    have hCast := congrArg (fun x : ℤ => (x : ZMod (p ^ k))) (hmul (b.val : ℤ))
    change (((c : ℤ) * squarePyr a : ℤ) : ZMod (p ^ k)) = _ at hCast
    push_cast at hCast
    simpa only [ZMod.natCast_zmod_val] using hCast
  have hu : IsUnit (c : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).2 (hcop.pow_right k)
  have ha := hu.mul_left_cancel (hEq.trans hb)
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ squarePyr a - m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact ha
  exact ⟨a, by simpa only [Nat.cast_pow] using hdvd⟩

theorem squarePyr_surjective_small_prime_power {p : ℕ} (hp : p = 2 ∨ p = 3) (k : ℕ) (m : ℤ) :
    ∃ a : ℤ, (p : ℤ) ^ k ∣ squarePyr a - m := by
  rcases hp with rfl | rfl
  · exact squarePyr_surjective_power_of_factor 2 3 k (by decide) (by decide) (by decide) m
  · exact squarePyr_surjective_power_of_factor 3 2 k (by decide) (by decide) (by decide) m

end OMA.A000330Local


namespace OMA.A000330Local

def scaledPyr {R : Type*} [Ring R] (a : R) : R := a*(6*a+1)*(12*a+1)

private theorem scaled_cubic {R : Type*} [CommRing R] (a : R) :
    24 * scaledPyr a = cubic (12*a+1) := by unfold scaledPyr cubic; ring

private theorem scaled_eq_square (a : ℤ) : squarePyr (6*a) = scaledPyr a := by
  have h := squarePyr_cubic (6*a)
  rw [show 2*(6*a)+1=12*a+1 by ring, ← scaled_cubic] at h
  omega

private theorem coprime_twentyfour {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 24 p := by
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  have hp2 := show ¬ p ∣ 2 from fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have hp3 := show ¬ p ∣ 3 from fun h => (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h)
  change ¬ p ∣ 2^3 * 3
  exact hp.not_dvd_mul (fun h => hp2 (hp.dvd_of_dvd_pow h)) hp3

private theorem scaled_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) (z : ZMod (p^k)) :
    ∃ a b c : ZMod (p^k), scaledPyr a + scaledPyr b + scaledPyr c = z := by
  let _ : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  by_cases hp5 : 5 ≤ p
  · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    obtain ⟨x, y, v, hres, hreg⟩ := regular_cubics_mod_prime hp hp5 (24*m)
    obtain ⟨w, _, hw, _⟩ := lift_three_cubics hp hres hreg k
    have h24 := (coprime_twentyfour hp hp5).pow_right k
    have unit24 : IsUnit (24 : ZMod (p^k)) := (ZMod.isUnit_iff_coprime 24 _).2 h24
    have unit12 : IsUnit (12 : ZMod (p^k)) :=
      (ZMod.isUnit_iff_coprime 12 _).2 (h24.of_dvd_left (by decide))
    obtain ⟨inv, hinv⟩ := unit12.exists_left_inv
    have coord (s : ℤ) : ∃ a : ZMod (p^k), 12 * a + 1 = (s : ZMod (p^k)) := by
      refine ⟨inv * ((s : ZMod (p^k)) - 1), ?_⟩
      have hprod : (12 : ZMod (p^k)) * inv = 1 := by rwa [mul_comm]
      rw [← mul_assoc, hprod, one_mul, sub_add_cancel]
    obtain ⟨a, ha⟩ := coord w
    obtain ⟨b, hb⟩ := coord y
    obtain ⟨c, hc⟩ := coord v
    have hm : (w^3-w + (y^3-y) + (v^3-v) - 24*m : ℤ) ≡ 0 [ZMOD ((p^k : ℕ) : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (by simpa only [Nat.cast_pow] using hw)
    have hcub := (ZMod.intCast_eq_intCast_iff _ _ (p^k)).2 hm
    push_cast at hcub
    refine ⟨a, b, c, unit24.mul_left_cancel ?_⟩
    rw [mul_add, mul_add, scaled_cubic, scaled_cubic, scaled_cubic, ha, hb, hc]
    simpa only [cubic] using sub_eq_zero.mp hcub
  · have hp6 : p ∣ 6 := by
      have hlo := hp.two_le
      interval_cases p
      · decide
      · decide
      · exact ((by decide : ¬ Nat.Prime 4) hp).elim
    obtain ⟨a, ha⟩ := compressedPyr_six_surjective p k hp.pos hp6 z
    exact ⟨a, 0, 0, by simpa [scaledPyr] using ha⟩

private theorem scaled_all_moduli (n : ℕ) (hn : 0 < n) (z : ZMod n) :
    ∃ a b c : ZMod n, scaledPyr a + scaledPyr b + scaledPyr c = z := by
  refine Nat.recOnPrimeCoprime (motive := fun n => 0 < n → ∀ z : ZMod n,
    ∃ a b c : ZMod n, scaledPyr a + scaledPyr b + scaledPyr c = z) ?_ ?_ ?_ n hn z
  · omega
  · intro p k hp _ z
    exact scaled_prime_power hp k z
  · intro m n hm hn hc sm sn _ z
    let e := ZMod.chineseRemainder hc
    obtain ⟨a₁, b₁, c₁, h₁⟩ := sm (by omega) (e z).1
    obtain ⟨a₂, b₂, c₂, h₂⟩ := sn (by omega) (e z).2
    refine ⟨e.symm (a₁,a₂), e.symm (b₁,b₂), e.symm (c₁,c₂), e.injective ?_⟩
    have he (v : ZMod m × ZMod n) : e (scaledPyr (e.symm v)) = scaledPyr v := by
      have h6 : e (6 : ZMod (m * n)) = 6 := map_ofNat e.toRingHom 6
      have h12 : e (12 : ZMod (m * n)) = 12 := map_ofNat e.toRingHom 12
      simp [scaledPyr, h6, h12]
    rw [map_add, map_add, he, he, he]
    exact Prod.ext h₁ h₂

/-- Every integer is a sum of three generalized square pyramidal numbers modulo
every positive modulus, even if all three indices are restricted to multiples of six. -/
theorem pyramidal_mod_everywhere (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ∃ a b c : ℤ, (n : ℤ) ∣ squarePyr (6*a) + squarePyr (6*b) + squarePyr (6*c) - m := by
  obtain ⟨a, b, c, he⟩ := scaled_all_moduli n hn (m : ZMod n)
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
  refine ⟨x, y, z, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [scaled_eq_square, scaled_eq_square, scaled_eq_square]
  unfold scaledPyr at he ⊢
  push_cast
  exact sub_eq_zero.mpr he

end OMA.A000330Local

private theorem A000330_square_matches (a : ℤ) :
    OMA.S_oeis_a000330.generalizedPolygonalPyramidal 4 a = OMA.A000330Local.squarePyr a := by
  unfold OMA.S_oeis_a000330.generalizedPolygonalPyramidal OMA.A000330Local.squarePyr
  norm_num

theorem OMA.solution : OMA.R_oeis_a000330_R3_H1_R3_H2_R1.H1 := by
  constructor
  · intro z m hm
    simpa only [A000330_square_matches] using OMA.A000330Local.pyramidal_mod_everywhere m hm z
  · intro u v
    refine ⟨-u-1, -v-1, u+v, ?_⟩
    simpa only [A000330_square_matches] using OMA.A000330Local.squarePyr_product_family u v

