import OMAReductions.R_oeis_a002893_R1_H2_R1

/-!
# Degrees above 10000: three infinite families settled, the rest split by parity

This reduction proves Sun's irreducibility statement outright for three infinite
families of degrees n above 10000 that are not prime powers:

* n = 2 p^(r+1) for every prime p at least 5 with ten a quadratic nonresidue modulo p
  and 6^(p-1) not congruent to 1 modulo p squared (generalized Eisenstein argument at p);
* n = 3 p^(r+1) for p in [11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] and every r
  (orbit of length three of x^p in the Galois ring of degree 3 over the integers modulo
  p squared, checked by explicit certificates; the merged parent also certifies
  p = 211, 227, 257, 277, 313, 317, left out here only to keep the check under the memory limit);
* n = 2^r + 1 for every r (first two coefficients and a 2-adic congruence).

What stays open: every other degree above 10000 that is not a prime power, split into
the odd ones (H1) and the even ones (H2). Both are still infinite and open; this file
does not settle Sun's conjecture for them.

The first two family blocks are copied, with namespaces renamed and otherwise unchanged,
from the merged reductions/oeis-a002893.R1.H2.R1.H2.R1.lean, which copies them from the
merged reductions/oeis-a002893.R3.lean (Credit: `teamwong111`), which itself adapts
Apache 2.0 code from the mathematics.distributed.systems project and from
reductions/oeis-a002893.R1.lean. The third block is copied from the merged
reductions/oeis-a002893.R1.H2.R2.lean with namespaces renamed and only linter clean-ups
(unused simp arguments dropped, letI written as let). Source of the conjecture: https://oeis.org/A002893
-/

open Polynomial Finset
namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

lemma prime_dvd_choose_mul_prime_pow_of_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (r a k : ℕ), ¬ (p ^ r ∣ k) → p ∣ (a * p ^ r).choose k
  | 0, _, _, hk => absurd (one_dvd _) hk
  | r + 1, a, k, hk => by
    have : Fact p.Prime := ⟨hp⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a * p ^ (r + 1)) (k := k) (p := p)
    have hmod0 : a * p ^ (r + 1) % p = 0 := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ p
    have hdiv : a * p ^ (r + 1) / p = a * p ^ r := by
      rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ hp.pos
    rw [hmod0, hdiv] at hluc
    by_cases hk0 : k % p = 0
    · have hndvd : ¬ (p ^ r ∣ k / p) := fun ⟨q, hq⟩ => hk ⟨q, by
        have hk_eq : k = p * (k / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk0)).symm
        rw [hk_eq, hq, pow_succ]; ring⟩
      have hih := prime_dvd_choose_mul_prime_pow_of_not_dvd hp r a (k / p) hndvd
      exact Nat.modEq_zero_iff_dvd.mp (hluc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hih _)))
    · have hch0 : (0 : ℕ).choose (k % p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, zero_mul] at hluc
      exact Nat.modEq_zero_iff_dvd.mp hluc

lemma one_add_X_pow_prime_decomp {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod (p ^ 2))[X],
      (1 + X : (ZMod (p ^ 2))[X]) ^ p = 1 + X ^ p + C (p : ZMod (p ^ 2)) * g ∧
      ∀ i, p ∣ i → g.coeff i = 0 := by
  let g : (ZMod (p ^ 2))[X] :=
    ∑ k ∈ Finset.Ico 1 p, C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k
  refine ⟨g, ?_, ?_⟩
  · rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ico 1 p)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have hp2 := hp.two_le; omega
    rw [hsplit, Finset.sum_insert (by simp [show (0 : ℕ) ≠ p by have := hp.two_le; omega]),
      Finset.sum_insert (by simp)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 1 p, X ^ k * (p.choose k : (ZMod (p ^ 2))[X]) =
        ∑ k ∈ Finset.Ico 1 p, C (p : ZMod (p ^ 2)) * (C (((p.choose k / p : ℕ) : ZMod (p ^ 2))) * X ^ k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_Ico.mp hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self (by omega) hk'.2
      have hmul : p * (p.choose k / p) = p.choose k := Nat.mul_div_cancel' hd
      conv_lhs => rw [← hmul]
      rw [← Polynomial.C_eq_natCast, Nat.cast_mul, map_mul]; ring
    rw [hsum_eq]; ring
  · intro i hi
    dsimp [g]; rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hne : i ≠ k := fun h => by
      subst h; exact absurd (Nat.le_of_dvd (by omega) hi) (by omega)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne, mul_zero]

lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {U δ : R} (hδ : δ ^ 2 = 0) :
    ∀ m : ℕ, (U + δ) ^ m = U ^ m + (m : R) * U ^ (m - 1) * δ
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := add_pow_of_sq_zero (U := U) hδ (m + 1)
    calc (U + δ) ^ (m + 2)
        = (U + δ) ^ (m + 1) * (U + δ) := pow_succ _ _
      _ = (U ^ (m + 1) + ((m + 1 : ℕ) : R) * U ^ m * δ) * (U + δ) := by rw [ih]; rfl
      _ = U ^ (m + 1) * U + U ^ (m + 1) * δ + ((m + 1 : ℕ) : R) * (U ^ m * U) * δ +
            ((m + 1 : ℕ) : R) * U ^ m * δ ^ 2 := by ring
      _ = U ^ (m + 2) + ((m + 2 : ℕ) : R) * U ^ (m + 1) * δ := by
          rw [hδ, mul_zero, add_zero, ← pow_succ U (m + 1), ← pow_succ U m]
          push_cast; ring

lemma coeff_one_add_X_pow_pow_eq_zero {R : Type*} [CommRing R] {p m i : ℕ}
    (hi : ¬ p ∣ i) : ((1 + X ^ p : R[X]) ^ m).coeff i = 0 := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)), ← Polynomial.C_eq_natCast,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hne : i ≠ p * j := fun h => hi ⟨j, h⟩
  rw [if_neg hne, mul_zero]

lemma coeff_mul_eq_zero_of_dvd {R : Type*} [CommRing R] {p : ℕ} {f g : R[X]}
    (hf : ∀ i, ¬ p ∣ i → f.coeff i = 0) (hg : ∀ j, p ∣ j → g.coeff j = 0)
    {k : ℕ} (hk : p ∣ k) : (f * g).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = k := by simpa using hx
  by_cases hx1 : p ∣ x.1
  · have hx2 : p ∣ x.2 := (Nat.dvd_add_right hx1).mp (hsum ▸ hk)
    rw [hg x.2 hx2, mul_zero]
  · rw [hf x.1 hx1, zero_mul]

/-- One-step Babbage congruence: `(a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2]` for every prime `p`. -/
theorem choose_mul_prime_modEq_sq {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  obtain ⟨g, hg_eq, hg_zero⟩ := one_add_X_pow_prime_decomp hp
  have hp2 : (C (p : ZMod (p ^ 2)) * g : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
    have h0 : (C (p : ZMod (p ^ 2)) : (ZMod (p ^ 2))[X]) ^ 2 = 0 := by
      rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
    rw [mul_pow, h0, zero_mul]
  have hpow : (1 + X : (ZMod (p ^ 2))[X]) ^ (a * p) =
      (1 + X ^ p) ^ a +
      (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) * (C (p : ZMod (p ^ 2)) * g) := by
    rw [mul_comm a p, pow_mul, hg_eq]
    exact add_pow_of_sq_zero hp2 a
  have hc := congrArg (fun f => f.coeff (b * p)) hpow
  have hlhs : ((1 + X : (ZMod (p ^ 2))[X]) ^ (a * p)).coeff (b * p) =
      ((a * p).choose (b * p) : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) X, add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b * p ≤ a * p
    · rw [Finset.sum_eq_single (b * p)]
      · simp
      · intro j _ hjb
        rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjb), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, mul_comm (X ^ j), ← Polynomial.C_eq_natCast,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hrhs1 : ((1 + X ^ p : (ZMod (p ^ 2))[X]) ^ a).coeff (b * p) =
      (a.choose b : ZMod (p ^ 2)) := by
    rw [add_comm (1 : (ZMod (p ^ 2))[X]) (X ^ p), add_pow, Polynomial.finsetSum_coeff]
    by_cases hba : b ≤ a
    · rw [Finset.sum_eq_single b]
      · simp [← pow_mul, mul_comm p b]
      · intro j _ hjb
        rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : b * p ≠ p * j := fun h => hjb (Nat.mul_right_cancel hp.pos (by linarith))
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hba)) hnot
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, mul_one, ← pow_mul, mul_comm (X ^ (p * j)),
        ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : b * p ≠ p * j := fun h => by
        have := Nat.mul_right_cancel hp.pos (by linarith : j * p = b * p); omega
      rw [if_neg hne, mul_zero]
  have hrhs2 : ((a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
      (C (p : ZMod (p ^ 2)) * g)).coeff (b * p) = 0 := by
    have hrearr : (a : (ZMod (p ^ 2))[X]) * (1 + X ^ p) ^ (a - 1) *
        (C (p : ZMod (p ^ 2)) * g) =
        (C ((a * p : ℕ) : ZMod (p ^ 2)) * (1 + X ^ p) ^ (a - 1)) * g := by
      rw [Nat.cast_mul, map_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]; ring
    rw [hrearr]
    apply coeff_mul_eq_zero_of_dvd (p := p)
    · intro i hi; rw [Polynomial.coeff_C_mul, coeff_one_add_X_pow_pow_eq_zero hi, mul_zero]
    · exact hg_zero
    · exact ⟨b, mul_comm b p⟩
  rw [hlhs, Polynomial.coeff_add, hrhs1, hrhs2, add_zero] at hc
  exact hc

/-- **Universal Babbage Congruence**: `(a * p ^ r).choose (b * p ^ r) ≡ a.choose b [MOD p ^ 2]`. -/
theorem choose_mul_prime_pow_modEq_sq {p : ℕ} (hp : p.Prime) :
    ∀ (r a b : ℕ), (a * p ^ r).choose (b * p ^ r) ≡ a.choose b [MOD p ^ 2]
  | 0, a, b => by simp; rfl
  | r + 1, a, b => by
    have h1 : (a * p ^ (r + 1)).choose (b * p ^ (r + 1)) =
        ((a * p ^ r) * p).choose ((b * p ^ r) * p) := by simp [pow_succ, mul_assoc]
    rw [h1]
    exact (choose_mul_prime_modEq_sq hp (a * p ^ r) (b * p ^ r)).trans
      (choose_mul_prime_pow_modEq_sq hp r a b)

lemma f_coeff {f : ℕ → ℤ[X]}
    (hf : ∀ n : ℕ, f n = ∑ k ∈ Finset.range (n+1),
      C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k) (n k : ℕ) :
    (f n).coeff k = if k ≤ n then ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) else 0 := by
  rw [hf]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hjk), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma prime_sq_dvd_sunCoeff_of_not_dvd {p : ℕ} (hp : p.Prime) (r a k : ℕ)
    (hk : ¬ (p ^ r ∣ k)) : p ^ 2 ∣ (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) (a * p ^ r) k := by
  have hd : p ∣ (a * p ^ r).choose k := prime_dvd_choose_mul_prime_pow_of_not_dvd hp r a k hk
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _

lemma sunCoeff_mul_prime_pow_modEq_sq {p : ℕ} (hp : p.Prime) (r a d : ℕ) :
    (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) (a * p ^ r) (d * p ^ r) ≡ (fun n k : ℕ => n.choose k ^ 2 * (2*k).choose k) a d [MOD p ^ 2] := by
  dsimp only
  have h1 := choose_mul_prime_pow_modEq_sq hp r a d
  have h2 : (2 * (d * p ^ r)).choose (d * p ^ r) ≡ (2 * d).choose d [MOD p ^ 2] := by
    rw [← mul_assoc]; exact choose_mul_prime_pow_modEq_sq hp r (2 * d) d
  exact (h1.pow 2).mul h2

lemma comp_pow_coeff {R : Type*} [CommRing R] (P : R[X]) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (P.comp (X ^ m)).coeff k = if m ∣ k then P.coeff (k / m) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hmk : m ∣ k
  · rw [if_pos hmk]
    obtain ⟨q, rfl⟩ := hmk
    rw [Nat.mul_div_cancel_left q hm]
    by_cases hq : q ∈ P.support
    · rw [Finset.sum_eq_single q]
      · rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
      · intro j _ hjq
        rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hne : m * q ≠ m * j := fun h => hjq (Nat.mul_left_cancel hm h).symm
        rw [if_neg hne, mul_zero]
      · intro hnot; exact absurd hq hnot
    · rw [Polynomial.notMem_support_iff.mp hq]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : m * q ≠ m * j := fun h => hq ((Nat.mul_left_cancel hm h) ▸ hj)
      rw [if_neg hne, mul_zero]
  · rw [if_neg hmk]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ m * j := fun h => hmk ⟨j, h⟩
    rw [if_neg hne, mul_zero]

/-- **Theorem 3a (Universal Babbage Polynomial Supercongruence for OEIS A002893)**:
For every prime `p`, every `a ≥ 0`, and every `r ≥ 0`,
`g_{a * p^r}(x) ≡ g_a(x^{p^r}) (mod p^2)` in `(ZMod (p ^ 2))[X]`! -/
theorem babbage {f : ℕ → ℤ[X]}
    (hf : ∀ n : ℕ, f n = ∑ k ∈ Finset.range (n+1),
      C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k) {p : ℕ} (hp : p.Prime) (a r : ℕ) :
    (f (a * p ^ r)).map (Int.castRingHom (ZMod (p ^ 2))) =
    ((f a).map (Int.castRingHom (ZMod (p ^ 2)))).comp (X ^ (p ^ r)) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  ext k
  rw [Polynomial.coeff_map, comp_pow_coeff _ hpr_pos, f_coeff hf]
  by_cases hdvd : p ^ r ∣ k
  · rw [if_pos hdvd, Polynomial.coeff_map, f_coeff hf]
    obtain ⟨d, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left d hpr_pos]
    have hle_iff : p ^ r * d ≤ a * p ^ r ↔ d ≤ a := by
      rw [mul_comm (p ^ r) d]; exact Nat.mul_le_mul_right_iff hpr_pos
    by_cases hda : d ≤ a
    · rw [if_pos (hle_iff.mpr hda), if_pos hda]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
      rw [mul_comm (p ^ r) d]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (sunCoeff_mul_prime_pow_modEq_sq hp r a d)
    · rw [if_neg (by rw [hle_iff]; exact hda), if_neg hda, map_zero]
  · rw [if_neg hdvd]
    split_ifs with hk
    · simp only [Int.coe_castRingHom, Int.cast_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (prime_sq_dvd_sunCoeff_of_not_dvd hp r a k hdvd)
    · simp

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

open Polynomial Finset

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit

private theorem remainder_nonzero {p : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A]
    {f q : ℤ[X]} (z : A) (hq : q.eval₂ (Int.castRingHom A) z = 0)
    (h : f.eval₂ (Int.castRingHom A) z ≠ 0) :
    (f.modByMonic q).map (Ideal.Quotient.mk (RingHom.ker (algebraMap ℤ (ZMod p)) ^ 2)) ≠ 0 := by
  intro hzero
  have hc (i : ℕ) : ((p^2 : ℕ) : ℤ) ∣ (f.modByMonic q).coeff i := by
    have hi := congrArg (fun g => Polynomial.coeff g i) hzero
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hi
    change (f.modByMonic q).coeff i ∈ RingHom.ker (Int.castRingHom (ZMod p)) ^ 2 at hi
    rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
    exact_mod_cast hi
  have hmap : (f.modByMonic q).map (Int.castRingHom (ZMod (p^2))) = 0 := by
    ext i
    exact (coeff_map ..).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc i) |>.trans (coeff_zero i).symm)
  have hhom : (algebraMap (ZMod (p^2)) A).comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom A := Subsingleton.elim _ _
  have heval : (f.modByMonic q).eval₂ (Int.castRingHom A) z = 0 := by
    simpa [Polynomial.eval₂_map, hhom] using congrArg (fun g : (ZMod (p^2))[X] => g.eval₂ (algebraMap (ZMod (p^2)) A) z) hmap
  apply h
  rw [← modByMonic_add_div f q, eval₂_add, eval₂_mul, heval, hq, zero_mul, zero_add]

/-- Lift irreducibility of a residual polynomial through a Frobenius orbit modulo the square of a prime. -/
theorem irreducible_lift {p r : ℕ} (hp : p.Prime) {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A]
    {f seed q : ℤ[X]} (h : f.map (Int.castRingHom (ZMod (p^2))) =
      (seed.map (Int.castRingHom (ZMod (p^2)))).comp (X ^ (p^r)))
    (hdeg : f.natDegree = seed.natDegree * p^r)
    (hpos : 0 < seed.natDegree) (hprim : f.IsPrimitive)
    (hq : q.Monic) (hqi : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))))
    (hl : (seed.leadingCoeff : ZMod p) ≠ 0)
    (z : A) (hz : q.eval₂ (Int.castRingHom A) z = 0)
    (hne : seed.eval₂ (Int.castRingHom A) (z^(p^r)) ≠ 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hcomp : π.comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
  have hmod := congrArg (Polynomial.map π) h
  simp only [Polynomial.map_map, hcomp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at hmod
  have hcoeff := congrArg (fun g : (ZMod p)[X] => g.coeff (seed.natDegree * p^r)) hmod
  rw [coeff_map, ← hdeg, coeff_natDegree, hdeg, ← expand_eq_comp_X_pow, coeff_expand_mul (pow_pos hp.pos r), coeff_map, coeff_natDegree] at hcoeff
  have hfrob := map_iterateFrobenius_expand p (seed.map (Int.castRingHom (ZMod p))) r
  have hsame : iterateFrobenius (ZMod p) p r = RingHom.id _ := Subsingleton.elim _ _
  rw [hsame, map_id, expand_eq_comp_X_pow] at hfrob
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  apply generalizedEisenstein (K := ZMod p) (q := q) (p := p^r) hqi hq hprim
    (hdeg ▸ Nat.mul_pos hpos (pow_pos hp.pos r))
  · change (Int.castRingHom (ZMod p)) f.leadingCoeff ≠ 0
    rw [hcoeff]; exact hl
  · change f.map (Int.castRingHom (ZMod p)) = C ((Int.castRingHom (ZMod p)) f.leadingCoeff) * _
    rw [hmod, hfrob, hs, mul_pow, ← Polynomial.C_pow, ZMod.pow_card_pow, hcoeff]
    rfl
  · apply remainder_nonzero z hz
    have hm : (algebraMap (ZMod (p^2)) A).comp (Int.castRingHom (ZMod (p^2))) = Int.castRingHom A := Subsingleton.elim _ _
    have he := congrArg (fun g : (ZMod (p^2))[X] => g.eval₂ (algebraMap (ZMod (p^2)) A) z) h
    simp only [eval₂_map, hm, eval₂_comp, eval₂_pow, eval₂_X] at he
    rw [he]; exact hne

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

/-- A closed orbit of the p-th-power map supplies certificates in every degree m*p^(r+1). -/
theorem irreducible_orbit {m p : ℕ} (hp : p.Prime) (hm : 0 < m)
    {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A] {seed q : ℤ[X]}
    (hseed : seed = ∑ k ∈ Finset.range (m+1),
      C ((m.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k)
    (hq : q.Monic) (hqi : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))))
    (hl : (seed.leadingCoeff : ZMod p) ≠ 0)
    (z : A) (hz : q.eval₂ (Int.castRingHom A) z = 0)
    (S : Set A) (hin : z^p ∈ S) (hclosed : ∀ a ∈ S, a^p ∈ S)
    (hnonzero : ∀ a ∈ S, seed.eval₂ (Int.castRingHom A) a ≠ 0) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (m * p^(r+1))) := by
  let f (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range (n+1),
    C ((n.choose k ^ 2 * (2*k).choose k : ℕ) : ℤ) * X^k
  have hc (n : ℕ) := f_coeff (f := f) (fun _ => rfl) n
  have hd (n : ℕ) : (f n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [hc, hi.not_ge]
    · simpa [hc] using (Nat.choose_pos (by omega : n ≤ 2*n)).ne'
  have hprim (n : ℕ) : (f n).IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro b hb
    apply isUnit_iff_dvd_one.mpr
    simpa [hc] using (C_dvd_iff_dvd_coeff _ _).mp hb 0
  have heq : seed = f m := hseed
  have hdeg : seed.natDegree = m := heq ▸ hd m
  have horb (j : ℕ) : z ^ (p ^ (j+1)) ∈ S := by
    induction j with
    | zero => simpa using hin
    | succ j ih => rw [pow_succ p (j+1), pow_mul]; exact hclosed _ ih
  have perm := babbage (f := f) (fun _ => rfl) hp m (r+1)
  rw [← heq] at perm
  have hi := OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit.irreducible_lift hp perm (by simp [hd, hdeg]) (hdeg ▸ hm)
    (hprim _) hq hqi hs hl z hz (hnonzero _ (horb r))
  simpa [f, OMA.S_oeis_a002893.g, Polynomial.map_sum] using hi

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift


open QuadraticAlgebra

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit

lemma norm_of_root {R : Type*} [CommRing R] {a b : R} (v : QuadraticAlgebra R a b)
    (h : v * v = algebraMap R _ a + algebraMap R _ b * v) (hu : IsUnit v.im) :
    v.norm = -a := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp only [re_mul, re_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero] at h1
  simp only [im_mul, im_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, zero_add] at h2
  have htr : v.re + v.re + b * v.im = b := by
    apply hu.mul_right_cancel
    linear_combination h2
  rw [norm_def]
  linear_combination v.re * htr - h1

lemma unit_of_reduction_ne_zero {p : ℕ} (hp : p.Prime) {y : ZMod (p^2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y ≠ 0) :
    IsUnit y := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hl : (y.val : ZMod (p^2)) = y := ZMod.natCast_zmod_val y
  rw [← hl, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)]
  intro hd
  apply h
  rw [← hl, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd

/-- A different norm prevents the power of a quadratic root from being another root. -/
theorem norm_obstruction {p : ℕ} (hp : p.Prime) (t : ℕ) (a b : ZMod (p^2))
    (ht : (-a)^t ≠ -a)
    (hirr : ∀ x : ZMod p, x^2 ≠
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) a +
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) b * x) :
    let R := ZMod (p^2)
    let A := QuadraticAlgebra R a b
    let v := (⟨0, 1⟩ : A)^t
    v*v ≠ algebraMap R A a + algebraMap R A b * v := by
  intro R A v h
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have h1 := congrArg (fun w : A => π w.re) h
  dsimp only [A, R] at h1
  simp only [re_mul, re_add, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, map_add, map_mul] at h1
  have hy : π v.im ≠ 0 := by
    intro hz
    apply hirr (π v.re)
    simpa [π, hz, pow_two] using h1
  have hnorm := norm_of_root v h (unit_of_reduction_ne_zero hp hy)
  change norm ((⟨0, 1⟩ : A)^t) = -a at hnorm
  rw [map_pow] at hnorm
  apply ht
  simpa [norm_def] using hnorm

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

open Polynomial

theorem irreducible_double_power_aux {p : ℕ} (hp : p.Prime) (k : ℤ)
    (hu : (6 : ZMod (p^2)) * k = 1)
    (hroot : ∀ x : ZMod p, 1 + 8*x + 6*x^2 ≠ 0)
    (hpow : ∀ r : ℕ, (6 : ZMod (p^2))^(p^(r+1)) ≠ 6) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*p^(r+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := ZMod (p^2)
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hu' : (6 : ZMod p) * k = 1 := by simpa only [map_mul, map_ofNat, map_intCast, map_one] using congrArg π hu
  let seed : ℤ[X] := 1 + 8*X + 6*X^2
  let q : ℤ[X] := X^2 + C (8*k)*X + C k
  let A := QuadraticAlgebra K (-(k : K)) (-(8*(k : K)))
  let z : A := ⟨0,1⟩
  let S : Set A := Set.range fun j : ℕ => z ^ (p^(j+1))
  have hseed : seed = ∑ i ∈ Finset.range (2+1), C (((2:ℕ).choose i ^ 2 * (2*i).choose i : ℕ) : ℤ) * X^i := by
    simp [seed, Finset.sum_range_succ, Nat.choose]
    ring
  have hlead : seed.leadingCoeff = 6 := by
    have hd : seed.natDegree = 2 := by unfold seed; compute_degree!
    rw [← coeff_natDegree, hd]; unfold seed; compute_degree!
  have hdeg : q.natDegree = 2 := by unfold q; compute_degree!
  have hqm : q.Monic := by unfold q; monicity <;> omega
  have hqi : Irreducible (q.map (Int.castRingHom (ZMod p))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hqm.natDegree_map, hdeg]; decide
    · intro x h
      apply hroot x
      simp [IsRoot, q] at h
      linear_combination 6*h - (8*x+1)*hu'
  have hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))) := by
    rw [hlead]
    simp only [seed, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow, Polynomial.map_ofNat, Polynomial.map_C, Int.coe_castRingHom, Int.cast_ofNat, map_mul, map_ofNat, map_intCast]
    have hx : (6 : (ZMod p)[X]) * C (k : ZMod p) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg (Polynomial.C (R := ZMod p)) hu'
    rw [map_intCast] at hx
    linear_combination -(8*X+1)*hx
  have hzrel : z*z = algebraMap K A (-(k:K)) + algebraMap K A (-(8*(k:K))) * z := by
    ext <;> simp [z, A, K, QuadraticAlgebra.algebraMap_eq]
  have hz : q.eval₂ (Int.castRingHom A) z = 0 := by
    have hk : algebraMap K A (k : K) = (k : A) := map_intCast .. 
    simp only [q, eval₂_add, eval₂_ofNat, eval₂_X, eval₂_mul, eval₂_C, map_mul, map_ofNat, Int.coe_castRingHom, pow_two, hzrel, map_neg, hk]
    ring
  apply irreducible_orbit hp (by decide : 0 < 2) hseed hqm hqi hs _ z hz S _ _ _ r
  · rw [hlead]
    intro h; norm_cast at h; change (6 : ZMod p) = 0 at h; rw [h, zero_mul] at hu'; exact zero_ne_one hu'
  · exact ⟨0, by simp⟩
  · rintro x ⟨j, rfl⟩; exact ⟨j+1, by dsimp only; rw [pow_succ p (j+1), pow_mul]⟩
  · rintro x ⟨j, rfl⟩ h
    let t := p^(j+1)
    have hc : (k : K)^t ≠ k := by
      intro h'
      have hh : (6 : K)^t * (k : K)^t = 1 := by rw [← mul_pow, hu, one_pow]
      rw [h'] at hh
      apply hpow j
      calc
        (6:K)^t = (6:K)^t * ((k:K)*6) := by rw [mul_comm (k:K), hu, mul_one]
        _ = 6 := by rw [← mul_assoc, hh, one_mul]
    have hn := OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunOrbit.norm_obstruction hp t (-(k:K)) (-(8*(k:K)))
      (by simpa using hc) (by
        intro y h'
        apply hroot y
        simp only [map_neg, map_mul, map_ofNat, map_intCast] at h'
        linear_combination 6*h' - (8*y+1)*hu')
    apply hn
    have hk : algebraMap K A (k : K) = (k : A) := map_intCast ..
    have hh : (6 : A) * (k : A) = 1 := by
      simpa only [map_mul, map_ofNat, map_intCast, map_one] using congrArg (algebraMap K A) hu
    change (z^t) * (z^t) = algebraMap K A (-(k:K)) + algebraMap K A (-(8*(k:K))) * (z^t)
    simp only [map_neg, map_mul, map_ofNat, hk]
    change seed.eval₂ (Int.castRingHom A) (z^t) = 0 at h
    simp [seed] at h
    linear_combination (k : A)*h - (z^t)^2 * hh

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

/- Adapted from reductions/oeis-a002893.R1.lean by the Open Math Agents
   contributors, under the Apache License 2.0. -/

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

theorem primePowerExponent_mod_prime_sq {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p) (r : ℕ) :
    b ^ (p ^ (r + 1)) ≡ b ^ p [MOD p ^ 2] := by
  have htot : (p ^ 2).totient = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hbase : b ^ (p * p) ≡ b ^ p [MOD p ^ 2] := by
    have he : p * p = p + (p ^ 2).totient := by
      rw [htot, Nat.add_comm p, ← Nat.mul_add_one, Nat.sub_one_add_one hp.ne_zero]
    change b ^ (p * p) % (p ^ 2) = b ^ p % (p ^ 2)
    rw [he, Nat.pow_add_totient_mod_eq hp2 (hb.pow_right 2)]
  induction r with
  | zero => simp only [Nat.zero_add, pow_one]; exact Nat.ModEq.refl _
  | succ r ih =>
    rw [pow_succ p (r+1), pow_mul]
    exact (ih.pow p).trans (by simpa [pow_mul] using hbase)

/-- The usual non-Wieferich hypothesis at base b controls every prime-power
degree, not just degree p. -/
theorem nonWieferich_primePowers {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p)
    (hnw : ¬ b ^ (p-1) ≡ 1 [MOD p ^ 2]) (r : ℕ) :
    ¬ b ^ (p ^ (r+1)) ≡ b [MOD p ^ 2] := by
  intro h
  have h1 := (primePowerExponent_mod_prime_sq hp hb r).symm.trans h
  have he : p - 1 + 1 = p := Nat.sub_one_add_one hp.ne_zero
  have h2 : b ^ (p-1) * b ≡ 1 * b [MOD p ^ 2] := by
    simpa only [← pow_succ, he, one_mul] using h1
  exact hnw (Nat.ModEq.cancel_right_of_coprime (hb.pow_right 2).symm h2)

theorem nonWieferich_six {p : ℕ} (hp : p.Prime) (hc : Nat.Coprime 6 p)
    (h : ¬ 6 ^ (p-1) ≡ 1 [MOD p ^ 2]) (r : ℕ) :
    (6 : ZMod (p^2)) ^ (p ^ (r+1)) ≠ 6 := by
  intro he
  apply nonWieferich_primePowers hp hc h r
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using he

theorem no_base_quadratic_root {R : Type*} [CommRing R] (h : ¬ IsSquare (10 : R)) (x : R) :
    1 + 8*x + 6*x^2 ≠ 0 := by
  intro hx
  apply h
  refine ⟨6*x+4, ?_⟩
  linear_combination -6 * hx

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

/-- The irreducible quadratic modulo p and the base-six Fermat quotient
    give a family in all degrees twice a positive power of p. -/
theorem irreducible_double_prime_power {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hns : ¬ IsSquare (10 : ZMod p)) (hw : ¬ 6^(p-1) ≡ 1 [MOD p^2]) (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*p^(r+1))) := by
  have hcop : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases p
    · exact (by decide : ¬ 5 ∣ 6) hd
    · exact (by decide : ¬ Nat.Prime 6) hp
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := ZMod.unitOfCoprime 6 (hcop.pow_right 2)
  let k : ℤ := ((↑u⁻¹ : ZMod (p^2)).val : ℕ)
  have hk : (k : ZMod (p^2)) = ↑u⁻¹ := by simp [k]
  apply irreducible_double_power_aux hp k _ (no_base_quadratic_root hns) (nonWieferich_six hp hcop hw) r
  rw [hk]
  exact u.mul_inv

theorem irreducible_double_seven_power (r : ℕ) :
    Irreducible (OMA.S_oeis_a002893.g (2*7^(r+1))) := by
  apply irreducible_double_prime_power (by decide) (by decide) _ (by decide) r
  intro ⟨x, hx⟩
  exact (by decide : ∀ x : ZMod 7, (10 : ZMod 7) ≠ x*x) x hx

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift


namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.Cubic

open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift

/-- The cubic family: modulo p squared the polynomial of degree 3 p^(r+1) agrees with
the cubic of degree 3 evaluated at x^(p^(r+1)). The certificate: z^p in the Galois ring
of degree 3 over the integers modulo p squared, a Hensel root k of the cubic congruent
to z^p, and the ring map sending z to k, whose cube is the identity. -/
theorem cubic_case {p : ℕ} (hp : p.Prime) (a b c : ℤ)
    (hca : (20 : ZMod p) * a = 54) (hcb : (20 : ZMod p) * b = 18) (hcc : (20 : ZMod p) * c = 1)
    (h20 : (20 : ZMod p) ≠ 0)
    (u0 u1 u2 k0 k1 k2 m0 m1 m2 s0 s1 s2 : ℤ)
    (hd0 : (p : ℤ) ∣ k0 - u0) (hd1 : (p : ℤ) ∣ k1 - u1) (hd2 : (p : ℤ) ∣ k2 - u2)
    (hc1 : ∀ (B : Type) [CommRing B] (z : B), z ^ 3 + (a : B) * z ^ 2 + (b : B) * z + (c : B) = 0 →
      ((p : B) ^ 2 = 0) → ∀ x : B, x = z → x ^ p = ((u0 : B) + (u1 : B) * z + (u2 : B) * z ^ 2))
    (hk : ∀ (B : Type) [CommRing B] (z : B), z ^ 3 + (a : B) * z ^ 2 + (b : B) * z + (c : B) = 0 →
      ((p : B) ^ 2 = 0) → ∀ x : B, x = ((k0 : B) + (k1 : B) * z + (k2 : B) * z ^ 2) → x ^ 3 + (a : B) * x ^ 2 + (b : B) * x + (c : B) = 0)
    (hm : ∀ (B : Type) [CommRing B] (z : B), z ^ 3 + (a : B) * z ^ 2 + (b : B) * z + (c : B) = 0 →
      ((p : B) ^ 2 = 0) → ∀ x : B, x = ((k0 : B) + (k1 : B) * z + (k2 : B) * z ^ 2) → ((k0 : B) + (k1 : B) * x + (k2 : B) * x ^ 2) = ((m0 : B) + (m1 : B) * z + (m2 : B) * z ^ 2))
    (hm' : ∀ (B : Type) [CommRing B] (z : B), z ^ 3 + (a : B) * z ^ 2 + (b : B) * z + (c : B) = 0 →
      ((p : B) ^ 2 = 0) → ∀ x : B, x = ((k0 : B) + (k1 : B) * z + (k2 : B) * z ^ 2) → ((m0 : B) + (m1 : B) * x + (m2 : B) * x ^ 2) = z)
    (hs1 : ∀ (B : Type) [CommRing B] (z : B), z ^ 3 + (a : B) * z ^ 2 + (b : B) * z + (c : B) = 0 →
      ((p : B) ^ 2 = 0) → ∀ x : B, x = ((u0 : B) + (u1 : B) * z + (u2 : B) * z ^ 2) → 1 + 18 * x + 54 * x ^ 2 + 20 * x ^ 3 = ((s0 : B) + (s1 : B) * z + (s2 : B) * z ^ 2))
    (hgcd : ∀ (B : Type) [CommRing B] (y : B), (p : B) = 0 →
      y ^ 3 + (a : B) * y ^ 2 + (b : B) * y + (c : B) = 0 →
      (u0 : B) + (u1 : B) * y + (u2 : B) * y ^ 2 = y → (1 : B) = 0)
    (hn1 : ¬ ((s0 : ZMod (p ^ 2)) = 0 ∧ (s1 : ZMod (p ^ 2)) = 0 ∧ (s2 : ZMod (p ^ 2)) = 0))
    (r : ℕ) : Irreducible (g (3 * p ^ (r + 1))) := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  have : Fact p.Prime := ⟨hp⟩
  have hroot : ∀ x : ZMod p, x ^ 3 + (a : ZMod p) * x ^ 2 + (b : ZMod p) * x + (c : ZMod p) ≠ 0 := by
    intro x hx
    have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have h1 := hc1 (ZMod p) x hx (by rw [hp0]; ring) x rfl
    rw [ZMod.pow_card] at h1
    exact one_ne_zero (hgcd (ZMod p) x hp0 hx h1.symm)
  let seed : ℤ[X] := C 20 * X ^ 3 + C 54 * X ^ 2 + C 18 * X + 1
  let q : ℤ[X] := X ^ 3 + C a * X ^ 2 + C b * X + C c
  let f : (ZMod (p ^ 2))[X] := q.map (Int.castRingHom (ZMod (p ^ 2)))
  let A := AdjoinRoot f
  let z : A := AdjoinRoot.root f
  have hseed : seed = ∑ i ∈ Finset.range (3 + 1),
      C (((3 : ℕ).choose i ^ 2 * (2 * i).choose i : ℕ) : ℤ) * X ^ i := by
    simp [seed, Finset.sum_range_succ, Nat.choose]
    ring
  have hlead : seed.leadingCoeff = 20 := by
    have hd : seed.natDegree = 3 := by unfold seed; compute_degree!
    rw [← coeff_natDegree, hd]; unfold seed; compute_degree!
  have hdeg : q.natDegree = 3 := by unfold q; compute_degree!
  have hqm : q.Monic := by unfold q; monicity!
  have hqi : Irreducible (q.map (Int.castRingHom (ZMod p))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hqm.natDegree_map, hdeg]; decide
    · intro x h
      apply hroot x
      simpa [IsRoot, q] using h
  have hs : seed.map (Int.castRingHom (ZMod p)) =
      C (seed.leadingCoeff : ZMod p) * (q.map (Int.castRingHom (ZMod p))) := by
    rw [hlead]
    simp only [seed, q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.map_C, Int.coe_castRingHom, map_intCast]
    have ha := congrArg (Polynomial.C (R := ZMod p)) hca
    have hb := congrArg (Polynomial.C (R := ZMod p)) hcb
    have hc := congrArg (Polynomial.C (R := ZMod p)) hcc
    simp only [map_mul, map_ofNat, map_one, map_intCast] at ha hb hc
    push_cast
    linear_combination -(X ^ 2 * ha + X * hb + hc)
  have hl : (seed.leadingCoeff : ZMod p) ≠ 0 := by
    rw [hlead]; exact_mod_cast h20
  have hfm : f.Monic := hqm.map _
  have hfd : f.natDegree = 3 := by rw [hqm.natDegree_map, hdeg]
  have hz3 : z ^ 3 + (a : A) * z ^ 2 + (b : A) * z + (c : A) = 0 := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, q, eval₂_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h0
    simp only [eq_intCast] at h0
    exact h0
  have hp2 : (p : A) ^ 2 = 0 := by
    have : ((p ^ 2 : ℕ) : A) = 0 := by
      rw [← map_natCast (algebraMap (ZMod (p ^ 2)) A), ZMod.natCast_self, map_zero]
    exact_mod_cast this
  have hne : ∀ (k0 k1 k2 : ℤ), ¬ ((k0 : ZMod (p ^ 2)) = 0 ∧ (k1 : ZMod (p ^ 2)) = 0 ∧
      (k2 : ZMod (p ^ 2)) = 0) → (k0 : A) + (k1 : A) * z + (k2 : A) * z ^ 2 ≠ 0 := by
    intro k0 k1 k2 hk
    have he : (k0 : A) + (k1 : A) * z + (k2 : A) * z ^ 2 = AdjoinRoot.mk f
        (C (k2 : ZMod (p ^ 2)) * X ^ 2 + C (k1 : ZMod (p ^ 2)) * X + C (k0 : ZMod (p ^ 2))) := by
      simp [z]; ring
    rw [he]
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hfm
    · intro h0
      apply hk
      refine ⟨?_, ?_, ?_⟩
      · have h1 := congrArg (fun P => P.coeff 0) h0
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h1
        simpa using h1
      · have h1 := congrArg (fun P => P.coeff 1) h0
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h1
        simpa using h1
      · have h1 := congrArg (fun P => P.coeff 2) h0
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h1
        simpa using h1
    · rw [hfd]; exact lt_of_le_of_lt natDegree_quadratic_le (by decide)
  have hz : q.eval₂ (Int.castRingHom A) z = 0 := by
    simp only [q, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast]
    exact hz3
  let K : A := ((k0 : A) + (k1 : A) * z + (k2 : A) * z ^ 2)
  have hK : f.eval₂ (Algebra.ofId (ZMod (p ^ 2)) A : ZMod (p ^ 2) →+* A) K = 0 := by
    simp only [f, q, eval₂_map, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast]
    exact hk A z hz3 hp2 K rfl
  let σ : A →ₐ[ZMod (p ^ 2)] A := AdjoinRoot.liftAlgHom f (Algebra.ofId (ZMod (p ^ 2)) A) K hK
  have hσz : σ z = K := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσ : ∀ e0 e1 e2 : ℤ, σ ((e0 : A) + (e1 : A) * z + (e2 : A) * z ^ 2) =
      (e0 : A) + (e1 : A) * K + (e2 : A) * K ^ 2 := by
    intro e0 e1 e2
    simp only [map_add, map_mul, map_pow, hσz]
    simp only [map_intCast σ]
  have hσ3 : ∀ y : A, σ (σ (σ y)) = y := by
    have h3 : (σ.comp (σ.comp σ)) = AlgHom.id (ZMod (p ^ 2)) A := by
      apply AdjoinRoot.algHom_ext
      change σ (σ (σ z)) = z
      rw [hσz, hσ, hm A z hz3 hp2 K rfl, hσ, hm' A z hz3 hp2 K rfl]
    intro y
    exact congrArg (fun φ : A →ₐ[ZMod (p ^ 2)] A => φ y) h3
  have hinj : Function.Injective σ := by
    intro x y h
    have h' := congrArg (fun t => σ (σ t)) h
    simpa only [hσ3] using h'
  have hU : z ^ p = ((u0 : A) + (u1 : A) * z + (u2 : A) * z ^ 2) := hc1 A z hz3 hp2 z rfl
  have hpow : (z ^ p) ^ p = σ (z ^ p) := by
    rw [map_pow, hσz, hU]
    obtain ⟨d0, e0⟩ := hd0
    obtain ⟨d1, e1⟩ := hd1
    obtain ⟨d2, e2⟩ := hd2
    have hdv : (p : A) ∣ K - ((u0 : A) + (u1 : A) * z + (u2 : A) * z ^ 2) := by
      refine ⟨(d0 : A) + (d1 : A) * z + (d2 : A) * z ^ 2, ?_⟩
      have f0 : (k0 : A) = u0 + p * d0 := by
        rw [show k0 = u0 + p * d0 by linarith, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have f1 : (k1 : A) = u1 + p * d1 := by
        rw [show k1 = u1 + p * d1 by linarith, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have f2 : (k2 : A) = u2 + p * d2 := by
        rw [show k2 = u2 + p * d2 by linarith, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      simp only [K, f0, f1, f2]
      ring
    have h2 := dvd_sub_pow_of_dvd_sub hdv 1
    rw [pow_one, show ((p : A) ^ (1 + 1)) = (p : A) ^ 2 by norm_num, hp2, zero_dvd_iff, sub_eq_zero] at h2
    exact h2.symm
  have hseedσ : ∀ y : A, seed.eval₂ (Int.castRingHom A) (σ y) =
      σ (seed.eval₂ (Int.castRingHom A) y) := by
    intro y
    simp only [seed, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_one]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
  have hseed0 : seed.eval₂ (Int.castRingHom A) (z ^ p) ≠ 0 := by
    simp only [seed, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, eval₂_one]
    simp only [eq_intCast, Int.cast_ofNat]
    rw [show (20 : A) * (z ^ p) ^ 3 + 54 * (z ^ p) ^ 2 + 18 * z ^ p + 1 =
      1 + 18 * z ^ p + 54 * (z ^ p) ^ 2 + 20 * (z ^ p) ^ 3 by ring, hs1 A z hz3 hp2 _ hU]
    exact hne _ _ _ hn1
  have hσne : ∀ y : A, y ≠ 0 → σ y ≠ 0 := by
    intro y hy h
    exact hy (hinj (by rw [h, map_zero]))
  apply irreducible_orbit hp (by decide : 0 < 3) hseed hqm hqi hs hl z hz
    ({z ^ p, σ (z ^ p), σ (σ (z ^ p))} : Set A)
  · exact Or.inl rfl
  · rintro x (rfl | rfl | rfl)
    · exact Or.inr (Or.inl hpow)
    · exact Or.inr (Or.inr (by rw [← map_pow, hpow]; exact Set.mem_singleton _))
    · refine Or.inl ?_
      rw [← map_pow, ← map_pow, hpow, hσ3]
  · rintro x (rfl | rfl | rfl)
    · exact hseed0
    · rw [hseedσ]; exact hσne _ hseed0
    · rw [hseedσ, hseedσ]; exact hσne _ (hσne _ hseed0)

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.Cubic

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.Cubic

open OMA.S_oeis_a002893

theorem cubic_11 (r : ℕ) : Irreducible (g (3 * 11 ^ (r + 1))) := by
  refine cubic_case (p := 11) (by norm_num) 6 2 5 (by decide) (by decide) (by decide) (by decide)
    (71) (8) (116) (82) (41) (83) (33) (79) (38) (88) (66) (99) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((30) + (7) * z + (34) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-6) + (1) * z) * hz + (0) * hp2
    have k5 : x ^ 5 = ((72) + (83) * z + (45) * z ^ 2) := by
      linear_combination x * k4 + ((30) + (7) * z + (34) * z ^ 2) * hx + ((34)) * hz + ((-2) + (-1) * z + (-2) * z ^ 2) * hp2
    have k10 : x ^ 10 = ((28) + (55) * z + (10) * z ^ 2) := by
      linear_combination (x ^ 5 + ((72) + (83) * z + (45) * z ^ 2)) * k5 + ((-4680) + (2025) * z) * hz + ((236) + (92) * z + (309) * z ^ 2) * hp2
    have k11 : x ^ 11 = ((71) + (8) * z + (116) * z ^ 2) := by
      linear_combination x * k10 + ((28) + (55) * z + (10) * z ^ 2) * hx + ((10)) * hz + ((-1) + (-1) * z ^ 2) * hp2
    exact k11
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((82) + (41) * z + (83) * z ^ 2) + ((82) + (41) * z + (83) * z ^ 2) ^ 2 + 6 * (x + ((82) + (41) * z + (83) * z ^ 2)) + 2) * hx + ((-94975790) + (16511273) * z + (-2583375) * z ^ 2 + (571787) * z ^ 3) * hz + ((3929511) + (894733) * z + (4561395) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (41 + 83 * (x + ((82) + (41) * z + (83) * z ^ 2))) * hx + ((-2865824) + (571787) * z) * hz + ((123063) + (28367) * z + (143174) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (79 + 38 * (x + ((82) + (41) * z + (83) * z ^ 2))) * hx + ((-1312064) + (261782) * z) * hz + ((56383) + (13008) * z + (65591) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((71) + (8) * z + (116) * z ^ 2)) + 20 * (x ^ 2 + x * ((71) + (8) * z + (116) * z ^ 2) + ((71) + (8) * z + (116) * z ^ 2) ^ 2)) * hx + ((-6273279040) + (1081150624) * z + (-180848640) * z ^ 2 + (31217920) * z ^ 3) * hz + ((259287825) + (59035422) * z + (300974125) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((10) + (4) * y) * hy + ((10) + (3) * y ^ 2) * hU + ((-69) + (-10) * y + (-131) * y ^ 2 + (-5) * y ^ 3 + (-32) * y ^ 4) * hp

theorem cubic_37 (r : ℕ) : Irreducible (g (3 * 37 ^ (r + 1))) := by
  refine cubic_case (p := 37) (by norm_num) 36 12 13 (by decide) (by decide) (by decide) (by decide)
    (445) (421) (575) (704) (88) (427) (629) (1280) (942) (962) (0) (518) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((468) + (419) * z + (1284) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-36) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((400) + (201) * z + (870) * z ^ 2) := by
      linear_combination (x ^ 4 + ((468) + (419) * z + (1284) * z ^ 2)) * k4 + ((-58275624) + (1648656) * z) * hz + ((553544) + (495447) * z + (1519003) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((1011) + (912) * z + (368) * z ^ 2) := by
      linear_combination x * k8 + ((400) + (201) * z + (870) * z ^ 2) * hx + ((870)) * hz + ((-9) + (-8) * z + (-23) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((45) + (777) * z + (869) * z ^ 2) := by
      linear_combination (x ^ 9 + ((1011) + (912) * z + (368) * z ^ 2)) * k9 + ((-4204032) + (135424) * z) * hz + ((40668) + (36911) * z + (110515) * z ^ 2) * hp2
    have k36 : x ^ 36 = ((958) + (817) * z + (387) * z ^ 2) := by
      linear_combination (x ^ 18 + ((45) + (777) * z + (869) * z ^ 2)) * k18 + ((-25835370) + (755161) * z) * hz + ((245333) + (219340) * z + (673260) * z ^ 2) * hp2
    have k37 : x ^ 37 = ((445) + (421) * z + (575) * z ^ 2) := by
      linear_combination x * k36 + ((958) + (817) * z + (387) * z ^ 2) * hx + ((387)) * hz + ((-4) + (-3) * z + (-10) * z ^ 2) * hp2
    exact k37
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((704) + (88) * z + (427) * z ^ 2) + ((704) + (88) * z + (427) * z ^ 2) ^ 2 + 36 * (x + ((704) + (88) * z + (427) * z ^ 2)) + 12) * hx + ((-3518613589959) + (98633864112) * z + (-2754626532) * z ^ 2 + (77854483) * z ^ 3) * hz + ((33412960872) + (29905959204) * z + (91689529716) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (88 + 427 * (x + ((704) + (88) * z + (427) * z ^ 2))) * hx + ((-2770671484) + (77854483) * z) * hz + ((26464879) + (23585729) * z + (72366678) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (1280 + 942 * (x + ((704) + (88) * z + (427) * z ^ 2))) * hx + ((-6112347864) + (171753918) * z) * hz + ((58384437) + (52032289) * z + (159647672) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((445) + (421) * z + (575) * z ^ 2)) + 20 * (x ^ 2 + x * ((445) + (421) * z + (575) * z ^ 2) + ((445) + (421) * z + (575) * z ^ 2) ^ 2)) * hx + ((-163959887576180) + (4596311955750) * z + (-128527162500) * z ^ 2 + (3802187500) * z ^ 3) * hz + ((1556961513231) + (1393551218292) * z + (4272522033454) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((22) + (9) * y) * hy + ((11) + (31) * y + (31) * y ^ 2) * hU + ((-140) + (-508) * y + (-920) * y ^ 2 + (-843) * y ^ 3 + (-482) * y ^ 4) * hp

theorem cubic_41 (r : ℕ) : Irreducible (g (3 * 41 ^ (r + 1))) := by
  refine cubic_case (p := 41) (by norm_num) 15 5 39 (by decide) (by decide) (by decide) (by decide)
    (20) (990) (1006) (1168) (1318) (1006) (498) (362) (675) (656) (287) (328) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((585) + (36) * z + (220) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-15) + (1) * z) * hz + (0) * hp2
    have k5 : x ^ 5 = ((1506) + (1166) * z + (98) * z ^ 2) := by
      linear_combination x * k4 + ((585) + (36) * z + (220) * z ^ 2) * hx + ((220)) * hz + ((-6) + (-1) * z + (-2) * z ^ 2) * hp2
    have k10 : x ^ 10 = ((563) + (241) * z + (10) * z ^ 2) := by
      linear_combination (x ^ 5 + ((1506) + (1166) * z + (98) * z ^ 2)) * k5 + ((84476) + (9604) * z) * hz + ((-611) + (1615) * z + (202) * z ^ 2) * hp2
    have k20 : x ^ 20 = ((898) + (397) * z + (550) * z ^ 2) := by
      linear_combination (x ^ 10 + ((563) + (241) * z + (10) * z ^ 2)) * k10 + ((3320) + (100) * z) * hz + ((111) + (149) * z + (11) * z ^ 2) * hp2
    have k40 : x ^ 40 = ((384) + (869) * z + (215) * z ^ 2) := by
      linear_combination (x ^ 20 + ((898) + (397) * z + (550) * z ^ 2)) * k20 + ((-4100800) + (302500) * z) * hz + ((95620) + (5603) * z + (36374) * z ^ 2) * hp2
    have k41 : x ^ 41 = ((20) + (990) * z + (1006) * z ^ 2) := by
      linear_combination x * k40 + ((384) + (869) * z + (215) * z ^ 2) * hx + ((215)) * hz + ((-5) + (-1) * z + (-2) * z ^ 2) * hp2
    exact k41
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((1168) + (1318) * z + (1006) * z ^ 2) + ((1168) + (1318) * z + (1006) * z ^ 2) ^ 2 + 15 * (x + ((1168) + (1318) * z + (1006) * z ^ 2)) + 5) * hx + ((-2563193995148) + (172763947276) * z + (-11270032896) * z ^ 2 + (1018108216) * z ^ 3) * hz + ((59468280603) + (3619046022) * z + (22625750682) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (1318 + 1006 * (x + ((1168) + (1318) * z + (1006) * z ^ 2))) * hx + ((-12603896344) + (1018108216) * z) * hz + ((293233734) + (15712266) * z + (111886313) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (362 + 675 * (x + ((1168) + (1318) * z + (1006) * z ^ 2))) * hx + ((-8456888700) + (683124300) * z) * hz + ((196751894) + (10542115) * z + (75072512) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((20) + (990) * z + (1006) * z ^ 2)) + 20 * (x ^ 2 + x * ((20) + (990) * z + (1006) * z ^ 2) + ((20) + (990) * z + (1006) * z ^ 2) ^ 2)) * hx + ((-54121333032120) + (3638380003544) * z + (-245317526400) * z ^ 2 + (20362164320) * z ^ 3) * hz + ((1255640683185) + (76567442557) * z + (477808884220) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((6) + (35) * y) * hy + ((15) + (29) * y + (4) * y ^ 2) * hU + ((-13) + (-410) * y + (-1076) * y ^ 2 + (-821) * y ^ 3 + (-99) * y ^ 4) * hp

theorem cubic_67 (r : ℕ) : Irreducible (g (3 * 67 ^ (r + 1))) := by
  refine cubic_case (p := 67) (by norm_num) 63 21 57 (by decide) (by decide) (by decide) (by decide)
    (1622) (3572) (4035) (2560) (825) (752) (1866) (3663) (3737) (3618) (2278) (1809) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((3591) + (1266) * z + (3948) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-63) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((3903) + (1346) * z + (3891) * z ^ 2) := by
      linear_combination (x ^ 4 + ((3591) + (1266) * z + (3948) * z ^ 2)) * k4 + ((-971966016) + (15586704) * z) * hz + ((12344610) + (4351066) * z + (13574625) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((3296) + (4129) * z + (321) * z ^ 2) := by
      linear_combination (x ^ 8 + ((3903) + (1346) * z + (3891) * z ^ 2)) * k8 + ((-943337931) + (15139881) * z) * hz + ((11981620) + (4223129) * z + (13175437) * z ^ 2) * hp2
    have k32 : x ^ 32 = ((4289) + (2038) * z + (3086) * z ^ 2) := by
      linear_combination (x ^ 16 + ((3296) + (4129) * z + (321) * z ^ 2)) * k16 + ((-3840765) + (103041) * z) * hz + ((51188) + (22722) * z + (57689) * z ^ 2) * hp2
    have k33 : x ^ 33 = ((3658) + (2329) * z + (647) * z ^ 2) := by
      linear_combination x * k32 + ((4289) + (2038) * z + (3086) * z ^ 2) * hx + ((3086)) * hz + ((-40) + (-14) * z + (-43) * z ^ 2) * hp2
    have k66 : x ^ 66 = ((4392) + (2006) * z + (3673) * z ^ 2) := by
      linear_combination (x ^ 33 + ((3658) + (2329) * z + (647) * z ^ 2)) * k33 + ((-23358641) + (418609) * z) * hz + ((299581) + (107754) * z + (328126) * z ^ 2) * hp2
    have k67 : x ^ 67 = ((1622) + (3572) * z + (4035) * z ^ 2) := by
      linear_combination x * k66 + ((4392) + (2006) * z + (3673) * z ^ 2) * hx + ((3673)) * hz + ((-47) + (-17) * z + (-52) * z ^ 2) * hp2
    exact k67
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((2560) + (825) * z + (752) * z ^ 2) + ((2560) + (825) * z + (752) * z ^ 2) ^ 2 + 63 * (x + ((2560) + (825) * z + (752) * z ^ 2)) + 21) * hx + ((-100070459147175) + (1596660539856) * z + (-25391695104) * z ^ 2 + (425259008) * z ^ 3) * hz + ((1270669049128) + (447869565072) * z + (1397277050376) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (825 + 752 * (x + ((2560) + (825) * z + (752) * z ^ 2))) * hx + ((-25858235904) + (425259008) * z) * hz + ((329438598) + (116275410) * z + (361672143) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (3663 + 3737 * (x + ((2560) + (825) * z + (752) * z ^ 2))) * hx + ((-128500302624) + (2113288448) * z) * hz + ((1637116826) + (577820678) * z + (1797298865) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((1622) + (3572) * z + (4035) * z ^ 2)) + 20 * (x ^ 2 + x * ((1622) + (3572) * z + (4035) * z ^ 2) + ((1622) + (3572) * z + (4035) * z ^ 2) ^ 2)) * hx + ((-311648440134016730) + (4972099558913550) * z + (-79285983880500) * z ^ 2 + (1313894857500) * z ^ 3) * hz + ((3957220132128965) + (1394789069376950) * z + (4351516778535033) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((49) + (32) * y) * hy + ((59) + (23) * y + (47) * y ^ 2) * hU + ((-1470) + (-3744) * y + (-5973) * y ^ 2 + (-3921) * y ^ 3 + (-2831) * y ^ 4) * hp

theorem cubic_71 (r : ℕ) : Irreducible (g (3 * 71 ^ (r + 1))) := by
  refine cubic_case (p := 71) (by norm_num) 24 8 32 (by decide) (by decide) (by decide) (by decide)
    (3587) (2456) (2083) (2664) (1675) (2722) (2353) (3365) (2319) (3692) (1775) (4473) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((768) + (160) * z + (568) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-24) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((1021) + (1520) * z + (4016) * z ^ 2) := by
      linear_combination (x ^ 4 + ((768) + (160) * z + (568) * z ^ 2)) * k4 + ((-7561216) + (322624) * z) * hz + ((48115) + (10000) * z + (35664) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((2391) + (1653) * z + (2772) * z ^ 2) := by
      linear_combination (x ^ 8 + ((1021) + (1520) * z + (4016) * z ^ 2)) * k8 + ((-374869504) + (16128256) * z) * hz + ((2379858) + (493147) * z + (1761228) * z ^ 2) * hp2
    have k17 : x ^ 17 = ((2034) + (379) * z + (658) * z ^ 2) := by
      linear_combination x * k16 + ((2391) + (1653) * z + (2772) * z ^ 2) * hx + ((2772)) * hz + ((-18) + (-4) * z + (-13) * z ^ 2) * hp2
    have k34 : x ^ 34 = ((4804) + (2404) * z + (2872) * z ^ 2) := by
      linear_combination (x ^ 17 + ((2034) + (379) * z + (658) * z ^ 2)) * k17 + ((-9892372) + (432964) * z) * hz + ((63616) + (13256) * z + (46969) * z ^ 2) * hp2
    have k35 : x ^ 35 = ((3875) + (1992) * z + (4050) * z ^ 2) := by
      linear_combination x * k34 + ((4804) + (2404) * z + (2872) * z ^ 2) * hx + ((2872)) * hz + ((-19) + (-4) * z + (-14) * z ^ 2) * hp2
    have k70 : x ^ 70 = ((299) + (653) * z + (2881) * z ^ 2) := by
      linear_combination (x ^ 35 + ((3875) + (1992) * z + (4050) * z ^ 2)) * k35 + ((-377524800) + (16402500) * z) * hz + ((2399486) + (498067) * z + (1778363) * z ^ 2) * hp2
    have k71 : x ^ 71 = ((3587) + (2456) * z + (2083) * z ^ 2) := by
      linear_combination x * k70 + ((299) + (653) * z + (2881) * z ^ 2) * hx + ((2881)) * hz + ((-19) + (-5) * z + (-14) * z ^ 2) * hp2
    exact k71
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((2664) + (1675) * z + (2722) * z ^ 2) + ((2664) + (1675) * z + (2722) * z ^ 2) ^ 2 + 24 * (x + ((2664) + (1675) * z + (2722) * z ^ 2)) + 8) * hx + ((-252454165147837) + (10644208259158) * z + (-446802053052) * z ^ 2 + (20168071048) * z ^ 3) * hz + ((1602569403136) + (333079653440) * z + (1187884299624) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (1675 + 2722 * (x + ((2664) + (1675) * z + (2722) * z ^ 2))) * hx + ((-459212603752) + (20168071048) * z) * hz + ((2918890207) + (605557940) * z + (2163633417) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (3365 + 2319 * (x + ((2664) + (1675) * z + (2722) * z ^ 2))) * hx + ((-391224845004) + (17182129596) * z) * hz + ((2486741065) + (515903974) * z + (1843302257) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((3587) + (2456) * z + (2083) * z ^ 2)) + 20 * (x ^ 2 + x * ((3587) + (2456) * z + (2083) * z ^ 2) + ((3587) + (2456) * z + (2083) * z ^ 2) ^ 2)) * hx + ((-2110017448906320) + (89013442699226) * z + (-3698816094720) * z ^ 2 + (180758115740) * z ^ 3) * hz + ((13394461834461) + (2783893353297) * z + (9928502427485) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((58) + (16) * y) * hy + ((65) + (34) * y + (23) * y ^ 2) * hU + ((-3310) + (-3979) * y + (-4266) * y ^ 2 + (-1799) * y ^ 3 + (-675) * y ^ 4) * hp

theorem cubic_73 (r : ℕ) : Irreducible (g (3 * 73 ^ (r + 1))) := by
  refine cubic_case (p := 73) (by norm_num) 10 52 11 (by decide) (by decide) (by decide) (by decide)
    (195) (2255) (1282) (3626) (4153) (333) (1693) (1175) (4996) (511) (949) (3577) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((110) + (509) * z + (48) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-10) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((5144) + (1432) * z + (3502) * z ^ 2) := by
      linear_combination (x ^ 4 + ((110) + (509) * z + (48) * z ^ 2)) * k4 + ((25824) + (2304) * z) * hz + ((-52) + (-236) * z + (-21) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((4110) + (4226) * z + (3715) * z ^ 2) := by
      linear_combination x * k8 + ((5144) + (1432) * z + (3502) * z ^ 2) * hx + ((3502)) * hz + ((-8) + (-34) * z + (-7) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((568) + (748) * z + (2088) * z ^ 2) := by
      linear_combination (x ^ 9 + ((4110) + (4226) * z + (3715) * z ^ 2)) * k9 + ((-106613070) + (13801225) * z) * hz + ((223238) + (1018353) * z + (74472) * z ^ 2) * hp2
    have k36 : x ^ 36 = ((3291) + (2828) * z + (522) * z ^ 2) := by
      linear_combination (x ^ 18 + ((568) + (748) * z + (2088) * z ^ 2)) * k18 + ((-40473792) + (4359744) * z) * hz + ((83605) + (386100) * z + (33958) * z ^ 2) * hp2
    have k72 : x ^ 72 = ((3271) + (3527) * z + (2889) * z ^ 2) := by
      linear_combination (x ^ 36 + ((3291) + (2828) * z + (522) * z ^ 2)) * k36 + ((227592) + (272484) * z) * hz + ((1562) + (709) * z + (-941) * z ^ 2) * hp2
    have k73 : x ^ 73 = ((195) + (2255) * z + (1282) * z ^ 2) := by
      linear_combination x * k72 + ((3271) + (3527) * z + (2889) * z ^ 2) * hx + ((2889)) * hz + ((-6) + (-28) * z + (-5) * z ^ 2) * hp2
    exact k73
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((3626) + (4153) * z + (333) * z ^ 2) + ((3626) + (4153) * z + (333) * z ^ 2) ^ 2 + 10 * (x + ((3626) + (4153) * z + (333) * z ^ 2)) + 52) * hx + ((-15245597708) + (6394310289) * z + (1012305681) * z ^ 2 + (36926037) * z ^ 3) * hz + ((40440503) + (166362253) * z + (1832457) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (4153 + 333 * (x + ((3626) + (4153) * z + (333) * z ^ 2))) * hx + ((551783664) + (36926037) * z) * hz + ((-314565) + (-3575257) * z + (-166834) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (1175 + 4996 * (x + ((3626) + (4153) * z + (333) * z ^ 2))) * hx + ((8278411968) + (554001444) * z) * hz + ((-4761021) + (-53687230) * z + (-2506817) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((195) + (2255) * z + (1282) * z ^ 2)) + 20 * (x ^ 2 + x * ((195) + (2255) * z + (1282) * z ^ 2) + ((195) + (2255) * z + (1282) * z ^ 2) ^ 2)) * hx + ((8088474069860) + (209487989376) * z + (-199030756400) * z ^ 2 + (42139955360) * z ^ 3) * hz + ((-16696015090) + (-79358196135) * z + (-16799785427) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((23) + (51) * y) * hy + ((47) + (13) * y + (13) * y ^ 2) * hU + ((-129) + (-1510) * y + (-1301) * y ^ 2 + (-637) * y ^ 3 + (-229) * y ^ 4) * hp

theorem cubic_79 (r : ℕ) : Irreducible (g (3 * 79 ^ (r + 1))) := by
  refine cubic_case (p := 79) (by norm_num) 58 72 4 (by decide) (by decide) (by decide) (by decide)
    (6128) (2765) (1033) (5812) (2212) (3403) (371) (4028) (2838) (4266) (5846) (4740) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((232) + (4172) * z + (3292) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-58) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((5138) + (5661) * z + (1422) * z ^ 2) := by
      linear_combination (x ^ 4 + ((232) + (4172) * z + (3292) * z ^ 2)) * k4 + ((-601092864) + (10837264) * z) * hz + ((385262) + (6927939) * z + (5464194) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((553) + (2610) * z + (4318) * z ^ 2) := by
      linear_combination x * k8 + ((5138) + (5661) * z + (1422) * z ^ 2) * hx + ((1422)) * hz + ((-1) + (-16) * z + (-13) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((4350) + (6180) * z + (1590) * z ^ 2) := by
      linear_combination (x ^ 9 + ((553) + (2610) * z + (4318) * z ^ 2)) * k9 + ((-1058877232) + (18645124) * z) * hz + ((678707) + (12204368) * z + (9627306) * z ^ 2) * hp2
    have k19 : x ^ 19 = ((6122) + (2208) * z + (1334) * z ^ 2) := by
      linear_combination x * k18 + ((4350) + (6180) * z + (1590) * z ^ 2) * hx + ((1590)) * hz + ((-2) + (-18) * z + (-14) * z ^ 2) * hp2
    have k38 : x ^ 38 = ((38) + (3164) * z + (5830) * z ^ 2) := by
      linear_combination (x ^ 19 + ((6122) + (2208) * z + (1334) * z ^ 2)) * k19 + ((-97323304) + (1779556) * z) * hz + ((68382) + (1125972) * z + (887330) * z ^ 2) * hp2
    have k39 : x ^ 39 = ((1644) + (4666) * z + (2038) * z ^ 2) := by
      linear_combination x * k38 + ((38) + (3164) * z + (5830) * z ^ 2) * hx + ((5830)) * hz + ((-4) + (-68) * z + (-54) * z ^ 2) * hp2
    have k78 : x ^ 78 = ((4799) + (5792) * z + (4709) * z ^ 2) := by
      linear_combination (x ^ 39 + ((1644) + (4666) * z + (2038) * z ^ 2)) * k39 + ((-221881136) + (4153444) * z) * hz + ((142641) + (2559552) * z + (2018671) * z ^ 2) * hp2
    have k79 : x ^ 79 = ((6128) + (2765) * z + (1033) * z ^ 2) := by
      linear_combination x * k78 + ((4799) + (5792) * z + (4709) * z ^ 2) * hx + ((4709)) * hz + ((-4) + (-54) * z + (-43) * z ^ 2) * hp2
    exact k79
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((5812) + (2212) * z + (3403) * z ^ 2) + ((5812) + (2212) * z + (3403) * z ^ 2) ^ 2 + 58 * (x + ((5812) + (2212) * z + (3403) * z ^ 2)) + 72) * hx + ((-7121411164498560) + (125526949255634) * z + (-2208824051842) * z ^ 2 + (39408131827) * z ^ 3) * hz + ((4564307473668) + (82076545697496) * z + (64735326908464) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (2212 + 3403 * (x + ((5812) + (2212) * z + (3403) * z ^ 2))) * hx + ((-2234439916550) + (39408131827) * z) * hz + ((1450524537) + (25766631192) * z + (20335106322) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (4028 + 2838 * (x + ((5812) + (2212) * z + (3403) * z ^ 2))) * hx + ((-1863455916300) + (32865200742) * z) * hz + ((1209696019) + (21488598871) * z + (16958870348) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((6128) + (2765) * z + (1033) * z ^ 2)) + 20 * (x ^ 2 + x * ((6128) + (2765) * z + (1033) * z ^ 2) + ((6128) + (2765) * z + (1033) * z ^ 2) ^ 2)) * hx + ((-3582346527673908) + (63174137548106) * z + (-1101641341820) * z ^ 2 + (22046058740) * z ^ 3) * hz + ((2296745803367) + (41288653294796) * z + (32564830452908) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((41) + (34) * y) * hy + ((35) + (41) * y + (47) * y ^ 2) * hU + ((-2717) + (-4444) * y + (-5599) * y ^ 2 + (-2206) * y ^ 3 + (-615) * y ^ 4) * hp

theorem cubic_103 (r : ℕ) : Irreducible (g (3 * 103 ^ (r + 1))) := by
  refine cubic_case (p := 103) (by norm_num) 13 73 67 (by decide) (by decide) (by decide) (by decide)
    (4554) (4179) (1969) (6923) (368) (2072) (3673) (10240) (8537) (5253) (2266) (10300) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k3 : x ^ 3 = ((10542) + (10536) * z + (10596) * z ^ 2) := by
      linear_combination x * k2 + ((1) * z ^ 2) * hx + ((1)) * hz + ((-1) + (-1) * z + (-1) * z ^ 2) * hp2
    have k6 : x ^ 6 = ((3304) + (9677) * z + (9230) * z ^ 2) := by
      linear_combination (x ^ 3 + ((10542) + (10536) * z + (10596) * z ^ 2)) * k3 + ((-1236298896) + (112275216) * z) * hz + ((7818188) + (7818787) * z + (773890) * z ^ 2) * hp2
    have k12 : x ^ 12 = ((4895) + (10166) * z + (10280) * z ^ 2) := by
      linear_combination (x ^ 6 + ((3304) + (9677) * z + (9230) * z ^ 2)) * k6 + ((-928870280) + (85192900) * z) * hz + ((5867209) + (5859510) * z + (566581) * z ^ 2) * hp2
    have k24 : x ^ 24 = ((2702) + (2874) * z + (1820) * z ^ 2) := by
      linear_combination (x ^ 12 + ((4895) + (10166) * z + (10280) * z ^ 2)) * k12 + ((-1164806240) + (105678400) * z) * hz + ((7358467) + (7356954) * z + (719384) * z ^ 2) * hp2
    have k25 : x ^ 25 = ((5368) + (7759) * z + (432) * z ^ 2) := by
      linear_combination x * k24 + ((2702) + (2874) * z + (1820) * z ^ 2) * hx + ((1820)) * hz + ((-12) + (-13) * z + (-2) * z ^ 2) * hp2
    have k50 : x ^ 50 = ((27) + (9402) * z + (9584) * z ^ 2) := by
      linear_combination (x ^ 25 + ((5368) + (7759) * z + (432) * z ^ 2)) * k25 + ((4277664) + (186624) * z) * hz + ((-24299) + (-22762) * z + (-415) * z ^ 2) * hp2
    have k51 : x ^ 51 = ((5021) + (589) * z + (1509) * z ^ 2) := by
      linear_combination x * k50 + ((27) + (9402) * z + (9584) * z ^ 2) * hx + ((9584)) * hz + ((-61) + (-66) * z + (-11) * z ^ 2) * hp2
    have k102 : x ^ 102 = ((6976) + (5519) * z + (10066) * z ^ 2) := by
      linear_combination (x ^ 51 + ((5021) + (589) * z + (1509) * z ^ 2)) * k51 + ((-27824451) + (2277081) * z) * hz + ((178098) + (177635) * z + (19887) * z ^ 2) * hp2
    have k103 : x ^ 103 = ((4554) + (4179) * z + (1969) * z ^ 2) := by
      linear_combination x * k102 + ((6976) + (5519) * z + (10066) * z ^ 2) * hx + ((10066)) * hz + ((-64) + (-69) * z + (-12) * z ^ 2) * hp2
    exact k103
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((6923) + (368) * z + (2072) * z ^ 2) + ((6923) + (368) * z + (2072) * z ^ 2) ^ 2 + 13 * (x + ((6923) + (368) * z + (2072) * z ^ 2)) + 73) * hx + ((-3939809331072) + (882412784512) * z + (-110901529088) * z ^ 2 + (8895477248) * z ^ 3) * hz + ((24912777246) + (21541842144) * z + (-515326800) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (368 + 2072 * (x + ((6923) + (368) * z + (2072) * z ^ 2))) * hx + ((-112481420800) + (8895477248) * z) * hz + ((719725178) + (718795776) * z + (82252183) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (10240 + 8537 * (x + ((6923) + (368) * z + (2072) * z ^ 2))) * hx + ((-463442996800) + (36650911808) * z) * hz + ((2965398474) + (2961563791) * z + (338894992) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((4554) + (4179) * z + (1969) * z ^ 2)) + 20 * (x ^ 2 + x * ((4554) + (4179) * z + (1969) * z ^ 2) + ((4554) + (4179) * z + (1969) * z ^ 2) ^ 2)) * hx + ((2804975598966) + (5142105889734) * z + (-1012662213200) * z ^ 2 + (152674724180) * z ^ 3) * hz + ((-17536369562) + (-51284963908) * z + (-31743440744) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((70) + (18) * y) * hy + ((35) + (42) * y + (50) * y ^ 2) * hU + ((-1593) + (-3338) * y + (-4605) * y ^ 2 + (-2834) * y ^ 3 + (-956) * y ^ 4) * hp

theorem cubic_131 (r : ℕ) : Irreducible (g (3 * 131 ^ (r + 1))) := by
  refine cubic_case (p := 131) (by norm_num) 42 14 59 (by decide) (by decide) (by decide) (by decide)
    (60) (12459) (15874) (6479) (8660) (16005) (10640) (8500) (1156) (5371) (5371) (15589) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((2478) + (529) * z + (1750) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-42) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((11496) + (818) * z + (151) * z ^ 2) := by
      linear_combination (x ^ 4 + ((2478) + (529) * z + (1750) * z ^ 2)) * k4 + ((-126773500) + (3062500) * z) * hz + ((436208) + (93046) * z + (308290) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((2586) + (4564) * z + (14433) * z ^ 2) := by
      linear_combination (x ^ 8 + ((11496) + (818) * z + (151) * z ^ 2)) * k8 + ((-710606) + (22801) * z) * hz + ((10144) + (1597) * z + (1961) * z ^ 2) * hp2
    have k32 : x ^ 32 = ((2682) + (6986) * z + (6934) * z ^ 2) := by
      linear_combination (x ^ 16 + ((2586) + (4564) * z + (14433) * z ^ 2)) * k16 + ((-8617338114) + (208311489) * z) * hz + ((29627040) + (6315247) * z + (20925780) * z ^ 2) * hp2
    have k64 : x ^ 64 = ((7616) + (2818) * z + (11241) * z ^ 2) := by
      linear_combination (x ^ 32 + ((2682) + (6986) * z + (6934) * z ^ 2)) * k32 + ((-1922493104) + (48080356) * z) * hz + ((6610004) + (1405258) * z + (4670915) * z ^ 2) * hp2
    have k65 : x ^ 65 = ((6060) + (4691) * z + (11204) * z ^ 2) := by
      linear_combination x * k64 + ((7616) + (2818) * z + (11241) * z ^ 2) * hx + ((11241)) * hz + ((-39) + (-9) * z + (-28) * z ^ 2) * hp2
    have k130 : x ^ 130 = ((16226) + (10014) * z + (6398) * z ^ 2) := by
      linear_combination (x ^ 65 + ((6060) + (4691) * z + (11204) * z ^ 2)) * k65 + ((-5167127944) + (125529616) * z) * hz + ((17766870) + (3787098) * z + (12552867) * z ^ 2) * hp2
    have k131 : x ^ 131 = ((60) + (12459) * z + (15874) * z ^ 2) := by
      linear_combination x * k130 + ((16226) + (10014) * z + (6398) * z ^ 2) * hx + ((6398)) * hz + ((-22) + (-5) * z + (-16) * z ^ 2) * hp2
    exact k131
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((6479) + (8660) * z + (16005) * z ^ 2) + ((6479) + (8660) * z + (16005) * z ^ 2) ^ 2 + 42 * (x + ((6479) + (8660) * z + (16005) * z ^ 2)) + 14) * hx + ((-287877955012599925) + (6903801182200725) * z + (-165538292955750) * z ^ 2 + (4099841200125) * z ^ 3) * hz + ((989732510895541) + (211116379914555) * z + (699492520153815) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (8660 + 16005 * (x + ((6479) + (8660) * z + (16005) * z ^ 2))) * hx + ((-167756638772250) + (4099841200125) * z) * hz + ((576791188894) + (122865707625) * z + (407487956204) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (8500 + 1156 * (x + ((6479) + (8660) * z + (16005) * z ^ 2))) * hx + ((-12116630704200) + (296120988900) * z) * hz + ((41660147576) + (8874278139) * z + (29431814740) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((60) + (12459) * z + (15874) * z ^ 2)) + 20 * (x ^ 2 + x * ((60) + (12459) * z + (15874) * z ^ 2) + ((60) + (12459) * z + (15874) * z ^ 2) ^ 2)) * hx + ((-5514232346425272220) + (132237029396042864) * z + (-3171625293339120) * z ^ 2 + (79999840952480) * z ^ 3) * hz + ((18958085684930690) + (4043894185557915) * z + (13398611188238101) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((68) * y) * hy + ((107) + (113) * y + (54) * y ^ 2) * hU + ((-49) + (-10258) * y + (-23744) * y ^ 2 + (-18850) * y ^ 3 + (-6544) * y ^ 4) * hp

theorem cubic_137 (r : ℕ) : Irreducible (g (3 * 137 ^ (r + 1))) := by
  refine cubic_case (p := 137) (by norm_num) 126 42 48 (by decide) (by decide) (by decide) (by decide)
    (4355) (13260) (7450) (9972) (6273) (17177) (8671) (12495) (1592) (7398) (11508) (2466) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((6048) + (5244) * z + (15834) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-126) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((6497) + (12403) * z + (15413) * z ^ 2) := by
      linear_combination (x ^ 4 + ((6048) + (5244) * z + (15834) * z ^ 2)) * k4 + ((-31424093064) + (250715556) * z) * hz + ((80366191) + (69680909) * z + (210406771) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((276) + (16166) * z + (7751) * z ^ 2) := by
      linear_combination (x ^ 8 + ((6497) + (12403) * z + (15413) * z ^ 2)) * k8 + ((-29550296816) + (237560569) * z) * hz + ((75574429) + (65526704) * z + (197864242) * z ^ 2) * hp2
    have k17 : x ^ 17 = ((3332) + (12576) * z + (15528) * z ^ 2) := by
      linear_combination x * k16 + ((276) + (16166) * z + (7751) * z ^ 2) * hx + ((7751)) * hz + ((-20) + (-18) * z + (-52) * z ^ 2) * hp2
    have k34 : x ^ 34 = ((16409) + (4469) * z + (5944) * z ^ 2) := by
      linear_combination (x ^ 17 + ((3332) + (12576) * z + (15528) * z ^ 2)) * k17 + ((-29990406528) + (241118784) * z) * hz + ((76698311) + (66498331) * z + (200805896) * z ^ 2) * hp2
    have k68 : x ^ 68 = ((12234) + (3080) * z + (3421) * z ^ 2) := by
      linear_combination (x ^ 34 + ((16409) + (4469) * z + (5944) * z ^ 2)) * k34 + ((-4398595664) + (35331136) * z) * hz + ((11263351) + (9760338) * z + (29461036) * z ^ 2) * hp2
    have k136 : x ^ 136 = ((2411) + (12441) * z + (13595) * z ^ 2) := by
      linear_combination (x ^ 68 + ((12234) + (3080) * z + (3421) * z ^ 2)) * k68 + ((-1453535006) + (11703241) * z) * hz + ((3725257) + (3226707) * z + (9736643) * z ^ 2) * hp2
    have k137 : x ^ 137 = ((4355) + (13260) * z + (7450) * z ^ 2) := by
      linear_combination x * k136 + ((2411) + (12441) * z + (13595) * z ^ 2) * hx + ((13595)) * hz + ((-35) + (-31) * z + (-91) * z ^ 2) * hp2
    exact k137
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((9972) + (6273) * z + (17177) * z ^ 2) + ((9972) + (6273) * z + (17177) * z ^ 2) ^ 2 + 126 * (x + ((9972) + (6273) * z + (17177) * z ^ 2)) + 42) * hx + ((-9998079948798380547) + (79558971287328213) * z + (-633023319530907) * z ^ 2 + (5068062324233) * z ^ 3) * hz + ((25569174625524840) + (22169563062223896) * z + (66942670798842924) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (6273 + 17177 * (x + ((9972) + (6273) * z + (17177) * z ^ 2))) * hx + ((-634874163971724) + (5068062324233) * z) * hz + ((1623723588233) + (1407831899778) * z + (4251044090704) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (12495 + 1592 * (x + ((9972) + (6273) * z + (17177) * z ^ 2))) * hx + ((-58841454796704) + (469718531768) * z) * hz + ((150490077499) + (130480785518) * z + (393995597583) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((4355) + (13260) * z + (7450) * z ^ 2)) + 20 * (x ^ 2 + x * ((4355) + (13260) * z + (7450) * z ^ 2) + ((4355) + (13260) * z + (7450) * z ^ 2) ^ 2)) * hx + ((-15768161091074994000) + (125474380488585000) * z + (-997846146000000) * z ^ 2 + (8269872500000) * z ^ 3) * hz + ((40325629177077347) + (34964037010885188) * z + (105576553068597186) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((125) + (48) * y) * hy + ((136) + (82) * y + (115) * y ^ 2) * hU + ((-4367) + (-15824) * y + (-19117) * y ^ 2 + (-15634) * y ^ 3 + (-6254) * y ^ 4) * hp

theorem cubic_139 (r : ℕ) : Irreducible (g (3 * 139 ^ (r + 1))) := by
  refine cubic_case (p := 139) (by norm_num) 100 126 7 (by decide) (by decide) (by decide) (by decide)
    (4274) (18118) (3379) (13448) (13114) (6576) (5773) (6206) (12745) (14734) (8896) (19182) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((700) + (12593) * z + (9874) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-100) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((12410) + (15224) * z + (13719) * z ^ 2) := by
      linear_combination (x ^ 4 + ((700) + (12593) * z + (9874) * z ^ 2)) * k4 + ((-9500901036) + (97495876) * z) * hz + ((3442202) + (61924780) * z + (48547074) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((4059) + (9562) * z + (18311) * z ^ 2) := by
      linear_combination (x ^ 8 + ((12410) + (15224) * z + (13719) * z ^ 2)) * k8 + ((-18403379988) + (188210961) * z) * hz + ((6675517) + (119967199) * z + (94052879) * z ^ 2) * hp2
    have k17 : x ^ 17 = ((7070) + (15393) * z + (13957) * z ^ 2) := by
      linear_combination x * k16 + ((4059) + (9562) * z + (18311) * z ^ 2) * hx + ((18311)) * hz + ((-7) + (-120) * z + (-95) * z ^ 2) * hp2
    have k34 : x ^ 34 = ((13225) + (18913) * z + (17810) * z ^ 2) := by
      linear_combination (x ^ 17 + ((7070) + (15393) * z + (13957) * z ^ 2)) * k17 + ((-19050104698) + (194797849) * z) * hz + ((6904441) + (124174072) * z + (97350045) * z ^ 2) * hp2
    have k68 : x ^ 68 = ((2810) + (8529) * z + (17281) * z ^ 2) := by
      linear_combination (x ^ 34 + ((13225) + (18913) * z + (17810) * z ^ 2)) * k34 + ((-31045928940) + (317196100) * z) * hz + ((11256995) + (202373941) * z + (158659228) * z ^ 2) * hp2
    have k69 : x ^ 69 = ((14280) + (8677) * z + (19319) * z ^ 2) := by
      linear_combination x * k68 + ((2810) + (8529) * z + (17281) * z ^ 2) * hx + ((17281)) * hz + ((-7) + (-113) * z + (-90) * z ^ 2) * hp2
    have k138 : x ^ 138 = ((18470) + (3045) * z + (10430) * z ^ 2) := by
      linear_combination (x ^ 69 + ((14280) + (8677) * z + (19319) * z ^ 2)) * k69 + ((-36987114174) + (373223761) * z) * hz + ((13410988) + (241085432) * z + (189033293) * z ^ 2) * hp2
    have k139 : x ^ 139 = ((4274) + (18118) * z + (3379) * z ^ 2) := by
      linear_combination x * k138 + ((18470) + (3045) * z + (10430) * z ^ 2) * hx + ((10430)) * hz + ((-4) + (-68) * z + (-54) * z ^ 2) * hp2
    exact k139
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((13448) + (13114) * z + (6576) * z ^ 2) + ((13448) + (13114) * z + (6576) * z ^ 2) ^ 2 + 100 * (x + ((13448) + (13114) * z + (6576) * z ^ 2)) + 126) * hx + ((-260913248053913048) + (2642892004731456) * z + (-26735810462208) * z ^ 2 + (284371070976) * z ^ 3) * hz + ((94529019539223) + (1700562919154428) * z + (1333187625090672) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (13114 + 6576 * (x + ((13448) + (13114) * z + (6576) * z ^ 2))) * hx + ((-27302909340672) + (284371070976) * z) * hz + ((9953408355) + (178070265494) * z + (139576329935) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (6206 + 12745 * (x + ((13448) + (13114) * z + (6576) * z ^ 2))) * hx + ((-52915994456640) + (551141925120) * z) * hz + ((19290769701) + (345119441603) * z + (270514033156) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((4274) + (18118) * z + (3379) * z ^ 2)) + 20 * (x ^ 2 + x * ((4274) + (18118) * z + (3379) * z ^ 2) + ((4274) + (18118) * z + (3379) * z ^ 2) ^ 2)) * hx + ((-636407844359382164) + (6447111122328134) * z + (-64748528699720) * z ^ 2 + (771604178780) * z ^ 3) * hz + ((230570698875411) + (4147936363416090) * z + (3251849778814060) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((18) + (76) * y) * hy + ((83) + (116) * y + (134) * y ^ 2) * hU + ((-2553) + (-14405) * y + (-21339) * y ^ 2 + (-20340) * y ^ 3 + (-3258) * y ^ 4) * hp

theorem cubic_149 (r : ℕ) : Irreducible (g (3 * 149 ^ (r + 1))) := by
  refine cubic_case (p := 149) (by norm_num) 107 135 82 (by decide) (by decide) (by decide) (by decide)
    (2284) (7031) (21322) (49) (5988) (1654) (22045) (16212) (20547) (15794) (15943) (19072) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((8774) + (14363) * z + (11314) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-107) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((1926) + (21048) * z + (6305) * z ^ 2) := by
      linear_combination (x ^ 4 + ((8774) + (14363) * z + (11314) * z ^ 2)) * k4 + ((-13371699808) + (128006596) * z) * hz + ((49392206) + (80849284) * z + (63686132) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((15814) + (16590) * z + (12443) * z ^ 2) := by
      linear_combination x * k8 + ((1926) + (21048) * z + (6305) * z ^ 2) * hx + ((6305)) * hz + ((-24) + (-39) * z + (-30) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((16610) + (10312) * z + (8543) * z ^ 2) := by
      linear_combination (x ^ 9 + ((15814) + (16590) * z + (12443) * z ^ 2)) * k9 + ((-16153763903) + (154828249) * z) * hz + ((59675632) + (97679695) * z + (76943367) * z ^ 2) * hp2
    have k36 : x ^ 36 = ((977) + (2198) * z + (12686) * z ^ 2) := by
      linear_combination (x ^ 18 + ((16610) + (10312) * z + (8543) * z ^ 2)) * k18 + ((-7632974011) + (72982849) * z) * hz + ((28205025) + (46160509) * z + (36361680) * z ^ 2) * hp2
    have k37 : x ^ 37 = ((3195) + (20045) * z + (21258) * z ^ 2) := by
      linear_combination x * k36 + ((977) + (2198) * z + (12686) * z ^ 2) * hx + ((12686)) * hz + ((-47) + (-78) * z + (-62) * z ^ 2) * hp2
    have k74 : x ^ 74 = ((20561) + (16432) * z + (11924) * z ^ 2) := by
      linear_combination (x ^ 37 + ((3195) + (20045) * z + (21258) * z ^ 2)) * k37 + ((-47501341128) + (451902564) * z) * hz + ((175447960) + (287183150) * z + (226213877) * z ^ 2) * hp2
    have k148 : x ^ 148 = ((14642) + (3180) * z + (6470) * z ^ 2) := by
      linear_combination (x ^ 74 + ((20561) + (16432) * z + (11924) * z ^ 2)) * k74 + ((-14821579696) + (142181776) * z) * hz + ((54762951) + (89632452) * z + (70603794) * z ^ 2) * hp2
    have k149 : x ^ 149 = ((2284) + (7031) * z + (21322) * z ^ 2) := by
      linear_combination x * k148 + ((14642) + (3180) * z + (6470) * z ^ 2) * hx + ((6470)) * hz + ((-24) + (-39) * z + (-32) * z ^ 2) * hp2
    exact k149
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((49) + (5988) * z + (1654) * z ^ 2) + ((49) + (5988) * z + (1654) * z ^ 2) ^ 2 + 107 * (x + ((49) + (5988) * z + (1654) * z ^ 2)) + 135) * hx + ((-4875685057782160) + (46114589443320) * z + (-435017144024) * z ^ 2 + (4524874264) * z ^ 3) * hz + ((18008475957773) + (29477775171072) * z + (23220058202360) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (5988 + 1654 * (x + ((49) + (5988) * z + (1654) * z ^ 2))) * hx + ((-451398611432) + (4524874264) * z) * hz + ((1667253294) + (2728200500) * z + (2150730933) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (16212 + 20547 * (x + ((49) + (5988) * z + (1654) * z ^ 2))) * hx + ((-5607549739476) + (56210756652) * z) * hz + ((20711640412) + (33891360179) * z + (26717691252) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((2284) + (7031) * z + (21322) * z ^ 2)) + 20 * (x ^ 2 + x * ((2284) + (7031) * z + (21322) * z ^ 2) + ((2284) + (7031) * z + (21322) * z ^ 2) ^ 2)) * hx + ((-229759274062229301116) + (2173065475839344576) * z + (-20552453728678480) * z ^ 2 + (193871429564960) * z ^ 3) * hz + ((848622155458825335) + (1389095564685580035) * z + (1094210341880196574) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((4) + (112) * y) * hy + ((118) + (144) * y + (72) * y ^ 2) * hU + ((-1811) + (-7840) * y + (-24888) * y ^ 2 + (-24084) * y ^ 3 + (-10304) * y ^ 4) * hp

theorem cubic_157 (r : ℕ) : Irreducible (g (3 * 157 ^ (r + 1))) := by
  refine cubic_case (p := 157) (by norm_num) 144 48 55 (by decide) (by decide) (by decide) (by decide)
    (6753) (22539) (15293) (944) (15003) (18276) (23561) (9645) (6373) (8007) (8007) (5495) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((7920) + (6857) * z + (20688) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-144) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((1362) + (1708) * z + (11515) * z ^ 2) := by
      linear_combination (x ^ 4 + ((7920) + (6857) * z + (20688) * z ^ 2)) * k4 + ((-61347326304) + (427993344) * z) * hz + ((136888542) + (118513556) * z + (357574182) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((7549) + (15569) * z + (19680) * z ^ 2) := by
      linear_combination x * k8 + ((1362) + (1708) * z + (11515) * z ^ 2) * hx + ((11515)) * hz + ((-26) + (-23) * z + (-68) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((1867) + (356) * z + (11398) * z ^ 2) := by
      linear_combination (x ^ 9 + ((7549) + (15569) * z + (19680) * z ^ 2)) * k9 + ((-55158749760) + (387302400) * z) * hz + ((123079566) + (106558214) * z + (321506307) * z ^ 2) * hp2
    have k19 : x ^ 19 = ((13984) + (21690) * z + (10527) * z ^ 2) := by
      linear_combination x * k18 + ((1867) + (356) * z + (11398) * z ^ 2) * hx + ((11398)) * hz + ((-26) + (-23) * z + (-67) * z ^ 2) * hp2
    have k38 : x ^ 38 = ((437) + (2539) * z + (11447) * z ^ 2) := by
      linear_combination (x ^ 19 + ((13984) + (21690) * z + (10527) * z ^ 2)) * k19 + ((-15501091716) + (110817729) * z) * hz + ((34595951) + (29963246) * z + (90372949) * z ^ 2) * hp2
    have k39 : x ^ 39 = ((11289) + (17908) * z + (5654) * z ^ 2) := by
      linear_combination x * k38 + ((437) + (2539) * z + (11447) * z ^ 2) * hx + ((11447)) * hz + ((-26) + (-23) * z + (-67) * z ^ 2) * hp2
    have k78 : x ^ 78 = ((16674) + (2286) * z + (23652) * z ^ 2) := by
      linear_combination (x ^ 39 + ((11289) + (17908) * z + (5654) * z ^ 2)) * k39 + ((-4400847440) + (31967716) * z) * hz + ((9824903) + (8515022) * z + (25665784) * z ^ 2) * hp2
    have k156 : x ^ 156 = ((12612) + (10161) * z + (7496) * z ^ 2) := by
      linear_combination (x ^ 78 + ((16674) + (2286) * z + (23652) * z ^ 2)) * k78 + ((-80447926032) + (559417104) * z) * hz + ((179516976) + (155414367) * z + (468921388) * z ^ 2) * hp2
    have k157 : x ^ 157 = ((6753) + (22539) * z + (15293) * z ^ 2) := by
      linear_combination x * k156 + ((12612) + (10161) * z + (7496) * z ^ 2) * hx + ((7496)) * hz + ((-17) + (-15) * z + (-44) * z ^ 2) * hp2
    exact k157
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((944) + (15003) * z + (18276) * z ^ 2) + ((944) + (15003) * z + (18276) * z ^ 2) ^ 2 + 144 * (x + ((944) + (15003) * z + (18276) * z ^ 2)) + 48) * hx + ((-17834509752290349597) + (124136465738169420) * z + (-864000986085360) * z ^ 2 + (6104406528576) * z ^ 3) * hz + ((39794638175055330) + (34452876893120460) * z + (103949790042286080) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (15003 + 18276 * (x + ((944) + (15003) * z + (18276) * z ^ 2))) * hx + ((-869012170761888) + (6104406528576) * z) * hz + ((1939051713759) + (1678662815628) * z + (5065093338899) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (9645 + 6373 * (x + ((944) + (15003) * z + (18276) * z ^ 2))) * hx + ((-303032094783624) + (2128659597648) * z) * hz + ((676164181161) + (585364312382) * z + (1766242061097) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((6753) + (22539) * z + (15293) * z ^ 2)) + 20 * (x ^ 2 + x * ((6753) + (22539) * z + (15293) * z ^ 2) + ((6753) + (22539) * z + (15293) * z ^ 2) ^ 2)) * hx + ((-206149318809726618628) + (1434896870536950126) * z + (-9984510807583500) * z ^ 2 + (71533267175140) * z ^ 3) * hz + ((459986715107978786) + (398241228312489645) * z + (1201556909190082921) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((132) + (100) * y) * hy + ((60) + (107) * y + (126) * y ^ 2) * hU + ((-2627) + (-13291) * y + (-26776) * y ^ 2 + (-28603) * y ^ 3 + (-12274) * y ^ 4) * hp

theorem cubic_167 (r : ℕ) : Irreducible (g (3 * 167 ^ (r + 1))) := by
  refine cubic_case (p := 167) (by norm_num) 153 51 142 (by decide) (by decide) (by decide) (by decide)
    (20005) (1600) (23262) (22510) (12455) (6562) (5226) (15433) (21327) (10521) (25384) (25551) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((21726) + (7661) * z + (23358) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-153) + (1) * z) * hz + (0) * hp2
    have k5 : x ^ 5 = ((1955) + (1806) * z + (3679) * z ^ 2) := by
      linear_combination x * k4 + ((21726) + (7661) * z + (23358) * z ^ 2) * hx + ((23358)) * hz + ((-119) + (-42) * z + (-128) * z ^ 2) * hp2
    have k10 : x ^ 10 = ((12586) + (25838) * z + (7605) * z ^ 2) := by
      linear_combination (x ^ 5 + ((1955) + (1806) * z + (3679) * z ^ 2)) * k5 + ((-2057572725) + (13535041) * z) * hz + ((10476501) + (3693975) * z + (11263795) * z ^ 2) * hp2
    have k20 : x ^ 20 = ((13838) + (5460) * z + (17483) * z ^ 2) := by
      linear_combination (x ^ 10 + ((12586) + (25838) * z + (7605) * z ^ 2)) * k10 + ((-8455915845) + (57836025) * z) * hz + ((43059932) + (15191989) * z + (46314479) * z ^ 2) * hp2
    have k40 : x ^ 40 = ((8892) + (10227) * z + (389) * z ^ 2) := by
      linear_combination (x ^ 20 + ((13838) + (5460) * z + (17483) * z ^ 2)) * k20 + ((-46574344857) + (305655289) * z) * hz + ((237145414) + (83618618) * z + (254967909) * z ^ 2) * hp2
    have k41 : x ^ 41 = ((540) + (16942) * z + (6488) * z ^ 2) := by
      linear_combination x * k40 + ((8892) + (10227) * z + (389) * z ^ 2) * hx + ((389)) * hz + ((-2) + (-1) * z + (-2) * z ^ 2) * hp2
    have k82 : x ^ 82 = ((10289) + (14470) * z + (4225) * z ^ 2) := by
      linear_combination (x ^ 41 + ((540) + (16942) * z + (6488) * z ^ 2)) * k41 + ((-6220564640) + (42094144) * z) * hz + ((31672719) + (11161738) * z + (34059795) * z ^ 2) * hp2
    have k83 : x ^ 83 = ((13608) + (17926) * z + (9492) * z ^ 2) := by
      linear_combination x * k82 + ((10289) + (14470) * z + (4225) * z ^ 2) * hx + ((4225)) * hz + ((-22) + (-8) * z + (-23) * z ^ 2) * hp2
    have k166 : x ^ 166 = ((7574) + (13295) * z + (11054) * z ^ 2) := by
      linear_combination (x ^ 83 + ((13608) + (17926) * z + (9492) * z ^ 2)) * k83 + ((-13444696608) + (90098064) * z) * hz + ((68461834) + (24144769) * z + (73614086) * z ^ 2) * hp2
    have k167 : x ^ 167 = ((20005) + (1600) * z + (23262) * z ^ 2) := by
      linear_combination x * k166 + ((7574) + (13295) * z + (11054) * z ^ 2) * hx + ((11054)) * hz + ((-57) + (-20) * z + (-61) * z ^ 2) * hp2
    exact k167
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((22510) + (12455) * z + (6562) * z ^ 2) + ((22510) + (12455) * z + (6562) * z ^ 2) ^ 2 + 153 * (x + ((22510) + (12455) * z + (6562) * z ^ 2)) + 51) * hx + ((-970954975004940455) + (6359807824992846) * z + (-41622549467124) * z ^ 2 + (282558696328) * z ^ 3) * hz + ((4943727560473558) + (1743182976540702) * z + (5315274549043206) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (12455 + 6562 * (x + ((22510) + (12455) * z + (6562) * z ^ 2))) * hx + ((-42158859824144) + (282558696328) * z) * hz + ((214775837838) + (75788237040) * z + (230874238553) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (15433 + 21327 * (x + ((22510) + (12455) * z + (6562) * z ^ 2))) * hx + ((-137019506776824) + (918337292988) * z) * hz + ((698037817876) + (246317533978) * z + (750358861165) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((20005) + (1600) * z + (23262) * z ^ 2)) + 20 * (x ^ 2 + x * ((20005) + (1600) * z + (23262) * z ^ 2) + ((20005) + (1600) * z + (23262) * z ^ 2) ^ 2)) * hx + ((-896658845909179940008) + (5873104249580928456) * z + (-38465950585603680) * z ^ 2 + (251750968414560) * z ^ 3) * hz + ((4565440004275707004) + (1609796707531655648) * z + (4908556700994994557) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((161) + (48) * y) * hy + ((114) + (12) * y + (74) * y ^ 2) * hU + ((-13793) + (-2619) * y + (-25021) * y ^ 2 + (-2425) * y ^ 3 + (-10308) * y ^ 4) * hp

theorem cubic_179 (r : ℕ) : Irreducible (g (3 * 179 ^ (r + 1))) := by
  refine cubic_case (p := 179) (by norm_num) 128 162 9 (by decide) (by decide) (by decide) (by decide)
    (2479) (22572) (21732) (7849) (16307) (14930) (24064) (15733) (17111) (4117) (8234) (24523) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((1152) + (20727) * z + (16222) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-128) + (1) * z) * hz + (0) * hp2
    have k5 : x ^ 5 = ((14207) + (550) * z + (26976) * z ^ 2) := by
      linear_combination x * k4 + ((1152) + (20727) * z + (16222) * z ^ 2) * hx + ((16222)) * hz + ((-5) + (-82) * z + (-65) * z ^ 2) * hp2
    have k10 : x ^ 10 = ((21955) + (31519) * z + (16438) * z ^ 2) := by
      linear_combination (x ^ 5 + ((14207) + (550) * z + (26976) * z ^ 2)) * k5 + ((-93116512128) + (727704576) * z) * hz + ((26161806) + (470595213) * z + (368334078) * z ^ 2) * hp2
    have k11 : x ^ 11 = ((12263) + (18402) * z + (10120) * z ^ 2) := by
      linear_combination x * k10 + ((21955) + (31519) * z + (16438) * z ^ 2) * hx + ((16438)) * hz + ((-5) + (-83) * z + (-65) * z ^ 2) * hp2
    have k22 : x ^ 22 = ((20415) + (1471) * z + (3983) * z ^ 2) := by
      linear_combination (x ^ 11 + ((12263) + (18402) * z + (10120) * z ^ 2)) * k11 + ((-12736586720) + (102414400) * z) * hz + ((3582274) + (64381781) * z + (50381661) * z ^ 2) * hp2
    have k44 : x ^ 44 = ((19220) + (25185) * z + (7718) * z ^ 2) := by
      linear_combination (x ^ 22 + ((20415) + (1471) * z + (3983) * z ^ 2)) * k22 + ((-2018911006) + (15864289) * z) * hz + ((580099) + (10205076) * z + (7990243) * z ^ 2) * hp2
    have k88 : x ^ 88 = ((14370) + (18620) * z + (27880) * z ^ 2) := by
      linear_combination (x ^ 44 + ((19220) + (25185) * z + (7718) * z ^ 2)) * k44 + ((-7235887412) + (59567524) * z) * hz + ((2044018) + (36598288) * z + (28634393) * z ^ 2) * hp2
    have k89 : x ^ 89 = ((5408) + (15591) * z + (6531) * z ^ 2) := by
      linear_combination x * k88 + ((14370) + (18620) * z + (27880) * z ^ 2) * hx + ((27880)) * hz + ((-8) + (-141) * z + (-111) * z ^ 2) * hp2
    have k178 : x ^ 178 = ((9991) + (14956) * z + (13965) * z ^ 2) := by
      linear_combination (x ^ 89 + ((5408) + (15591) * z + (6531) * z ^ 2)) * k89 + ((-5256057366) + (42653961) * z) * hz + ((1477287) + (26568023) * z + (20791458) * z ^ 2) * hp2
    have k179 : x ^ 179 = ((2479) + (22572) * z + (21732) * z ^ 2) := by
      linear_combination x * k178 + ((9991) + (14956) * z + (13965) * z ^ 2) * hx + ((13965)) * hz + ((-4) + (-71) * z + (-56) * z ^ 2) * hp2
    exact k179
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((7849) + (16307) * z + (14930) * z ^ 2) + ((7849) + (16307) * z + (14930) * z ^ 2) ^ 2 + 128 * (x + ((7849) + (16307) * z + (14930) * z ^ 2)) + 162) * hx + ((-6666559271985291137) + (52607714120283010) * z + (-415075449483100) * z ^ 2 + (3327970157000) * z ^ 3) * hz + ((1872570579548277) + (33691493264291687) * z + (26366245806643421) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (16307 + 14930 * (x + ((7849) + (16307) * z + (14930) * z ^ 2))) * hx + ((-418710359687400) + (3327970157000) * z) * hz + ((117640309438) + (2116193274056) * z + (1656105129009) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (15733 + 17111 * (x + ((7849) + (16307) * z + (14930) * z ^ 2))) * hx + ((-479876286979980) + (3814125743900) * z) * hz + ((134825406832) + (2425330414596) * z + (1898031804549) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((2479) + (22572) * z + (21732) * z ^ 2)) + 20 * (x ^ 2 + x * ((2479) + (22572) * z + (21732) * z ^ 2) + ((2479) + (22572) * z + (21732) * z ^ 2) ^ 2)) * hx + ((-411692552407140019776) + (3248781069179680416) * z + (-25635159934790400) * z ^ 2 + (205271702703360) * z ^ 3) * hz + ((115640366154904124) + (2080614040406448094) * z + (1628244279990482069) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((91) + (59) * y) * hy + ((143) + (6) * y + (9) * y ^ 2) * hU + ((-1985) + (-18200) * y + (-18361) * y ^ 2 + (-1906) * y ^ 3 + (-1093) * y ^ 4) * hp

theorem cubic_193 (r : ℕ) : Irreducible (g (3 * 193 ^ (r + 1))) := by
  refine cubic_case (p := 193) (by norm_num) 22 136 29 (by decide) (by decide) (by decide) (by decide)
    (26420) (4209) (30433) (8471) (21000) (3992) (28756) (16248) (33257) (29143) (14089) (21230) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k3 : x ^ 3 = ((37220) + (37113) * z + (37227) * z ^ 2) := by
      linear_combination x * k2 + ((1) * z ^ 2) * hx + ((1)) * hz + ((-1) + (-1) * z + (-1) * z ^ 2) * hp2
    have k6 : x ^ 6 = ((24350) + (32172) * z + (19307) * z ^ 2) := by
      linear_combination (x ^ 3 + ((37220) + (37113) * z + (37227) * z ^ 2)) * k3 + ((-27725478336) + (1385849529) * z) * hz + ((21622706) + (100223847) * z + (11426710) * z ^ 2) * hp2
    have k12 : x ^ 12 = ((849) + (35078) * z + (6343) * z ^ 2) := by
      linear_combination (x ^ 6 + ((24350) + (32172) * z + (19307) * z ^ 2)) * k6 + ((-6958435870) + (372760249) * z) * hz + ((5433369) + (25157829) * z + (2801833) * z ^ 2) * hp2
    have k24 : x ^ 24 = ((17819) + (14868) * z + (11305) * z ^ 2) := by
      linear_combination (x ^ 12 + ((849) + (35078) * z + (6343) * z ^ 2)) * k12 + ((-440140770) + (40233649) * z) * hz + ((342688) + (1577275) * z + (146381) * z ^ 2) * hp2
    have k48 : x ^ 48 = ((23852) + (11117) * z + (21362) * z ^ 2) := by
      linear_combination (x ^ 24 + ((17819) + (14868) * z + (11305) * z ^ 2)) * k24 + ((-2475501070) + (127803025) * z) * hz + ((1935811) + (8953038) * z + (1012208) * z ^ 2) * hp2
    have k96 : x ^ 96 = ((28783) + (16068) * z + (14251) * z ^ 2) := by
      linear_combination (x ^ 48 + ((23852) + (11117) * z + (21362) * z ^ 2)) * k48 + ((-9564408260) + (456335044) * z) * hz + ((7461589) + (34579616) * z + (4013478) * z ^ 2) * hp2
    have k192 : x ^ 192 = ((37011) + (3968) * z + (10649) * z ^ 2) := by
      linear_combination (x ^ 96 + ((28783) + (16068) * z + (14251) * z ^ 2)) * k96 + ((-4010031886) + (203091001) * z) * hz + ((3144228) + (14507763) * z + (1655853) * z ^ 2) * hp2
    have k193 : x ^ 193 = ((26420) + (4209) * z + (30433) * z ^ 2) := by
      linear_combination x * k192 + ((37011) + (3968) * z + (10649) * z ^ 2) * hx + ((10649)) * hz + ((-9) + (-38) * z + (-7) * z ^ 2) * hp2
    exact k193
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((8471) + (21000) * z + (3992) * z ^ 2) + ((8471) + (21000) * z + (3992) * z ^ 2) ^ 2 + 22 * (x + ((8471) + (21000) * z + (3992) * z ^ 2)) + 136) * hx + ((-60754184177664) + (5738000169664) * z + (-395596852736) * z ^ 2 + (63616767488) * z ^ 3) * hz + ((47316190546) + (217474176952) * z + (15564821416) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (21000 + 3992 * (x + ((8471) + (21000) * z + (3992) * z ^ 2))) * hx + ((-730254196736) + (63616767488) * z) * hz + ((576230419) + (2654847304) * z + (253543895) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (16248 + 33257 * (x + ((8471) + (21000) * z + (3992) * z ^ 2))) * hx + ((-6083683321856) + (529985680448) * z) * hz + ((4800488725) + (22117209327) * z + (2112234832) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((26420) + (4209) * z + (30433) * z ^ 2)) + 20 * (x ^ 2 + x * ((26420) + (4209) * z + (30433) * z ^ 2) + ((26420) + (4209) * z + (30433) * z ^ 2) ^ 2)) * hx + ((-2596752603595503776) + (192529827908463786) * z + (-12167969947132220) * z ^ 2 + (563721103854740) * z ^ 3) * hz + ((2021697075728978) + (9331127422715095) * z + (840255430929526) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((165) + (15) * y) * hy + ((44) + (109) * y + (92) * y ^ 2) * hU + ((-6048) + (-15999) * y + (-21938) * y ^ 2 + (-19196) * y ^ 3 + (-14507) * y ^ 4) * hp


end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.Cubic

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

private theorem val_two_of_odd {n : ℕ} (hn : n % 2 = 1) : padicValNat 2 n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rw [Nat.dvd_iff_mod_eq_zero, hn]
  decide

private theorem val_two_of_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    1 ≤ padicValNat 2 n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hn.ne').mp (by
    simpa only [pow_one] using (Nat.dvd_iff_mod_eq_zero.mpr he : 2 ∣ n))

private theorem twice_le_two_pow (u : ℕ) : 2 * u ≤ 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
    by_cases hu : u = 0
    · subst u
      decide
    · rw [pow_succ]
      omega

private theorem twice_val_le {u : ℕ} (hu : 0 < u) : 2 * padicValNat 2 u ≤ u :=
  (twice_le_two_pow _).trans (Nat.le_of_dvd hu pow_padicValNat_dvd)

private theorem val_choose_two_power_add_bit (r u e : ℕ) (hu : 0 < u)
    (he : e < 2) (hbound : 2 * u ≤ 2 ^ r) :
    padicValNat 2 ((2 ^ r + 1).choose (2 * u + e)) + 1 + padicValNat 2 u = r := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  have hN : 0 < N := by positivity
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at hbound
    omega
  have hNodd : (N + 1) % 2 = 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp [N, pow_succ, Nat.add_mod]
  have htwice : padicValNat 2 (2 * u) = 1 + padicValNat 2 u := by
    rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hu.ne', padicValNat_self]
  have hpower : padicValNat 2 (N.choose (2 * u)) + (1 + padicValNat 2 u) = r := by
    have h := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_two hbound
      (show 2 * u ≠ 0 by omega)
    rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two, htwice] at h
    exact h
  have hcoef : padicValNat 2 ((N + 1).choose (2 * u + e)) =
      padicValNat 2 (N.choose (2 * u)) := by
    have hp : N.choose (2 * u) ≠ 0 := (Nat.choose_pos hbound).ne'
    have hnew : (N + 1).choose (2 * u + e) ≠ 0 :=
      (Nat.choose_pos (by omega : 2 * u + e ≤ N + 1)).ne'
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp only [add_zero] at hnew ⊢
      have h := Nat.choose_mul_succ_eq N (2 * u)
      have hlast : 0 < N + 1 - 2 * u := by omega
      have hodd : (N + 1 - 2 * u) % 2 = 1 := by omega
      have hv := congrArg (padicValNat 2) h
      rw [padicValNat.mul hp (by omega : N + 1 ≠ 0),
        padicValNat.mul hnew hlast.ne', val_two_of_odd hNodd, val_two_of_odd hodd] at hv
      omega
    · have h := Nat.add_one_mul_choose_eq N (2 * u)
      have hv := congrArg (padicValNat 2) h
      rw [padicValNat.mul (by omega : N + 1 ≠ 0) hp,
        padicValNat.mul hnew (by omega : 2 * u + 1 ≠ 0), val_two_of_odd hNodd,
        val_two_of_odd (by omega : (2 * u + 1) % 2 = 1)] at hv
      omega
  change padicValNat 2 ((N + 1).choose (2 * u + e)) + 1 + padicValNat 2 u = r
  omega

theorem val_central_step (k : ℕ) (hk : 0 < k) :
    padicValNat 2 k + padicValNat 2 (Nat.centralBinom k) =
      1 + padicValNat 2 (Nat.centralBinom (k - 1)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one]
  have h := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ t)
  rw [padicValNat.mul (by omega : t + 1 ≠ 0) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by omega : 2 * (2 * t + 1) ≠ 0) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (by omega : 2 * t + 1 ≠ 0),
    padicValNat_self, val_two_of_odd (by omega : (2 * t + 1) % 2 = 1), add_zero] at h
  exact h

theorem val_central_two_pow (r : ℕ) :
    padicValNat 2 (Nat.centralBinom (2 ^ r)) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast Nat.prime_two r
  change ((Nat.centralBinom (2 ^ r) : ℕ) : ZMod 4) = 2 at h
  have hmod : Nat.centralBinom (2 ^ r) ≡ 2 [MOD 4] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
  have h4 : ¬ (2 : ℕ) ^ 2 ∣ Nat.centralBinom (2 ^ r) := by
    rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.dvd_iff_mod_eq_zero]
    change Nat.centralBinom (2 ^ r) % 4 = 2 % 4 at hmod
    omega
  have h2 : 2 ∣ Nat.centralBinom (2 ^ r) :=
    Nat.two_dvd_centralBinom_of_one_le (Nat.one_le_pow _ _ (by decide))
  have hl := (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).mp
    (by simpa only [pow_one] using h2 : (2 : ℕ) ^ 1 ∣ Nat.centralBinom (2 ^ r))
  have hu := mt (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).mpr h4
  omega

theorem val_central_two_pow_add_one (r : ℕ) (hr : r ≠ 0) :
    padicValNat 2 (Nat.centralBinom (2 ^ r + 1)) = 2 := by
  have h := val_central_step (2 ^ r + 1) (by positivity)
  rw [Nat.add_sub_cancel, val_central_two_pow] at h
  have ho : (2 ^ r + 1) % 2 = 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp [pow_succ, Nat.add_mod]
  rw [val_two_of_odd ho, zero_add] at h
  exact h

private theorem val_central_two_pow_sub_one (r : ℕ) :
    padicValNat 2 (Nat.centralBinom (2 ^ r - 1)) = r := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := val_central_step (2 ^ r) (by positivity)
  rw [padicValNat.prime_pow, val_central_two_pow] at h
  omega

private theorem val_central_drop_pair {N : ℕ} (hN : N % 2 = 0) (t : ℕ)
    (ht : 2 * t + 1 < N) :
    padicValNat 2 (Nat.centralBinom (N - 1 - 2 * t)) + t ≥
      padicValNat 2 (Nat.centralBinom (N - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hi := ih (by omega)
    let k := N - 1 - 2 * t
    have hk : 2 < k := by dsimp [k]; omega
    have hs := val_central_step k (by omega)
    have hs' := val_central_step (k - 1) (by omega)
    have hke : (k - 1) % 2 = 0 := by dsimp [k]; omega
    have he := val_two_of_even (by omega : 0 < k - 1) hke
    change padicValNat 2 (Nat.centralBinom k) + t ≥ _ at hi
    rw [show N - 1 - 2 * (t + 1) = k - 1 - 1 by dsimp [k]; omega]
    omega

/-- The terms beyond the first two in the reciprocal evaluation at an even integer
vanish modulo the indicated power of two. -/
theorem two_pow_dvd_tail (r m j : ℕ) (hr : 4 ≤ r) (hm : 0 < m) (hme : 2 ∣ m)
    (hj : 2 ≤ j) (hjn : j ≤ 2 ^ r + 1) :
    2 ^ (3 * r - 1) ∣ ((2 ^ r + 1).choose (2 ^ r + 1 - j)) ^ 2 *
      Nat.centralBinom (2 ^ r + 1 - j) * m ^ j := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  change _ ∣ ((N + 1).choose (N + 1 - j)) ^ 2 * Nat.centralBinom (N + 1 - j) * m ^ j
  have hN : 0 < N := by positivity
  have hNe : N % 2 = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp [N, pow_succ]
  have hchoosePos : (N + 1).choose (N + 1 - j) ≠ 0 :=
    (Nat.choose_pos (Nat.sub_le _ _)).ne'
  have hmval : 1 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le hm.ne').mp (by simpa only [pow_one] using hme)
  have hmj : j ≤ padicValNat 2 (m ^ j) := by
    rw [padicValNat.pow]
    simpa only [mul_one] using Nat.mul_le_mul_left j hmval
  apply (padicValNat_dvd_iff_le (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _))
    (pow_ne_zero _ hm.ne'))).mpr
  rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _))
    (pow_ne_zero _ hm.ne'), padicValNat.mul (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _),
    padicValNat.pow]
  by_cases hTop : j < N
  · let u := j / 2
    let e := j % 2
    have hu : 0 < u := by dsimp [u]; omega
    have he : e < 2 := Nat.mod_lt _ (by decide)
    have hje : j = 2 * u + e := by dsimp [u, e]; omega
    have h2u : 2 * u ≤ N := by omega
    have hvChoose := val_choose_two_power_add_bit r u e hu he h2u
    rw [← hje] at hvChoose
    rw [Nat.choose_symm hjn]
    have hvLower := val_central_drop_pair hNe (u - 1) (by omega)
    have hNval : padicValNat 2 (Nat.centralBinom (N - 1)) = r :=
      val_central_two_pow_sub_one r
    rw [hNval] at hvLower
    have hk : N - 1 - 2 * (u - 1) = N + 1 - 2 * u := by omega
    rw [hk] at hvLower
    have hvCentral : r ≤ padicValNat 2 (Nat.centralBinom (N + 1 - j)) + (u - 1) + e := by
      rcases (by omega : e = 0 ∨ e = 1) with he0 | he1
      · rw [show N + 1 - j = N + 1 - 2 * u by omega, he0, add_zero]
        exact hvLower
      · have hs := val_central_step (N + 1 - 2 * u) (by omega)
        rw [show N + 1 - 2 * u - 1 = N + 1 - j by omega] at hs
        omega
    have htwice := twice_val_le hu
    omega
  · have hbig : 3 * r - 1 ≤ N := by
      have grow : ∀ t : ℕ, 3 * (4 + t) ≤ (2 : ℕ) ^ (4 + t) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          rw [show 4 + (t + 1) = 4 + t + 1 by omega, pow_succ]
          omega
      have h := grow (r - 4)
      rw [show 4 + (r - 4) = r by omega] at h
      omega
    omega

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

open Polynomial

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

/-- A monic polynomial that reduces to a power of X modulo two can have no
factorization into two nonlinear factors if its linear coefficient is nonzero mod four. -/
theorem irreducible_of_mod_two_monomial {f : ℤ[X]} (hmonic : f.Monic)
    (hdeg : 0 < f.natDegree) (hmod : f.map (Int.castRingHom (ZMod 2)) = X ^ f.natDegree)
    (hlinear : ¬ (4 : ℤ) ∣ f.coeff 1) (hroot : ∀ x : ℤ, f.eval x ≠ 0) :
    Irreducible f := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨not_isUnit_of_natDegree_pos f hdeg, ?_⟩
  intro g h he
  by_contra! hnon
  have hgdvd : g ∣ f := ⟨h, he⟩
  have hhdvd : h ∣ f := ⟨g, he.trans (mul_comm g h)⟩
  have hgd : 0 < g.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hnon.1 hgdvd
  have hhd : 0 < h.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hnon.2 hhdvd
  have hgLead : IsUnit g.leadingCoeff :=
    isUnit_of_dvd_one (by simpa only [hmonic.leadingCoeff] using leadingCoeff_dvd_leadingCoeff hgdvd)
  have hhLead : IsUnit h.leadingCoeff :=
    isUnit_of_dvd_one (by simpa only [hmonic.leadingCoeff] using leadingCoeff_dvd_leadingCoeff hhdvd)
  have hprodLead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← he, hmonic.leadingCoeff]
  have no_linear (p q : ℤ[X]) (hpq : f = p * q)
      (hunit : p.leadingCoeff * q.leadingCoeff = 1) (hp : p.natDegree = 1) : False := by
    have hcoeff : p.coeff 1 = p.leadingCoeff := by simpa only [hp] using (coeff_natDegree (p := p))
    have hpform := eq_X_add_C_of_natDegree_le_one hp.le
    let x : ℤ := -(q.leadingCoeff * p.coeff 0)
    have hz : p.eval x = 0 := by
      rw [hpform]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [hcoeff]
      dsimp [x]
      linear_combination -(p.coeff 0) * hunit
    apply hroot x
    rw [hpq, eval_mul, hz, zero_mul]
  have hg₂ : 2 ≤ g.natDegree := by
    by_contra! hg
    exact no_linear g h he hprodLead (by omega)
  have hh₂ : 2 ≤ h.natDegree := by
    by_contra! hh
    exact no_linear h g (he.trans (mul_comm g h))
      (by simpa only [mul_comm] using hprodLead) (by omega)
  let φ := Int.castRingHom (ZMod 2)
  have hgDegree : (g.map φ).natDegree = g.natDegree :=
    natDegree_map_eq_of_isUnit_leadingCoeff φ hgLead
  have hhDegree : (h.map φ).natDegree = h.natDegree :=
    natDegree_map_eq_of_isUnit_leadingCoeff φ hhLead
  have hg₀ : g.map φ ≠ 0 := by
    intro hg
    rw [hg, natDegree_zero] at hgDegree
    omega
  have hh₀ : h.map φ ≠ 0 := by
    intro hh
    rw [hh, natDegree_zero] at hhDegree
    omega
  have hproduct : g.map φ * h.map φ = X ^ f.natDegree := by
    rw [← Polynomial.map_mul, ← he]
    exact hmod
  have htail := congrArg natTrailingDegree hproduct
  rw [natTrailingDegree_mul hg₀ hh₀, natTrailingDegree_X_pow] at htail
  have htop := congrArg natDegree hproduct
  rw [natDegree_mul hg₀ hh₀, natDegree_X_pow] at htop
  have hgt := natTrailingDegree_le_natDegree (g.map φ)
  have hht := natTrailingDegree_le_natDegree (h.map φ)
  have hgdiv (i : ℕ) (hi : i < 2) : (2 : ℤ) ∣ g.coeff i := by
    have hz := coeff_eq_zero_of_lt_natTrailingDegree
      (p := g.map φ) (show i < (g.map φ).natTrailingDegree by omega)
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hhdiv (i : ℕ) (hi : i < 2) : (2 : ℤ) ∣ h.coeff i := by
    have hz := coeff_eq_zero_of_lt_natTrailingDegree
      (p := h.map φ) (show i < (h.map φ).natTrailingDegree by omega)
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply hlinear
  rw [he, mul_coeff_one]
  exact dvd_add (by simpa using mul_dvd_mul (hgdiv _ (by decide)) (hhdiv _ (by decide)))
    (by simpa using mul_dvd_mul (hgdiv _ (by decide)) (hhdiv _ (by decide)))

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

/-- The constant and linear terms force an even reciprocal root into one residue class. -/
theorem reciprocal_congruence (r m : ℕ) (hr : 4 ≤ r)
    (h : (2 : ℤ) ^ (3 * r - 1) ∣
      (Nat.centralBinom (2 ^ r + 1) : ℤ) -
        (m : ℤ) * ((2 : ℤ) ^ r + 1) ^ 2 * (Nat.centralBinom (2 ^ r) : ℤ)) :
    (2 : ℤ) ^ (3 * r - 2) ∣ (m : ℤ) + 2 * (2 : ℤ) ^ r - 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  let Q : ℕ := 2 ^ (3 * r - 2)
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hNe : N % 2 = 0 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp [N, pow_succ]
  obtain ⟨b, hb⟩ := Nat.two_dvd_centralBinom_of_one_le hN
  have hbOdd : Odd b := by
    by_contra hnot
    have he : 2 ∣ b := by
      rw [← even_iff_two_dvd]
      exact (Nat.even_or_odd b).resolve_right hnot
    have hv := (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero N)).mp
      (show 2 ^ (2 : ℕ) ∣ Nat.centralBinom N by
        rw [hb, pow_succ, pow_one]
        exact mul_dvd_mul_left _ he)
    have hval : padicValNat 2 (Nat.centralBinom N) = 1 := val_central_two_pow r
    omega
  have hbZ : (Nat.centralBinom N : ℤ) = 2 * (b : ℤ) := by exact_mod_cast hb
  have hrec : ((N : ℤ) + 1) * (Nat.centralBinom (N + 1) : ℤ) =
        2 * (2 * (N : ℤ) + 1) * (Nat.centralBinom N : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ N
  have hQpow : (2 : ℤ) ^ (3 * r - 1) = 2 * (Q : ℤ) := by
    simp only [Q, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 3 * r - 1 = (3 * r - 2) + 1 by omega, pow_succ']
  have hNz : ((2 : ℤ) ^ r) = (N : ℤ) := by simp [N]
  rw [hNz, hQpow] at h
  change 2 * (Q : ℤ) ∣ (Nat.centralBinom (N + 1) : ℤ) -
    (m : ℤ) * ((N : ℤ) + 1) ^ 2 * (Nat.centralBinom N : ℤ) at h
  have hscaled := dvd_mul_of_dvd_right h ((N : ℤ) + 1)
  have hprod : 2 * (Q : ℤ) ∣ 2 *
      ((b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3)) := by
    have heq : ((N : ℤ) + 1) * ((Nat.centralBinom (N + 1) : ℤ) -
        (m : ℤ) * ((N : ℤ) + 1) ^ 2 * (Nat.centralBinom N : ℤ)) =
        2 * ((b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3)) := by
      rw [mul_sub, hrec, hbZ]
      ring
    rwa [← heq]
  have hbmod : (Q : ℤ) ∣
      (b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3) :=
    Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hprod
  have hbCoprime : Q.Coprime b := (Nat.coprime_two_left.mpr hbOdd).pow_left _
  have hbGcd : Int.gcd (Q : ℤ) (b : ℤ) = 1 := by simpa using hbCoprime.gcd_eq_one
  have hmod : (Q : ℤ) ∣ 2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hbmod hbGcd
  have hdN : (Q : ℤ) ∣ (N : ℤ) ^ 3 := by
    rw [← hNz]
    simp only [Q, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hid : 2 * (2 * (N : ℤ) + 1) - ((N : ℤ) + 1) ^ 3 * (2 - 2 * (N : ℤ)) =
      (N : ℤ) ^ 3 * (2 * ((N : ℤ) + 2)) := by ring
  have hbase : (Q : ℤ) ∣ 2 * (2 * (N : ℤ) + 1) -
      ((N : ℤ) + 1) ^ 3 * (2 - 2 * (N : ℤ)) := by
    rw [hid]
    exact dvd_mul_of_dvd_left hdN _
  have hmul : (Q : ℤ) ∣ ((N : ℤ) + 1) ^ 3 * ((m : ℤ) + 2 * (N : ℤ) - 2) := by
    (convert Int.dvd_sub hbase hmod using 1; ring)
  have hoddN : Odd (N + 1) := by
    refine ⟨N / 2, ?_⟩
    omega
  have hc : Q.Coprime ((N + 1) ^ 3) :=
    ((Nat.coprime_two_left.mpr hoddN).pow_right 3).pow_left _
  have hGcd : Int.gcd (Q : ℤ) (((N : ℤ) + 1) ^ 3) = 1 := by
    exact_mod_cast hc.gcd_eq_one
  rw [hNz]
  change (Q : ℤ) ∣ (m : ℤ) + 2 * (N : ℤ) - 2
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hmul hGcd

/-- The forced congruence rules out a positive reciprocal root below the elementary bound. -/
theorem not_dvd_of_small (r m : ℕ) (hr : 4 ≤ r) (hm : 0 < m)
    (hsmall : m ≤ 2 * (2 ^ r + 1) ^ 2) :
    ¬ (2 : ℤ) ^ (3 * r - 2) ∣ (m : ℤ) + 2 * (2 : ℤ) ^ r - 2 := by
  let N : ℤ := 2 ^ r
  let Q : ℤ := 2 ^ (3 * r - 2)
  have hN : 16 ≤ N := by
    dsimp [N]
    exact (show (16 : ℤ) = 2 ^ (4 : ℕ) by decide) ▸
      pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hr
  have hQ : 4 * Q = N ^ 3 := by
    dsimp [N, Q]
    rw [← pow_mul, show (4 : ℤ) = 2 ^ (2 : ℕ) by decide, ← pow_add]
    congr 1
    omega
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hh : (m : ℤ) ≤ 2 * (N + 1) ^ 2 := by
    dsimp [N]
    exact_mod_cast hsmall
  have hcut : (m : ℤ) + 2 * N - 2 < Q := by
    have hprod : 0 < N * (N * (N - 8) - 24) := by
      have hfac : 16 * 8 ≤ N * (N - 8) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      exact mul_pos (by omega) (by omega)
    nlinarith only [hprod, hQ, hh]
  intro hd
  have hge := Int.le_of_dvd (show 0 < (m : ℤ) + 2 * N - 2 by omega) hd
  omega

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

open Finset Polynomial

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

private theorem a_pos {n k : ℕ} (hk : k ≤ n) : 0 < (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) :=
  Nat.mul_pos (pow_pos (Nat.choose_pos hk) _) (Nat.centralBinom_pos k)

private theorem a_step (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) * k ^ 3 = 2 * (2 * k - 1) * (n - k + 1) ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := Nat.choose_succ_right_eq n t
  have hb := Nat.succ_mul_centralBinom_succ t
  have hsub : n - (t + 1) + 1 = n - t := by omega
  have ht : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsub, ht]
  calc
    _ = ((n.choose (t + 1)) * (t + 1)) ^ 2 *
          ((t + 1) * Nat.centralBinom (t + 1)) := by ring
    _ = _ := by rw [hc, hb]; ring

private theorem a_step_lt {n k d : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hd : 2 * n ^ 2 < d) : (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) < d * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by
  have hk3 : 2 * k - 1 ≤ k ^ 3 := by
    have hk2 : 2 * k - 1 ≤ k ^ 2 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
      nlinarith only [sq_nonneg t]
    exact hk2.trans (Nat.pow_le_pow_right hk (by decide))
  have hwidth : (n - k + 1) ^ 2 ≤ n ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  have ha := a_pos (show k - 1 ≤ n by omega)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    _ = 2 * (2 * k - 1) * (n - k + 1) ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := a_step n k hk hkn
    _ ≤ 2 * k ^ 3 * n ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by gcongr
    _ = (2 * n ^ 2) * (k ^ 3 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1))) := by ring
    _ < d * (k ^ 3 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1))) :=
      Nat.mul_lt_mul_of_pos_right hd (Nat.mul_pos (pow_pos hk _) ha)
    _ = _ := by ring

private theorem sum_pairs (f : ℕ → ℤ) (q : ℕ) :
    ∑ j ∈ range (2 * q), f j = ∑ i ∈ range q, (f (2 * i) + f (2 * i + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ac_rfl

private theorem negative_reciprocal_eval_of_large {n m : ℕ} (ho : Odd n)
    (hm : 2 * n ^ 2 < m) :
    ∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j < 0 := by
  obtain ⟨q, hq⟩ := ho
  have hn : n + 1 = 2 * (q + 1) := by omega
  let term := fun j : ℕ => ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j
  change (∑ j ∈ range (n + 1), term j) < 0
  rw [hn, sum_pairs]
  apply sum_neg
  · intro i hi
    have hi' : i < q + 1 := mem_range.mp hi
    have hk : 0 < n - 2 * i := by omega
    have hstep : ((((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) : ℤ) < (m : ℤ) * ((((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) : ℤ) := by
      exact_mod_cast (show (((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) < m * (((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) by
        rw [show n - (2 * i + 1) = (n - 2 * i) - 1 by omega]
        exact a_step_lt hk (Nat.sub_le _ _) hm)
    have hm' : 0 < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
    have hfactor : 0 < (m : ℤ) ^ (2 * i) := pow_pos hm' _
    have heven : Even (2 * i) := ⟨i, by omega⟩
    have hoddPow : (-(m : ℤ)) ^ (2 * i + 1) = -((m : ℤ) ^ (2 * i) * m) := by
      rw [pow_succ, heven.neg_pow, mul_neg]
    dsimp [term]
    rw [hoddPow, heven.neg_pow]
    calc
      _ = (((((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) : ℤ) - (m : ℤ) * ((((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) : ℤ)) *
          (m : ℤ) ^ (2 * i) := by ring
      _ < _ := mul_neg_of_neg_of_pos (sub_neg.mpr hstep) hfactor
  · exact ⟨0, by simp⟩

private theorem f_coeff (n j : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).coeff j = if j ≤ n then ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp [Finset.mem_range]

private theorem f_degree (n : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [f_coeff, if_neg hj.not_ge]) ?_
  rw [f_coeff]
  simp

private theorem f_monic (n : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).Monic := by
  rw [Monic, ← coeff_natDegree, f_degree, f_coeff]
  simp

private theorem f_mod_two (n : ℕ) :
    ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom (ZMod 2)) = X ^ n := by
  ext j
  rw [coeff_map, f_coeff, coeff_X_pow]
  by_cases hj : j = n
  · subst j
    simp
  by_cases hjn : j ≤ n
  · have he : 2 ∣ (((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) :=
      dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr he
    simpa [hjn, hj, eq_comm] using hz
  · simp [hjn, hj]

private theorem no_integer_root (r : ℕ) (hr : 4 ≤ r) (x : ℤ) :
    ((∑ j ∈ range ((2 ^ r + 1) + 1), C ((((2 ^ r + 1 : ℕ).choose ((2 ^ r + 1) - j)) ^ 2 * Nat.centralBinom ((2 ^ r + 1) - j)) : ℤ) * X ^ j)).eval x ≠ 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hzero
  let n : ℕ := 2 ^ r + 1
  have hn : 0 < n := by positivity
  have hodd : Odd n := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    exact ⟨2 ^ s, by simp [n, pow_succ, Nat.mul_comm]⟩
  have hnneg : x < 0 := by
    by_contra! hx
    have hpos : 0 < ∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * x ^ j := by
      apply sum_pos'
      · intro i hi
        exact mul_nonneg (Int.natCast_nonneg _) (pow_nonneg hx _)
      · refine ⟨0, by simp, ?_⟩
        simpa using (show 0 < ((((n : ℕ).choose (n)) ^ 2 * Nat.centralBinom (n)) : ℤ) by exact_mod_cast a_pos (Nat.le_refl n))
    exact hpos.ne' (by simpa [eval_finsetSum] using hzero)
  let m := (-x).toNat
  have hmZ : (m : ℤ) = -x := Int.toNat_of_nonneg (by omega)
  have hx : x = -(m : ℤ) := by omega
  have hm : 0 < m := by exact_mod_cast (show (0 : ℤ) < m by omega)
  have hE : (∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j) = 0 := by
    simpa [hx, eval_finsetSum] using hzero
  have hsmall : m ≤ 2 * n ^ 2 := by
    by_contra! hl
    exact (negative_reciprocal_eval_of_large hodd hl).ne hE
  have hxe : (x : ZMod 2) = 0 := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.eval (x : ZMod 2)) (f_mod_two n)
    change eval ((Int.castRingHom (ZMod 2)) x) (((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom (ZMod 2))) =
      eval (x : ZMod 2) (X ^ n) at h
    rw [eval_map_apply, eval_pow, eval_X] at h
    change (Int.castRingHom (ZMod 2)) (((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).eval x) = _ at h
    rw [hzero, map_zero] at h
    by_contra hnz
    exact (pow_ne_zero n hnz) h.symm
  have hme : 2 ∣ m := by
    have hmzero : (m : ZMod 2) = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod 2)) hmZ
      simpa [hxe] using h
    exact (ZMod.natCast_eq_zero_iff _ _).mp hmzero
  have hrest : (2 : ℤ) ^ (3 * r - 1) ∣
      ∑ j ∈ range (n - 1), ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (-(m : ℤ)) ^ (2 + j) := by
    apply dvd_sum
    intro j hj
    have hj' : j < n - 1 := mem_range.mp hj
    have hd := two_pow_dvd_tail r m (2 + j) hr hm hme (by omega)
      (show 2 + j ≤ n by omega)
    have hz : (2 : ℤ) ^ (3 * r - 1) ∣
        ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (m : ℤ) ^ (2 + j) := by exact_mod_cast hd
    rw [neg_pow, ← mul_assoc, mul_right_comm]
    exact dvd_mul_of_dvd_left hz _
  rw [show n + 1 = 2 + (n - 1) by omega, sum_range_add] at hE
  have hfirst : (2 : ℤ) ^ (3 * r - 1) ∣
      (Nat.centralBinom (2 ^ r + 1) : ℤ) -
        (m : ℤ) * ((2 : ℤ) ^ r + 1) ^ 2 * (Nat.centralBinom (2 ^ r) : ℤ) := by
    have hsmall : (∑ j ∈ range 2, ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j) =
        -(∑ j ∈ range (n - 1), ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (-(m : ℤ)) ^ (2 + j)) := by
      linarith only [hE]
    have hd : (2 : ℤ) ^ (3 * r - 1) ∣
        ∑ j ∈ range 2, ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j := by
      rw [hsmall]
      exact dvd_neg.mpr hrest
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      Nat.sub_zero, Nat.choose_self,] at hd
    convert hd using 1
    simp [n, Nat.cast_pow]
    ring
  exact not_dvd_of_small r m hr hm hsmall (reciprocal_congruence r m hr hfirst)

theorem irreducible_two_pow_add_one_large (r : ℕ) (hr : 4 ≤ r) :
    Irreducible (OMA.S_oeis_a002893.g (2 ^ r + 1)) := by
  let n : ℕ := 2 ^ r + 1
  have hlin : ¬ (4 : ℤ) ∣ ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).coeff 1 := by
    have hn : 0 < n := by positivity
    rw [f_coeff, if_pos (show 1 ≤ n by omega)]
    have hv : padicValNat 2 ((((n : ℕ).choose (n - 1)) ^ 2 * Nat.centralBinom (n - 1))) = 1 := by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hodd : ¬ 2 ∣ n := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
        simp [n, pow_succ, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      rw [show n - 1 = 2 ^ r by simp [n], show n.choose (2 ^ r) = n by simp [n],
        padicValNat.mul (by positivity) (Nat.centralBinom_ne_zero _), padicValNat.pow,
        padicValNat.eq_zero_of_not_dvd hodd, val_central_two_pow]
    intro hd
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdN : (2 : ℕ) ^ 2 ∣ (((n : ℕ).choose (n - 1)) ^ 2 * Nat.centralBinom (n - 1)) := by exact_mod_cast hd
    have hl := (padicValNat_dvd_iff_le (a_pos (Nat.sub_le n 1)).ne').mp hdN
    omega
  have hi : Irreducible ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)) :=
    irreducible_of_mod_two_monomial (f_monic n) (by rw [f_degree]; positivity)
      (by rw [f_degree]; exact f_mod_two n) hlin (no_integer_root r hr)
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (f_monic n).isPrimitive).mp hi
  apply OMA.R_oeis_a002893_R1.PrimePower.irreducible_of_reciprocal n (fun k => (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)))
    (by simp) (a_pos (Nat.le_refl n)).ne'
  have heq : (∑ k ∈ range (n + 1), C (((((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) : ℕ) : ℚ) * X ^ (n - k)) =
      ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom ℚ) := by
    rw [← Finset.sum_range_reflect (fun k => C (((((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) : ℕ) : ℚ) * X ^ (n - k)) (n + 1)]
    simp only [Polynomial.map_sum, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Nat.sub_sub_self (show k ≤ n by simpa using hk), Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow]
  rwa [heq]


end OMA.R_oeis_a002893_R1_H2_R1_H4_R1.TwoPower

open OMA.S_oeis_a002893

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1

/-- Odd degrees above 10000 that are not prime powers and are outside the families. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    (∀ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∀ r : ℕ, n ≠ 3 * p ^ (r + 1)) →
    Irreducible (g n)

/-- Even degrees above 10000 that are not prime powers and are outside the family. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1.H4 := by
  intro h1 h2 n hlo hpp
  by_cases hf : ∃ p r : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬ IsSquare (10 : ZMod p) ∧
      ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∧ n = 2 * p ^ (r + 1)
  · obtain ⟨p, r, hp, h5, hns, hw, rfl⟩ := hf
    exact SunPrimeLift.irreducible_double_prime_power hp h5 hns hw r
  by_cases hb : ∃ r : ℕ, n = 2 ^ r + 1
  · obtain ⟨r, rfl⟩ := hb
    have hlarge : 4 ≤ r := by
      by_contra! hlt
      have hle : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hle
      omega
    exact TwoPower.irreducible_two_pow_add_one_large r hlarge
  by_cases hc : ∃ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∃ r : ℕ, n = 3 * p ^ (r + 1)
  · obtain ⟨p, hp, r, rfl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Cubic.cubic_11 r
    · exact Cubic.cubic_37 r
    · exact Cubic.cubic_41 r
    · exact Cubic.cubic_67 r
    · exact Cubic.cubic_71 r
    · exact Cubic.cubic_73 r
    · exact Cubic.cubic_79 r
    · exact Cubic.cubic_103 r
    · exact Cubic.cubic_131 r
    · exact Cubic.cubic_137 r
    · exact Cubic.cubic_139 r
    · exact Cubic.cubic_149 r
    · exact Cubic.cubic_157 r
    · exact Cubic.cubic_167 r
    · exact Cubic.cubic_179 r
    · exact Cubic.cubic_193 r
  rcases Nat.even_or_odd n with he | ho
  · exact h2 n hlo he hpp (fun p r a b c d e => hf ⟨p, r, a, b, c, d, e⟩)
  · exact h1 n hlo ho hpp (fun r h => hb ⟨r, h⟩) (fun p hp r h => hc ⟨p, hp, r, h⟩)

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1
