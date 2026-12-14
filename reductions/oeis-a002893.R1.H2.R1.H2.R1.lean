import OMAReductions.R_oeis_a002893_R1_H2_R1

/-!
# Degrees twice or three times a prime power in the band from 101 to 1000

Every degree n = 2 p^(r+1) with p a prime at least 5, ten a quadratic nonresidue
modulo p and the base-six Fermat quotient at p nonzero is settled here, by the
generalized Eisenstein argument at p: modulo p squared the polynomial of degree
2 p^(r+1) agrees with the quadratic of degree 2 evaluated at x^(p^(r+1)).
In the band this settles 47 of the 742 degrees that are not prime powers.
The same argument with the cubic of degree 3 settles 22 more degrees
n = 3 p^(r+1) (p = 11, 37, 41, ..., 317): here x^p in the Galois ring of degree 3
over the integers modulo p squared has an orbit of length three, checked by
explicit certificates. So 69 of the 742 degrees are settled.
The rest are split by size into three hypotheses.

The family block below is copied, with namespaces renamed and otherwise
unchanged, from the merged reductions/oeis-a002893.R3.lean (Credit: `teamwong111`),
which itself adapts Apache 2.0 code from the mathematics.distributed.systems
project and from reductions/oeis-a002893.R1.lean.
-/

open Polynomial Finset
namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

open Polynomial Finset

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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
  have hi := OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit.irreducible_lift hp perm (by simp [hd, hdeg]) (hdeg ▸ hm)
    (hprim _) hq hqi hs hl z hz (hnonzero _ (horb r))
  simpa [f, OMA.S_oeis_a002893.g, Polynomial.map_sum] using hi

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift


open QuadraticAlgebra

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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
    have hn := OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunOrbit.norm_obstruction hp t (-(k:K)) (-(8*(k:K)))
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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

/- Adapted from reductions/oeis-a002893.R1.lean by the Open Math Agents
   contributors, under the Apache License 2.0. -/

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift


namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic

open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift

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

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic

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

theorem cubic_211 (r : ℕ) : Irreducible (g (3 * 211 ^ (r + 1))) := by
  refine cubic_case (p := 211) (by norm_num) 66 22 95 (by decide) (by decide) (by decide) (by decide)
    (22586) (20456) (30515) (8449) (27419) (7094) (36006) (17101) (37427) (6541) (7385) (23632) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k3 : x ^ 3 = ((44426) + (44499) * z + (44455) * z ^ 2) := by
      linear_combination x * k2 + ((1) * z ^ 2) * hx + ((1)) * hz + ((-1) + (-1) * z + (-1) * z ^ 2) * hp2
    have k6 : x ^ 6 = ((21018) + (19133) * z + (1444) * z ^ 2) := by
      linear_combination (x ^ 3 + ((44426) + (44499) * z + (44455) * z ^ 2)) * k3 + ((-126475897560) + (1976247025) * z) * hz + ((269921698) + (58369760) * z + (186650387) * z ^ 2) * hp2
    have k12 : x ^ 12 = ((15094) + (11937) * z + (1499) * z ^ 2) := by
      linear_combination (x ^ 6 + ((21018) + (19133) * z + (1444) * z ^ 2)) * k6 + ((-82362872) + (2085136) * z) * hz + ((185670) + (54315) * z + (130654) * z ^ 2) * hp2
    have k13 : x ^ 13 = ((35679) + (26637) * z + (2045) * z ^ 2) := by
      linear_combination x * k12 + ((15094) + (11937) * z + (1499) * z ^ 2) * hx + ((1499)) * hz + ((-4) + (-1) * z + (-2) * z ^ 2) * hp2
    have k26 : x ^ 26 = ((23114) + (23865) * z + (43792) * z ^ 2) := by
      linear_combination (x ^ 13 + ((35679) + (26637) * z + (2045) * z ^ 2)) * k13 + ((-167068320) + (4182025) * z) * hz + ((385087) + (116326) * z + (264817) * z ^ 2) * hp2
    have k52 : x ^ 52 = ((805) + (14785) * z + (42656) * z ^ 2) := by
      linear_combination (x ^ 26 + ((23114) + (23865) * z + (43792) * z ^ 2)) * k26 + ((-124480599264) + (1917739264) * z) * hz + ((265631751) + (57444603) * z + (183646441) * z ^ 2) * hp2
    have k104 : x ^ 104 = ((28748) + (13433) * z + (18993) * z ^ 2) := by
      linear_combination (x ^ 52 + ((805) + (14785) * z + (42656) * z ^ 2)) * k52 + ((-118827928256) + (1819534336) * z) * hz + ((253557957) + (54836649) * z + (175263376) * z ^ 2) * hp2
    have k105 : x ^ 105 = ((21026) + (11591) * z + (6483) * z ^ 2) := by
      linear_combination x * k104 + ((28748) + (13433) * z + (18993) * z ^ 2) * hx + ((18993)) * hz + ((-41) + (-9) * z + (-28) * z ^ 2) * hp2
    have k210 : x ^ 210 = ((6790) + (34038) * z + (23663) * z ^ 2) := by
      linear_combination (x ^ 105 + ((21026) + (11591) * z + (6483) * z ^ 2)) * k105 + ((-2623644168) + (42029289) * z) * hz + ((5608326) + (1217735) * z + (3877784) * z ^ 2) * hp2
    have k211 : x ^ 211 = ((22586) + (20456) * z + (30515) * z ^ 2) := by
      linear_combination x * k210 + ((6790) + (34038) * z + (23663) * z ^ 2) * hx + ((23663)) * hz + ((-51) + (-12) * z + (-35) * z ^ 2) * hp2
    exact k211
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((8449) + (27419) * z + (7094) * z ^ 2) + ((8449) + (27419) * z + (7094) * z ^ 2) ^ 2 + 66 * (x + ((8449) + (27419) * z + (7094) * z ^ 2)) + 22) * hx + ((-84803508668489765) + (1291324135033294) * z + (-19422719479692) * z ^ 2 + (357004386584) * z ^ 3) * hz + ((180955817060603) + (39150227991827) * z + (125120465222557) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (27419 + 7094 * (x + ((8449) + (27419) * z + (7094) * z ^ 2))) * hx + ((-20802576157976) + (357004386584) * z) * hz + ((44400426228) + (9591627480) * z + (30801190309) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (17101 + 37427 * (x + ((8449) + (27419) * z + (7094) * z ^ 2))) * hx + ((-109751623606508) + (1883507636972) * z) * hz + ((234250716202) + (50604071668) * z + (162502961029) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((22586) + (20456) * z + (30515) * z ^ 2)) + 20 * (x ^ 2 + x * ((22586) + (20456) * z + (30515) * z ^ 2) + ((22586) + (20456) * z + (30515) * z ^ 2) ^ 2)) * hx + ((-156963583315020856960) + (2389567770705604550) * z + (-36364274079399000) * z ^ 2 + (568290136817500) * z ^ 3) * hz + ((334932742871662272) + (72464466675799861) * z + (231586939085523282) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((32) + (188) * y) * hy + ((14) + (66) * y + (34) * y ^ 2) * hU + ((-1513) + (-8510) * y + (-12092) * y ^ 2 + (-12900) * y ^ 3 + (-4918) * y ^ 4) * hp

theorem cubic_227 (r : ℕ) : Irreducible (g (3 * 227 ^ (r + 1))) := by
  refine cubic_case (p := 227) (by norm_num) 207 69 193 (by decide) (by decide) (by decide) (by decide)
    (4517) (28615) (21839) (12462) (45640) (27514) (38860) (5888) (24015) (16571) (28148) (12258) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k3 : x ^ 3 = ((51336) + (51460) * z + (51322) * z ^ 2) := by
      linear_combination x * k2 + ((1) * z ^ 2) * hx + ((1)) * hz + ((-1) + (-1) * z + (-1) * z ^ 2) * hp2
    have k6 : x ^ 6 = ((1575) + (42328) * z + (33381) * z ^ 2) := by
      linear_combination (x ^ 3 + ((51336) + (51460) * z + (51322) * z ^ 2)) * k3 + ((-539945110348) + (2633947684) * z) * hz + ((2022395965) + (713251648) * z + (2165670067) * z ^ 2) * hp2
    have k7 : x ^ 7 = ((50121) + (17091) * z + (37347) * z ^ 2) := by
      linear_combination x * k6 + ((1575) + (42328) * z + (33381) * z ^ 2) * hx + ((33381)) * hz + ((-126) + (-45) * z + (-134) * z ^ 2) * hp2
    have k14 : x ^ 14 = ((44873) + (14234) * z + (39222) * z ^ 2) := by
      linear_combination (x ^ 7 + ((50121) + (17091) * z + (37347) * z ^ 2)) * k7 + ((-287446675509) + (1394798409) * z) * hz + ((1076669845) + (379715068) * z + (1152928575) * z ^ 2) * hp2
    have k28 : x ^ 28 = ((22553) + (36886) * z + (17890) * z ^ 2) := by
      linear_combination (x ^ 14 + ((44873) + (14234) * z + (39222) * z ^ 2)) * k14 + ((-317325041892) + (1538365284) * z) * hz + ((1188568508) + (419177566) * z + (1272756294) * z ^ 2) * hp2
    have k56 : x ^ 56 = ((11888) + (36787) * z + (44364) * z ^ 2) := by
      linear_combination (x ^ 28 + ((22553) + (36886) * z + (17890) * z ^ 2)) * k28 + ((-64931003620) + (320052100) * z) * hz + ((243206589) + (85779521) * z + (260451428) * z ^ 2) * hp2
    have k112 : x ^ 112 = ((22346) + (38598) * z + (3206) * z ^ 2) := by
      linear_combination (x ^ 56 + ((11888) + (36787) * z + (44364) * z ^ 2)) * k56 + ((-404146013736) + (1968164496) * z) * hz + ((1513716974) + (533817730) * z + (1620928595) * z ^ 2) * hp2
    have k113 : x ^ 113 = ((51119) + (7248) * z + (44833) * z ^ 2) := by
      linear_combination x * k112 + ((22346) + (38598) * z + (3206) * z ^ 2) * hx + ((3206)) * hz + ((-13) + (-4) * z + (-13) * z ^ 2) * hp2
    have k226 : x ^ 226 = ((29937) + (25805) * z + (41093) * z ^ 2) := by
      linear_combination (x ^ 113 + ((51119) + (7248) * z + (44833) * z ^ 2)) * k113 + ((-415419663855) + (2009997889) * z) * hz + ((1555989991) + (548754453) * z + (1666203821) * z ^ 2) * hp2
    have k227 : x ^ 227 = ((4517) + (28615) * z + (21839) * z ^ 2) := by
      linear_combination x * k226 + ((29937) + (25805) * z + (41093) * z ^ 2) * hx + ((41093)) * hz + ((-154) + (-55) * z + (-165) * z ^ 2) * hp2
    exact k227
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((12462) + (45640) * z + (27514) * z ^ 2) + ((12462) + (45640) * z + (27514) * z ^ 2) ^ 2 + 207 * (x + ((12462) + (45640) * z + (27514) * z ^ 2)) + 69) * hx + ((-179760927328827964716) + (869794399074701508) * z + (-4207880105021688) * z ^ 2 + (20828653672744) * z ^ 3) * hz + ((673288031524603855) + (237451409656058880) * z + (720978640293018090) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (45640 + 27514 * (x + ((12462) + (45640) * z + (27514) * z ^ 2))) * hx + ((-4242430506767128) + (20828653672744) * z) * hz + ((15889952479938) + (5603428650448) * z + (17016090336521) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (5888 + 24015 * (x + ((12462) + (45640) * z + (27514) * z ^ 2))) * hx + ((-3702913739187780) + (18179840006940) * z) * hz + ((13869201445804) + (4890831511711) * z + (14852126514968) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((4517) + (28615) * z + (21839) * z ^ 2)) + 20 * (x ^ 2 + x * ((4517) + (28615) * z + (21839) * z ^ 2) + ((4517) + (28615) * z + (21839) * z ^ 2) ^ 2)) * hx + ((-1807039789039355247698) + (8743571523547481754) * z + (-42303107712491760) * z ^ 2 + (208318692254380) * z ^ 3) * hz + ((6768201969501443804) + (2386971145854086338) * z + (7247609979710774562) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((130) + (98) * y) * hy + ((94) + (156) * y + (109) * y ^ 2) * hU + ((-1981) + (-15076) * y + (-31025) * y ^ 2 + (-28838) * y ^ 3 + (-10487) * y ^ 4) * hp

theorem cubic_257 (r : ℕ) : Irreducible (g (3 * 257 ^ (r + 1))) := by
  refine cubic_case (p := 257) (by norm_num) 234 78 90 (by decide) (by decide) (by decide) (by decide)
    (28061) (20953) (7312) (64555) (51793) (12452) (1260) (14255) (53597) (41634) (4112) (41120) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((21060) + (18162) * z + (54678) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-234) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((25435) + (7466) * z + (18636) * z ^ 2) := by
      linear_combination (x ^ 4 + ((21060) + (18162) * z + (54678) * z ^ 2)) * k4 + ((-697599858384) + (2989683684) * z) * hz + ((950573525) + (819762334) * z + (2467982928) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((50684) + (59822) * z + (26042) * z ^ 2) := by
      linear_combination (x ^ 8 + ((25435) + (7466) * z + (18636) * z ^ 2)) * k8 + ((-80990043312) + (347300496) * z) * hz + ((110368829) + (95177006) * z + (286538546) * z ^ 2) * hp2
    have k32 : x ^ 32 = ((55163) + (24230) * z + (47337) * z ^ 2) := by
      linear_combination (x ^ 16 + ((50684) + (59822) * z + (26042) * z ^ 2)) * k16 + ((-155579699728) + (678185764) * z) * hz + ((212035637) + (182898210) * z + (550484787) * z ^ 2) * hp2
    have k64 : x ^ 64 = ((7753) + (34139) * z + (57308) * z ^ 2) := by
      linear_combination (x ^ 32 + ((55163) + (24230) * z + (47337) * z ^ 2)) * k32 + ((-522051276126) + (2240791569) * z) * hz + ((711406044) + (613499091) * z + (1846977644) * z ^ 2) * hp2
    have k128 : x ^ 128 = ((51517) + (49212) * z + (13417) * z ^ 2) := by
      linear_combination (x ^ 64 + ((7753) + (34139) * z + (57308) * z ^ 2)) * k64 + ((-764591530552) + (3284206864) * z) * hz + ((1041852228) + (898470682) * z + (2704966072) * z ^ 2) * hp2
    have k256 : x ^ 256 = ((5440) + (26822) * z + (42987) * z ^ 2) := by
      linear_combination (x ^ 128 + ((51517) + (49212) * z + (13417) * z ^ 2)) * k128 + ((-40803163218) + (180015889) * z) * hz + ((55639581) + (48017620) * z + (144403445) * z ^ 2) * hp2
    have k257 : x ^ 257 = ((28061) + (20953) * z + (7312) * z ^ 2) := by
      linear_combination x * k256 + ((5440) + (26822) * z + (42987) * z ^ 2) * hx + ((42987)) * hz + ((-59) + (-51) * z + (-152) * z ^ 2) * hp2
    exact k257
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((64555) + (51793) * z + (12452) * z ^ 2) + ((64555) + (51793) * z + (12452) * z ^ 2) ^ 2 + 234 * (x + ((64555) + (51793) * z + (12452) * z ^ 2)) + 78) * hx + ((-23380512838889505647) + (100060206358930620) * z + (-427694569778256) * z ^ 2 + (1930711289408) * z ^ 3) * hz + ((31858868801925415) + (27474681402355935) * z + (82715476039062285) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (51793 + 12452 * (x + ((64555) + (51793) * z + (12452) * z ^ 2))) * hx + ((-435725193759328) + (1930711289408) * z) * hz + ((594515626270) + (513195812682) * z + (1542226558795) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (14255 + 53597 * (x + ((64555) + (51793) * z + (12452) * z ^ 2))) * hx + ((-1875486926591608) + (8310338337488) * z) * hz + ((2558966550070) + (2208942654572) * z + (6638187952289) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((28061) + (20953) * z + (7312) * z ^ 2)) + 20 * (x ^ 2 + x * ((28061) + (20953) * z + (7312) * z ^ 2) + ((28061) + (20953) * z + (7312) * z ^ 2) ^ 2)) * hx + ((-96286684333744207756) + (412068999797186496) * z + (-1762377064965120) * z ^ 2 + (7818771906560) * z ^ 3) * hz + ((131202622779984491) + (113147453527564786) * z + (340642590360560986) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((255) + (15) * y) * hy + ((234) + (88) * y + (104) * y ^ 2) * hU + ((-25639) + (-28768) * y + (-25424) * y ^ 2 + (-10997) * y ^ 3 + (-2959) * y ^ 4) * hp

theorem cubic_277 (r : ℕ) : Irreducible (g (3 * 277 ^ (r + 1))) := by
  refine cubic_case (p := 277) (by norm_num) 252 84 97 (by decide) (by decide) (by decide) (by decide)
    (50787) (40883) (12193) (17547) (71907) (5268) (58930) (4821) (71461) (15789) (49860) (2770) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((24444) + (21071) * z + (63420) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-252) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((60156) + (24577) * z + (27535) * z ^ 2) := by
      linear_combination (x ^ 4 + ((24444) + (21071) * z + (63420) * z ^ 2)) * k4 + ((-1010895647160) + (4022096400) * z) * hz + ((1277971500) + (1101618959) * z + (3315713634) * z ^ 2) * hp2
    have k16 : x ^ 16 = ((49816) + (20537) * z + (73042) * z ^ 2) := by
      linear_combination (x ^ 8 + ((60156) + (24577) * z + (27535) * z ^ 2)) * k8 + ((-189706953310) + (758176225) * z) * hz + ((239872710) + (206764038) * z + (622272963) * z ^ 2) * hp2
    have k17 : x ^ 17 = ((50723) + (52608) * z + (28913) * z ^ 2) := by
      linear_combination x * k16 + ((49816) + (20537) * z + (73042) * z ^ 2) * hx + ((73042)) * hz + ((-93) + (-80) * z + (-240) * z ^ 2) * hp2
    have k34 : x ^ 34 = ((7764) + (45194) * z + (47539) * z ^ 2) := by
      linear_combination (x ^ 17 + ((50723) + (52608) * z + (28913) * z ^ 2)) * k17 + ((-207620205180) + (835961569) * z) * hz + ((262504825) + (226307469) * z + (681043303) * z ^ 2) * hp2
    have k68 : x ^ 68 = ((10487) + (50151) * z + (35791) * z ^ 2) := by
      linear_combination (x ^ 34 + ((7764) + (45194) * z + (47539) * z ^ 2)) * k34 + ((-565212088160) + (2259956521) * z) * hz + ((714536001) + (615924896) * z + (1853880417) * z ^ 2) * hp2
    have k69 : x ^ 69 = ((57807) + (73203) * z + (8112) * z ^ 2) := by
      linear_combination x * k68 + ((10487) + (50151) * z + (35791) * z ^ 2) * hx + ((35791)) * hz + ((-46) + (-40) * z + (-117) * z ^ 2) * hp2
    have k138 : x ^ 138 = ((29126) + (1111) * z + (60898) * z ^ 2) := by
      linear_combination (x ^ 69 + ((57807) + (73203) * z + (8112) * z ^ 2)) * k69 + ((-15395099616) + (65804544) * z) * hz + ((19505875) + (16881083) * z + (50571935) * z ^ 2) * hp2
    have k276 : x ^ 276 = ((15887) + (13934) * z + (21625) * z ^ 2) := by
      linear_combination (x ^ 138 + ((29126) + (1111) * z + (60898) * z ^ 2)) * k138 + ((-934423418452) + (3708566404) * z) * hz + ((1181299377) + (1018283842) * z + (3064900240) * z ^ 2) * hp2
    have k277 : x ^ 277 = ((50787) + (40883) * z + (12193) * z ^ 2) := by
      linear_combination x * k276 + ((15887) + (13934) * z + (21625) * z ^ 2) * hx + ((21625)) * hz + ((-28) + (-24) * z + (-71) * z ^ 2) * hp2
    exact k277
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((17547) + (71907) * z + (5268) * z ^ 2) + ((17547) + (71907) * z + (5268) * z ^ 2) ^ 2 + 252 * (x + ((17547) + (71907) * z + (5268) * z ^ 2)) + 84) * hx + ((-1974287449836283005) + (7846337126146860) * z + (-30854894200560) * z ^ 2 + (146196608832) * z ^ 3) * hz + ((2495873634667249) + (2151456660986517) * z + (6475577895800901) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (71907 + 5268 * (x + ((17547) + (71907) * z + (5268) * z ^ 2))) * hx + ((-32850444608928) + (146196608832) * z) * hz + ((41550344606) + (35951925180) * z + (108097911299) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (4821 + 71461 * (x + ((17547) + (71907) * z + (5268) * z ^ 2))) * hx + ((-445619897911656) + (1983173094864) * z) * hz + ((563634777262) + (487690913720) * z + (1466360001585) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((50787) + (40883) * z + (12193) * z ^ 2)) + 20 * (x ^ 2 + x * ((50787) + (40883) * z + (12193) * z ^ 2) + ((50787) + (40883) * z + (12193) * z ^ 2) ^ 2)) * hx + ((-555939153085822530100) + (2209035089898825606) * z + (-8771447036995260) * z ^ 2 + (36254483061140) * z ^ 3) * hz + ((702812502044623616) + (605828549606172060) * z + (1823456130547217726) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((99) + (199) * y) * hy + ((252) + (101) * y + (71) * y ^ 2) * hU + ((-46238) + (-55810) * y + (-39167) * y ^ 2 + (-15106) * y ^ 3 + (-3126) * y ^ 4) * hp

theorem cubic_313 (r : ℕ) : Irreducible (g (3 * 313 ^ (r + 1))) := by
  refine cubic_case (p := 313) (by norm_num) 34 220 47 (by decide) (by decide) (by decide) (by decide)
    (53813) (89728) (62245) (86991) (64062) (3088) (10944) (33906) (94881) (51019) (16902) (37873) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((1598) + (7433) * z + (936) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-34) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((86780) + (2162) * z + (69402) * z ^ 2) := by
      linear_combination (x ^ 4 + ((1598) + (7433) * z + (936) * z ^ 2)) * k4 + ((-15872688) + (876096) * z) * hz + ((7640) + (35466) * z + (4135) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((69052) + (3535) * z + (91719) * z ^ 2) := by
      linear_combination x * k8 + ((86780) + (2162) * z + (69402) * z ^ 2) * hx + ((69402)) * hz + ((-34) + (-155) * z + (-25) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((40072) + (53629) * z + (10792) * z ^ 2) := by
      linear_combination (x ^ 9 + ((69052) + (3535) * z + (91719) * z ^ 2)) * k9 + ((-285372295344) + (8412374961) * z) * hz + ((136954200) + (636803596) * z + (80276565) * z ^ 2) * hp2
    have k19 : x ^ 19 = ((80590) + (17088) * z + (78577) * z ^ 2) := by
      linear_combination x * k18 + ((40072) + (53629) * z + (10792) * z ^ 2) * hx + ((10792)) * hz + ((-6) + (-24) * z + (-4) * z ^ 2) * hp2
    have k38 : x ^ 38 = ((80617) + (12533) * z + (34510) * z ^ 2) := by
      linear_combination (x ^ 19 + ((80590) + (17088) * z + (78577) * z ^ 2)) * k19 + ((-207242280034) + (6174344929) * z) * hz + ((99489449) + (462450996) * z + (58190230) * z ^ 2) * hp2
    have k39 : x ^ 39 = ((43503) + (32030) * z + (14821) * z ^ 2) := by
      linear_combination x * k38 + ((80617) + (12533) * z + (34510) * z ^ 2) * hx + ((34510)) * hz + ((-17) + (-77) * z + (-12) * z ^ 2) * hp2
    have k78 : x ^ 78 = ((44169) + (78738) * z + (43007) * z ^ 2) := by
      linear_combination (x ^ 39 + ((43503) + (32030) * z + (14821) * z ^ 2)) * k39 + ((-6519076134) + (219662041) * z) * hz + ((3146802) + (14562355) * z + (1792795) * z ^ 2) * hp2
    have k156 : x ^ 156 = ((9366) + (15152) * z + (13223) * z ^ 2) := by
      linear_combination (x ^ 78 + ((44169) + (78738) * z + (43007) * z ^ 2)) * k78 + ((-56113899334) + (1849602049) * z) * hz + ((26940197) + (125193501) * z + (15422827) * z ^ 2) * hp2
    have k312 : x ^ 312 = ((8762) + (21232) * z + (59304) * z ^ 2) := by
      linear_combination (x ^ 156 + ((9366) + (15152) * z + (13223) * z ^ 2)) * k156 + ((-5544112994) + (174847729) * z) * hz + ((2660648) + (12368921) * z + (1536308) * z ^ 2) * hp2
    have k313 : x ^ 313 = ((53813) + (89728) * z + (62245) * z ^ 2) := by
      linear_combination x * k312 + ((8762) + (21232) * z + (59304) * z ^ 2) * hx + ((59304)) * hz + ((-29) + (-134) * z + (-21) * z ^ 2) * hp2
    exact k313
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((86991) + (64062) * z + (3088) * z ^ 2) + ((86991) + (64062) * z + (3088) * z ^ 2) ^ 2 + 34 * (x + ((86991) + (64062) * z + (3088) * z ^ 2)) + 220) * hx + ((-13970642524232) + (5759963085760) * z + (831459662336) * z ^ 2 + (29446377472) * z ^ 3) * hz + ((13424411484) + (43458205578) * z + (3164382268) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (64062 + 3088 * (x + ((86991) + (64062) * z + (3088) * z ^ 2))) * hx + ((220580830208) + (29446377472) * z) * hz + ((132761489) + (-158110606) * z + (3616047) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (33906 + 94881 * (x + ((86991) + (64062) * z + (3088) * z ^ 2))) * hx + ((6777503157696) + (904760926464) * z) * hz + ((4077473631) + (-4859325937) * z + (111044676) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((53813) + (89728) * z + (62245) * z ^ 2)) + 20 * (x ^ 2 + x * ((53813) + (89728) * z + (62245) * z ^ 2) + ((53813) + (89728) * z + (62245) * z ^ 2) ^ 2)) * hx + ((-99518241451067878080) + (3847980882117457650) * z + (-143133127888373000) * z ^ 2 + (4823290387122500) * z ^ 3) * hz + ((47743270473641818) + (221633104436783436) * z + (25965647127594897) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((85) + (4) * y) * hy + ((92) + (65) * y + (15) * y ^ 2) * hU + ((-15830) + (-37609) * y + (-39520) * y ^ 2 + (-17227) * y ^ 3 + (-2983) * y ^ 4) * hp

theorem cubic_317 (r : ℕ) : Irreducible (g (3 * 317 ^ (r + 1))) := by
  refine cubic_case (p := 317) (by norm_num) 288 96 111 (by decide) (by decide) (by decide) (by decide)
    (66506) (47190) (32136) (39878) (5029) (15018) (60323) (95459) (85471) (39625) (34870) (57060) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by decide) r
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    have k2 : x ^ 2 = ((1) * z ^ 2) := by
      linear_combination (x ^ 1 + ((1) * z)) * hx + (0) * hz + (0) * hp2
    have k4 : x ^ 4 = ((31968) + (27537) * z + (82848) * z ^ 2) := by
      linear_combination (x ^ 2 + ((1) * z ^ 2)) * k2 + ((-288) + (1) * z) * hz + (0) * hp2
    have k8 : x ^ 8 = ((28827) + (16554) * z + (72453) * z ^ 2) := by
      linear_combination (x ^ 4 + ((31968) + (27537) * z + (82848) * z ^ 2)) * k4 + ((-1972209067200) + (6863791104) * z) * hz + ((2178509373) + (1876543206) * z + (5645825340) * z ^ 2) * hp2
    have k9 : x ^ 9 = ((97326) + (7080) * z + (51802) * z ^ 2) := by
      linear_combination x * k8 + ((28827) + (16554) * z + (72453) * z ^ 2) * hx + ((72453)) * hz + ((-81) + (-69) * z + (-208) * z ^ 2) * hp2
    have k18 : x ^ 18 = ((61475) + (71812) * z + (96350) * z ^ 2) := by
      linear_combination (x ^ 9 + ((97326) + (7080) * z + (51802) * z ^ 2)) * k9 + ((-772099278432) + (2683447204) * z) * hz + ((852953977) + (734657984) * z + (2210362474) * z ^ 2) * hp2
    have k19 : x ^ 19 = ((57473) + (56863) * z + (57976) * z ^ 2) := by
      linear_combination x * k18 + ((61475) + (71812) * z + (96350) * z ^ 2) * hx + ((96350)) * hz + ((-107) + (-92) * z + (-276) * z ^ 2) * hp2
    have k38 : x ^ 38 = ((34567) + (49841) * z + (61408) * z ^ 2) := by
      linear_combination (x ^ 19 + ((57473) + (56863) * z + (57976) * z ^ 2)) * k19 + ((-961436995312) + (3361216576) * z) * hz + ((1062034746) + (914840357) * z + (2752351753) * z ^ 2) * hp2
    have k39 : x ^ 39 = ((16964) + (68250) * z + (50401) * z ^ 2) := by
      linear_combination x * k38 + ((34567) + (49841) * z + (61408) * z ^ 2) * hx + ((61408)) * hz + ((-68) + (-59) * z + (-176) * z ^ 2) * hp2
    have k78 : x ^ 78 = ((64432) + (57772) * z + (49785) * z ^ 2) := by
      linear_combination (x ^ 39 + ((16964) + (68250) * z + (50401) * z ^ 2)) * k39 + ((-724715374188) + (2540260801) * z) * hz + ((800522388) + (689558285) * z + (2074660219) * z ^ 2) * hp2
    have k79 : x ^ 79 = ((760) + (8055) * z + (89619) * z ^ 2) := by
      linear_combination x * k78 + ((64432) + (57772) * z + (49785) * z ^ 2) * hx + ((49785)) * hz + ((-55) + (-47) * z + (-143) * z ^ 2) * hp2
    have k158 : x ^ 158 = ((88297) + (37039) * z + (100377) * z ^ 2) := by
      linear_combination (x ^ 79 + ((760) + (8055) * z + (89619) * z ^ 2)) * k79 + ((-2311647004278) + (8031565161) * z) * hz + ((2553441849) + (2199510602) * z + (6617475624) * z ^ 2) * hp2
    have k316 : x ^ 316 = ((33126) + (90433) * z + (50098) * z ^ 2) := by
      linear_combination (x ^ 158 + ((88297) + (37039) * z + (100377) * z ^ 2)) * k158 + ((-2894320405746) + (10075542129) * z) * hz + ((3197139601) + (2753962270) * z + (8285644425) * z ^ 2) * hp2
    have k317 : x ^ 317 = ((66506) + (47190) * z + (32136) * z ^ 2) := by
      linear_combination x * k316 + ((33126) + (90433) * z + (50098) * z ^ 2) * hx + ((50098)) * hz + ((-56) + (-48) * z + (-143) * z ^ 2) * hp2
    exact k317
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (x ^ 2 + x * ((39878) + (5029) * z + (15018) * z ^ 2) + ((39878) + (5029) * z + (15018) * z ^ 2) ^ 2 + 288 * (x + ((39878) + (5029) * z + (15018) * z ^ 2)) + 96) * hx + ((-80451423804194234099) + (279668012969256534) * z + (-972100673851428) * z ^ 2 + (3387164585832) * z ^ 3) * hz + ((88866523760209988) + (76548612881715906) * z + (230306500259360934) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (5029 + 15018 * (x + ((39878) + (5029) * z + (15018) * z ^ 2))) * hx + ((-973234916140824) + (3387164585832) * z) * hz + ((1075271505737) + (926077484294) * z + (2786223926357) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (95459 + 85471 * (x + ((39878) + (5029) * z + (15018) * z ^ 2))) * hx + ((-5538910741608228) + (19277157032604) * z) * hz + ((6119625200773) + (5270526615422) * z + (15857061217189) * z ^ 2) * hp2
  · intro B _ z hz hp2 x hx
    push_cast at hz hp2 hx ⊢
    linear_combination (18 + 54 * (x + ((66506) + (47190) * z + (32136) * z ^ 2)) + 20 * (x ^ 2 + x * ((66506) + (47190) * z + (32136) * z ^ 2) + ((66506) + (47190) * z + (32136) * z ^ 2) ^ 2)) * hx + ((-15579136949310197613792) + (54156764470457435904) * z + (-188236353482012160) * z ^ 2 + (663751402629120) * z ^ 3) * hz + ((17208691570787403940) + (14823371302344688022) * z + (44598048579070564932) * z ^ 2) * hp2
  · intro B _ y hp hy hU
    push_cast at hp hy hU ⊢
    linear_combination ((37) + (282) * y) * hy + ((292) + (116) * y + (280) * y ^ 2) * hU + ((-61274) + (-67914) * y + (-105732) * y ^ 2 + (-53697) * y ^ 3 + (-28386) * y ^ 4) * hp

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1.Cubic

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1

open OMA.S_oeis_a002893

/-- Leftover degrees from 101 to 300. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 300 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [111, 123, 201, 213, 219, 237] →
    Irreducible (g n)

/-- Leftover degrees from 301 to 600. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [309, 363, 393, 411, 417, 447, 471, 501, 537, 579] →
    Irreducible (g n)

/-- Leftover degrees from 601 to 1000. -/
def H3 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [633, 681, 771, 831, 939, 951] →
    Irreducible (g n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002893_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hlo hhi hpp
  by_cases hf : ∃ p r : ℕ, p.Prime ∧ 5 ≤ p ∧ ¬ IsSquare (10 : ZMod p) ∧
      ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] ∧ n = 2 * p ^ (r + 1)
  · obtain ⟨p, r, hp, h5, hns, hw, rfl⟩ := hf
    exact SunPrimeLift.irreducible_double_prime_power hp h5 hns hw r
  by_cases hc : n ∈ [111, 123, 201, 213, 219, 237, 309, 363, 393, 411, 417, 447, 471, 501, 537, 579, 633, 681, 771, 831, 939, 951]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Cubic.cubic_37 0
    · exact Cubic.cubic_41 0
    · exact Cubic.cubic_67 0
    · exact Cubic.cubic_71 0
    · exact Cubic.cubic_73 0
    · exact Cubic.cubic_79 0
    · exact Cubic.cubic_103 0
    · exact Cubic.cubic_11 1
    · exact Cubic.cubic_131 0
    · exact Cubic.cubic_137 0
    · exact Cubic.cubic_139 0
    · exact Cubic.cubic_149 0
    · exact Cubic.cubic_157 0
    · exact Cubic.cubic_167 0
    · exact Cubic.cubic_179 0
    · exact Cubic.cubic_193 0
    · exact Cubic.cubic_211 0
    · exact Cubic.cubic_227 0
    · exact Cubic.cubic_257 0
    · exact Cubic.cubic_277 0
    · exact Cubic.cubic_313 0
    · exact Cubic.cubic_317 0
  have hx : ∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) →
      ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] → n ≠ 2 * p ^ (r + 1) :=
    fun p r a b c d e => hf ⟨p, r, a, b, c, d, e⟩
  have hy : ∀ l : List ℕ, (∀ m ∈ l, m ∈ [111, 123, 201, 213, 219, 237, 309, 363, 393, 411, 417, 447, 471, 501, 537, 579, 633, 681, 771, 831, 939, 951]) → n ∉ l :=
    fun l hl h => hc (hl n h)
  by_cases c1 : n ≤ 300
  · exact h1 n hlo c1 hpp hx (hy _ (by decide))
  by_cases c2 : n ≤ 600
  · exact h2 n (by omega) c2 hpp hx (hy _ (by decide))
  · exact h3 n (by omega) hhi hpp hx (hy _ (by decide))

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1
