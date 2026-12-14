import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

/-!
# Prime divisors of the two seeds with 2,5-smooth successors

Let `a = v₂(n) = 2t` and `e = v₅(n)`. If a prime `p ∣ 5^e+1` has
`p+1 = 2^v 5^w` with `w > 0`, quadratic reciprocity gives `p = 1 mod 4`.
Thus `v = 1`. Reduction modulo three makes `w` even, and raising
`2 * 5^w = 1 mod p` to the power `e` gives `p ∣ 2^e-1`.

The odd number `(5^e+1)/2` is squarefree in the assigned branch. If the
remaining primes divide `B`, it divides `(2^e-1) * B`. This bounds `e`.
At the binary seed, every prime larger than `2 * 5^e` must have an odd
prime factor different from five in its successor. The binary seed is
also squarefree, so bounding these remaining primes at bounded `e`
bounds `a`.

Credit: @UlteriorAI. The unitary balance and five-adic budget come from
@adammcarter. The exponent hypotheses come from @leirosario97-debug's
parent reduction. The squarefree five-seed argument adapts
`FiveShiftProduct.odd_seed_squarefree`, and the binary valuation at five
uses the lifting calculation in @yuka30240's `binary_five_exponent`.
The use of prime divisors of successors follows S. W. Graham,
*Unitary Perfect Numbers with Squarefree Odd Part* (1989).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 kill_sq kill_v5)

private theorem minus_one_of_dvd {b e p : ℕ} (h : p ∣ b ^ e + 1) :
    (b : ZMod p) ^ e = -1 := by
  have z := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at z
  linear_combination z

/-- A prime divisor of `5^e+1` congruent to `-1` modulo five is `1` modulo four. -/
theorem five_root_mod_four {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (root : p ∣ 5 ^ e + 1) (h5 : 5 ∣ p + 1) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have residue : p % 5 = 4 := by omega
  have cast : (p : ZMod 5) = 4 := by
    rw [← ZMod.natCast_mod p 5, residue]
    rfl
  have sqp : IsSquare (p : ZMod 5) := by rw [cast]; exact ⟨2, by decide⟩
  have square : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp2).mp sqp
  have neg : IsSquare (-1 : ZMod p) := by
    rw [← minus_one_of_dvd (b := 5) root]
    exact square.pow _
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp neg
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

private theorem dyadic_exponent_one {p v w : ℕ} (h4 : p % 4 = 1)
    (shape : p + 1 = 2 ^ v * 5 ^ w) : v = 1 := by
  rcases v with _ | v
  · have h := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := w))
    simp only [pow_zero, one_mul] at shape
    omega
  · by_contra h
    have hd : 4 ∣ p + 1 := shape ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (by omega : 2 ≤ v + 1)) _
    omega

/-- A mixed 2,5-smooth successor at the five seed forces its prime
to divide the smaller integer 2^e-1. -/
theorem mixed_five_root_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (root : p ∣ 5 ^ e + 1) (v w : ℕ) (hw : 0 < w)
    (shape : p + 1 = 2 ^ v * 5 ^ w) : p ∣ 2 ^ e - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h5 : 5 ∣ p + 1 := shape ▸ dvd_mul_of_dvd_right (dvd_pow_self 5 hw.ne') _
  have hv := dyadic_exponent_one (five_root_mod_four hp hp2 root h5) shape
  rw [hv, pow_one] at shape
  have hp3 : p ≠ 3 := by intro h; subst p; norm_num at h5
  have evenw : Even w := by
    by_contra h
    have oddw := Nat.not_even_iff_odd.mp h
    have hm : 5 ^ w ≡ 2 [MOD 3] := by
      have hn := (show (5 : ℕ) ≡ 2 [MOD 3] by decide).pow w
      have hz : (2 : ZMod 3)^w = -1 := by
        rw [show (2 : ZMod 3) = -1 by decide, oddw.neg_one_pow]
      have hm : 2^w ≡ 2 [MOD 3] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hz.trans (by decide : (-1 : ZMod 3) = 2))
      exact hn.trans hm
    change 5 ^ w % 3 = 2 at hm
    have h3p : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  have one : (2 : ZMod p) * 5 ^ w = 1 := by
    have z := congrArg (fun x : ℕ => (x : ZMod p)) shape
    push_cast at z
    simpa using z.symm
  have hroot : (5 : ZMod p)^e = -1 := minus_one_of_dvd root
  have ztwo := congrArg (fun x : ZMod p => x^e) one
  simp only [mul_pow, one_pow] at ztwo
  rw [pow_right_comm, hroot, evenw.neg_one_pow, mul_one] at ztwo
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^e))]
  push_cast
  exact sub_eq_zero.mpr ztwo

private theorem sqfree_five_half {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 ≠ 0) :
    Squarefree ((5 ^ n.factorization 5 + 1) / 2) := by
  let e := n.factorization 5
  have mod4 : 5 ^ e % 4 = 1 := by
    simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow e
  have half : (5 ^ e + 1) / 2 ∣ 1 + 5 ^ e := ⟨2, by omega⟩
  obtain ⟨primes, _, balance⟩ := setup hn hs
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp twice
  change p * p ∣ (5 ^ e + 1) / 2 at twice
  have both := twice.trans half
  have once : p ∣ 1 + 5 ^ e := (dvd_mul_right p p).trans both
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    have h : 5 ∣ 5 ^ e := dvd_pow_self 5 he
    omega
  exact kill_sq (R := 1) (F := ∅) primes balance (one_dvd _) (Finset.empty_subset _)
    hp hp2 hp5 (by simpa [e] using both)

private theorem squarefree_dvd_of_prime_dvd {m b : ℕ} (hm : Squarefree m) (hb : b ≠ 0)
    (h : ∀ p, p ∈ m.primeFactors → p ∣ b) : m ∣ b := by
  have subset : m.primeFactors ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hb⟩
  have d := (Finset.prod_dvd_prod_of_subset _ _ id subset).trans (Nat.prod_primeFactors_dvd b)
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hm] using d

/-- The product of the two factors covers the entire squarefree odd seed. -/
theorem five_seed_half_dvd {e B : ℕ} (ep : 0 < e) (hpB : 0 < B)
    (sq : Squarefree ((5 ^ e + 1) / 2))
    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 5 ^ e + 1 → ¬ p ∣ 2 ^ e - 1 →
      ((∃ k : ℕ, p + 1 = 2 ^ k) ∨ (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1)) → p ∣ B) :
    (5 ^ e + 1) / 2 ∣ (2 ^ e - 1) * B := by
  have hbig : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) ep.ne'
  have mod4 : 5 ^ e % 4 = 1 := by simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow e
  let M := (5 ^ e + 1) / 2
  have half : 2 * M = 5 ^ e + 1 := by dsimp [M]; omega
  apply squarefree_dvd_of_prime_dvd sq (Nat.mul_ne_zero (by omega) hpB.ne')
  intro p hp
  obtain ⟨pr, d, _⟩ := Nat.mem_primeFactors.mp hp
  have root : p ∣ 5 ^ e + 1 := half ▸ d.mul_left 2
  have p2 : p ≠ 2 := by rintro rfl; omega
  by_cases hsmall : p ∣ 2 ^ e - 1
  · exact hsmall.mul_right _
  apply dvd_mul_of_dvd_right _ _
  apply cover p pr p2 root hsmall
  by_cases h : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1
  · exact Or.inr h
  obtain ⟨v, w, shape⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 5)
    (by omega : p + 1 ≠ 0) (fun r hr r2 rd => by
      by_contra r5
      exact h ⟨r, hr, r2, r5, rd⟩)
  rcases Nat.eq_zero_or_pos w with wz | wp
  · exact Or.inl ⟨v, by simpa [wz] using shape⟩
  · exact (hsmall (mixed_five_root_dvd pr p2 root v w wp shape)).elim

/-- A cap on the remaining prime divisors bounds the five exponent itself. -/
theorem bound_five_exponent {e K : ℕ} (ep : 0 < e)
    (sq : Squarefree ((5 ^ e + 1) / 2))
    (cap : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 5 ^ e + 1 → ¬ p ∣ 2 ^ e - 1 →
      ((∃ k : ℕ, p + 1 = 2 ^ k) ∨ (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1)) → p ≤ K) :
    2 ^ e ≤ 2 * K.factorial := by
  let M := (5 ^ e + 1) / 2
  have mod4 : 5 ^ e % 4 = 1 := by simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow e
  have half : 2 * M = 5 ^ e + 1 := by dsimp [M]; omega
  have hbig : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) ep.ne'
  have prod := five_seed_half_dvd ep (Nat.factorial_pos K) sq
    (fun p hp p2 root outside kind => Nat.dvd_factorial hp.pos (cap p hp p2 root outside kind))
  have upper := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.factorial_pos _)) prod
  have upper' : M ≤ 2 ^ e * K.factorial := upper.trans
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have lo : 2 ^ e * 2 ^ e ≤ 5 ^ e := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have total : 2 ^ e * 2 ^ e ≤ 2 ^ e * (2 * K.factorial) := by
    calc
      _ ≤ 5 ^ e := lo
      _ ≤ 2 * M := by omega
      _ ≤ 2 * (2 ^ e * K.factorial) := Nat.mul_le_mul_left _ upper'
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left total (by positivity)

/-- In this branch the binary seed is squarefree even at five. -/
theorem binary_squarefree {t e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ (2 * t) + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (2 * t + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ht : Odd t) (h5 : ¬ 5 ∣ t) : Squarefree (2 ^ (2 * t) + 1) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pos : 0 < 2 * t := by have := ht.pos; omega
  have evenPow : 2 ∣ 2 ^ (2 * t) := dvd_pow_self _ pos.ne'
  obtain ⟨_, _, _, _, square, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts primes (hK5 e) balance
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases hp2 : p = 2
  · subst p; omega
  by_cases hp5 : p = 5
  · subst p
    have lift := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide : Odd 5)
      (by decide) (by decide) ht
    rw [one_pow, padicValNat.eq_zero_of_not_dvd h5, add_zero] at lift
    have fac : (2 ^ (2 * t) + 1).factorization 5 = 1 := by
      rw [Nat.factorization_def _ (by decide : Nat.Prime 5), pow_mul]
      simpa using lift
    have twice := (Nat.prime_five.pow_dvd_iff_le_factorization
      (by positivity : 2 ^ (2 * t) + 1 ≠ 0)).mp (by simpa only [pow_two] using hd : 5^2 ∣ _)
    omega
  · exact square p hp hp2 (by simpa using hp5) hd

/-- Above twice the entire five-component, a binary seed prime must have
an odd prime other than five in its successor. -/
theorem large_binary_root_has_child {p t e : ℕ} {P : Finset ℕ}
    (primes : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (noFive : 5 ∉ P)
    (balance : (2 ^ (2 * t) + 1) * (1 + 5 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (2 * t + 1) * 5 ^ e * ∏ q ∈ P, q)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (root : p ∣ 2 ^ (2 * t) + 1)
    (large : 2 * 5 ^ e < p) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have z := minus_one_of_dvd root
  rw [Nat.mul_comm 2 t, pow_mul] at z
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one z
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  obtain ⟨_, seed, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts primes (hK5 e) balance
  have mem := seed p hp hp2 (by simpa using hp5) root
  by_contra none
  obtain ⟨v, w, shape⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 5)
    (by omega : p + 1 ≠ 0) (fun r hr r2 rd => by
      by_contra r5
      exact none ⟨r, hr, r2, r5, rd⟩)
  have hv := dyadic_exponent_one (by omega : p % 4 = 1) shape
  rw [hv, pow_one] at shape
  have we : w ≤ e := by
    by_contra! small
    have d : 5 ^ (e+1) ∣ p + 1 := shape ▸ dvd_mul_of_dvd_right (pow_dvd_pow 5 small) _
    exact kill_v5 (R := 1) (F := {p}) primes noFive balance (one_dvd _)
      (Finset.singleton_subset_iff.mpr mem) (by simpa using d.mul_left (1 + 5^e))
  have le : 5 ^ w ≤ 5 ^ e := Nat.pow_le_pow_right (by decide) we
  omega

/-- Uniformly bound five-seed primes that do not divide `2^e-1` whose successors are
powers of two or have an odd prime factor different from five. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n = 2 * t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17, 41, 43, 59, 67, 73, 97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 5 ^ n.factorization 5 + 1 →
      ¬ p ∣ 2 ^ n.factorization 5 - 1 →
      ((∃ k : ℕ, p + 1 = 2 ^ k) ∨
        (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1)) → p ≤ K

/-- At bounded five exponent, bound the large binary seed primes whose
successors have an odd prime divisor different from five. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n = 2 * t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17, 41, 43, 59, 67, 73, 97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 ≤ E → ∀ p : ℕ, p.Prime → p ≠ 5 → p ∣ 2 ^ (2 * t) + 1 →
      2 * 5 ^ n.factorization 5 < p →
      (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨K, fiveCap⟩ binaryCap
  let E := 2 * K.factorial
  obtain ⟨B, cap⟩ := binaryCap E
  let L := max 5 (max B (2 * 5 ^ E))
  refine ⟨L.factorial, ?_⟩
  intro n t hn hs big he residues sieve ha ht divs small indices
  let e := n.factorization 5
  have five := fiveCap n t hn hs big he residues sieve ha ht divs small indices
  have epos : 0 < e := by dsimp [e]; omega
  have powBound := bound_five_exponent epos (sqfree_five_half hn hs epos.ne') five
  have eb : e ≤ E := (e.lt_pow_self (by decide : 1 < (2 : ℕ))).le.trans powBound
  have cb := cap n t hn hs big he residues sieve ha ht divs small indices eb
  obtain ⟨primes, noFive, balance⟩ := setup hn hs
  rw [ha] at balance
  have hot : Odd t := Nat.odd_iff.mpr (by omega)
  have nt5 : ¬ 5 ∣ t := by
    intro h
    rcases divs 5 h with h | h <;> norm_num at h
  have sq := binary_squarefree primes balance hot nt5
  have full : 2 ^ (2 * t) + 1 ∣ L.factorial := by
    apply squarefree_dvd_of_prime_dvd sq (Nat.factorial_ne_zero _)
    intro p hmem
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hmem
    apply Nat.dvd_factorial hp.pos
    by_cases hp5 : p = 5
    · exact hp5 ▸ le_max_left _ _
    by_cases above : 2 * 5 ^ e < p
    · have hp2 : p ≠ 2 := by have := Nat.one_le_pow e 5 (by decide); omega
      have child := large_binary_root_has_child primes noFive balance hp hp2 hp5 hpd above
      exact (cb p hp hp5 hpd above child).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have powLe := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) eb
      exact (show p ≤ 2 * 5 ^ E by omega).trans ((le_max_right _ _).trans (le_max_right _ _))
  have size := Nat.le_of_dvd (Nat.factorial_pos L) full
  have grow := (2 * t).lt_pow_self (by decide : 1 < (2 : ℕ))
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2
