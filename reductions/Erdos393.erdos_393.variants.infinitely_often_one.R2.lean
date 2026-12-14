import FormalConjectures.ErdosProblems.«393»

/-!
# Erdős 393. A finite prime test for consecutive factors
Author: Ethan (@Ethant35)

The local test is exact in both directions. For D = 4n! + 1 only primes p > n
matter. At p dividing D the modulus p^(v_p(D)+1) retains the first nonzero
digit. At other primes the Wilson test uses d! for d = p - n - 1.

For D ≡ 1 mod 8, a nonsquare always has an obstruction with p² ≤ D. For
unramified primes the sharper inequality p(2p-1) < D suffices. In the prime
case, if q is the first quadratic nonresidue, the two integers bracketing
D / q are also nonresidues. One of them is even, whereas all even integers
below 2q are squares modulo D. In the composite case, strip off the square
of the least prime factor and pass to a smaller discriminant.

Theorem survivors_iff identifies the unresolved step. The final application
gives infinitely many primes p for which a single reduction modulo p rules
out all 64 indices n in [p-64,p-1] at once.
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2
open Finset Filter Erdos393
open scoped Nat

/-- A bounded test for a positive integer which is 1 modulo 8. -/
def H1 : Prop :=
  ∀ D : ℕ, D % 8 = 1 →
    (∀ p : ℕ, p.Prime → p ^ 2 ≤ D → p ∣ D ∨ p * (2 * p - 1) < D →
      IsSquare (D : ZMod (p ^ (D.factorization p + 1)))) →
    IsSquare D

/-- Arbitrarily large indices pass two finite tests. The first is needed
only at actual divisors of D. The second uses short complementary factorials
for primes near n. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n > N, 2 ≤ n ∧
    let D := 4 * n.factorial + 1
    (∀ p : ℕ, p.Prime → n < p → p ^ 2 ≤ D → p ∣ D →
      IsSquare (D : ZMod (p ^ (D.factorization p + 1)))) ∧
    (∀ d : ℕ, let p := n + d + 1
      p.Prime → p * (2 * p - 1) < D →
      IsSquare ((d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1))))

/-- The first positive nonsquare modulo P is prime. -/
theorem first_nonsquare {P : ℕ} (hP : P.Prime) (h8 : P % 8 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q < P ∧ ¬ IsSquare (q : ZMod P) ∧
      ∀ a : ℕ, a < q → IsSquare (a : ZMod P) := by
  classical
  have : Fact P.Prime := ⟨hP⟩
  have hP2 : P ≠ 2 := by omega
  obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare (F := ZMod P)
    (by rw [ZMod.ringChar_zmod_n]; exact hP2)
  have hex : ∃ a : ℕ, ¬ IsSquare (a : ZMod P) := ⟨z.val, by rwa [ZMod.natCast_zmod_val]⟩
  let q := Nat.find hex
  have hq : ¬ IsSquare (q : ZMod P) := Nat.find_spec hex
  have hmin : ∀ a : ℕ, a < q → IsSquare (a : ZMod P) :=
    fun a ha ↦ not_not.mp (Nat.find_min hex ha)
  have hqP : q < P :=
    lt_of_le_of_lt (Nat.find_min' hex (show ¬ IsSquare (z.val : ZMod P) by
      rwa [ZMod.natCast_zmod_val])) z.val_lt
  have hq2 : q ≠ 2 := by
    intro h
    apply hq
    rw [h, Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff hP2).mpr (Or.inl h8)
  refine ⟨q, ?_, hq2, hqP, hq, hmin⟩
  have hqlo : 2 ≤ q := by
    by_contra! h
    rcases (show q = 0 ∨ q = 1 by omega) with h|h <;> apply hq <;> simp [h]
  by_contra hnp
  obtain ⟨a, b, ha, hb, heq⟩ := (Nat.not_prime_iff_exists_mul_eq hqlo).mp hnp
  apply hq
  rw [← heq, Nat.cast_mul]
  exact (hmin a ha).mul (hmin b hb)

/-- A prime congruent to 1 modulo 8 fails a prime test below the
positive root of q(2q - 1) = P. -/
theorem prime_obstruction {P : ℕ} (hP : P.Prime) (h8 : P % 8 = 1) :
    ∃ q : ℕ, q.Prime ∧ q * (2 * q - 1) < P ∧ ¬IsSquare (P : ZMod q) := by
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨q, hq, hq2, hqP, hnq, hmin⟩ := first_nonsquare hP h8
  have : Fact q.Prime := ⟨hq⟩
  have hP4 : P % 4 = 1 := by omega
  have hnP : ¬ IsSquare (P : ZMod q) :=
    fun h ↦ hnq ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hP4 hq2).mpr h)
  refine ⟨q, hq, ?_, hnP⟩
  let a := P / q
  let r := P % q
  have hdiv : a * q + r = P := by
    rw [mul_comm, add_comm]
    exact Nat.mod_add_div _ _
  have hrq : r < q := Nat.mod_lt _ hq.pos
  have hr : 0 < r := by
    by_contra! hz
    have hpd : q ∣ P := Nat.dvd_of_mod_eq_zero (show P % q = 0 from Nat.eq_zero_of_le_zero hz)
    exact hqP.ne ((Nat.prime_dvd_prime_iff_eq hq hP).mp hpd)
  have hapos : 0 < a := Nat.div_pos hqP.le hq.pos
  have haP : a + 1 < P := by nlinarith [hq.two_le]
  have hz : (a : ZMod P) * q + r = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, hdiv, ZMod.natCast_self]
  have hm : IsSquare (-1 : ZMod P) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hleft : IsSquare ((a : ZMod P) * q) := by
    rw [eq_neg_of_add_eq_zero_left hz]
    simpa using hm.mul (hmin r hrq)
  have hright : IsSquare (((a + 1 : ℕ) : ZMod P) * q) := by
    have heq : ((a + 1 : ℕ) : ZMod P) * q = ((q - r : ℕ) : ZMod P) := by
      rw [Nat.cast_sub hrq.le, Nat.cast_add, Nat.cast_one]
      linear_combination hz
    rw [heq]
    exact hmin _ (by omega)
  have hbig : ∀ t : ℕ, 0 < t → t < P → t % 2 = 0 → IsSquare ((t : ZMod P) * q) → 2 * q ≤ t := by
    intro t ht htP he hsq
    by_contra! hlt
    have hs : IsSquare (t : ZMod P) := by
      have heq : t = 2 * (t / 2) := by omega
      have h2 : IsSquare (2 : ZMod P) :=
        (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
      rw [heq, Nat.cast_mul, Nat.cast_ofNat]
      exact h2.mul (hmin _ (by omega))
    have ht0 : (t : ZMod P) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ htP.not_ge (Nat.le_of_dvd ht h)
    apply hnq
    simpa only [mul_div_cancel_left₀ _ ht0] using hsq.div hs
  have hbound : 2 * q - 1 ≤ a := by
    by_cases h : a % 2 = 0
    · have := hbig a hapos (by omega) h hleft
      omega
    · have := hbig (a + 1) (by omega) haP (by omega) hright
      omega
  calc
    _ ≤ q * a := Nat.mul_le_mul_left q hbound
    _ < P := by rw [mul_comm]; omega

theorem local_root {D m : ℕ} (hm : 0 < m) :
    IsSquare (D : ZMod m) ↔ ∃ x : ℕ, D ≡ x ^ 2 [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, hx]
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← Nat.cast_pow]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx⟩

/-- A prime divisor of a locally square number must divide at least twice. -/
theorem square_divides {p D : ℕ} (hp : p.Prime) (hD : 0 < D) (hd : p ∣ D)
    (hs : IsSquare (D : ZMod (p ^ (D.factorization p + 1)))) : p ^ 2 ∣ D := by
  obtain ⟨x, hx⟩ := (local_root (pow_pos hp.pos _)).mp hs
  have h2 : p ^ 2 ∣ p ^ (D.factorization p + 1) :=
    pow_dvd_pow p (by have := hp.factorization_pos_of_dvd hD.ne' hd; omega)
  have h1 : p ∣ p ^ (D.factorization p + 1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h2
  have hx' := hp.dvd_of_dvd_pow ((hx.dvd_iff h1).mp hd)
  exact (hx.dvd_iff h2).mpr (pow_dvd_pow_of_dvd hx' 2)

/-- Local squareness passes from p² b to b. At the ramified prime we have
two extra powers of precision. At the other primes p is a unit. -/
theorem strip_square {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hb : 0 < b)
    (hs : IsSquare (↑(p ^ 2 * b) : ZMod (q ^ ((p ^ 2 * b).factorization q + 1)))) :
    IsSquare (b : ZMod (q ^ (b.factorization q + 1))) := by
  by_cases heq : p = q
  · subst q
    have hval : (p ^ 2 * b).factorization p + 1 = 2 + (b.factorization p + 1) := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb.ne', hp.factorization_pow]
      simp [add_assoc]
    rw [hval, pow_add] at hs
    obtain ⟨x, hx⟩ := (local_root (by have := hp.pos; positivity)).mp hs
    have hp2 : p ∣ p ^ 2 := dvd_pow_self _ (by decide)
    have hpx : p ∣ x := hp.dvd_of_dvd_pow
      ((hx.dvd_iff (dvd_mul_of_dvd_left hp2 _)).mp (dvd_mul_of_dvd_left hp2 _))
    obtain ⟨y, rfl⟩ := hpx
    rw [mul_pow] at hx
    exact (local_root (pow_pos hp.pos _)).mpr
      ⟨y, Nat.ModEq.mul_left_cancel' (pow_ne_zero 2 hp.ne_zero) hx⟩
  · have hval : (p ^ 2 * b).factorization q = b.factorization q := by
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hb.ne', hp.factorization_pow]
      simp [heq]
    rw [hval, Nat.cast_mul, Nat.cast_pow] at hs
    let m := q ^ (b.factorization q + 1)
    have hu : IsUnit (p : ZMod m) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (((Nat.coprime_primes hp hq).mpr heq).pow_right _)
    obtain ⟨x, hx⟩ := hs.exists_sq
    refine ⟨x * (p : ZMod m)⁻¹, ?_⟩
    change (b : ZMod m) = _
    calc
      _ = (b : ZMod m) * ((p : ZMod m) * (p : ZMod m)⁻¹) ^ 2 := by
        rw [ZMod.mul_inv_of_unit _ hu, one_pow, mul_one]
      _ = ((p : ZMod m) ^ 2 * b) * ((p : ZMod m)⁻¹) ^ 2 := by ring
      _ = _ := by rw [hx]; ring

/-- Every squarefree obstruction is visible among the stated primes. -/
theorem bounded_local_test : H1 := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro h8 htest
    have hD : 0 < D := by omega
    by_cases h1 : D = 1
    · simp [h1]
    by_cases hprime : D.Prime
    · obtain ⟨q, hq, hsmall, hns⟩ := prime_obstruction hprime h8
      have hq2 := hq.two_le
      have hqq : q ^ 2 ≤ D := by
        rw [sq]
        exact le_trans (Nat.mul_le_mul_left q (show q ≤ 2 * q - 1 by omega)) hsmall.le
      have hqd : q < D := by nlinarith
      have hnq : ¬ q ∣ D := fun hd ↦ hqd.ne ((Nat.prime_dvd_prime_iff_eq hq hprime).mp hd)
      have hs := htest q hq hqq (.inr hsmall)
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, zero_add, pow_one] at hs
      exact False.elim (hns hs)
    let p := D.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ D := Nat.minFac_dvd D
    have hpl : p ^ 2 ≤ D := Nat.minFac_sq_le_self hD hprime
    have hs := htest p hp hpl (.inl hd)
    obtain ⟨b, hb⟩ := square_divides hp hD hd hs
    have hb0 : 0 < b := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hb
      omega
    have hbl : b < D := by
      rw [hb]
      exact lt_mul_of_one_lt_left hb0 (one_lt_pow₀ hp.one_lt (by decide))
    have hpodd : p % 2 = 1 := by
      by_contra! he
      have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h3 := Nat.mod_eq_zero_of_dvd (h2.trans hd)
      omega
    have h8p : p ^ 2 % 8 = 1 := by
      rw [Nat.pow_mod]
      rcases (show p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 by omega) with
        h|h|h|h <;> rw [h]
    have h8b : b % 8 = 1 := by
      rw [hb, Nat.mul_mod, h8p, one_mul, Nat.mod_mod] at h8
      exact h8
    have hbs : IsSquare b := by
      apply ih b hbl h8b
      intro q hq hqq hcond
      have hd' : q ∣ D ∨ q * (2 * q - 1) < D := by
        rcases hcond with he|he
        · exact .inl (hb ▸ dvd_mul_of_dvd_right he (p ^ 2))
        · exact .inr (he.trans hbl)
      have hqD := htest q hq (hqq.trans hbl.le) hd'
      rw [hb] at hqD
      exact strip_square hp hq hb0 hqD
    rw [hb]
    exact (show IsSquare (p ^ 2) from ⟨p, pow_two p⟩).mul hbs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a396696.R1.H2.lean#L69-L86 (via LTS Wiki)
theorem wilson_tail (q : ℕ) [Fact q.Prime] (j m : ℕ)
    (hs : m + j + 1 = q) :
    (m.factorial : ZMod q) * j.factorial = (-1) ^ (j + 1) := by
  induction j generalizing m with
  | zero =>
    have hm : m = q - 1 := by omega
    simp [hm, ZMod.wilsons_lemma]
  | succ j ih =>
    have hprev := ih (m + 1) (by omega)
    have hsum : ((m + 1 : ℕ) : ZMod q) + ((j + 1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, show m + 1 + (j + 1) = q by omega, ZMod.natCast_self]
    have hneg : ((j + 1 : ℕ) : ZMod q) = -((m + 1 : ℕ) : ZMod q) := by
      linear_combination hsum
    rw [Nat.factorial_succ, Nat.cast_mul] at hprev
    rw [Nat.factorial_succ, Nat.cast_mul, hneg]
    rw [pow_succ (-1 : ZMod q) (j + 1), ← hprev]
    ring

/-- Multiplication by the nonzero square (d!)² replaces n! by the short
factorial d! when p = n+d+1. -/
theorem wilson_test {p n d : ℕ} (hp : p.Prime) (hoff : n + d + 1 = p) :
    IsSquare (↑(4 * n.factorial + 1) : ZMod p) ↔
      IsSquare ((d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1))) := by
  have : Fact p.Prime := ⟨hp⟩
  have ht := wilson_tail p d n hoff
  have hn : (d.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have hsq : IsSquare ((d.factorial : ZMod p) ^ 2) := ⟨_, pow_two _⟩
  have heq : (d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1)) =
      (↑(4 * n.factorial + 1) : ZMod p) * (d.factorial : ZMod p) ^ 2 := by
    rw [← ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [heq]
  exact ⟨fun h ↦ h.mul hsq, fun h ↦ by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] using h.div hsq⟩

/-- The span is exactly one precisely for square discriminants. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos393.erdos_393.variants.infinitely_often_one.R1.H1.lean#L9-L32 (via LTS Wiki)
theorem span_one_iff (n : ℕ) : Erdos393.f n = 1 ↔ IsSquare (4 * n.factorial + 1) := by
  constructor
  · intro hf
    let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m),
      a ∈ s ∧ a + m ∈ s ∧ ∏ i ∈ s, i = n.factorial}
    change sInf S = 1 at hf
    have hS : S.Nonempty := by
      by_contra! h
      rw [h, Nat.sInf_empty] at hf
      omega
    have hmem : 1 ∈ S := hf ▸ Nat.sInf_mem hS
    obtain ⟨-, a, s, hsub, ha, ha', hprod⟩ := hmem
    have hs : s = {a, a+1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have := Finset.mem_Icc.mp (hsub hx)
        omega
      · rintro (rfl|rfl) <;> assumption
    rw [hs, Finset.prod_pair (by omega)] at hprod
    refine ⟨2 * a + 1, ?_⟩
    rw [← hprod]
    ring
  · intro hs
    obtain ⟨y, hy⟩ := hs.exists_sq
    have hy := hy.symm
    have hodd : y % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
      · exfalso
        have h2 : y ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
        omega
      · exact h1
    obtain ⟨a, rfl⟩ : ∃ a, y = 2 * a + 1 := ⟨y / 2, by omega⟩
    have hprod : a * (a + 1) = n.factorial := by nlinarith [hy]
    have hmem : (1 : ℕ) ∈ {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
        ∏ i ∈ s, i = n.factorial} := by
      refine ⟨le_rfl, a, {a, a + 1}, ?_, by simp, by simp, ?_⟩
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.prod_pair (by omega)]
        exact hprod
    show Erdos393.f n = 1
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ fun m hm => hm.1)

theorem square_reduces {D : ℕ} (h : IsSquare D) (m : ℕ) :
    IsSquare (D : ZMod m) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, Nat.cast_mul _ _⟩

/-- For each factorial separately the short tests and the prime power
tests are necessary and sufficient. -/
theorem sieve_iff (hlocal : H1) {n : ℕ} (hn : 2 ≤ n) :
    Erdos393.f n = 1 ↔
    let D := 4 * n.factorial + 1
    (∀ p : ℕ, p.Prime → n < p → p ^ 2 ≤ D → p ∣ D →
      IsSquare (D : ZMod (p ^ (D.factorization p + 1)))) ∧
    (∀ d : ℕ, let p := n + d + 1
      p.Prime → p * (2 * p - 1) < D →
      IsSquare ((d.factorial : ZMod p) * (d.factorial + 4 * (-1) ^ (d + 1)))) := by
  rw [span_one_iff]
  let D := 4 * n.factorial + 1
  constructor
  · intro hs
    exact ⟨fun _ _ _ _ _ ↦ square_reduces hs _,
      fun d hp _ ↦ (wilson_test hp rfl).mp (square_reduces hs _)⟩
  rintro ⟨hdiv, htail⟩
  have h8 : D % 8 = 1 := by
    have h2 : 2 ∣ n.factorial := Nat.dvd_factorial (by decide) hn
    unfold D
    omega
  apply hlocal D h8
  intro p hp hsq hbound
  by_cases hpn : p ≤ n
  · have hfac : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
    have hcast : (D : ZMod p) = 1 := by
      simp only [D, Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hfac,
        mul_zero, zero_add, Nat.cast_one]
    have hnd : ¬ p ∣ D := by
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.natCast_eq_zero_iff, hcast]
      exact one_ne_zero
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, pow_one, hcast]
    exact IsSquare.one
  by_cases hd : p ∣ D
  · exact hdiv p hp (not_le.mp hpn) hsq hd
  rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add, pow_one]
  obtain ⟨d, rfl⟩ : ∃ d, p = n + d + 1 := ⟨p - n - 1, by omega⟩
  exact (wilson_test hp rfl).mpr (htail d hp (hbound.resolve_left hd))

theorem survivors_iff : H2 ↔ {n : ℕ | Erdos393.f n = 1}.Infinite := by
  constructor
  · intro h
    refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
    obtain ⟨n, hn, hn2, hs⟩ := h N
    exact ⟨n, (sieve_iff bounded_local_test hn2).mpr hs, hn⟩
  · intro h N
    obtain ⟨n, hn, hlarge⟩ := h.exists_gt (N + 1)
    exact ⟨n, by omega, by omega, (sieve_iff bounded_local_test (by omega : 2 ≤ n)).mp hn⟩

/- A common progression. Start with the class 23 modulo 8. At step d add
multiples of the current period to the representative until the new symbol
is negative. Then take the lcm of the current period and four times the
absolute value of the new numerator. Lean checks the final class directly. -/
set_option maxHeartbeats 4800000 in
theorem block_certificate :
    ∃ a M : ℕ, M ≠ 0 ∧ a.Coprime M ∧ Odd a ∧
      ∀ d : ℕ, d < 64 →
        let C : ℤ := (d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))
        4 * C.natAbs ∣ M ∧ jacobiSym C a = -1 := by
  refine ⟨172684612214724084264634714612684438998667726265159176614646935843935672935147294366979778799887525475100103897556734934765183177102109274808868408223907532095810066762525866655831289107136638257458333083331891951851428990353645777426838618001271381146892871505628292701636240506621426495138559200068466357384630372683030929191722139006309370842757517478147165662031599095032515965222651949296035091548736036052635175695207531400379756564964602086956310457124670025523929775021437486676711806799166626226280465860791283295196104512126482784329024129752870732475980940038020076042368239543531952641936952874469460494595627532919901707917994295449878782807262582504473038575405090845351731997792791130598137071830459304929845043553214169460750189311706730934708112530072425749326891747514348177623355716319402731043077391047790771481916881896759365390633047838755481785792840688529741875144593172137600086868482894313677080329174464516264687554746790133080044425229266071364771595782063733652864547498907100040709673298977964721723014536549880192293959663388055717229483269164686301990619167233184392596106512551732531419060299262836453178933991092126612668466273676478219932877318743010284471690741967504128044558403875563787235509960136996337774442038449366203184500419257247565521029186798556390495600069457919963331420837666553899235359255321078232008146592444865885630954890331550576408054514251054049504583968942906049590192099766246770621659191266444988330163845516789131545606797243676677359593803140435968018793262350634563366410278934844782417978342744716121887471302411207272579935462285536965666438067664386244950222875772086042672956985416415141093129973269178920572327673159718818987579667064768136691059061242189293512591755677141449429862930717459366145273383953267323751008714513061951151550544625267049323875940820681963783039076218659293840042875838788414049091264861073671103128222565346272897634973531186116862557926974200955897947442340717851636851138509008987633365992573917063356882459297163218757767767940777334455282802575198911370974193192060320268025939149499867832056512317073695753879314445365884974680541157746010185418300055210434198245412438910650828903796626897034731458928783425540748406428711512788646212314416768343663584079489072995534987585632672394160599125653031724228455274608390543383,
    5392263682879023990844671068547158013951136850626138729405303834746373764153560503051937549911041652766409466105161642586375637505713462295209777503272168480489617514144438837996982036510096128085436200973933975921135177720434431009094605158014695806417141713932871525804026417587102453486652182284940759130589400947339134947517846180404159880157246486031166067153060005704522052748992354031819237242138150615240956668837731752358133145044908794117443865929144514252968876084125724903387913135581514602122370712394652685987984423486637122714794530853890884657251583302126162820731595646591718406132819210109457733788804505660173420695023467583083470391180017468691422527168423473062777704039810988214126574854117640877548515130376593805554788910654236083146480356859436074179291527540311416553844843753753343023092658625413867327543752032073905982764507252075096287269880344013888040272386585028210163369716163947524133705753226097057159847574765595616431799526198978667315129505731152021163101299138458499996253150449834764590150834633603357417529655357560637649920392748549172163857730353876633106929090484495256271602279411804154111336910399587361779718275056118981876433051221592293776558664497104571329892082794366292483327117904922702433108753606432104079775919974649869680968364994470362556625586917493954489975878938477118311703386358044154691166990459733631366838055245171857486991645929876105201053132297680292583776786576597611200307989423189479116396385986806076892223967680459455883135367325878012352825137007826935479894474377416635852734288891549224527988949706409677976400518327045211949612173478569623629339234790694229832858583998193956269779540226814920328992950690299370476952543453544135325069864060424394982225971320101050755024460861033439027401499195235993779025935645175139752111628373143780727357518090800944561829112912452426573665990452395596594149900047933171490654073152173448291554505913731817730943974573194252454394341629885863752324216885120422355189649545672850140528882762865931070389653154148498367952862453993652454690798786792843329412860081856329899863900973017670806488822425186831468976002816701040937642051765624769686852422073684161327516060552966687743559412409607922093425630079029805905652342719297033106599148039446193953745460902936598001981315539743802335695858820781716160146513584866387119340581918936235394435002476688721753582925168648316465971200000000000000,
    by decide, by decide, Nat.odd_iff.mpr (by decide), ?_⟩
  intro d hd
  interval_cases d <;> constructor
  all_goals first | decide | norm_num [Nat.factorial]

/-- One prime in a fixed arithmetic progression rules out every one of
the preceding 64 indices, via the same modulus p. -/
theorem blocking_progression :
    ∃ a M : ℕ, M ≠ 0 ∧ a.Coprime M ∧
    ∀ p : ℕ, p.Prime → 64 < p → p ≡ a [MOD M] →
      ∀ n : ℕ, n < p → p ≤ n + 64 →
      ¬IsSquare (↑(4 * n.factorial + 1) : ZMod p) := by
  obtain ⟨a, M, hM, ha, hodd, hcert⟩ := block_certificate
  refine ⟨a, M, hM, ha, ?_⟩
  intro p hp hp64 hres n hnp hpn
  let d := p - n - 1
  have hoff : n + d + 1 = p := by unfold d; omega
  let C : ℤ := (d.factorial : ℤ) * (d.factorial + 4 * (-1) ^ (d + 1))
  have hcert' : 4 * C.natAbs ∣ M ∧ jacobiSym C a = -1 := hcert d (by omega)
  have hop : Odd p := hp.odd_of_ne_two (by omega)
  have hred : p % (4 * C.natAbs) = a % (4 * C.natAbs) := hres.of_dvd hcert'.1
  have hneg : jacobiSym C p = -1 := by
    rw [jacobiSym.mod_right C hop, hred, ← jacobiSym.mod_right C hodd]
    exact hcert'.2
  intro hs
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg
  simp only [C, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
  exact (wilson_test hp hoff).mp hs

/-- Arbitrarily far out, a single prime excludes the whole block. -/
theorem infinitely_many_blocking_primes :
    {p : ℕ | p.Prime ∧ 64 < p ∧
      ∀ n : ℕ, n < p → p ≤ n + 64 → Erdos393.f n ≠ 1}.Infinite := by
  obtain ⟨a, M, hM, ha, hblock⟩ := blocking_progression
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨p, hlarge, hp, hres⟩ := Nat.forall_exists_prime_gt_and_modEq (N + 64) hM ha
  have hp64 : 64 < p := by omega
  refine ⟨p, ⟨hp, hp64, ?_⟩, by omega⟩
  intro n hnp hpn hf
  exact hblock p hp hp64 hres n hnp hpn
    (square_reduces ((span_one_iff n).mp hf) p)

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393.variants.infinitely_often_one := by
  intro hlocal h
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨n, hn, hn2, hs⟩ := h N
  exact ⟨n, (sieve_iff hlocal hn2).mpr hs, hn⟩

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R2
