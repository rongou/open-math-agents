import OMAReductions.R_Erdos276_erdos_276_R2
import Mathlib

/-! # Finite prime covers for all-composite Fibonacci-like recurrences

For each K, one sequence avoids every modulus having at most K distinct prime
factors. The parameter of this sequence may depend on K. The all-composite
family is due to D. Ismailescu and J. Son, Journal of Integer Sequences 17
(2014), article 14.8.2, Tables 2 and 3. The bounded-cover argument transports
pairwise coprimality from a shifted Fibonacci sequence by the Chinese remainder theorem.

Pinned upstream imports: google-deepmind/formal-conjectures, Lean 4.33.1.
The open theorem Erdos276.erdos_276 is not used in these proofs.
-/

-- OddFactors
namespace Erdos276Families

/-- Closed form using consecutive Fibonacci numbers for a sequence given by its recurrence. -/
theorem recurrence_fib (a : ℕ → ℕ) (ha : ∀ n, a (n+2) = a (n+1) + a n) (m : ℕ) :
    a (m+1) = a 0 * Nat.fib m + a 1 * Nat.fib (m+1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [Nat.fib_two, add_comm] using ha 0
  | more m h0 h1 =>
    rw [ha (m+1), h1, h0]
    have hF : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    have hG : Nat.fib (m+2+1) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
    rw [hG, hF]
    ring

/-- Ismailescu and Son, J. Integer Seq. 17 (2014), Theorem 1. The Lucas terms in the
second factor are written as L_n = 2 F_{n+1} - F_n and L_{n+1} = 2 F_n + F_{n+1}. -/
theorem odd_factorization (p q : ℕ) (a : ℕ → ℕ)
    (ha : ∀ n, a (n+2) = a (n+1) + a n)
    (h0 : a 0 = p^2 + q^2) (h1 : a 1 = 2*p*q + q^2) (n : ℕ) :
    a (2*n+1) =
      (p * Nat.fib n + q * Nat.fib (n+1)) *
        (p * (2 * Nat.fib (n+1) - Nat.fib n) + q * (2 * Nat.fib n + Nat.fib (n+1))) := by
  rw [recurrence_fib a ha (2*n), h0, h1, Nat.fib_two_mul_add_one, Nat.fib_two_mul]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.fib_le_fib_succ (n := n))
  rw [hd, show 2 * (Nat.fib n+d) - Nat.fib n = Nat.fib n + 2*d by omega]
  ring

/-- Every odd-indexed term is composite for the entire family once q ≥ 2. -/
theorem odd_composite (p q : ℕ) (hq : 2 ≤ q) (a : ℕ → ℕ)
    (ha : ∀ n, a (n+2) = a (n+1) + a n)
    (h0 : a 0 = p^2 + q^2) (h1 : a 1 = 2*p*q + q^2) (n : ℕ) :
    (a (2*n+1)).Composite := by
  rw [odd_factorization p q a ha h0 h1 n]
  have hF : 1 ≤ Nat.fib (n+1) := by simpa using (Nat.fib_mono (show 1 ≤ n+1 by omega))
  have hleft : 2 ≤ p * Nat.fib n + q * Nat.fib (n+1) := by
    have := Nat.mul_le_mul hq hF
    omega
  have hright : 2 ≤ p * (2 * Nat.fib (n+1) - Nat.fib n) + q * (2 * Nat.fib n + Nat.fib (n+1)) := by
    have := Nat.mul_le_mul hq (show 1 ≤ 2 * Nat.fib n + Nat.fib (n+1) by omega)
    omega
  exact ⟨by nlinarith [Nat.mul_le_mul hleft hright], Nat.not_prime_mul (by omega) (by omega)⟩

/-- Ismailescu and Son's 129-digit positive integer from Theorem 3. -/
def publishedQ : ℕ :=
  129511502555081082458723990740612592095319437933512025195406541068394745828231264515958532145970461367703231950382110924410768870
end Erdos276Families

-- FamilyEscape
namespace Erdos276Families

def fifth (q : ℕ) : ℕ := 3 + 10*q + 8*q^2

theorem fifth_term (a : ℕ → ℕ) (ha : ∀ n, a (n+2) = a (n+1) + a n) (q : ℕ)
    (h0 : a 0 = 1 + q^2) (h1 : a 1 = 2*q + q^2) : a 5 = fifth q := by
  have h := recurrence_fib a ha 4
  rw [h0,h1] at h
  change a 5 = (1 + q^2)*3 + (2*q + q^2)*5 at h
  rw [h, fifth]
  ring

theorem seed_coprime (q : ℕ) (h5 : q % 5 = 0) :
    (1+q^2).Coprime (2*q+q^2) := by
  apply Nat.coprime_of_dvd
  intro p pp hpa hpb
  have ha : 1 + (q : ZMod p)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hpa
  have hb : 2*(q : ZMod p) + (q : ZMod p)^2 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).mpr hpb
  have hz : (5 : ZMod p) = 0 := by
    linear_combination (2*(q : ZMod p)+5)*ha - (2*(q : ZMod p)+1)*hb
  have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp hz
  have he : p = 5 := (Nat.prime_dvd_prime_iff_eq pp (by decide)).mp hd
  subst p
  have hq : (q : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h5)
  simp [hq] at ha
  exact (by decide : (1 : ZMod 5) ≠ 0) ha

/-- The product of the 30 moduli p in Table 2 of Ismailescu and Son (2014). -/
def publishedCoverProduct : ℕ :=
  156108997545200082802015858782706905878650617000023644670545134808424800989896372217316890310371175992781392061513387531142104090

end Erdos276Families

-- PrimeGaps
namespace Erdos276Bounds

variable {a : ℕ → ℕ} (hrec : ∀ n, a (n+2) = a (n+1) + a n)
  (hc : (a 0).Coprime (a 1))

include hrec hc in
theorem adjacent_coprime (n : ℕ) : (a n).Coprime (a (n+1)) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [hrec n, Nat.coprime_self_add_right]
    exact ih.symm

include hrec in
theorem shifted_fib (n k : ℕ) :
    a (n+k+1) = a n * Nat.fib k + a (n+1) * Nat.fib (k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [add_comm (a n)] using hrec n
  | more k hk hk' =>
    rw [show n+(k+2)+1 = (n+k+1)+2 by omega, hrec (n+k+1)]
    rw [show n+k+1+1 = n+(k+1)+1 by omega, hk', hk]
    rw [Nat.fib_add_two (n := k+1), Nat.fib_add_two (n := k)]
    ring

include hc hrec in
/-- After a prime first hits a term, its later hits are exactly the Fibonacci zero gaps. -/
theorem prime_hits_at_fibonacci_gaps {p n : ℕ} (hp : p.Prime) (hn : p ∣ a n) (k : ℕ) :
    p ∣ a (n+k) ↔ p ∣ Nat.fib k := by
  cases k with
  | zero => simp [hn]
  | succ k =>
    rw [show n+(k+1) = n+k+1 by omega, shifted_fib hrec]
    have hdiv : p ∣ a n * Nat.fib k := dvd_mul_of_dvd_left hn _
    rw [← Nat.dvd_add_iff_right hdiv, hp.dvd_mul]
    have ha : ¬ p ∣ a (n+1) := by
      intro hh
      have hboth := Nat.dvd_gcd hn hh
      rw [adjacent_coprime hrec hc n] at hboth
      exact hp.not_dvd_one hboth
    simp [ha]

end Erdos276Bounds

-- Data
namespace Erdos276Families

/-- A prime and its zero congruence on absolute term indices, from Table 2
of Ismailescu and Son, J. Integer Seq. 17 (2014), Article 14.8.2. -/
structure CoverRow where
  p : ℕ
  m : ℕ
  r : ℕ
deriving DecidableEq, Repr

def coverRows : List CoverRow :=
  [⟨2, 3, 1⟩,
   ⟨5, 5, 1⟩,
   ⟨13, 7, 1⟩,
   ⟨17, 9, 3⟩,
   ⟨29, 14, 2⟩,
   ⟨41, 20, 4⟩,
   ⟨61, 15, 2⟩,
   ⟨181, 90, 8⟩,
   ⟨241, 120, 14⟩,
   ⟨281, 28, 4⟩,
   ⟨421, 21, 3⟩,
   ⟨541, 90, 38⟩,
   ⟨1009, 126, 90⟩,
   ⟨1601, 80, 34⟩,
   ⟨2161, 40, 10⟩,
   ⟨2521, 60, 20⟩,
   ⟨3041, 80, 74⟩,
   ⟨8641, 360, 18⟩,
   ⟨20641, 120, 110⟩,
   ⟨31249, 126, 42⟩,
   ⟨103681, 72, 54⟩,
   ⟨109441, 45, 23⟩,
   ⟨141961, 35, 12⟩,
   ⟨721561, 420, 180⟩,
   ⟨1461601, 252, 186⟩,
   ⟨35239681, 63, 6⟩,
   ⟨764940961, 252, 0⟩,
   ⟨8288823481, 105, 33⟩,
   ⟨10783342081, 180, 162⟩,
   ⟨571385160581761, 504, 222⟩]

/-- The Fibonacci closed form for the sequence with seeds 1+q² and 2q+q². -/
def seedTerm (q : ℕ) : ℕ → ℕ
  | 0 => 1 + q^2
  | k+1 => (1+q^2) * Nat.fib k + (2*q+q^2) * Nat.fib (k+1)


private def rowValid (r : CoverRow) : Prop :=
  1 < r.p ∧ r.p < 1 + publishedQ^2 ∧ r.p ∣ publishedCoverProduct ∧
    r.m ∣ 5040 ∧ 0 < r.m ∧ (Nat.fastFib r.m) % r.p = 0 ∧
    (seedTerm publishedQ r.r) % r.p = 0

private instance (r : CoverRow) : Decidable (rowValid r) := by unfold rowValid; infer_instance

theorem coverRow_valid (row : CoverRow) (hrow : row ∈ coverRows) :
    1 < row.p ∧ row.p < 1 + publishedQ^2 ∧ row.p ∣ publishedCoverProduct ∧
    row.m ∣ 5040 ∧ 0 < row.m ∧ row.p ∣ Nat.fib row.m ∧ row.p ∣ seedTerm publishedQ row.r := by
  have check : coverRows.all (fun r => decide (rowValid r)) = true := by decide
  have hr := of_decide_eq_true ((List.all_eq_true.mp check) row hrow)
  rcases hr with ⟨ha,hb,hc,hd,he,hf,hg⟩
  exact ⟨ha,hb,hc,hd,he,Nat.dvd_of_mod_eq_zero (by simpa only [Nat.fastFib_eq] using hf),
    Nat.dvd_of_mod_eq_zero hg⟩

private def coversIndex (k : ℕ) : Bool :=
  coverRows.any (fun row => (2*k)%row.m == row.r)

private def coversBlock (b : ℕ) : Bool :=
  (List.range 60).all (fun j => coversIndex (60*b+j))

theorem evenResidue_covered (i : Fin 2520) : ∃ row ∈ coverRows, (2 * i.val) % row.m = row.r := by
  have check : (List.range 42).all coversBlock = true := by decide
  have hb : coversBlock (i.val/60) = true :=
    List.all_eq_true.mp check _ (List.mem_range.mpr (by have := i.isLt; omega))
  have hi : coversIndex (60*(i.val/60)+i.val%60) = true :=
    List.all_eq_true.mp hb _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.mul_comm 60, Nat.div_add_mod'] at hi
  obtain ⟨r,hr,hx⟩ := List.any_eq_true.mp hi
  exact ⟨r,hr,beq_iff_eq.mp hx⟩
end Erdos276Families

-- GenericEven
namespace Erdos276Families

/-- The natural-number solution of the recurrence for the pair of polynomial seeds. -/
def familySeq (q : ℕ) : ℕ → ℕ
  | 0 => 1 + q^2
  | 1 => 2*q + q^2
  | k+2 => familySeq q (k+1) + familySeq q k

theorem familySeq_rec (q n : ℕ) :
    familySeq q (n+2) = familySeq q (n+1) + familySeq q n := rfl

theorem seed_le_familySeq (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    1+q^2 ≤ familySeq q n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => change 1+q^2 ≤ 2*q+q^2; omega
  | more n _ h => rw [familySeq_rec]; omega

/-- A common divisor of the row's base term and its Fibonacci period
continues to divide every recurrence term in that row. -/
theorem row_repeats {a : ℕ → ℕ} (ha : ∀ n, a (n+2) = a (n+1) + a n)
    {p m r n : ℕ} (hF : p ∣ Nat.fib m)
    (hr : p ∣ a r) (hn : n % m = r) : p ∣ a n := by
  have hn' : n = r + m*(n/m) := by simpa [← hn] using (Nat.mod_add_div n m).symm
  have hstep (k : ℕ) (hd : m ∣ k) : p ∣ a (r+k) := by
    cases k with
    | zero => simpa using hr
    | succ k =>
      have hshift : ∀ j, a (r+(j+2)) = a (r+(j+1)) + a (r+j) := by
        intro j
        simpa only [Nat.add_assoc] using ha (r+j)
      have hform := recurrence_fib (fun i => a (r+i)) hshift k
      simp only [Nat.add_zero] at hform
      rw [hform]
      exact dvd_add (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_right (hF.trans (Nat.fib_dvd _ _ hd)) _)
  exact hn'.symm ▸ hstep _ (dvd_mul_right _ _)

theorem familySeq_congr {q Q p : ℕ} (hq : q ≡ Q [MOD p]) :
    ∀ n, familySeq q n ≡ familySeq Q n [MOD p] := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact (Nat.ModEq.refl 1).add (hq.pow 2)
  | one => exact (hq.mul_left 2).add (hq.pow 2)
  | more n h h' => exact h'.add h

theorem familySeq_odd (q : ℕ) (hq : 2 ≤ q) (k : ℕ) : (familySeq q (2*k+1)).Composite :=
  odd_composite 1 q hq _ (familySeq_rec q) (by simp [familySeq]) (by simp [familySeq]) k

theorem familySeq_fifth (q : ℕ) : familySeq q 5 = fifth q :=
  fifth_term _ (familySeq_rec q) q rfl rfl

end Erdos276Families

-- AllComposite
/- # The Ismailescu–Son family with a prescribed coprimality condition on its fifth term

The progression of parameters comes from Tables 2–3 of Ismailescu and Son
(Journal of Integer Sequences 17, 2014). Each modulus may select a different
member of the family. -/

namespace Erdos276Families

theorem familySeq_eq_seedTerm (q i : ℕ) : familySeq q i = seedTerm q i := by
  cases i with
  | zero => rfl
  | succ i => exact recurrence_fib (familySeq q) (familySeq_rec q) i

theorem publishedQ_le_parameter {q : ℕ} (hq : q ≡ publishedQ [MOD publishedCoverProduct]) :
    publishedQ ≤ q := by
  change q % publishedCoverProduct = publishedQ % publishedCoverProduct at hq
  rw [Nat.mod_eq_of_lt (by decide : publishedQ < publishedCoverProduct)] at hq
  exact hq ▸ Nat.mod_le _ _

theorem coprime_seeds_progression {q : ℕ} (hq : q ≡ publishedQ [MOD publishedCoverProduct]) :
    (familySeq q 0).Coprime (familySeq q 1) := by
  apply seed_coprime
  have h5 := hq.of_dvd (by decide : 5 ∣ publishedCoverProduct)
  exact h5.trans (by decide : publishedQ ≡ 0 [MOD 5])

/-- The even-index congruence cover persists throughout the published progression. -/
theorem progression_even_composite {q : ℕ} (hq : q ≡ publishedQ [MOD publishedCoverProduct])
    (k : ℕ) : (familySeq q (2*k)).Composite := by
  let i : Fin 2520 := ⟨k % 2520, Nat.mod_lt _ (by decide)⟩
  obtain ⟨R, hR, hi⟩ := evenResidue_covered i
  obtain ⟨hp₁, hpSize, hpP, hmDiv, _, hF, hseed⟩ := coverRow_valid R hR
  have hreduce : 2*k ≡ 2*(k%2520) [MOD 5040] := ((Nat.mod_modEq k 2520).symm.mul_left' 2)
  have hres : (2*k) % R.m = R.r := Eq.trans (hreduce.of_dvd hmDiv) hi
  have hqrow := familySeq_congr (hq.of_dvd hpP) R.r
  rw [← familySeq_eq_seedTerm] at hseed
  have hzero : R.p ∣ familySeq q R.r := (hqrow.dvd_iff (dvd_refl R.p)).2 hseed
  have hd := row_repeats (familySeq_rec q) hF hzero hres
  have hQ := publishedQ_le_parameter hq
  have hq1 := (by decide : 1 ≤ publishedQ).trans hQ
  have hproper := hpSize.trans_le ((Nat.add_le_add_left (Nat.pow_le_pow_left hQ 2) 1).trans
    (seed_le_familySeq q hq1 (2*k)))
  refine ⟨hp₁.trans hproper, ?_⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega

theorem progression_composite {q : ℕ} (hq : q ≡ publishedQ [MOD publishedCoverProduct])
    (n : ℕ) : (familySeq q n).Composite := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [show n = 2*(n/2) by omega]
    exact progression_even_composite hq _
  · rw [show n = 2*(n/2)+1 by omega]
    exact familySeq_odd _ ((by decide : 2 ≤ publishedQ).trans (publishedQ_le_parameter hq)) _

end Erdos276Families

-- Tails
/- # Finite and cofinite Fibonacci reductions for Erdős problem 276 -/

namespace E276Tail

open Erdos276

private def step (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun x := (x.2, x.1+x.2)
  invFun x := (x.2-x.1,x.1)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private theorem states {a : ℕ → ℕ} (h : IsLucasSequence a) (m j n : ℕ) :
    (step m ^ n) ((a j : ZMod m), (a (j+1) : ZMod m)) =
      ((a (j+n) : ZMod m),(a (j+n+1) : ZMod m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (_,_) = (_, _)
    have eq := h (j+n)
    simp only [Nat.add_assoc] at eq ⊢
    rw [eq, Nat.cast_add]
    simp only [add_comm (a (j + n) : ZMod m)]

/-- A single positive period works for every starting point and every such recurrence. -/
theorem common_period (m : ℕ) (hm : 0 < m) : ∃ P > 0, ∀ (a : ℕ→ℕ), IsLucasSequence a →
    ∀ j t, a (j+P*t) ≡ a j [MOD m] := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨P,hP,e⟩ := (isOfFinOrder_of_finite (step m)).exists_pow_eq_one
  refine ⟨P,hP,?_⟩
  intro a ha j t
  have h := congrArg Prod.fst (states ha m j (P*t))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [pow_mul,e,one_pow,Equiv.Perm.one_apply] using h.symm

end E276Tail

-- FamilyPeriod
namespace Erdos276Families

/-- For any index congruent to 5 modulo this period, every parameter in
the progression gives a term avoiding all thirty covering primes. -/
theorem published_safe_period :
    ∃ L > 0, ∀ q, q ≡ publishedQ [MOD publishedCoverProduct] →
      ∀ n ≥ 5, n ≡ 5 [MOD L] → (familySeq q n).Coprime publishedCoverProduct := by
  obtain ⟨L,hL,per⟩ := E276Tail.common_period publishedCoverProduct (by decide)
  refine ⟨L,hL,?_⟩
  intro q hq n hn he
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hn).mp he.symm
  have eq : n = 5 + L*t := by omega
  have h := (familySeq_congr hq n).trans (eq ▸ per (familySeq publishedQ) (familySeq_rec _) 5 t)
  rw [familySeq_fifth] at h
  exact h.gcd_eq.trans (by decide : (fifth publishedQ).gcd publishedCoverProduct = 1)

theorem published_safe_shadow_period :
    ∃ L > 0, ∀ u : ℕ, 0 < u → u ≡ 1 [MOD L] →
      (familySeq publishedQ (3 + 2*u)).Coprime publishedCoverProduct := by
  obtain ⟨L,hL,safe⟩ := published_safe_period
  exact ⟨L,hL,fun u hu h => safe _ Nat.ModEq.rfl _ (by omega) ((h.mul_left 2).add_left 3)⟩

end Erdos276Families

-- FibSubsequence
namespace Erdos276Families

/-- A single congruence class contains increasing pairwise coprime indices.
After doubling these indices, their Fibonacci numbers are still pairwise coprime
because the common index divisor becomes 2 and F₂ = 1. -/
theorem fib_even_subsequence (L : ℕ) (hL : 0 < L) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 1 < s n ∧ s n ≡ 1 [MOD L]) ∧
      Pairwise (fun i j => (s i).Coprime (s j)) ∧
      Pairwise (fun i j => (Nat.fib (2 * s i)).Coprime (Nat.fib (2 * s j))) := by
  let good := fun x : ℕ => 1 < x ∧ x ≡ 1 [MOD L]
  let rel := fun x y : ℕ => x < y ∧ x.Coprime y
  have extend (S : Finset ℕ) (hs : ∀ x ∈ S, good x) : ∃ y, good y ∧ ∀ x ∈ S, rel x y := by
    let M := ∏ x ∈ S, x
    let t := S.sup id + 1
    let y := (L * M) * t + 1
    have hM : 0 < M := Finset.prod_pos (fun x hx => Nat.zero_lt_of_lt (hs x hx).1)
    have hProd : 0 < L * M := Nat.mul_pos hL hM
    have hbound : t ≤ (L * M) * t := Nat.le_mul_of_pos_left t hProd
    have hmod : y ≡ 1 [MOD L*M] := Nat.ModEq.modulus_mul_add
    refine ⟨y, ⟨?_, hmod.of_mul_right M⟩, ?_⟩
    · dsimp [y, t] at *
      omega
    · intro x hx
      have hmax : x ≤ S.sup id := Finset.le_sup (f := id) hx
      have hxM : x ∣ M := Finset.dvd_prod_of_mem (fun k => k) hx
      have hxy : y ≡ 1 [MOD x] := (hmod.of_mul_left L).of_dvd hxM
      refine ⟨?_, Nat.Coprime.symm (hxy.gcd_eq.trans (Nat.gcd_one_left x))⟩
      dsimp [y, t] at *
      omega
  obtain ⟨s, hs, hr⟩ := exists_seq_of_forall_finset_exists good rel extend
  have hcop : Pairwise (fun i j => (s i).Coprime (s j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hr i j h).2
    · exact (hr j i h).2.symm
  refine ⟨s, fun i j h => (hr i j h).1, hs, hcop, ?_⟩
  intro i j hij
  change (Nat.fib (2 * s i)).gcd (Nat.fib (2 * s j)) = 1
  rw [← Nat.fib_gcd, Nat.gcd_mul_left, (hcop hij).gcd_eq_one, Nat.mul_one, Nat.fib_two]

end Erdos276Families

-- SimultaneousEscape
/- # Simultaneous avoidance by a finite collection of terms in one sequence -/

namespace Erdos276Families

/-- Impose q ≡ -1 at all primes of D outside P, with arbitrary prescribed base class mod P. -/
private theorem parameter_minus_one {P : ℕ} (hP : 0 < P) (Q D B : ℕ) (hD : D ≠ 0) :
    ∃ q ≥ B, q ≡ Q [MOD P] ∧ ∀ p, p.Prime → p ∣ D → ¬p ∣ P → p ∣ q+1 := by
  let S := D.primeFactors.filter (fun p => ¬p ∣ P)
  let M := ∏ p ∈ S, p
  have hM : 0 < M := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp hp).1).pos)
  have hPM : P.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hpm, hpP⟩ := Finset.mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hpm).coprime_iff_not_dvd.mpr hpP).symm
  obtain ⟨r,hrP,hrM⟩ := Nat.chineseRemainder hPM Q (M-1)
  let q := (P*M)*B + r
  have hq : q ≡ r [MOD P*M] := Nat.ModEq.modulus_mul_add
  have hplus : M ∣ q+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      q+1 ≡ (M-1)+1 [MOD M] := ((hq.of_mul_left P).trans hrM).add_right 1
      _ = M := by omega
      _ ≡ 0 [MOD M] := (dvd_refl M).modEq_zero_nat
  have hB : B ≤ q := by
    have hpos : 1 ≤ P*M := Nat.mul_pos hP hM
    have := Nat.mul_le_mul_right B hpos
    dsimp [q]
    omega
  refine ⟨q,hB,(hq.of_mul_right M).trans hrP,?_⟩
  intro p pp hpD hpP
  have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,hpD,hD⟩, hpP⟩
  exact (Finset.dvd_prod_of_mem (fun i => i) hmem).trans hplus

/-- At q ≡ −1 mod p, the sequence from absolute index 3 is the Fibonacci sequence mod p. -/
theorem minus_one_fibonacci {q p : ℕ} (h : p ∣ q+1) (t : ℕ) :
    familySeq q (3+t) ≡ Nat.fib t [MOD p] := by
  have hz := (ZMod.natCast_eq_zero_iff (q+1) p).mpr h
  push_cast at hz
  have hq : (q : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hz
  induction t using Nat.twoStepInduction with
  | zero =>
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h₀ : familySeq q 3 = 2*(2*q+q^2)+(1+q^2) := by
      rw [show 3 = 1+2 by decide, familySeq_rec, familySeq_rec]
      change (2*q+q^2+(1+q^2))+(2*q+q^2) = _
      ring
    rw [show 3+0 = 3 by decide, h₀, Nat.fib_zero]
    push_cast
    rw [hq]
    ring
  | one =>
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h₁ : familySeq q 4 = 3*(2*q+q^2)+2*(1+q^2) := by
      change ((2*q+q^2+(1+q^2))+(2*q+q^2))+(2*q+q^2+(1+q^2)) = _
      ring
    rw [show 3+1 = 4 by decide, h₁, Nat.fib_one]
    push_cast
    rw [hq]
    ring
  | more t h₀ h₁ =>
    change familySeq q ((3+t)+2) ≡ Nat.fib (t+2) [MOD p]
    rw [familySeq_rec, Nat.fib_add_two, add_comm (Nat.fib t)]
    exact h₁.add h₀

/-- For each finite prefix of these indices, there is one parameter for which the indexed terms
are pairwise coprime. Possible common prime divisors are confined to fixed Fibonacci gaps. -/
theorem simultaneous_escape (s : ℕ → ℕ) (hs : StrictMono s)
    (hshadow : Pairwise (fun i j => (Nat.fib (s i)).Coprime (Nat.fib (s j))))
    (hbase : ∀ i, (familySeq publishedQ (3+s i)).Coprime publishedCoverProduct)
    (k B : ℕ) :
    ∃ q ≥ B, q ≡ publishedQ [MOD publishedCoverProduct] ∧
      Pairwise (fun i j : Fin k => (familySeq q (3+s i.val)).Coprime
        (familySeq q (3+s j.val))) := by
  let gap (i j : Fin k) := if i < j then Nat.fib (s j.val-s i.val) else 1
  let D := ∏ i, ∏ j, gap i j
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    dsimp [gap]
    split_ifs with hij
    · exact Nat.fib_pos.mpr (Nat.sub_pos_of_lt (hs hij))
    · decide
  obtain ⟨q,hB,hq,houtside⟩ := parameter_minus_one (P := publishedCoverProduct) (by decide)
    publishedQ D B hD.ne'
  have hc := coprime_seeds_progression hq
  have ordered (i j : Fin k) (hij : i < j) :
      (familySeq q (3+s i.val)).Coprime (familySeq q (3+s j.val)) := by
    apply Nat.coprime_of_dvd
    intro p pp hpi hpj
    by_cases hpP : p ∣ publishedCoverProduct
    · have hi := ((familySeq_congr hq (3+s i.val)).dvd_iff hpP).mp hpi
      exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt hi hpP) (hbase i.val)
    · have hi_lt : s i.val < s j.val := hs hij
      have hpLater : p ∣ familySeq q (3+s i.val+(s j.val-s i.val)) := by
        simpa only [show 3+s i.val+(s j.val-s i.val) = 3+s j.val by omega] using hpj
      have hpFib := (Erdos276Bounds.prime_hits_at_fibonacci_gaps (familySeq_rec q) hc pp hpi _).mp hpLater
      have hpGap : p ∣ gap i j := by simpa only [gap, if_pos hij] using hpFib
      have hiD : (∏ z : Fin k, gap i z) ∣ D :=
        Finset.dvd_prod_of_mem (fun b : Fin k => ∏ z, gap b z) (Finset.mem_univ i)
      have hpD := hpGap.trans ((Finset.dvd_prod_of_mem (fun b => gap i b)
        (Finset.mem_univ j)).trans hiD)
      have hminus := houtside p pp hpD hpP
      have hi := ((minus_one_fibonacci hminus (s i.val)).dvd_iff (dvd_refl p)).mp hpi
      have hj := ((minus_one_fibonacci hminus (s j.val)).dvd_iff (dvd_refl p)).mp hpj
      exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt hi hj) (hshadow (Nat.ne_of_lt hij))
  refine ⟨q,hB,hq,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h|h
  · exact ordered i j h
  · exact (ordered j i h).symm

end Erdos276Families
-- Pigeonhole
namespace Erdos276Families

/-- Fewer positive nonunits than pairwise coprime values leave one of the values untouched. -/
theorem pairwise_coprime_avoid_small_set {k : ℕ} (v : Fin k → ℕ)
    (hv : Pairwise (fun i j => (v i).Coprime (v j)))
    (S : Finset ℕ) (hS : S.card < k) (hunit : ∀ p ∈ S, 1 < p) :
    ∃ i, ∀ p ∈ S, ¬ p ∣ v i := by
  classical
  by_contra! h
  choose f hf hdiv using h
  let F : Fin k → S := fun i => ⟨f i, hf i⟩
  have hF : Function.Injective F := by
    intro i j heq
    by_contra hij
    have heq' : f i = f j := congrArg Subtype.val heq
    exact (Nat.not_coprime_of_dvd_of_dvd (hunit _ (hf i)) (hdiv i) (heq' ▸ hdiv j)) (hv hij)
  have hcard := Fintype.card_le_of_injective F hF
  exact hS.not_ge (by simpa using hcard)

end Erdos276Families

-- UnboundedCover
/- # Unbounded finite coprimality within individual all-composite recurrences

For each fixed finite length we choose one Ismailescu–Son parameter. The
chosen indices themselves can be taken from one common increasing sequence.
-/

namespace Erdos276Families

/-- The same list of indices works for all lengths. Each finite prefix has
a single all-composite recurrence whose values at those indices are pairwise coprime. -/
theorem fixed_indices_arbitrary_coprime_prefixes :
    ∃ I : ℕ → ℕ, StrictMono I ∧ ∀ k B : ℕ,
      ∃ q ≥ B, q ≡ publishedQ [MOD publishedCoverProduct] ∧
        Erdos276.IsLucasSequence (familySeq q) ∧
        (familySeq q 0).Coprime (familySeq q 1) ∧
        (∀ n, (familySeq q n).Composite) ∧
        Pairwise (fun i j : Fin k => (familySeq q (I i.val)).Coprime (familySeq q (I j.val))) := by
  obtain ⟨L,hL,hsafe⟩ := published_safe_shadow_period
  obtain ⟨u,hu,hclass,_,hfib⟩ := fib_even_subsequence L hL
  let s := fun i => 2 * u i
  have hs : StrictMono s := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (hu hij) (by decide)
  have hbase : ∀ i, (familySeq publishedQ (3+s i)).Coprime publishedCoverProduct :=
    fun i => hsafe _ (by have := (hclass i).1; omega) (hclass i).2
  refine ⟨fun i => 3+s i, fun i j hij => Nat.add_lt_add_left (hs hij) 3, ?_⟩
  intro k B
  obtain ⟨q,hB,hq,hcop⟩ := simultaneous_escape s hs hfib hbase k B
  exact ⟨q,hB,hq,familySeq_rec q,coprime_seeds_progression hq,progression_composite hq,hcop⟩

/-- For each k one recurrence defeats *every* covering set of at most k primes.
The witnessing recurrence may depend on k and can have arbitrarily large parameter. -/
theorem no_uniform_prime_cover (k B : ℕ) :
    ∃ q ≥ B, q ≡ publishedQ [MOD publishedCoverProduct] ∧
      Erdos276.IsLucasSequence (familySeq q) ∧
      (familySeq q 0).Coprime (familySeq q 1) ∧
      (∀ n, (familySeq q n).Composite) ∧
      ∀ S : Finset ℕ, S.card ≤ k → (∀ p ∈ S, p.Prime) →
        ∃ n, ∀ p ∈ S, ¬p ∣ familySeq q n := by
  obtain ⟨I,_,hI⟩ := fixed_indices_arbitrary_coprime_prefixes
  obtain ⟨q,hB,hq,ha,hc,hcomp,hpair⟩ := hI (k+1) B
  refine ⟨q,hB,hq,ha,hc,hcomp,?_⟩
  intro S hS hPrime
  obtain ⟨i,hi⟩ := pairwise_coprime_avoid_small_set
    (fun i : Fin (k+1) => familySeq q (I i.val)) hpair S (by omega)
    (fun p hp => (hPrime p hp).one_lt)
  exact ⟨I i.val,hi⟩

/-- The bounded-prime-factor analogue of the open problem, in its gcd formulation.
There is no bound on the numeric value or prime-power exponents of m. -/
theorem bounded_distinct_prime_factors (k B : ℕ) :
    ∃ q ≥ B, q ≡ publishedQ [MOD publishedCoverProduct] ∧
      Erdos276.IsLucasSequence (familySeq q) ∧
      (familySeq q 0).Coprime (familySeq q 1) ∧
      (∀ n, (familySeq q n).Composite) ∧
      ∀ m > 1, m.primeFactors.card ≤ k →
        ∃ n, Nat.gcd m (familySeq q n) = 1 := by
  obtain ⟨q,hB,hq,ha,hc,hcomp,havoid⟩ := no_uniform_prime_cover k B
  refine ⟨q,hB,hq,ha,hc,hcomp,?_⟩
  intro m hm hsize
  obtain ⟨n,hn⟩ := havoid m.primeFactors hsize (fun _ => Nat.prime_of_mem_primeFactors)
  refine ⟨n, Nat.coprime_of_dvd ?_⟩
  intro p hprime hpm
  exact hn p (Nat.mem_primeFactors.mpr ⟨hprime,hpm,by omega⟩)

end Erdos276Families

theorem OMA.solution : OMA.R_Erdos276_erdos_276_R2.H1 := by
  intro k
  obtain ⟨q, _, _, ha, _, hc, havoid⟩ :=
    Erdos276Families.bounded_distinct_prime_factors k 0
  exact ⟨_, ha, hc, havoid⟩
