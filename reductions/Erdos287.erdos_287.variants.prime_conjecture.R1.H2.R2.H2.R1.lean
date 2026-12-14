import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-
A lower Rosser sieve for Cunningham pairs of the second kind.
Credit: @Eloitor

Sieve m = 12k+1 over primes q = 6k+1 with N ≤ m and q ≤ N.
For a decreasing list of distinct primes, retain the term if every
even prefix has product times the square of its last prime at most
N^(9/10). The sifting primes are between 5 and (2N)^(1/3).
The parity weight 1 - λ(m) kills all surviving composites, including
squares. The estimates below concern an Euler sum and two averages
over moduli. Neither distribution estimate assumes primality of m.
-/

open Filter Finset ArithmeticFunction
open scoped symmDiff

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R1

/-- Numerical main term of the lower linear sieve, with limiting sieve parameter 2.7. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let P := (Icc 4 (2*N)).filter fun p => p.Prime ∧ p^3 ≤ 2*N
    let W := P.powerset.filter fun s => ∀ p ∈ s,
      Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ N^9
    3 ≤ Real.log N * ∑ s ∈ W, (-1 : ℝ)^s.card / Nat.totient (∏ p ∈ s, p)

/-- A fixed-residue distribution estimate. The prime interval has length
N/2 and the progression has modulus 6d, with φ(6d) = 2φ(d). -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let Q := (range (N+1)).filter fun k =>
      (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N
    let D := (Icc 1 N).filter fun d => d^10 ≤ N^9 ∧ ∀ p ∈ d.primeFactors, 3 < p
    (∑ d ∈ D, |(∑ k ∈ Q.filter (fun k => d ∣ 12*k+1), Real.log (6*k+1 : ℕ)) -
      (N : ℝ) / 4 / Nat.totient d|) * Real.log N ≤ (N : ℝ) / 24

/-- Cancellation of the Liouville twist in the same progressions. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let Q := (range (N+1)).filter fun k =>
      (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N
    let D := (Icc 1 N).filter fun d => d^10 ≤ N^9 ∧ ∀ p ∈ d.primeFactors, 3 < p
    (∑ d ∈ D, |∑ k ∈ Q.filter (fun k => d ∣ 12*k+1),
      Real.log (6*k+1 : ℕ) * (liouville (12*k+1) : ℝ)|) * Real.log N ≤ (N : ℝ) / 24

/-- Pair each even subset with an odd subset by toggling the smallest
available prime. Adding a new last prime to an even prefix introduces
no new even prefix. -/
lemma rosser_nonpos (P : Finset ℕ) (B m a : ℕ) (ha : a ∈ P)
    (ham : a ∈ m.primeFactors) (hle : ∀ p ∈ m.primeFactors, a ≤ p) :
    let W := P.powerset.filter fun s => ∀ p ∈ s,
      Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ B
    ∑ s ∈ W.filter (· ⊆ m.primeFactors), (-1 : ℝ)^s.card ≤ 0 := by
  intro W
  let T := W.filter (· ⊆ m.primeFactors)
  have toggle (s : Finset ℕ) (hs : s ∈ T) (he : Even s.card) :
      s ∆ {a} ∈ T ∧ ¬Even (s ∆ {a}).card := by
    obtain ⟨hw, hm⟩ := mem_filter.mp hs
    obtain ⟨hp, hb⟩ := mem_filter.mp hw
    have hP := mem_powerset.mp hp
    by_cases h : a ∈ s
    · have eq : s ∆ {a} = s.erase a := by
        ext p
        by_cases e : p = a <;> simp [mem_symmDiff, e, h, and_comm]
      rw [eq]
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        ((erase_subset _ _).trans hP), ?_⟩, (erase_subset _ _).trans hm⟩, ?_⟩
      · intro p hps
        obtain ⟨hne, hs'⟩ := mem_erase.mp hps
        have hlt : a < p := lt_of_le_of_ne (hle p (hm hs')) (Ne.symm hne)
        rw [filter_erase, erase_eq_of_notMem (by simp [hlt.not_ge])]
        exact hb p hs'
      · rwa [← card_erase_add_one h, Nat.even_add_one] at he
    · have eq : s ∆ {a} = insert a s := by
        ext p
        by_cases e : p = a <;> simp [mem_symmDiff, e, h]
      rw [eq]
      refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset ha hP), ?_⟩, insert_subset ham hm⟩, by simp [h, Nat.even_add_one, he]⟩
      intro p hps
      rcases mem_insert.mp hps with rfl | hs'
      · have hall : (insert p s).filter (p ≤ ·) = insert p s := by
          exact filter_true_of_mem fun r hr => hle r ((insert_subset ham hm) hr)
        simp [hall, h, Nat.even_add_one, he]
      · have hlt : a < p := lt_of_le_of_ne (hle p (hm hs')) (by rintro rfl; contradiction)
        rw [filter_insert, if_neg hlt.not_ge]
        exact hb p hs'
  have hc : (T.filter fun s => Even s.card).card ≤ (T.filter fun s => ¬Even s.card).card :=
    card_le_card_of_injOn (fun s => s ∆ {a})
      (fun s hs => mem_filter.mpr (toggle s (mem_filter.mp hs).1 (mem_filter.mp hs).2))
      (symmDiff_left_injective _).injOn
  change ∑ s ∈ T, (-1 : ℝ)^s.card ≤ 0
  rw [← sum_filter_add_sum_filter_not T (fun s => Even s.card)]
  have heq : ∀ s ∈ T.filter (fun s => Even s.card), (-1 : ℝ)^s.card = 1 :=
    fun s hs => (mem_filter.mp hs).2.neg_one_pow
  have hoq : ∀ s ∈ T.filter (fun s => ¬Even s.card), (-1 : ℝ)^s.card = -1 :=
    fun s hs => (Nat.not_even_iff_odd.mp (mem_filter.mp hs).2).neg_one_pow
  rw [sum_congr rfl heq, sum_congr rfl hoq, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc' : ((T.filter fun s => Even s.card).card : ℝ) ≤
      (T.filter fun s => ¬Even s.card).card := by exact_mod_cast hc
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

lemma rough_parity {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3) :
    (1 : ℝ) - liouville m = if m.Prime then 2 else 0 := by
  by_cases hp : m.Prime
  · norm_num [hp, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  obtain ⟨s, hs, _, he⟩ := semiprime_of_rough_composite hm hp hr
  have ht := Nat.minFac_prime (show m ≠ 1 by omega)
  rw [if_neg hp, he, liouville_apply_mul, liouville_apply hs.ne_zero,
    liouville_apply ht.ne_zero, cardFactors_apply_prime hs, cardFactors_apply_prime ht]
  norm_num

lemma parity_nonneg {m : ℕ} (hm : m ≠ 0) : 0 ≤ (1 : ℝ) - liouville m := by
  rw [liouville_apply hm]
  push_cast
  exact sub_nonneg.mpr ((le_abs_self _).trans (abs_neg_one_pow _).le)

/-- The last even prefix controls the whole product, since at most one
smaller prime follows it. -/
lemma support {s : Finset ℕ} {N : ℕ} (hN : 4 ≤ N)
    (hs : ∀ p ∈ s, 3 < p ∧ p^3 ≤ 2*N)
    (hb : ∀ p ∈ s,
      Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ N^9) :
    (∏ p ∈ s, p)^10 ≤ N^9 := by
  rcases s.eq_empty_or_nonempty with h | h
  · have hn : 0 < N := by omega
    simpa [h] using (one_le_pow₀ (show 1 ≤ N from hn) : 1 ≤ N^9)
  let a := s.min' h
  have ha : a ∈ s := min'_mem s h
  have hmin : ∀ r ∈ s, a ≤ r := fun r hr => min'_le s r hr
  by_cases he : Even s.card
  · have ht := hb a ha
    rw [filter_true_of_mem hmin] at ht
    have ha1 : 1 ≤ a^2 := one_le_pow₀ (by have := (hs a ha).1; omega)
    exact le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ ha1) _) (ht he)
  let t := s.erase a
  have hprod : (∏ p ∈ t, p) * a = ∏ p ∈ s, p := prod_erase_mul s _ ha
  have hcard : t.card + 1 = s.card := card_erase_add_one ha
  have ht : Even t.card := by
    rw [← hcard, Nat.even_add_one] at he
    exact not_not.mp he
  rw [← hprod]
  rcases t.eq_empty_or_nonempty with ht0 | ht0
  · rw [ht0, prod_empty, one_mul]
    have ha3 := (hs a ha).2
    have h1 : a^3 ≤ N^2 := by nlinarith
    have h2 : a^10 ≤ (a^3)^4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by have := (hs a ha).1; omega) (by decide)
    exact h2.trans ((Nat.pow_le_pow_left h1 4).trans (by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by decide)))
  let b := t.min' ht0
  have hbt : b ∈ t := min'_mem _ _
  obtain ⟨hne, hbs⟩ := mem_erase.mp hbt
  have hab : a < b := lt_of_le_of_ne (hmin b hbs) (Ne.symm hne)
  have heq : s.filter (b ≤ ·) = t := by
    ext r
    simp only [t, mem_filter, mem_erase]
    exact ⟨fun ⟨h1,h2⟩ => ⟨by omega, h1⟩,
      fun ⟨h1,h2⟩ => ⟨h2, min'_le t r (mem_erase.mpr ⟨h1,h2⟩)⟩⟩
  have hlast := hb b hbs
  rw [heq] at hlast
  exact le_trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (hab.le.trans (le_self_pow₀ (by omega) (by decide)))) _) (hlast ht)

/-- The squarefree product map both preserves divisibility tests and
avoids counting the same progression error more than once. -/
lemma product_map {N : ℕ} (hN : 4 ≤ N) :
    let P := (Icc 4 (2*N)).filter fun p => p.Prime ∧ p^3 ≤ 2*N
    let W := P.powerset.filter fun s => ∀ p ∈ s,
      Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ N^9
    let D := (Icc 1 N).filter fun d => d^10 ≤ N^9 ∧ ∀ p ∈ d.primeFactors, 3 < p
    let f := fun s : Finset ℕ => ∏ p ∈ s, p
    Set.InjOn f ↑W ∧ W.image f ⊆ D ∧
      ∀ s ∈ W, ∀ m : ℕ, m ≠ 0 → (f s ∣ m ↔ s ⊆ m.primeFactors) := by
  intro P W D f
  have info (s : Finset ℕ) (hs : s ∈ W) (p : ℕ) (hp : p ∈ s) :
      3 < p ∧ p.Prime ∧ p^3 ≤ 2*N := by
    obtain ⟨hl, ht⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hs).1 hp)
    exact ⟨(mem_Icc.mp hl).1, ht⟩
  have fac (s : Finset ℕ) (hs : s ∈ W) : (f s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (info s hs p hp).2.1
  refine ⟨fun s hs t ht he => (fac s hs).symm.trans ((congrArg Nat.primeFactors he).trans
    (fac t ht)), ?_, ?_⟩
  · intro d hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    have hpos : 0 < f s := prod_pos fun p hp => (info s hs p hp).2.1.pos
    have hb : (f s)^10 ≤ N^9 :=
      support hN (fun p hp => ⟨(info s hs p hp).1, (info s hs p hp).2.2⟩) (mem_filter.mp hs).2
    have hle : f s ≤ N := by
      exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
        (hb.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hb, ?_⟩
    rw [fac s hs]
    exact fun p hp => (info s hs p hp).1
  · intro s hs m hm
    constructor
    · intro hd
      exact (fac s hs) ▸ Nat.primeFactors_mono hd hm
    · intro h
      exact (prod_dvd_prod_of_subset s m.primeFactors (fun p => p) h).trans
        (Nat.prod_primeFactors_dvd m)

/-- The signed sieve counts a prime with weight two, annihilates rough
semiprimes, and contributes at most zero on all other inputs. -/
lemma pointwise {N k : ℕ} (hN : 4 ≤ N) (hlo : N ≤ 12*k+1) (hhi : 6*k+1 ≤ N) :
    let P := (Icc 4 (2*N)).filter fun p => p.Prime ∧ p^3 ≤ 2*N
    let W := P.powerset.filter fun s => ∀ p ∈ s,
      Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ N^9
    let m := 12*k+1
    (∑ s ∈ W.filter (· ⊆ m.primeFactors), (-1 : ℝ)^s.card) *
        (1 - liouville m) ≤ if m.Prime then 2 else 0 := by
  intro P W m
  have hm : 1 < m := by dsimp [m]; omega
  have htop : m ≤ 2*N := by dsimp [m]; omega
  have ha := Nat.minFac_prime (show m ≠ 1 by omega)
  have had := Nat.minFac_dvd m
  have ha4 : 4 ≤ m.minFac := by
    have hh := ha.two_le
    have h2 : ¬2 ∣ m := by dsimp [m]; omega
    have h3 : ¬3 ∣ m := by dsimp [m]; omega
    have hn2 : m.minFac ≠ 2 := fun e => h2 (e ▸ had)
    have hn3 : m.minFac ≠ 3 := fun e => h3 (e ▸ had)
    omega
  have hle (p : ℕ) (hp : p ∈ m.primeFactors) : m.minFac ≤ p :=
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp)
  by_cases h : 2*N < m.minFac ^ 3
  · have eq : W.filter (· ⊆ m.primeFactors) = {∅} := by
      ext s
      rw [mem_singleton]
      constructor
      · intro hs
        obtain ⟨hw,hd⟩ := mem_filter.mp hs
        apply eq_empty_of_forall_notMem
        intro p hp
        have hP := mem_powerset.mp (mem_filter.mp hw).1 hp
        exact h.not_ge ((Nat.pow_le_pow_left (hle p (hd hp)) 3).trans (mem_filter.mp hP).2.2)
      · rintro rfl
        simp [W]
    rw [eq, sum_singleton, card_empty, pow_zero, one_mul, rough_parity hm (htop.trans_lt h)]
  · have hp : m.minFac ∈ P := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨ha4, (Nat.le_of_dvd (by omega) had).trans htop⟩, ha, le_of_not_gt h⟩
    have hu := rosser_nonpos P (N^9) m m.minFac hp (ha.mem_primeFactors had (by omega)) hle
    exact (mul_nonpos_of_nonpos_of_nonneg hu (parity_nonneg (by omega : m ≠ 0))).trans
      (by split <;> norm_num)

/-- A signed sum loses at most the total absolute error on the moduli. -/
lemma distribution_bound (W : Finset (Finset ℕ)) (D : Finset ℕ) (f : Finset ℕ → ℕ)
    (hi : Set.InjOn f ↑W) (hs : W.image f ⊆ D) (A B M : ℕ → ℝ) :
    (∑ s ∈ W, (-1 : ℝ)^s.card * M (f s)) - (∑ d ∈ D, |A d - M d|) - (∑ d ∈ D, |B d|) ≤
      ∑ s ∈ W, (-1 : ℝ)^s.card * (A (f s) - B (f s)) := by
  have bound (g : ℕ → ℝ) : ∑ s ∈ W, |g (f s)| ≤ ∑ d ∈ D, |g d| := by
    rw [← sum_image (f := fun d => |g d|) hi]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  refine le_trans (sub_le_sub (sub_le_sub_left (bound fun d => A d - M d) _)
    (bound B)) ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  have hx := neg_abs_le ((-1 : ℝ)^s.card * (A (f s) - M (f s)))
  have hy := le_abs_self ((-1 : ℝ)^s.card * B (f s))
  rw [abs_mul, abs_neg_one_pow, one_mul] at hx hy
  linarith only [hx, hy]

lemma interchange (W : Finset (Finset ℕ)) (Q : Finset ℕ) (f : Finset ℕ → ℕ)
    (hf : ∀ s ∈ W, ∀ m : ℕ, m ≠ 0 → (f s ∣ m ↔ s ⊆ m.primeFactors))
    (L V : ℕ → ℝ) :
    (∑ s ∈ W, (-1 : ℝ)^s.card *
      ((∑ k ∈ Q.filter (fun k => f s ∣ 12*k+1), L k) -
       (∑ k ∈ Q.filter (fun k => f s ∣ 12*k+1), L k * V k))) =
    ∑ k ∈ Q, (∑ s ∈ W.filter (· ⊆ (12*k+1).primeFactors), (-1 : ℝ)^s.card) *
      (1 - V k) * L k := by
  simp_rw [← sum_sub_distrib, mul_sum, sum_filter, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro s hs
  simp only [hf s hs (12*k+1) (by omega)]
  split <;> ring

lemma combine (N L U E F C : ℝ) (hn : 0 ≤ N) (hl : 0 ≤ L)
    (hm : 3 ≤ L * U) (he : E * L ≤ N / 24) (hf : F * L ≤ N / 24)
    (h : N / 4 * U - E - F ≤ C * (2 * L)) : N / 3 ≤ C * L^2 := by
  have ha := mul_le_mul_of_nonneg_left hm hn
  have hb := mul_le_mul_of_nonneg_right h hl
  linarith only [ha, hb, he, hf]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2.H2
  filter_upwards [h1, h2, h3, eventually_ge_atTop (4 : ℕ)] with N hm he hf hN
  let P := (Icc 4 (2*N)).filter fun p => p.Prime ∧ p^3 ≤ 2*N
  let W := P.powerset.filter fun s => ∀ p ∈ s,
    Even (s.filter (p ≤ ·)).card → ((∏ r ∈ s.filter (p ≤ ·), r) * p^2)^10 ≤ N^9
  let Q := (range (N+1)).filter fun k =>
    (6*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N
  let D := (Icc 1 N).filter fun d => d^10 ≤ N^9 ∧ ∀ p ∈ d.primeFactors, 3 < p
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  let L := fun k : ℕ => Real.log (6*k+1 : ℕ)
  let V := fun k : ℕ => (liouville (12*k+1) : ℝ)
  let A := fun d : ℕ => ∑ k ∈ Q.filter (fun k => d ∣ 12*k+1), L k
  let B := fun d : ℕ => ∑ k ∈ Q.filter (fun k => d ∣ 12*k+1), L k * V k
  let M := fun d : ℕ => (N : ℝ) / 4 / Nat.totient d
  let G := Q.filter (fun k => (12*k+1).Prime)
  have heq : G = (range (N+1)).filter (fun k =>
      (6*k+1).Prime ∧ (12*k+1).Prime ∧ N ≤ 12*k+1 ∧ 6*k+1 ≤ N) := by
    ext k
    simp only [G, Q, mem_filter]
    tauto
  rw [← heq]
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  refine combine N (Real.log N) (∑ s ∈ W, (-1 : ℝ)^s.card / Nat.totient (f s))
    (∑ d ∈ D, |A d - M d|) (∑ d ∈ D, |B d|) G.card (by positivity) hlog hm he hf ?_
  obtain ⟨hi, hs, hd⟩ := product_map hN
  have hmain : (N : ℝ) / 4 * (∑ s ∈ W, (-1 : ℝ)^s.card / Nat.totient (f s)) =
      ∑ s ∈ W, (-1 : ℝ)^s.card * M (f s) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    dsimp [M]
    ring
  rw [hmain]
  refine (distribution_bound W D f hi hs A B M).trans ?_
  dsimp only [A, B]
  rw [interchange W Q f hd L V]
  have hcard : (G.card : ℝ) * (2 * Real.log N) =
      ∑ k ∈ Q, if (12*k+1).Prime then 2 * Real.log N else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hcard]
  apply sum_le_sum
  intro k hk
  obtain ⟨_, hlo, hhi⟩ := (mem_filter.mp hk).2
  have hl : 0 ≤ L k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 6*k+1 by omega))
  have hu : L k ≤ Real.log N :=
    Real.log_le_log (by positivity) (by exact_mod_cast hhi)
  refine (mul_le_mul_of_nonneg_right (pointwise hN hlo hhi) hl).trans ?_
  split
  · exact mul_le_mul_of_nonneg_left hu (by norm_num)
  · simp

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R2_H2_R1
