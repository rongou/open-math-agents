import OMAReductions.R_oeis_a085044_R1_H1_R1_H3_R1

-- Reduction oeis-a085044.R1.H1.R1.H3.R1.H2.R1 of step oeis-a085044.R1.H1.R1.H3.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1

/-!
## A085044 for twice an odd number

Write τ for the number of positive divisors. There are two independent
arguments here.

* Unconditionally, the parent pair lemma forces every exception to be
  divisible by one prime from each of 256 disjoint pairs (q, 2q-1).
  The lemmas finite_range and rare_exceptions give a lower bound for
  the first possible exception and a uniform bound on their count.
* For n = 2h, h odd, 3 ∣ h, the nonsquare case reduces to a special case
  of the published sieve theorem below. The progression argument uses
  the three positions in the R3 reduction of oeis-a085044. Here we also
  construct their primitive linear forms by CRT. If τ(h) = 2s, assign
  odd parts with divisor counts 4(s+3), 4(s+2), 4(2s+3). Any two hits
  suffice. For square h the desired difference is 2 modulo 4, so
  this argument does not handle it. The finite argument applies again
  to the square root, yielding the much smaller residual family H2.

The prime pairs in the numerical certificate are sorted by q. All q
lie in (25000, 50000], and all 2q-1 are larger than 50000. The primality
tests and the count are checked in Lean.
-/

/-- Restricted two-out-of-three sieve. The three primitive forms have slopes
divisible by six. Their roots are distinct because after multiplying the
forms by A, 2B, C respectively they have common slope and distinct constants.
They are admissible at 2 and 3 by primitivity, and at larger primes by
root counting. Theorem 1 of arXiv:2003.03661 suffices, using two distinct
prime factors greater than 6ABC for each successful form. -/
def H1 : Prop :=
  ∀ A B C x y z h : ℕ, 0 < A → 0 < B → 0 < C → 0 < h →
    A*x+h = 2*B*y → 2*B*y+h = C*z →
    (12*B*C).Coprime x → (6*A*C).Coprime y → (12*A*B).Coprime z →
    ∃ t : ℕ,
      let hit := fun D w : ℕ => D.Coprime w ∧ w.divisors.card = 4
      let u := x + 12*B*C*t
      let v := y + 6*A*C*t
      let w := z + 12*A*B*t
      (hit A u ∧ hit B v) ∨ (hit B v ∧ hit C w) ∨ (hit A u ∧ hit C w)

/-- Only twice an odd square survives. Each prime pair is obstructed,
and the root itself needs at least 256 different large prime factors. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → 3 ∣ s → 13 ∣ s → 37 ∣ s →
    256 ≤ (s.primeFactors.filter fun p => 25000 < p).card →
    25000^256 ≤ s →
    (∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 → q ∣ s ∨ p ∣ s) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → q ≠ r →
      p+2 = q*r → p ∣ s ∨ q ∣ s ∨ r ∣ s) →
    (∀ c : ℕ, 0 < c → (c+2).divisors.card = c.divisors.card+2 →
      ¬ (c*(c+2)).Coprime s) →
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2+k).divisors.card

/-- If every good pair is obstructed, every interval of possible dyadic
partners contributes distinct large prime factors. -/
lemma obstruction_count (n b : ℕ) (hn : n % 4 = 2) (hb : 2 ≤ b)
    (blocked : ∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 → q ∣ n ∨ p^2 ∣ n) :
    ((Finset.Ioc b (2*b)).filter fun q => q.Prime ∧ (2*q-1).Prime).card ≤
      (n.primeFactors.filter fun p => b < p).card := by
  let f (q : ℕ) := if q ∣ n then q else 2*q-1
  apply Finset.card_le_card_of_injOn f
  · intro q hq
    obtain ⟨hbq, hq', hp⟩ := Finset.mem_filter.mp hq
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hbq
    have d := blocked (2*q-1) q hp hq' (by omega) (by omega)
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors]
    unfold f
    split
    · exact ⟨⟨hq', by assumption, by omega⟩, lo⟩
    · rename_i h
      exact ⟨⟨hp, dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (d.resolve_left h),
        by omega⟩, by omega⟩
  · intro x hx y hy eq
    obtain ⟨lx, ux⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    obtain ⟨ly, uy⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    unfold f at eq
    split_ifs at eq <;> omega

/-- Count a certified pair, discarding the gap up to the next one. -/
lemma count_step {i k : ℕ} (q : ℕ)
    (h : i < q ∧ q ≤ 50000 ∧ q.Prime ∧ (2*q-1).Prime)
    (tail : k ≤ ((Finset.Ioc q 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card) :
    k+1 ≤ ((Finset.Ioc i 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  obtain ⟨hi, hu, hq, hp⟩ := h
  let S := (Finset.Ioc q 50000).filter fun r => r.Prime ∧ (2*r-1).Prime
  have hn : q ∉ S := fun h => (lt_irrefl q) (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
  have hs : insert q S ⊆ ((Finset.Ioc i 50000).filter fun r => r.Prime ∧ (2*r-1).Prime) := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi,hu⟩,hq,hp⟩, ?_⟩
    intro r hr
    obtain ⟨hr', pr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hjr, hrj⟩ := Finset.mem_Ioc.mp hr'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hrj⟩, pr⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn] at hc
  exact le_trans (Nat.succ_le_succ tail) hc

set_option maxHeartbeats 1600000 in
lemma block_240 :
    16 ≤ ((Finset.Ioc 44497 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 44647 (by norm_num) ?_
  refine count_step 44917 (by norm_num) ?_
  refine count_step 44959 (by norm_num) ?_
  refine count_step 45061 (by norm_num) ?_
  refine count_step 45541 (by norm_num) ?_
  refine count_step 45691 (by norm_num) ?_
  refine count_step 45697 (by norm_num) ?_
  refine count_step 45757 (by norm_num) ?_
  refine count_step 45979 (by norm_num) ?_
  refine count_step 46021 (by norm_num) ?_
  refine count_step 46279 (by norm_num) ?_
  refine count_step 46381 (by norm_num) ?_
  refine count_step 46411 (by norm_num) ?_
  refine count_step 46447 (by norm_num) ?_
  refine count_step 46471 (by norm_num) ?_
  refine count_step 46549 (by norm_num) ?_
  exact Nat.zero_le _

set_option maxHeartbeats 1600000 in
lemma block_224 :
    32 ≤ ((Finset.Ioc 43207 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 43591 (by norm_num) ?_
  refine count_step 43627 (by norm_num) ?_
  refine count_step 43669 (by norm_num) ?_
  refine count_step 43711 (by norm_num) ?_
  refine count_step 43717 (by norm_num) ?_
  refine count_step 43759 (by norm_num) ?_
  refine count_step 43777 (by norm_num) ?_
  refine count_step 43987 (by norm_num) ?_
  refine count_step 44059 (by norm_num) ?_
  refine count_step 44089 (by norm_num) ?_
  refine count_step 44119 (by norm_num) ?_
  refine count_step 44131 (by norm_num) ?_
  refine count_step 44257 (by norm_num) ?_
  refine count_step 44371 (by norm_num) ?_
  refine count_step 44449 (by norm_num) ?_
  refine count_step 44497 (by norm_num) ?_
  exact block_240

set_option maxHeartbeats 1600000 in
lemma block_208 :
    48 ≤ ((Finset.Ioc 41719 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 41809 (by norm_num) ?_
  refine count_step 41851 (by norm_num) ?_
  refine count_step 41887 (by norm_num) ?_
  refine count_step 42061 (by norm_num) ?_
  refine count_step 42157 (by norm_num) ?_
  refine count_step 42337 (by norm_num) ?_
  refine count_step 42349 (by norm_num) ?_
  refine count_step 42397 (by norm_num) ?_
  refine count_step 42457 (by norm_num) ?_
  refine count_step 42649 (by norm_num) ?_
  refine count_step 42667 (by norm_num) ?_
  refine count_step 42727 (by norm_num) ?_
  refine count_step 42859 (by norm_num) ?_
  refine count_step 42967 (by norm_num) ?_
  refine count_step 43177 (by norm_num) ?_
  refine count_step 43207 (by norm_num) ?_
  exact block_224

set_option maxHeartbeats 1600000 in
lemma block_192 :
    64 ≤ ((Finset.Ioc 40351 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 40357 (by norm_num) ?_
  refine count_step 40459 (by norm_num) ?_
  refine count_step 40507 (by norm_num) ?_
  refine count_step 40591 (by norm_num) ?_
  refine count_step 40759 (by norm_num) ?_
  refine count_step 40819 (by norm_num) ?_
  refine count_step 40927 (by norm_num) ?_
  refine count_step 41011 (by norm_num) ?_
  refine count_step 41077 (by norm_num) ?_
  refine count_step 41131 (by norm_num) ?_
  refine count_step 41281 (by norm_num) ?_
  refine count_step 41491 (by norm_num) ?_
  refine count_step 41539 (by norm_num) ?_
  refine count_step 41611 (by norm_num) ?_
  refine count_step 41617 (by norm_num) ?_
  refine count_step 41719 (by norm_num) ?_
  exact block_208

set_option maxHeartbeats 1600000 in
lemma block_176 :
    80 ≤ ((Finset.Ioc 39079 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 39097 (by norm_num) ?_
  refine count_step 39139 (by norm_num) ?_
  refine count_step 39439 (by norm_num) ?_
  refine count_step 39451 (by norm_num) ?_
  refine count_step 39667 (by norm_num) ?_
  refine count_step 39679 (by norm_num) ?_
  refine count_step 39769 (by norm_num) ?_
  refine count_step 39829 (by norm_num) ?_
  refine count_step 39847 (by norm_num) ?_
  refine count_step 39901 (by norm_num) ?_
  refine count_step 39937 (by norm_num) ?_
  refine count_step 40039 (by norm_num) ?_
  refine count_step 40087 (by norm_num) ?_
  refine count_step 40111 (by norm_num) ?_
  refine count_step 40237 (by norm_num) ?_
  refine count_step 40351 (by norm_num) ?_
  exact block_192

set_option maxHeartbeats 1600000 in
lemma block_160 :
    96 ≤ ((Finset.Ioc 37039 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 37159 (by norm_num) ?_
  refine count_step 37189 (by norm_num) ?_
  refine count_step 37357 (by norm_num) ?_
  refine count_step 37507 (by norm_num) ?_
  refine count_step 37567 (by norm_num) ?_
  refine count_step 37591 (by norm_num) ?_
  refine count_step 37861 (by norm_num) ?_
  refine count_step 37897 (by norm_num) ?_
  refine count_step 37957 (by norm_num) ?_
  refine count_step 38167 (by norm_num) ?_
  refine count_step 38281 (by norm_num) ?_
  refine count_step 38299 (by norm_num) ?_
  refine count_step 38377 (by norm_num) ?_
  refine count_step 38569 (by norm_num) ?_
  refine count_step 38821 (by norm_num) ?_
  refine count_step 39079 (by norm_num) ?_
  exact block_176

set_option maxHeartbeats 1600000 in
lemma block_144 :
    112 ≤ ((Finset.Ioc 35491 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 35617 (by norm_num) ?_
  refine count_step 35671 (by norm_num) ?_
  refine count_step 35677 (by norm_num) ?_
  refine count_step 35797 (by norm_num) ?_
  refine count_step 35911 (by norm_num) ?_
  refine count_step 36037 (by norm_num) ?_
  refine count_step 36241 (by norm_num) ?_
  refine count_step 36307 (by norm_num) ?_
  refine count_step 36451 (by norm_num) ?_
  refine count_step 36469 (by norm_num) ?_
  refine count_step 36571 (by norm_num) ?_
  refine count_step 36709 (by norm_num) ?_
  refine count_step 36739 (by norm_num) ?_
  refine count_step 36781 (by norm_num) ?_
  refine count_step 36847 (by norm_num) ?_
  refine count_step 37039 (by norm_num) ?_
  exact block_160

set_option maxHeartbeats 1600000 in
lemma block_128 :
    128 ≤ ((Finset.Ioc 34057 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 34141 (by norm_num) ?_
  refine count_step 34261 (by norm_num) ?_
  refine count_step 34369 (by norm_num) ?_
  refine count_step 34501 (by norm_num) ?_
  refine count_step 34537 (by norm_num) ?_
  refine count_step 34729 (by norm_num) ?_
  refine count_step 34747 (by norm_num) ?_
  refine count_step 34849 (by norm_num) ?_
  refine count_step 34939 (by norm_num) ?_
  refine count_step 35059 (by norm_num) ?_
  refine count_step 35089 (by norm_num) ?_
  refine count_step 35149 (by norm_num) ?_
  refine count_step 35251 (by norm_num) ?_
  refine count_step 35311 (by norm_num) ?_
  refine count_step 35461 (by norm_num) ?_
  refine count_step 35491 (by norm_num) ?_
  exact block_144

set_option maxHeartbeats 1600000 in
lemma block_112 :
    144 ≤ ((Finset.Ioc 32941 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 33151 (by norm_num) ?_
  refine count_step 33181 (by norm_num) ?_
  refine count_step 33301 (by norm_num) ?_
  refine count_step 33349 (by norm_num) ?_
  refine count_step 33427 (by norm_num) ?_
  refine count_step 33487 (by norm_num) ?_
  refine count_step 33529 (by norm_num) ?_
  refine count_step 33577 (by norm_num) ?_
  refine count_step 33637 (by norm_num) ?_
  refine count_step 33739 (by norm_num) ?_
  refine count_step 33769 (by norm_num) ?_
  refine count_step 33871 (by norm_num) ?_
  refine count_step 33889 (by norm_num) ?_
  refine count_step 33967 (by norm_num) ?_
  refine count_step 33997 (by norm_num) ?_
  refine count_step 34057 (by norm_num) ?_
  exact block_128

set_option maxHeartbeats 1600000 in
lemma block_96 :
    160 ≤ ((Finset.Ioc 31771 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 31849 (by norm_num) ?_
  refine count_step 31891 (by norm_num) ?_
  refine count_step 31957 (by norm_num) ?_
  refine count_step 32077 (by norm_num) ?_
  refine count_step 32119 (by norm_num) ?_
  refine count_step 32191 (by norm_num) ?_
  refine count_step 32257 (by norm_num) ?_
  refine count_step 32359 (by norm_num) ?_
  refine count_step 32587 (by norm_num) ?_
  refine count_step 32647 (by norm_num) ?_
  refine count_step 32707 (by norm_num) ?_
  refine count_step 32719 (by norm_num) ?_
  refine count_step 32749 (by norm_num) ?_
  refine count_step 32779 (by norm_num) ?_
  refine count_step 32839 (by norm_num) ?_
  refine count_step 32941 (by norm_num) ?_
  exact block_112

set_option maxHeartbeats 1600000 in
lemma block_80 :
    176 ≤ ((Finset.Ioc 30577 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 30631 (by norm_num) ?_
  refine count_step 30649 (by norm_num) ?_
  refine count_step 30781 (by norm_num) ?_
  refine count_step 30829 (by norm_num) ?_
  refine count_step 30841 (by norm_num) ?_
  refine count_step 30859 (by norm_num) ?_
  refine count_step 30931 (by norm_num) ?_
  refine count_step 31069 (by norm_num) ?_
  refine count_step 31237 (by norm_num) ?_
  refine count_step 31249 (by norm_num) ?_
  refine count_step 31267 (by norm_num) ?_
  refine count_step 31327 (by norm_num) ?_
  refine count_step 31387 (by norm_num) ?_
  refine count_step 31657 (by norm_num) ?_
  refine count_step 31699 (by norm_num) ?_
  refine count_step 31771 (by norm_num) ?_
  exact block_96

set_option maxHeartbeats 1600000 in
lemma block_64 :
    192 ≤ ((Finset.Ioc 29269 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 29287 (by norm_num) ?_
  refine count_step 29347 (by norm_num) ?_
  refine count_step 29527 (by norm_num) ?_
  refine count_step 29599 (by norm_num) ?_
  refine count_step 29611 (by norm_num) ?_
  refine count_step 29641 (by norm_num) ?_
  refine count_step 29671 (by norm_num) ?_
  refine count_step 29917 (by norm_num) ?_
  refine count_step 30109 (by norm_num) ?_
  refine count_step 30169 (by norm_num) ?_
  refine count_step 30187 (by norm_num) ?_
  refine count_step 30319 (by norm_num) ?_
  refine count_step 30367 (by norm_num) ?_
  refine count_step 30469 (by norm_num) ?_
  refine count_step 30529 (by norm_num) ?_
  refine count_step 30577 (by norm_num) ?_
  exact block_80

set_option maxHeartbeats 1600000 in
lemma block_48 :
    208 ≤ ((Finset.Ioc 28219 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 28351 (by norm_num) ?_
  refine count_step 28387 (by norm_num) ?_
  refine count_step 28411 (by norm_num) ?_
  refine count_step 28429 (by norm_num) ?_
  refine count_step 28447 (by norm_num) ?_
  refine count_step 28537 (by norm_num) ?_
  refine count_step 28549 (by norm_num) ?_
  refine count_step 28597 (by norm_num) ?_
  refine count_step 28621 (by norm_num) ?_
  refine count_step 28687 (by norm_num) ?_
  refine count_step 28729 (by norm_num) ?_
  refine count_step 28927 (by norm_num) ?_
  refine count_step 29077 (by norm_num) ?_
  refine count_step 29209 (by norm_num) ?_
  refine count_step 29221 (by norm_num) ?_
  refine count_step 29269 (by norm_num) ?_
  exact block_64

set_option maxHeartbeats 1600000 in
lemma block_32 :
    224 ≤ ((Finset.Ioc 27271 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 27337 (by norm_num) ?_
  refine count_step 27361 (by norm_num) ?_
  refine count_step 27487 (by norm_num) ?_
  refine count_step 27529 (by norm_num) ?_
  refine count_step 27691 (by norm_num) ?_
  refine count_step 27751 (by norm_num) ?_
  refine count_step 27817 (by norm_num) ?_
  refine count_step 27919 (by norm_num) ?_
  refine count_step 27961 (by norm_num) ?_
  refine count_step 27967 (by norm_num) ?_
  refine count_step 28027 (by norm_num) ?_
  refine count_step 28051 (by norm_num) ?_
  refine count_step 28057 (by norm_num) ?_
  refine count_step 28099 (by norm_num) ?_
  refine count_step 28201 (by norm_num) ?_
  refine count_step 28219 (by norm_num) ?_
  exact block_48

set_option maxHeartbeats 1600000 in
lemma block_16 :
    240 ≤ ((Finset.Ioc 26227 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 26251 (by norm_num) ?_
  refine count_step 26407 (by norm_num) ?_
  refine count_step 26431 (by norm_num) ?_
  refine count_step 26479 (by norm_num) ?_
  refine count_step 26539 (by norm_num) ?_
  refine count_step 26557 (by norm_num) ?_
  refine count_step 26641 (by norm_num) ?_
  refine count_step 26701 (by norm_num) ?_
  refine count_step 26959 (by norm_num) ?_
  refine count_step 27061 (by norm_num) ?_
  refine count_step 27067 (by norm_num) ?_
  refine count_step 27091 (by norm_num) ?_
  refine count_step 27109 (by norm_num) ?_
  refine count_step 27211 (by norm_num) ?_
  refine count_step 27259 (by norm_num) ?_
  refine count_step 27271 (by norm_num) ?_
  exact block_32

set_option maxHeartbeats 1600000 in
lemma block_0 :
    256 ≤ ((Finset.Ioc 25000 50000).filter fun r => r.Prime ∧ (2*r-1).Prime).card := by
  refine count_step 25111 (by norm_num) ?_
  refine count_step 25171 (by norm_num) ?_
  refine count_step 25189 (by norm_num) ?_
  refine count_step 25411 (by norm_num) ?_
  refine count_step 25447 (by norm_num) ?_
  refine count_step 25579 (by norm_num) ?_
  refine count_step 25609 (by norm_num) ?_
  refine count_step 25621 (by norm_num) ?_
  refine count_step 25741 (by norm_num) ?_
  refine count_step 25759 (by norm_num) ?_
  refine count_step 25819 (by norm_num) ?_
  refine count_step 26029 (by norm_num) ?_
  refine count_step 26041 (by norm_num) ?_
  refine count_step 26119 (by norm_num) ?_
  refine count_step 26161 (by norm_num) ?_
  refine count_step 26227 (by norm_num) ?_
  exact block_16

lemma forced_factors {n : ℕ} (hn : n % 4 = 2)
    (blocked : ∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 → q ∣ n ∨ p^2 ∣ n) :
    256 ≤ (n.primeFactors.filter fun p => 25000 < p).card :=
  block_0.trans (obstruction_count n 25000 hn (by decide) blocked)

lemma size_bound {n : ℕ} (hn : 0 < n)
    (hc : 256 ≤ (n.primeFactors.filter fun p => 25000 < p).card) :
    25000^256 ≤ n := by
  let S := n.primeFactors.filter fun p => 25000 < p
  have hd : (∏ p ∈ S, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  calc
    25000^256 ≤ 25000^S.card := Nat.pow_le_pow_right (by decide) hc
    _ = ∏ _p ∈ S, 25000 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (by intros; omega)
      fun _ h => (Finset.mem_filter.mp h).2.le
    _ ≤ n := Nat.le_of_dvd hn hd

/-- Unconditional range for the whole layer with dyadic valuation one. -/
theorem finite_range (n : ℕ) (hn : n % 4 = 2)
    (small : n < 25000^256 ∨ (n.primeFactors.filter fun p => 25000 < p).card < 256) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card := by
  by_contra fail
  have hc := forced_factors hn (by
    intro p q hp hq he h2
    by_contra! h
    exact fail (OMA.R_oeis_a085044_R1_H1_R1.pair p q n hp hq he h2 hn h.1 h.2))
  exact small.elim (not_lt.mpr (size_bound (by omega) hc)) (not_lt.mpr hc)

/-- Count possible exceptions up to any cutoff. For each q in the interval
one of two primes divides n. Record which one, then divide out their
product. The choices occupy at most 2^k subsets and the quotient is
at most X / (2*b)^k, where k is the number of good partners. -/
theorem count_exceptions (S : Finset ℕ) (X b l : ℕ) (hb : 1 ≤ b)
    (cert : l ≤ ((Finset.Ioc (2*b) (4*b)).filter fun q => q.Prime ∧ (2*q-1).Prime).card)
    (bad : ∀ n ∈ S, n ≤ X ∧ n % 4 = 2 ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card) :
    b ^ l * S.card ≤ X := by
  let Q := (Finset.Ioc (2*b) (4*b)).filter fun q => q.Prime ∧ (2*q-1).Prime
  let T (n : ℕ) := Q.filter fun q => q ∣ n
  let f (U : Finset ℕ) (q : ℕ) := if q ∈ U then q else 2*q-1
  let P (U : Finset ℕ) := ∏ p ∈ Q.image (f U), p
  have bound (U : Finset ℕ) : (2*b)^Q.card ≤ P U := by
    have inj : Set.InjOn (f U) (Q : Set ℕ) := by
      intro q hq r hr e
      obtain ⟨lq,uq⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
      obtain ⟨lr,ur⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
      unfold f at e
      split_ifs at e <;> omega
    calc
      _ = ∏ _p ∈ Q.image (f U), (2*b) := by
        rw [Finset.prod_const, Finset.card_image_of_injOn inj]
      _ ≤ P U := by
        apply Finset.prod_le_prod (by intros; omega)
        intro p hp
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨lq,uq⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
        unfold f
        split <;> omega
  have divides (n : ℕ) (hn : n ∈ S) : P (T n) ∣ n := by
    obtain ⟨_,mod4,fail⟩ := bad n hn
    refine (Finset.prod_dvd_prod_of_subset _ n.primeFactors id ?_).trans
      (Nat.prod_primeFactors_dvd n)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨interval, hq', hp'⟩ := Finset.mem_filter.mp hq
    have lo := (Finset.mem_Ioc.mp interval).1
    unfold f
    split
    · rename_i h
      exact Nat.mem_primeFactors.mpr ⟨hq', (Finset.mem_filter.mp h).2, by omega⟩
    · rename_i h
      have nd : ¬q ∣ n := fun d => h (Finset.mem_filter.mpr ⟨hq,d⟩)
      refine Nat.mem_primeFactors.mpr ⟨hp', ?_, by omega⟩
      by_contra np
      exact fail (OMA.R_oeis_a085044_R1_H1_R1.pair _ _ _ hp' hq' (by omega) (by omega)
        mod4 nd (fun d => np ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans d)))
  have count : S.card ≤ (Q.powerset ×ˢ Finset.Ioc 0 (X / (2*b)^Q.card)).card := by
    apply Finset.card_le_card_of_injOn (fun n => (T n, n / P (T n)))
    · intro n hn
      obtain ⟨leX,mod4,_⟩ := bad n hn
      have pos : 0 < (2*b)^Q.card := by positivity
      have pd := divides n hn
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) pd) (pos.trans_le (bound _)),
          (Nat.le_div_iff_mul_le pos).mpr ?_⟩⟩
      exact (Nat.mul_le_mul_left _ (bound (T n))).trans ((Nat.div_mul_cancel pd).le.trans leX)
    · intro n hn m hm he
      have et : T n = T m := congrArg Prod.fst he
      have eq : n / P (T n) = m / P (T m) := congrArg Prod.snd he
      calc
        n = n / P (T n) * P (T n) := (Nat.div_mul_cancel (divides n hn)).symm
        _ = m / P (T m) * P (T m) := by rw [eq, et]
        _ = m := Nat.div_mul_cancel (divides m hm)
  rw [Finset.card_product, Finset.card_powerset, Nat.card_Ioc, Nat.sub_zero] at count
  apply (Nat.mul_le_mul_right S.card (Nat.pow_le_pow_right hb cert)).trans
  apply (Nat.mul_le_mul_left _ count).trans
  rw [← mul_assoc, ← mul_pow, mul_comm b 2]
  exact Nat.mul_div_le _ _

/-- In particular, among all positive integers at most X, the number
of exceptions congruent to two modulo four is at most X / 12500^256. -/
theorem rare_exceptions (S : Finset ℕ) (X : ℕ)
    (bad : ∀ n ∈ S, n ≤ X ∧ n % 4 = 2 ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card) :
    12500^256 * S.card ≤ X :=
  count_exceptions S X 12500 256 (by decide) block_0 bad

/-- Translate by h twice. The parameters A, B and C will be powers of
three distinct odd primes that are larger than h. -/
lemma progression {A B C h : ℕ} (hh : Odd h) (h3 : 3 ∣ h)
    (a : A.Coprime 12) (b : B.Coprime 12) (c : C.Coprime 12)
    (ab : A.Coprime B) (ac : A.Coprime C) (bc : B.Coprime C)
    (ah : A.Coprime h) (bh : B.Coprime h) (ch : C.Coprime h)
    (hb : h ≤ B) (hc : 2*h ≤ C) :
    ∃ x y z : ℕ, A*x+h = 2*B*y ∧ 2*B*y+h = C*z ∧
      (12*B*C).Coprime x ∧ (6*A*C).Coprime y ∧ (12*A*B).Coprime z := by
  obtain ⟨d,hd4,hd3⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 4 3) h 1
  obtain ⟨u,huA,huB⟩ := Nat.chineseRemainder ab 0 (B-h)
  obtain ⟨v,hvC,hv12⟩ := Nat.chineseRemainder c (C-2*h) d
  obtain ⟨t, htu, htv⟩ := Nat.chineseRemainder
    ((ac.mul_right a).mul_left (bc.mul_right b)) u v
  have hA : A ∣ t := Nat.modEq_zero_iff_dvd.mp
    ((htu.of_dvd (dvd_mul_right A B)).trans huA)
  have hB : B ∣ t+h := by
    have e := ((htu.of_dvd (dvd_mul_left B A)).trans huB).add_right h
    rw [Nat.sub_add_cancel hb] at e
    exact (e.dvd_iff (dvd_refl B)).mpr (dvd_refl B)
  have hC : C ∣ t+2*h := by
    have e := ((htv.of_dvd (dvd_mul_right C 12)).trans hvC).add_right (2*h)
    rw [Nat.sub_add_cancel hc] at e
    exact (e.dvd_iff (dvd_refl C)).mpr (dvd_refl C)
  have td := (htv.of_dvd (dvd_mul_left 12 C)).trans hv12
  have t4 : t % 4 = h % 4 := (td.of_dvd (by decide : 4 ∣ 12)).trans hd4
  have t3 : t % 3 = 1 % 3 := (td.of_dvd (by decide : 3 ∣ 12)).trans hd3
  have hodd := hh.not_two_dvd_nat
  have b2 := b.of_dvd_right (by decide : 2 ∣ 12)
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := b2.symm.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ t+h) hB
  obtain ⟨z,hz⟩ := hC
  have hC : C ∣ t+2*h := ⟨z,hz⟩
  have left : Nat.Coprime 12 t := by
    have t₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ t)
    have t₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ t)
    exact (t₂.mul_left t₂).mul_left t₃
  have mid : Nat.Coprime 6 y := by
    have y₂ : ¬2 ∣ y := by
      rintro ⟨w, hw⟩
      have : 4 ∣ t+h := ⟨B*w, by rw [hy,hw]; ring⟩
      omega
    have y₃ : ¬3 ∣ y := by
      intro dy
      have : 3 ∣ t+h := hy.symm ▸ dy.mul_left (2*B)
      omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr y₂).mul_left
      (Nat.prime_three.coprime_iff_not_dvd.mpr y₃)
  have right : Nat.Coprime 12 (t+2*h) := by
    have z₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ t+2*h)
    have z₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ t+2*h)
    exact (z₂.mul_left z₂).mul_left z₃
  have beside {D i j : ℕ} (di : D ∣ i) (dj : D.Coprime j) :
      D.Coprime (i+j) := (Nat.coprime_add_iff_right di).mpr dj
  have before {D i j : ℕ} (di : D ∣ i+j) (dj : D.Coprime j) : D.Coprime i := by
    apply Nat.coprime_of_dvd
    intro p hp dp pi
    exact (hp.coprime_iff_not_dvd.mp (dj.of_dvd_left dp))
      ((Nat.dvd_add_iff_right pi).mpr (dp.trans di))
  have bt := before hB bh
  have ct := before hC ((c.of_dvd_right (by decide : 2 ∣ 12)).mul_right ch)
  have cy := before (show C ∣ t+h+h by rwa [show t+h+h = t+2*h by omega]) ch
  have bz : B.Coprime (t+2*h) := by
    rw [show t+2*h = t+h+h by omega]
    exact beside hB bh
  have az := beside (show A ∣ t from ⟨x,hx⟩)
    ((a.of_dvd_right (by decide : 2 ∣ 12)).mul_right ah)
  have ay := beside (show A ∣ t from ⟨x,hx⟩) ah
  have dy : y ∣ t+h := by rw [hy]; exact dvd_mul_left _ _
  refine ⟨x,y,z, by omega, by omega, ?_, ?_, ?_⟩
  · exact ((left.mul_left bt).mul_left ct).of_dvd_right (by rw [hx]; exact dvd_mul_left _ _)
  · exact mid.mul_left (ay.of_dvd_right dy) |>.mul_left (cy.of_dvd_right dy)
  · exact ((right.mul_left az).mul_left bz).of_dvd_right (by rw [hz]; exact dvd_mul_left _ _)

lemma even_or_square {m : ℕ} (hm : m ≠ 0) : 2 ∣ m.divisors.card ∨ IsSquare m := by
  rw [Nat.card_divisors hm]
  by_cases h : ∃ p ∈ m.primeFactors, 2 ∣ m.factorization p + 1
  · obtain ⟨p,hp,hd⟩ := h
    exact Or.inl (hd.trans (Finset.dvd_prod_of_mem (fun q => m.factorization q + 1) hp))
  right
  refine (Nat.prod_primeFactors_pow_factorization hm).symm ▸ ?_
  apply Finset.isSquare_prod
  intro p hp
  have hn : ¬2 ∣ m.factorization p + 1 := fun hd => h ⟨p,hp,hd⟩
  refine ⟨p^(m.factorization p / 2), ?_⟩
  rw [← pow_add]
  congr 1
  omega

lemma pow_card {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

lemma make_powers (h s : ℕ) (hpos : 0 < h) :
    ∃ A B C : ℕ, 0 < A ∧ h ≤ B ∧ 2*h ≤ C ∧ A.Coprime 12 ∧ B.Coprime 12 ∧
      C.Coprime 12 ∧ A.Coprime B ∧ A.Coprime C ∧ B.Coprime C ∧
      A.Coprime h ∧ B.Coprime h ∧ C.Coprime h ∧
      A.divisors.card = s+3 ∧ B.divisors.card = s+2 ∧ C.divisors.card = 2*s+3 := by
  obtain ⟨p,lp,hp⟩ := Nat.exists_infinite_primes (2*h+13)
  obtain ⟨q,lq,hq⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,lr,hr⟩ := Nat.exists_infinite_primes (q+1)
  have cp {u : ℕ} (hu : u.Prime) (lu : 2*h+13 ≤ u) : u.Coprime 12 ∧ u.Coprime h := by
    refine ⟨hu.coprime_iff_not_dvd.mpr (fun d => ?_), hu.coprime_iff_not_dvd.mpr (fun d => ?_)⟩
    · have := Nat.le_of_dvd (by decide : 0 < 12) d
      omega
    · have := Nat.le_of_dvd (by omega : 0 < h) d
      omega
  obtain ⟨p12,ph⟩ := cp hp lp
  obtain ⟨q12,qh⟩ := cp hq (by omega)
  obtain ⟨r12,rh⟩ := cp hr (by omega)
  refine ⟨p^(s+2), q^(s+1), r^(2*s+2), pow_pos hp.pos _, ?_, ?_,
    p12.pow_left _, q12.pow_left _, r12.pow_left _,
    ((Nat.coprime_primes hp hq).mpr (by omega)).pow _ _,
    ((Nat.coprime_primes hp hr).mpr (by omega)).pow _ _,
    ((Nat.coprime_primes hq hr).mpr (by omega)).pow _ _,
    ph.pow_left _, qh.pow_left _, rh.pow_left _, pow_card hp _, pow_card hq _, pow_card hr _⟩
  · exact le_trans (show h ≤ q by omega) (Nat.le_self_pow (by omega) _)
  · exact le_trans (show 2*h ≤ r by omega) (Nat.le_self_pow (by omega) _)

lemma double_card {x : ℕ} (co : Nat.Coprime 2 x) :
    (2*x).divisors.card = 2*x.divisors.card := by
  rw [co.card_divisors_mul, show (2 : ℕ).divisors.card = 2 by decide]

/-- Two adjacent hits give a witness after doubling the two numbers.
The two outer hits already have the desired separation. -/
lemma triangle {h s X Y Z : ℕ} (hh : Nat.Coprime 2 h)
    (hs : h.divisors.card = 2*s)
    (cx : Nat.Coprime 2 X) (cy : Nat.Coprime 2 Y) (cz : Nat.Coprime 2 Z)
    (xy : X+h = 2*Y) (yz : 2*Y+h = Z)
    (hits : (X.divisors.card = (s+3)*4 ∧ Y.divisors.card = (s+2)*4) ∨
      (Y.divisors.card = (s+2)*4 ∧ Z.divisors.card = (2*s+3)*4) ∨
      (X.divisors.card = (s+3)*4 ∧ Z.divisors.card = (2*s+3)*4)) :
    ∃ k : ℕ, 1 ≤ k ∧ (2*h).divisors.card + k.divisors.card = (2*h+k).divisors.card := by
  have xn := Nat.prime_two.coprime_iff_not_dvd.mp cx
  have yn := Nat.prime_two.coprime_iff_not_dvd.mp cy
  rw [double_card hh, hs]
  rcases hits with ⟨ax,ay⟩ | ⟨ay,az⟩ | ⟨ax,az⟩
  · refine ⟨2*X, by omega, ?_⟩
    rw [show 2*h+2*X = 4*Y by omega, double_card cx, (cy.mul_left cy).card_divisors_mul,
      show (4 : ℕ).divisors.card = 3 by decide, ax, ay]
    omega
  · refine ⟨4*Y, by omega, ?_⟩
    rw [show 2*h+4*Y = 2*Z by omega, double_card cz, (cy.mul_left cy).card_divisors_mul,
      show (4 : ℕ).divisors.card = 3 by decide, ay, az]
    omega
  · refine ⟨X, by omega, ?_⟩
    rw [show 2*h+X = Z by omega, ax, az]
    omega

lemma form_odd {D S x : ℕ} (d : D.Coprime 12) (e : 2 ∣ S) (cx : S.Coprime x) (t : ℕ) :
    Nat.Coprime 2 (D*(x+S*t)) :=
  (d.symm.of_dvd_left (by decide : 2 ∣ 12)).mul_right
    ((Nat.coprime_add_mul_left_right S x t).mpr cx |>.of_dvd_left e)

theorem nonsquare (sieve : H1) (h : ℕ) (hh : Odd h) (h3 : 3 ∣ h)
    (ns : ¬ IsSquare h) :
    ∃ k : ℕ, 1 ≤ k ∧ (2*h).divisors.card + k.divisors.card = (2*h+k).divisors.card := by
  have hn := hh.not_two_dvd_nat
  have hpos : 0 < h := by omega
  obtain ⟨s,hs⟩ := (even_or_square hpos.ne').resolve_right ns
  obtain ⟨A,B,C,ap,bl,cl,a,b,c,ab,ac,bc,ah,bh,ch,da,db,dc⟩ := make_powers h s hpos
  obtain ⟨x,y,z,xy,yz,cx,cy,cz⟩ := progression hh h3 a b c ab ac bc ah bh ch bl cl
  obtain ⟨t,hits⟩ := sieve A B C x y z h ap (by omega) (by omega) hpos xy yz cx cy cz
  have eq1 : A*(x+12*B*C*t)+h = 2*(B*(y+6*A*C*t)) := by linear_combination xy
  have eq2 : 2*(B*(y+6*A*C*t))+h = C*(z+12*A*B*t) := by linear_combination yz
  apply triangle (Nat.prime_two.coprime_iff_not_dvd.mpr hn) hs
    (form_odd a (by use 6*B*C; ring) cx t)
    (form_odd b (by use 3*A*C; ring) cy t)
    (form_odd c (by use 6*A*B; ring) cz t) eq1 eq2
  rcases hits with ⟨⟨cu,du⟩,⟨cv,dv⟩⟩ | ⟨⟨cv,dv⟩,⟨cw,dw⟩⟩ | ⟨⟨cu,du⟩,⟨cw,dw⟩⟩
  · left
    rw [cu.card_divisors_mul, cv.card_divisors_mul, du, dv, da, db]
    exact ⟨rfl,rfl⟩
  · right; left
    rw [cv.card_divisors_mul, cw.card_divisors_mul, dv, dw, db, dc]
    exact ⟨rfl,rfl⟩
  · right; right
    rw [cu.card_divisors_mul, cw.card_divisors_mul, du, dw, da, dc]
    exact ⟨rfl,rfl⟩

lemma scale_seed (m c : ℕ) (hm : Odd m) (hc : 0 < c) (h : Nat.Coprime (c * (c+2)) m)
    (hs : (c+2).divisors.card = c.divisors.card + 2) :
    ∃ k : ℕ, 1 ≤ k ∧ (2*m).divisors.card + k.divisors.card = (2*m+k).divisors.card := by
  have hn := hm.not_two_dvd_nat
  obtain ⟨cb,cs⟩ := Nat.coprime_mul_iff_left.mp h
  refine ⟨c*m, Nat.mul_pos hc (by omega), OMA.R_oeis_a085044_R1.lift 2 c m
    (Nat.prime_two.coprime_iff_not_dvd.mpr hn) cb (by rwa [add_comm]) ?_⟩
  rw [add_comm 2 c, hs, show (2 : ℕ).divisors.card = 2 by decide, add_comm]

lemma remove_two_square {p s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2*s^2) :
    p ∣ s :=
  hp.dvd_of_dvd_pow (((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hd)

lemma square_case (residual : H2) (s : ℕ) (hn : (2*s^2) % 4 = 2)
    (h13 : 13 ^ 2 ∣ 2*s^2) (h3 : 3 ∣ 2*s^2) (h37 : 37 ^ 2 ∣ 2*s^2) :
    ∃ k : ℕ, 1 ≤ k ∧ (2*s^2).divisors.card + k.divisors.card = (2*s^2+k).divisors.card := by
  have so : Odd s := by
    rcases Nat.even_or_odd s with e | o
    · obtain ⟨a,ha⟩ := e
      have : 4 ∣ 2*s^2 := ⟨2*a^2, by rw [ha]; ring⟩
      omega
    · exact o
  have sn := so.not_two_dvd_nat
  by_contra fail
  have blocked : ∀ p q : ℕ, p.Prime → q.Prime → p+1 = 2*q → q ≠ 2 →
      q ∣ 2*s^2 ∨ p^2 ∣ 2*s^2 := by
    intro p q hp hq he h2
    by_contra! h
    exact fail (OMA.R_oeis_a085044_R1_H1_R1.pair p q _ hp hq he h2 hn h.1 h.2)
  have hc : 256 ≤ (s.primeFactors.filter fun p => 25000 < p).card := by
    apply (forced_factors hn blocked).trans
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp',hlarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp'
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,remove_two_square pr (by omega) dvd,by omega⟩,hlarge⟩
  apply fail
  refine residual s so (remove_two_square Nat.prime_three (by decide) h3)
    (remove_two_square (by norm_num) (by decide) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h13))
    (remove_two_square (by norm_num) (by decide) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h37))
    hc (size_bound (by omega) hc) ?_ ?_ ?_
  · intro p q hp hq he h2
    rcases blocked p q hp hq he h2 with d | d
    · exact Or.inl (remove_two_square hq h2 d)
    · exact Or.inr (remove_two_square hp (by omega) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans d))
  · intro p q r hp hq hr ne he
    by_contra! h
    apply fail
    apply scale_seed _ p (so.pow) hp.pos
    · rw [he]
      exact ((hp.coprime_iff_not_dvd.mpr h.1).mul_left
        ((hq.coprime_iff_not_dvd.mpr h.2.1).mul_left
          (hr.coprime_iff_not_dvd.mpr h.2.2))).pow_right 2
    · rw [he, ((Nat.coprime_primes hq hr).mpr ne).card_divisors_mul,
        OMA.R_oeis_a085044_R1_H1_R1.tau_prime p hp, OMA.R_oeis_a085044_R1_H1_R1.tau_prime q hq,
        OMA.R_oeis_a085044_R1_H1_R1.tau_prime r hr]
  · intro c hc hs cop
    exact fail (scale_seed _ c so.pow hc (cop.pow_right 2) hs)

lemma odd_half {h : ℕ} (hn : (2*h) % 4 = 2) : Odd h :=
  ⟨h/2, by omega⟩

theorem split_by_square (sieve : H1) (residual : H2) (h : ℕ)
    (hn : (2*h) % 4 = 2) (h13 : 13 ^ 2 ∣ 2*h) (h3 : 3 ∣ 2*h) (h37 : 37 ^ 2 ∣ 2*h) :
    ∃ k : ℕ, 1 ≤ k ∧ (2*h).divisors.card + k.divisors.card = (2*h+k).divisors.card := by
  by_cases sq : IsSquare h
  · obtain ⟨s,rfl⟩ := (isSquare_iff_exists_sq h).mp sq
    exact square_case residual s hn h13 h3 h37
  · exact nonsquare sieve h (odd_half hn)
      ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3) sq

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1_H1_R1_H3_R1.H2 := by
  intro sieve residual n hn
  obtain ⟨h,rfl⟩ : 2 ∣ n := by omega
  exact fun h13 h3 h37 _ _ _ _ _ _ _ _ => split_by_square sieve residual h hn h13 h3 h37

end OMA.R_oeis_a085044_R1_H1_R1_H3_R1_H2_R1
