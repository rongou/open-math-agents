import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2
import Mathlib

/-!
# The 119-multiplier modular obstruction

Five distinct primes divide the total product, each with multiplicity one. Of six
disjoint blocks of 19 positions, one has every multiplier equal to one. The
nonzero walks modulo 3, 5, 11 and 19 must all start that block at minus one.
Starting there, record the remaining product together with the four residues.
The table below contains the initial pair and is closed under all admissible
transitions. It excludes the pair required after one full revolution.

The prime allocation lemma and Lucas certificate verifier are adapted from the
merged proof for the 75-through-95-factor cases in the same reduction tree.
-/

namespace A245211Count119
open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨43691, 6, [2, 5, 17, 257]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨288403, 3, [2, 3, 71, 677]⟩,
  ⟨1153613, 2, [2, 2, 288403]⟩,
  ⟨823679683, 7, [2, 3, 7, 17, 1153613]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨14197, 11, [2, 2, 3, 7, 13, 13]⟩,
  ⟨38767, 5, [2, 3, 7, 13, 71]⟩,
  ⟨143162553165560959297, 10, [2, 2, 2, 2, 2, 2, 3, 7, 7, 17, 43, 109, 347, 14197, 38767]⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide

theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


private abbrev primes : List ℕ := [3, 43, 43691, 823679683, 143162553165560959297]
private theorem primes_prime : ∀ p ∈ primes, Nat.Prime p := certified (by decide)
private abbrev total : ℕ := 2^119+1
private abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 19
private def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*6, (d*s.2.2.2-1)*10)
private def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2 != 0
private abbrev base : State := (2,4,10,18)
private def divisors119 : List ℕ := [1, 3, 43, 129, 43691, 131073, 1878713, 5636139, 823679683, 2471039049, 35418226369, 106254679107, 35987389029953, 107962167089859, 1547457728287979, 4642373184863937, 143162553165560959297, 429487659496682877891, 6155989786119121249771, 18467969358357363749313, 6254915110356523872645227, 18764745331069571617935681, 268961349745330526523744761, 806884049235991579571234283, 117920086408879897470928862851, 353760259226639692412786588553, 5070563715581835591249941102593, 15211691146745506773749823307779, 5152046495290371600402352946823041, 15456139485871114801207058840469123, 221537999297485978817301176713390763, 664613997892457936451903530140172289]
private def allowed : List (ℕ × State) := [
  (1, 1, 1, 1, 1),
  (1, 1, 4, 4, 4),
  (1, 2, 1, 4, 7),
  (1, 2, 1, 9, 10),
  (1, 2, 4, 1, 13),
  (1, 1, 4, 10, 14),
  (1, 1, 1, 8, 18),
  (1, 2, 4, 10, 12),
  (1, 2, 4, 3, 8),
  (1, 2, 1, 8, 16),
  (1, 2, 4, 1, 7),
  (1, 2, 3, 3, 12),
  (1, 2, 1, 6, 15),
  (1, 2, 4, 9, 18),
  (1, 2, 1, 10, 11),
  (1, 2, 1, 3, 7),
  (1, 2, 4, 10, 6),
  (1, 2, 4, 3, 2),
  (1, 2, 4, 7, 17),
  (1, 2, 4, 8, 5),
  (1, 1, 1, 10, 7),
  (1, 2, 3, 6, 14),
  (1, 2, 3, 10, 10),
  (1, 2, 1, 2, 13),
  (1, 2, 1, 10, 5),
  (1, 1, 4, 7, 13),
  (1, 2, 1, 7, 16),
  (1, 2, 4, 3, 15),
  (1, 1, 4, 8, 1),
  (1, 2, 1, 4, 8),
  (1, 2, 4, 4, 3),
  (1, 1, 4, 9, 8),
  (1, 2, 3, 6, 8),
  (1, 2, 1, 9, 11),
  (1, 2, 3, 10, 4),
  (1, 2, 4, 9, 6),
  (1, 1, 1, 4, 4),
  (1, 2, 1, 3, 14),
  (1, 2, 4, 6, 17),
  (1, 2, 4, 10, 13),
  (1, 2, 1, 4, 2),
  (1, 2, 4, 4, 16),
  (1, 2, 4, 8, 12),
  (1, 2, 4, 2, 15),
  (1, 2, 4, 6, 11),
  (1, 1, 3, 9, 6),
  (1, 2, 4, 10, 7),
  (1, 2, 3, 1, 12),
  (1, 2, 1, 4, 15),
  (1, 2, 4, 7, 18),
  (1, 2, 1, 1, 7),
  (1, 2, 4, 4, 10),
  (1, 2, 1, 9, 18),
  (1, 2, 4, 1, 2),
  (1, 2, 4, 9, 13),
  (1, 2, 1, 10, 6),
  (1, 1, 4, 7, 14),
  (1, 2, 3, 4, 14),
  (1, 2, 4, 10, 1),
  (1, 2, 3, 8, 10),
  (1, 2, 4, 3, 16),
  (1, 2, 3, 1, 6),
  (1, 2, 4, 7, 12),
  (1, 2, 1, 8, 5),
  (1, 2, 3, 2, 13),
  (1, 2, 1, 9, 12),
  (1, 2, 3, 10, 5),
  (1, 2, 4, 9, 7),
  (1, 2, 4, 10, 14),
  (1, 1, 1, 9, 8),
  (1, 2, 3, 9, 11),
  (1, 2, 4, 4, 17),
  (1, 2, 4, 8, 13),
  (1, 2, 1, 9, 6),
  (1, 2, 1, 2, 2),
  (1, 2, 4, 9, 1),
  (1, 2, 3, 7, 10),
  (1, 2, 4, 6, 12),
  (1, 2, 4, 10, 8),
  (1, 2, 1, 4, 16),
  (1, 1, 1, 9, 2),
  (1, 2, 4, 1, 3),
  (1, 1, 1, 7, 1),
  (1, 2, 4, 9, 14),
  (1, 2, 4, 6, 6),
  (1, 2, 4, 10, 2),
  (1, 1, 4, 4, 7),
  (1, 2, 3, 1, 7),
  (1, 1, 1, 9, 15),
  (1, 2, 1, 8, 6),
  (1, 2, 4, 2, 4),
  (1, 2, 4, 10, 15),
  (1, 2, 1, 1, 15),
  (1, 2, 4, 4, 18),
  (1, 1, 4, 9, 4),
  (1, 2, 3, 2, 8),
  (1, 2, 4, 8, 14),
  (1, 2, 1, 9, 7),
  (1, 2, 4, 1, 10),
  (1, 2, 3, 3, 15),
  (1, 2, 4, 9, 2),
  (1, 2, 1, 10, 14),
  (1, 2, 4, 7, 1),
  (1, 2, 1, 8, 13),
  (1, 2, 4, 4, 12),
  (1, 2, 4, 8, 8),
  (1, 2, 4, 9, 15),
  (1, 1, 1, 4, 13),
  (1, 2, 4, 6, 7),
  (1, 2, 4, 10, 3),
  (1, 2, 4, 3, 18),
  (1, 2, 4, 7, 14),
  (1, 2, 4, 4, 6),
  (1, 2, 3, 2, 15),
  (1, 2, 3, 6, 11),
  (1, 2, 1, 9, 14),
  (1, 2, 4, 1, 17),
  (1, 1, 4, 6, 3),
  (1, 2, 1, 6, 6),
  (1, 2, 1, 10, 2),
  (1, 2, 3, 4, 10),
  (1, 2, 1, 7, 13),
  (1, 2, 4, 10, 16),
  (1, 2, 3, 8, 6),
  (1, 2, 1, 4, 5),
  (1, 2, 4, 7, 8),
  (1, 2, 3, 9, 13),
  (1, 1, 4, 9, 5),
  (1, 2, 4, 8, 15),
  (1, 2, 1, 9, 8),
  (1, 2, 4, 10, 10),
  (1, 1, 4, 8, 11),
  (1, 2, 3, 1, 15),
  (1, 2, 1, 6, 13),
  (1, 2, 4, 9, 16),
  (1, 2, 3, 7, 6),
  (1, 2, 4, 6, 8),
  (1, 1, 1, 8, 10),
  (1, 2, 4, 10, 4),
  (1, 1, 3, 6, 14),
  (1, 2, 4, 7, 15),
  (1, 1, 4, 1, 1),
  (1, 2, 4, 4, 7),
  (1, 2, 4, 8, 3),
  (1, 1, 4, 2, 8),
  (1, 2, 4, 1, 18),
  (1, 2, 3, 3, 4),
  (1, 2, 1, 6, 7),
  (1, 2, 4, 6, 2),
  (1, 2, 1, 7, 14),
  (1, 2, 4, 10, 17),
  (1, 2, 4, 3, 13),
  (1, 2, 3, 1, 3),
  (1, 2, 1, 4, 6),
  (1, 2, 3, 9, 14),
  (1, 1, 4, 6, 17),
  (1, 2, 1, 3, 12),
  (1, 2, 3, 4, 5),
  (1, 2, 4, 10, 11),
  (1, 2, 4, 3, 7),
  (1, 2, 4, 7, 3),
  (1, 1, 4, 1, 8),
  (1, 1, 3, 10, 17),
  (1, 2, 3, 9, 8),
  (1, 2, 1, 1, 11),
  (1, 1, 1, 6, 16),
  (1, 2, 4, 8, 10),
  (1, 1, 1, 10, 12),
  (1, 2, 4, 1, 6),
  (1, 2, 1, 7, 2),
  (1, 1, 3, 9, 4),
  (1, 2, 4, 10, 5),
  (1, 1, 1, 1, 7),
  (1, 2, 4, 3, 1),
  (1, 2, 1, 4, 13),
  (1, 2, 3, 6, 13),
  (1, 2, 1, 9, 16),
  (1, 2, 1, 10, 4),
  (43, 2, 1, 9, 4),
  (43, 2, 4, 6, 10),
  (43, 1, 3, 7, 4),
  (43, 2, 4, 8, 5),
  (43, 1, 3, 2, 14),
  (43, 1, 4, 1, 16),
  (43, 2, 1, 3, 14),
  (43, 2, 3, 1, 18),
  (43, 1, 3, 3, 15),
  (43, 2, 4, 4, 10),
  (43, 2, 4, 3, 16),
  (43, 1, 3, 8, 6),
  (43, 2, 1, 4, 3),
  (43, 1, 3, 6, 5),
  (43, 2, 1, 1, 14),
  (43, 2, 4, 4, 17),
  (43, 2, 1, 3, 3),
  (43, 2, 4, 8, 14),
  (43, 2, 4, 9, 2),
  (43, 1, 3, 4, 18),
  (43, 1, 1, 1, 5),
  (43, 2, 4, 7, 14),
  (43, 1, 1, 6, 8),
  (43, 2, 4, 1, 17),
  (43, 2, 1, 4, 5),
  (43, 2, 4, 7, 8),
  (43, 2, 4, 9, 16),
  (43, 2, 1, 2, 11),
  (43, 2, 4, 3, 13),
  (43, 2, 1, 6, 1),
  (43, 1, 1, 9, 5),
  (43, 2, 4, 1, 6),
  (43691, 1, 1, 9, 12),
  (43691, 1, 1, 2, 8),
  (43691, 1, 4, 9, 7),
  (43691, 1, 4, 6, 18),
  (43691, 1, 1, 1, 14),
  (43691, 1, 1, 6, 17),
  (43691, 1, 4, 8, 7),
  (43691, 1, 4, 3, 17),
  (43691, 1, 1, 1, 2),
  (43691, 1, 1, 4, 4),
  (43691, 1, 1, 6, 18),
  (43691, 1, 4, 4, 6),
  (43691, 1, 4, 10, 10),
  (43691, 1, 4, 2, 12),
  (43691, 1, 4, 1, 18),
  (43691, 1, 1, 2, 11),
  (43691, 1, 3, 1, 3),
  (43691, 1, 3, 10, 2),
  (43691, 1, 1, 3, 12),
  (43691, 1, 4, 2, 13),
  (43691, 1, 4, 1, 7),
  (43691, 1, 4, 1, 1),
  (43691, 1, 4, 9, 12),
  (43691, 1, 1, 10, 18),
  (43691, 1, 3, 1, 18),
  (43691, 1, 4, 4, 16),
  (43691, 1, 1, 9, 5),
  (43691, 1, 1, 1, 7),
  (43691, 1, 4, 6, 5),
  (131073, 2, 1, 6, 2),
  (131073, 2, 3, 2, 5),
  (131073, 2, 3, 4, 13),
  (131073, 2, 3, 8, 10),
  (131073, 2, 1, 9, 12),
  (131073, 2, 1, 8, 18),
  (131073, 2, 1, 1, 8),
  (131073, 2, 1, 3, 3),
  (131073, 2, 1, 4, 10),
  (131073, 2, 1, 8, 6),
  (131073, 2, 3, 1, 1),
  (131073, 2, 1, 4, 4),
  (131073, 2, 1, 7, 6),
  (131073, 2, 1, 9, 14),
  (131073, 2, 1, 10, 2),
  (131073, 2, 4, 7, 8),
  (131073, 2, 3, 6, 18),
  (131073, 2, 4, 3, 13),
  (131073, 2, 3, 10, 2),
  (131073, 2, 3, 3, 17),
  (131073, 2, 4, 1, 6),
  (131073, 2, 3, 7, 7),
  (131073, 2, 1, 10, 10),
  (131073, 2, 3, 9, 2),
  (131073, 2, 1, 1, 5),
  (131073, 2, 3, 6, 13),
  (1878713, 1, 1, 1, 1),
  (1878713, 1, 1, 9, 1),
  (1878713, 1, 4, 10, 16),
  (1878713, 1, 3, 2, 3),
  (1878713, 1, 4, 9, 4),
  (1878713, 1, 1, 4, 7),
  (1878713, 1, 3, 3, 18),
  (1878713, 1, 3, 7, 2),
  (1878713, 1, 3, 6, 8),
  (1878713, 1, 3, 10, 4),
  (1878713, 1, 3, 4, 1),
  (5636139, 2, 3, 10, 3),
  (5636139, 2, 4, 8, 12),
  (5636139, 2, 4, 6, 6),
  (5636139, 2, 1, 10, 1),
  (5636139, 2, 4, 9, 15),
  (5636139, 2, 1, 3, 5),
  (5636139, 2, 4, 4, 7),
  (5636139, 2, 4, 7, 3),
  (5636139, 2, 4, 2, 13),
  (5636139, 2, 4, 3, 1),
  (823679683, 2, 4, 3, 14),
  (823679683, 2, 4, 7, 10),
  (823679683, 2, 4, 4, 2),
  (823679683, 1, 4, 2, 3),
  (823679683, 2, 4, 1, 13),
  (823679683, 2, 4, 9, 5),
  (823679683, 2, 1, 4, 14),
  (823679683, 2, 1, 2, 13),
  (823679683, 2, 1, 6, 3),
  (823679683, 2, 4, 1, 16),
  (823679683, 2, 1, 10, 1),
  (823679683, 1, 3, 9, 14),
  (823679683, 1, 1, 7, 8),
  (823679683, 2, 1, 1, 10),
  (823679683, 2, 1, 10, 3),
  (823679683, 1, 3, 6, 15),
  (35418226369, 2, 1, 1, 12),
  (35418226369, 2, 3, 3, 6),
  (35418226369, 1, 4, 4, 14),
  (35418226369, 1, 1, 8, 4),
  (35987389029953, 1, 3, 4, 2),
  (35987389029953, 1, 4, 8, 16),
  (35987389029953, 1, 1, 3, 7),
  (107962167089859, 2, 4, 1, 13),
  (107962167089859, 2, 1, 6, 5),
  (1547457728287979, 1, 1, 2, 18),
  (4642373184863937, 2, 1, 9, 6),
  (143162553165560959297, 2, 3, 1, 4),
  (143162553165560959297, 2, 1, 3, 13),
  (143162553165560959297, 2, 4, 10, 12),
  (143162553165560959297, 1, 3, 6, 3),
  (143162553165560959297, 2, 1, 1, 12),
  (143162553165560959297, 2, 4, 10, 6),
  (143162553165560959297, 2, 3, 10, 10),
  (143162553165560959297, 2, 3, 3, 6),
  (143162553165560959297, 2, 4, 10, 7),
  (143162553165560959297, 2, 3, 9, 4),
  (143162553165560959297, 2, 1, 10, 6),
  (143162553165560959297, 2, 4, 10, 1),
  (143162553165560959297, 2, 3, 8, 10),
  (143162553165560959297, 2, 1, 7, 11),
  (143162553165560959297, 2, 3, 9, 11),
  (143162553165560959297, 2, 1, 10, 7),
  (143162553165560959297, 2, 1, 8, 6),
  (143162553165560959297, 2, 4, 10, 15),
  (143162553165560959297, 1, 4, 10, 11),
  (143162553165560959297, 2, 3, 7, 11),
  (143162553165560959297, 2, 1, 10, 14),
  (143162553165560959297, 1, 3, 9, 8),
  (143162553165560959297, 2, 4, 10, 3),
  (143162553165560959297, 2, 1, 4, 11),
  (143162553165560959297, 2, 1, 9, 14),
  (143162553165560959297, 2, 1, 4, 5),
  (143162553165560959297, 2, 1, 3, 5),
  (143162553165560959297, 1, 1, 2, 14),
  (143162553165560959297, 2, 3, 6, 13),
  (6155989786119121249771, 1, 4, 10, 2),
  (6155989786119121249771, 2, 4, 1, 8),
  (6155989786119121249771, 2, 4, 3, 17),
  (6155989786119121249771, 2, 4, 7, 16),
  (6254915110356523872645227, 1, 3, 1, 7),
  (6254915110356523872645227, 1, 3, 4, 16),
  (6254915110356523872645227, 1, 1, 10, 15),
  (6254915110356523872645227, 1, 3, 10, 15),
  (18764745331069571617935681, 2, 1, 7, 4),
  (18764745331069571617935681, 2, 4, 3, 11),
  (18764745331069571617935681, 2, 4, 1, 5),
  (268961349745330526523744761, 1, 1, 10, 6),
  (806884049235991579571234283, 2, 1, 7, 17),
  (806884049235991579571234283, 2, 3, 4, 16),
  (117920086408879897470928862851, 2, 4, 1, 13),
  (117920086408879897470928862851, 2, 4, 3, 8),
  (117920086408879897470928862851, 2, 4, 7, 17),
  (117920086408879897470928862851, 2, 4, 4, 16),
  (117920086408879897470928862851, 2, 1, 2, 16),
  (5070563715581835591249941102593, 1, 3, 1, 13),
  (5070563715581835591249941102593, 2, 1, 6, 18),
  (221537999297485978817301176713390763, 1, 3, 9, 17),
  (664613997892457936451903530140172289, 2, 4, 10, 18)]

private theorem divides119 {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors119 := by
  let flags : Fin 5 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 5 → Bool,
      (∏ j : Fin 5, if b j then primes[j] else 1) ∈ divisors119 := by decide
  simpa [tokenMultiplier, flags] using enumerated flags

private def successorsOK (v : ℕ × State) : Bool :=
  divisors119.all fun d =>
    !(decide (d ∣ v.1) && live (advance d v.2)) ||
      allowed.contains (v.1 / d, advance d v.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed : allowed.all successorsOK = true := by decide

private theorem next_mem {r d : ℕ} {s : State} (h : (r,s) ∈ allowed)
    (hd : d ∈ divisors119) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    (r / d, advance d s) ∈ allowed := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp closed (r,s) h) d hd
  simpa [hl,hdiv] using H

private theorem initial : (total,base) ∈ allowed := by decide
private theorem final_bad : (1,base) ∉ allowed := by decide

private def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => true
  | k+1 => live s && unitRun k (advance 1 s)

private theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unitRun_base : ∀ s : State, unitRun 19 s = true → s = base := by
  have explicit : ∀ a : ZMod 3, ∀ b : ZMod 5, ∀ c : ZMod 11, ∀ e : ZMod 19,
      unitRun 19 (a,b,c,e) = true → (a,b,c,e) = base := by decide
  rintro ⟨a,b,c,e⟩ h
  exact explicit a b c e h

private theorem quietBlock (pos : Fin primes.length → Fin 119) :
    ∃ t : ℕ, t < 6 ∧ ∀ j : Fin primes.length, (pos j).val / 19 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 19)
  have size : used.card ≤ 5 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 6 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

private theorem obstruction (d : Fin 119 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 119 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 119 := ⟨19*t, by omega⟩
  let idx (j : ℕ) : Fin 119 := ⟨(19*t+j)%119, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 19) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 19*t+j := by
        change ((19*t+j)%119) = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live,X,ha,hb,hc,he]
  have step (i : ℕ) : X (i+1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      change (19*t+(i+1))%119 = ((19*t+i)%119+1)%119
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (12 : ZMod 11) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 19 hl (by
    intro j hj
    rw [step j,quiet j hj]))
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 119, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 119, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 119, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 119) : (rem k, X k) ∈ allowed := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 119 := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (by decide : total ≠ 0) hzero
      have hm : d (idx k) ∈ divisors119 := by rw [alloc]; exact divides119 pos (idx k)
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : live (advance (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have h := next_mem (ih (by omega)) hm hd hl' 
      rwa [eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace 119 (by omega)
  have endx : X 119 = X 0 := by simp [X,idx]
  have endr : rem 119 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end A245211Count119

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R2.H1 := A245211Count119.obstruction
