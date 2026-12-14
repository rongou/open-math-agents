import OMAReductions.R_oeis_a005117_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c1b8a940500b3ae93bae28a5e503552f261d554/reductions/oeis-a005117.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @perturbedmuffin (parent reduction).

namespace FiniteSquarefreeBases
open OMA.S_oeis_a005117

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3c1b8a940500b3ae93bae28a5e503552f261d554/proofs/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R3.H2.lean (via LTS Wiki)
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


private def verified0 : List ℕ := []

private theorem sound0 : ∀ p ∈ verified0, Nat.Prime p := by simp [verified0]

private def batch0 : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩]

private theorem validated0 : checkAll batch0 verified0 = true := by decide +kernel

private def verified1 : List ℕ := batch0.map Certificate.prime ++ verified0

private theorem sound1 (p : ℕ) (hp : p ∈ verified1) : Nat.Prime p := by
  change p ∈ batch0.map Certificate.prime ++ verified0 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch0 verified0 sound0 validated0 p hb
  · exact sound0 p hv

private def batch1 : List Certificate := [
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩]

private theorem validated1 : checkAll batch1 verified1 = true := by decide +kernel

private def verified2 : List ℕ := batch1.map Certificate.prime ++ verified1

private theorem sound2 (p : ℕ) (hp : p ∈ verified2) : Nat.Prime p := by
  change p ∈ batch1.map Certificate.prime ++ verified1 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch1 verified1 sound1 validated1 p hb
  · exact sound1 p hv

private def batch2 : List Certificate := [
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩]

private theorem validated2 : checkAll batch2 verified2 = true := by decide +kernel

private def verified3 : List ℕ := batch2.map Certificate.prime ++ verified2

private theorem sound3 (p : ℕ) (hp : p ∈ verified3) : Nat.Prime p := by
  change p ∈ batch2.map Certificate.prime ++ verified2 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch2 verified2 sound2 validated2 p hb
  · exact sound2 p hv

private def batch3 : List Certificate := [
  ⟨107, 2, [2, 53]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩]

private theorem validated3 : checkAll batch3 verified3 = true := by decide +kernel

private def verified4 : List ℕ := batch3.map Certificate.prime ++ verified3

private theorem sound4 (p : ℕ) (hp : p ∈ verified4) : Nat.Prime p := by
  change p ∈ batch3.map Certificate.prime ++ verified3 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch3 verified3 sound3 validated3 p hb
  · exact sound3 p hv

private def batch4 : List Certificate := [
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨883, 2, [2, 3, 3, 7, 7]⟩]

private theorem validated4 : checkAll batch4 verified4 = true := by decide +kernel

private def verified5 : List ℕ := batch4.map Certificate.prime ++ verified4

private theorem sound5 (p : ℕ) (hp : p ∈ verified5) : Nat.Prime p := by
  change p ∈ batch4.map Certificate.prime ++ verified4 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch4 verified4 sound4 validated4 p hb
  · exact sound4 p hv

private def batch5 : List Certificate := [
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨1823, 5, [2, 911]⟩,
  ⟨2591, 7, [2, 5, 7, 37]⟩,
  ⟨8429, 2, [2, 2, 7, 7, 43]⟩,
  ⟨10597, 5, [2, 2, 3, 883]⟩]

private theorem validated5 : checkAll batch5 verified5 = true := by decide +kernel

private def verified6 : List ℕ := batch5.map Certificate.prime ++ verified5

private theorem sound6 (p : ℕ) (hp : p ∈ verified6) : Nat.Prime p := by
  change p ∈ batch5.map Certificate.prime ++ verified5 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch5 verified5 sound5 validated5 p hb
  · exact sound5 p hv

private def batch6 : List Certificate := [
  ⟨12613, 2, [2, 2, 3, 1051]⟩,
  ⟨17971, 3, [2, 3, 5, 599]⟩,
  ⟨40427, 2, [2, 17, 29, 41]⟩,
  ⟨107827, 5, [2, 3, 17971]⟩,
  ⟨1154911, 6, [2, 3, 5, 137, 281]⟩,
  ⟨2158889, 3, [2, 2, 2, 421, 641]⟩]

private theorem validated6 : checkAll batch6 verified6 = true := by decide +kernel

private def verified7 : List ℕ := batch6.map Certificate.prime ++ verified6

private theorem sound7 (p : ℕ) (hp : p ∈ verified7) : Nat.Prime p := by
  change p ∈ batch6.map Certificate.prime ++ verified6 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch6 verified6 sound6 validated6 p hb
  · exact sound6 p hv

private def batch7 : List Certificate := [
  ⟨3829499, 2, [2, 739, 2591]⟩,
  ⟨8526389, 2, [2, 2, 13, 13, 12613]⟩,
  ⟨47622919, 12, [2, 3, 7, 107, 10597]⟩,
  ⟨74891653, 6, [2, 2, 3, 11, 61, 71, 131]⟩,
  ⟨272844449, 3, [2, 2, 2, 2, 2, 8526389]⟩,
  ⟨6290898853, 2, [2, 2, 3, 7, 74891653]⟩]

private theorem validated7 : checkAll batch7 verified7 = true := by decide +kernel

private def verified8 : List ℕ := batch7.map Certificate.prime ++ verified7

private theorem sound8 (p : ℕ) (hp : p ∈ verified8) : Nat.Prime p := by
  change p ∈ batch7.map Certificate.prime ++ verified7 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch7 verified7 sound7 validated7 p hb
  · exact sound7 p hv

private def batch8 : List Certificate := [
  ⟨37374686369, 3, [2, 2, 2, 2, 2, 541, 2158889]⟩,
  ⟨56484386381593, 5, [2, 2, 2, 3, 3, 13, 307, 1823, 107827]⟩,
  ⟨1149047357728537, 5, [2, 2, 2, 3, 3, 7, 61, 37374686369]⟩,
  ⟨10924077837949751, 17, [2, 5, 5, 5, 19, 8429, 272844449]⟩,
  ⟨2947572487215160729, 13, [2, 2, 2, 3, 7, 11, 29, 1154911, 47622919]⟩,
  ⟨2949501016246432771, 17, [2, 3, 3, 3, 5, 10924077837949751]⟩]

private theorem validated8 : checkAll batch8 verified8 = true := by decide +kernel

private def verified9 : List ℕ := batch8.map Certificate.prime ++ verified8

private theorem sound9 (p : ℕ) (hp : p ∈ verified9) : Nat.Prime p := by
  change p ∈ batch8.map Certificate.prime ++ verified8 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch8 verified8 sound8 validated8 p hb
  · exact sound8 p hv

private def batch9 : List Certificate := [
  ⟨705122777143055819410757, 2, [2, 2, 181, 40427, 3829499, 6290898853]⟩,
  ⟨308843776388658448901911567, 3, [2, 3, 73, 705122777143055819410757]⟩,
  ⟨15165464795788684474879465585969, 13, [2, 2, 2, 2, 3, 3, 11, 31, 308843776388658448901911567]⟩]

private theorem validated9 : checkAll batch9 verified9 = true := by decide +kernel

private def verified10 : List ℕ := batch9.map Certificate.prime ++ verified9

private theorem sound10 (p : ℕ) (hp : p ∈ verified10) : Nat.Prime p := by
  change p ∈ batch9.map Certificate.prime ++ verified9 at hp
  rcases List.mem_append.mp hp with hb | hv
  · exact checkAll_sound batch9 verified9 sound9 validated9 p hb
  · exact sound9 p hv

private def table (i : ℕ) : ℕ := ([1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21] : List ℕ).getD i 0

private def base (j : Fin 5) : ℕ := ([84, 18, 18, 27, 198] : List ℕ).getD j.val 0

private def value (j : Fin 5) : ℕ := ([2947572487215160729, 56484386381593, 1149047357728537, 2949501016246432771, 15165464795788684474879465585969] : List ℕ).getD j.val 0

private abbrev eligible (m : ℕ) : Prop := 0 < m ∧ Squarefree m

private theorem counts : ∀ j : Fin 14, eligible (table j.val) ∧
    Nat.count eligible (table j.val) = j.val := by decide +kernel

private theorem coefficient {i : ℕ} (hi : i < 14) : coeff i = table i := by
  obtain ⟨he, hc⟩ := counts ⟨i, hi⟩
  change Nat.nth eligible i = table i
  calc
    Nat.nth eligible i = Nat.nth eligible (Nat.count eligible (table i)) :=
      congrArg (Nat.nth eligible) hc.symm
    _ = table i := Nat.nth_count he

private theorem rows : ∀ j : Fin 5,
    base j ≤ (j.val + 10 + 3) * (j.val + 10 + 4) ∧
    table (j.val + 10 - 1) < base j ∧
    (∑ i ∈ Finset.range (j.val + 10), table i * base j ^ i) = value j ∧
    value j ∈ verified10 := by decide +kernel

private theorem witness (j : Fin 5) :
    ∃ b ∈ primeBases (j.val + 10), b ≤ (j.val + 10 + 3) * (j.val + 10 + 4) := by
  obtain ⟨hb, hl, hv, hp⟩ := rows j
  have hj := j.isLt
  refine ⟨base j, ?_, hb⟩
  change coeff (j.val + 10 - 1) < base j ∧
    Nat.Prime (∑ i ∈ Finset.range (j.val + 10), coeff i * base j ^ i)
  rw [coefficient (by omega : j.val + 10 - 1 < 14)]
  refine ⟨hl, ?_⟩
  have eqsum : (∑ i ∈ Finset.range (j.val + 10), coeff i * base j ^ i) =
      ∑ i ∈ Finset.range (j.val + 10), table i * base j ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    rw [coefficient (by omega : i < 14)]
  rw [eqsum, hv]
  exact sound10 _ hp

end FiniteSquarefreeBases

theorem OMA.solution : OMA.R_oeis_a005117_R1_H2_R1.H1 := by
  intro n hn hn'
  let j : Fin 5 := ⟨n - 10, by omega⟩
  have hj : j.val + 10 = n := by dsimp [j]; omega
  exact hj ▸ FiniteSquarefreeBases.witness j
