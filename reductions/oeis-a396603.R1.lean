import OMAStatements.S_oeis_a396603
import Mathlib

/-!
# A396603 reduces to the all-ones binary words

A fresh power of two always extends a legal prefix. Its only set bit is the
already reserved leading cell, and its new provisional end cell can be
placed in a distant spiral corner. This gives existence, uniqueness, and
a finite search bound for the specified greedy sequence.

For a fixed bit length, deleting ones while retaining the leading one
preserves eligibility whenever the smaller value has not yet occurred.
Consequently, after the all-ones word of a length occurs, every positive
word of that length has occurred. The remaining obligations ask for the
all-ones words of odd and even positive lengths.
-/

namespace OMA.R_oeis_a396603_R1

open OMA.S_oeis_a396603

private theorem spiral_down {i : ℕ} {r : ℤ} (hr : 0 < r)
    (hi : position i = (r, r - 1)) (k : ℕ) (hk : (k : ℤ) ≤ 2*r-1) :
    position (i+k) = (r, r-1-k) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.add_succ, position, ih (by omega)]
    simp only [nextPosition]
    rw [if_pos (by omega : 0 < r ∧ -r < r - 1 - (k : ℤ) ∧ r - 1 - (k : ℤ) < r)]
    push_cast
    congr 1
    omega

private theorem spiral_left {i : ℕ} {r : ℤ} (hr : 0 < r)
    (hi : position i = (r, -r)) (k : ℕ) (hk : (k : ℤ) ≤ 2*r) :
    position (i+k) = (r-k, -r) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.add_succ, position, ih (by omega)]
    simp only [nextPosition]
    rw [if_neg (by omega : ¬ (0 < r - (k : ℤ) ∧ -(r - (k : ℤ)) < -r ∧ -r < r - (k : ℤ))),
      if_pos (by omega : -r < 0 ∧ -r < r - (k : ℤ) ∧ r - (k : ℤ) ≤ - -r)]
    push_cast
    congr 1
    omega

private theorem spiral_up {i : ℕ} {r : ℤ} (hr : 0 < r)
    (hi : position i = (-r, -r)) (k : ℕ) (hk : (k : ℤ) ≤ 2*r) :
    position (i+k) = (-r, -r+k) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.add_succ, position, ih (by omega)]
    simp only [nextPosition]
    rw [if_neg (by omega : ¬ (0 < -r ∧ - -r < -r + (k : ℤ) ∧ -r + (k : ℤ) < -r)),
      if_neg (by omega : ¬ (-r + (k : ℤ) < 0 ∧ -r + (k : ℤ) < -r ∧ -r ≤ -(-r + (k : ℤ)))),
      if_pos (by omega : -r < 0 ∧ -r ≤ -r + (k : ℤ) ∧ -r + (k : ℤ) < - -r)]
    push_cast
    congr 1
    omega

private theorem spiral_right {i : ℕ} {r : ℤ} (hr : 0 < r)
    (hi : position i = (-r, r)) (k : ℕ) (hk : (k : ℤ) ≤ 2*r) :
    position (i+k) = (-r+k, r) := by
  induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [Nat.add_succ, position, ih (by omega)]
    simp only [nextPosition]
    rw [if_neg (by omega : ¬ (0 < -r + (k : ℤ) ∧ -(-r + (k : ℤ)) < r ∧ r < -r + (k : ℤ))),
      if_neg (by omega : ¬ (r < 0 ∧ r < -r + (k : ℤ) ∧ -r + (k : ℤ) ≤ -r)),
      if_neg (by omega : ¬ (-r + (k : ℤ) < 0 ∧ -r + (k : ℤ) ≤ r ∧ r < -(-r + (k : ℤ))))]
    push_cast
    congr 1
    omega

private theorem spiral_corner (r : ℕ) :
    position (4*r*(r+1)) = ((r : ℤ), (r : ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let s := 4*r*(r+1)
    have hstart : position (s+1) = ((r : ℤ)+1, (r : ℤ)+1-1) := by
      change position (s+1) = _
      rw [position, show position s = _ from ih]
      change nextPosition (r : ℤ) (r : ℤ) = _
      rw [nextPosition,
        if_neg (by omega : ¬ (0 < (r : ℤ) ∧ -(r : ℤ) < r ∧ (r : ℤ) < r)),
        if_neg (by omega : ¬ ((r : ℤ) < 0 ∧ (r : ℤ) < r ∧ (r : ℤ) ≤ -r)),
        if_neg (by omega : ¬ ((r : ℤ) < 0 ∧ (r : ℤ) ≤ r ∧ (r : ℤ) < -r))]
      congr 1
      omega
    have hd := spiral_down (r := (r : ℤ)+1) (by omega) hstart (2*r+1) (by omega)
    have hd' : position ((s+1)+(2*r+1)) = ((r : ℤ)+1, -((r : ℤ)+1)) := by
      rw [hd]
      push_cast
      congr 1
      omega
    have hl := spiral_left (by omega) hd' (2*r+2) (by omega)
    have hl' : position (((s+1)+(2*r+1))+(2*r+2)) = (-((r : ℤ)+1), -((r : ℤ)+1)) := by
      rw [hl]
      push_cast
      congr 1
      omega
    have hu := spiral_up (by omega) hl' (2*r+2) (by omega)
    have hu' : position ((((s+1)+(2*r+1))+(2*r+2))+(2*r+2)) = (-((r : ℤ)+1), (r : ℤ)+1) := by
      rw [hu]
      push_cast
      congr 1
      omega
    have hr := spiral_right (by omega) hu' (2*r+2) (by omega)
    convert hr using 1
    · congr 1
      dsimp [s]
      ring
    · push_cast
      congr 1
      omega

private theorem position_bound (i : ℕ) :
    -(i : ℤ) ≤ (position i).1 ∧ (position i).1 ≤ i ∧
    -(i : ℤ) ≤ (position i).2 ∧ (position i).2 ≤ i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [position]
    simp only [nextPosition]
    split
    · simp +dsimp only
      omega
    · split
      · simp +dsimp only
        omega
      · split <;> simp +dsimp only <;> omega

private theorem offset_mono (a : ℕ → ℕ) : Monotone (bitOffset a) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Nat.le_add_right _ _

private theorem earlier_length {a : ℕ → ℕ} {j n : ℕ} (hj : j < n) :
    bitOffset a j + bitLength (a j) ≤ bitOffset a n :=
  offset_mono a (Nat.succ_le_iff.mpr hj)

private def cells (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {i | (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n}

private def Safe (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i ∈ cells a n, ∀ j ∈ cells a n, ¬ KnightMove (position i) (position j)

private theorem cell_le {a : ℕ → ℕ} {n i : ℕ} (hi : i ∈ cells a n) :
    i ≤ bitOffset a n := by
  rcases hi with ⟨j, hj, k, hk, rfl, _⟩ | rfl
  · have := earlier_length (a := a) hj
    omega
  · exact le_rfl

private theorem knight_symm {x y : ℤ × ℤ} (h : KnightMove x y) : KnightMove y x := by
  unfold KnightMove at *
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
    show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg, Int.natAbs_neg]
  exact h

private theorem knight_irrefl (x : ℤ × ℤ) : ¬ KnightMove x x := by
  simp [KnightMove]

private theorem no_knight_at_corner {s i : ℕ} (hi : i ≤ s) :
    ¬ KnightMove (position i) (position (4 * (s+3) * (s+3+1))) := by
  rw [spiral_corner]
  unfold KnightMove
  have h := (position_bound i).2.1
  have hx : ∀ m : ℕ, m ≤ 2 → ((position i).1 - ((s+3 : ℕ) : ℤ)).natAbs ≠ m := by
    intro m hm he
    rcases Int.natAbs_eq_iff.mp he with he | he <;> omega
  rintro (⟨he, _⟩ | ⟨he, _⟩)
  · exact hx 1 (by decide) he
  · exact hx 2 (by decide) he

private theorem bitLength_pow (k : ℕ) : bitLength (2^k) = k + 1 := by
  simp [bitLength, Nat.log2_two_pow]

private theorem one_at_pow {s k i : ℕ} (hi : OneAt s (2^k) i) : i = s := by
  obtain ⟨j, hj, rfl, hbit⟩ := hi
  rw [bitLength_pow] at hj
  rw [bitLength_pow, Nat.testBit_two_pow, decide_eq_true_eq] at hbit
  omega

/-- A single leading one and a sufficiently far provisional end cell always give an unused move. -/
private theorem escape {a : ℕ → ℕ} {n : ℕ} (h : Safe a n) :
    ∃ v, Eligible a n v ∧ v ≤ 2^(4 * (bitOffset a n + 3) * (bitOffset a n + 4)) := by
  let s := bitOffset a n
  let t := 4 * (s+3) * (s+3+1)
  have ht : 2*s + 1 ≤ t := by dsimp [t]; nlinarith
  let k := t - s - 1
  have hkt : s + (k+1) = t := by dsimp [k]; omega
  refine ⟨2^k, ?_, ?_⟩
  · refine ⟨by positivity, ?_, ?_⟩
    · intro j hj he
      have hlen := earlier_length (a := a) hj
      rw [he, bitLength_pow] at hlen
      change bitOffset a j + (k+1) ≤ s at hlen
      omega
    · have classify : ∀ i, ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
          OneAt s (2^k) i ∨ i = s + bitLength (2^k)) → i ∈ cells a n ∨ i = t := by
        intro i hi
        rcases hi with hprev | hnow | hend
        · exact Or.inl (Or.inl hprev)
        · exact Or.inl (Or.inr (one_at_pow hnow))
        · exact Or.inr (by simpa only [bitLength_pow, hkt] using hend)
      intro i hi j hj
      rcases classify i hi with hi | rfl <;> rcases classify j hj with hj | rfl
      · exact h i hi j hj
      · exact no_knight_at_corner (cell_le hi)
      · exact fun ha => no_knight_at_corner (cell_le hj) (knight_symm ha)
      · exact knight_irrefl _
  · apply Nat.pow_le_pow_right (by decide)
    change k ≤ t
    dsimp [k]
    omega

private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ j < n, a j = b j) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitOffset, bitOffset, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  rw [offset_congr h]
  have point (i : ℕ) :
      (∃ j < n, OneAt (bitOffset a j) (a j) i) ↔
      (∃ j < n, OneAt (bitOffset b j) (b j) i) := by
    have he (j : ℕ) (hj : j < n) : bitOffset a j = bitOffset b j :=
      offset_congr (fun t ht => h t (ht.trans hj))
    constructor
    · rintro ⟨j, hj, hj'⟩
      exact ⟨j, hj, he j hj ▸ h j hj ▸ hj'⟩
    · rintro ⟨j, hj, hj'⟩
      exact ⟨j, hj, (he j hj).symm ▸ (h j hj).symm ▸ hj'⟩
  have unused : (∀ j < n, a j ≠ v) ↔ (∀ j < n, b j ≠ v) := by
    constructor <;> intro hv j hj <;> simpa only [h j hj] using hv j hj
  simp_rw [point, unused]

private theorem safe_next {a : ℕ → ℕ} {n v : ℕ} (hv : Eligible a n v) :
    Safe (Function.update a n v) (n+1) := by
  let b := Function.update a n v
  have hb (i : ℕ) (hi : i < n) : a i = b i := (Function.update_of_ne hi.ne _ _).symm
  have hoff : bitOffset b (n+1) = bitOffset a n + bitLength v := by
    rw [bitOffset, ←offset_congr hb]
    simp [b]
  have sub (i : ℕ) (hi : i ∈ cells b (n+1)) :
      (∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        OneAt (bitOffset a n) v i ∨ i = bitOffset a n + bitLength v := by
    rcases hi with ⟨j, hj, hbit⟩ | hend
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hEq
      · have he := offset_congr (fun t ht => hb t (ht.trans hj))
        exact Or.inl ⟨j, hj, he.symm ▸ (hb j hj).symm ▸ hbit⟩
      · subst j
        apply Or.inr ∘ Or.inl
        rw [offset_congr hb]
        simpa [b] using hbit
    · exact Or.inr (Or.inr (hoff ▸ hend))
  intro i hi j hj
  exact hv.2.2 i (sub i hi) j (sub j hj)

open Classical in
private noncomputable def prefixTable : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 => Function.update (prefixTable n) n (if n = 0 then 0 else sInf {v | Eligible (prefixTable n) n v})

private theorem prefix_keep {j n : ℕ} (hj : j < n) :
    prefixTable (n+1) j = prefixTable n j := by
  rw [prefixTable, Function.update_of_ne hj.ne]

private theorem prefix_stable {j n : ℕ} (hj : j < n) :
    prefixTable n j = prefixTable (j+1) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (prefix_keep hj).trans (ih hj)
    · rfl

private theorem base_safe : Safe (prefixTable 1) 1 := by
  have h0 : prefixTable 1 0 = 0 := by simp [prefixTable]
  have only1 (i : ℕ) (hi : i ∈ cells (prefixTable 1) 1) : i = 1 := by
    rcases hi with ⟨j, hj, hp⟩ | hp
    · obtain rfl : j = 0 := by omega
      simp [h0, OneAt] at hp
    · simpa [bitOffset, bitLength, h0] using hp
  intro i hi j hj
  rw [only1 i hi, only1 j hj]
  exact knight_irrefl _

private theorem prefix_safe {n : ℕ} (hn : 0 < n) : Safe (prefixTable n) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact base_safe
    · rw [prefixTable, if_neg h0]
      apply safe_next
      obtain ⟨v, hv, _⟩ := escape (ih (by omega))
      exact Nat.sInf_mem (show Set.Nonempty {v | Eligible (prefixTable n) n v} from ⟨v, hv⟩)

private noncomputable def greedy (j : ℕ) : ℕ := prefixTable (j+1) j

private theorem greedy_base : greedy 0 = 0 := by simp [greedy, prefixTable]

private theorem greedy_least {n : ℕ} (hn : 0 < n) :
    IsLeast {v | Eligible greedy n v} (greedy n) := by
  have he (v : ℕ) : Eligible (prefixTable n) n v ↔ Eligible greedy n v :=
    eligible_congr (fun _ hj => prefix_stable hj)
  have hh : greedy n = sInf {v | Eligible (prefixTable n) n v} := by
    simp [greedy, prefixTable, hn.ne']
  rw [hh]
  obtain ⟨v, hv, _⟩ := escape (prefix_safe hn)
  refine ⟨(he _).mp (Nat.sInf_mem (show Set.Nonempty {v | Eligible (prefixTable n) n v} from ⟨v, hv⟩)), ?_⟩
  intro w hw
  exact Nat.sInf_le ((he _).mpr hw)

private theorem bitLength_ones (k : ℕ) (hk : 0 < k) :
    bitLength (2^k - 1) = k := by
  have hp (j : ℕ) : 0 < 2^j := by positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hlo : 2^d ≤ 2^(d+1) - 1 := by rw [pow_succ]; have := hp d; omega
  have hhi : 2^(d+1) - 1 < 2^(d+1) := by have := hp (d+1); omega
  have hne : 2^(d+1) - 1 ≠ 0 := by have := hp d; omega
  have h1 : d ≤ (2^(d+1) - 1).log2 := by
    by_contra! hh
    exact (not_lt_of_ge hlo) ((Nat.log2_lt hne).mp hh)
  have h2 : (2^(d+1) - 1).log2 < d+1 := (Nat.log2_lt hne).mpr hhi
  change (2^(d+1)-1).log2 + 1 = d+1
  omega

private theorem cell_subset {a : ℕ → ℕ} {n x y : ℕ}
    (hlen : bitLength x = bitLength y)
    (hbits : ∀ j, x.testBit j = true → y.testBit j = true)
    (hy : Eligible a n y) (hx : 0 < x) (huse : ∀ j < n, a j ≠ x) :
    Eligible a n x := by
  have sub (i : ℕ) :
      OneAt (bitOffset a n) x i → OneAt (bitOffset a n) y i := by
    rintro ⟨j, hj, he, ht⟩
    exact ⟨j, hlen ▸ hj, he, hlen ▸ hbits _ ht⟩
  refine ⟨hx, huse, ?_⟩
  intro i hi j hj
  have lift (i : ℕ) :
      ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ OneAt (bitOffset a n) x i ∨
        i = bitOffset a n + bitLength x) →
      ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ OneAt (bitOffset a n) y i ∨
        i = bitOffset a n + bitLength y) := by
    rintro (hp | hc | he)
    · exact Or.inl hp
    · exact Or.inr (Or.inl (sub i hc))
    · exact Or.inr (Or.inr (hlen ▸ he))
  exact hy.2.2 i (lift i hi) j (lift j hj)

/-- Within a fixed length, erasing ones cannot create an attack or change the next leading cell. -/
private theorem attained_of_subword {n x : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hxy : x ≤ greedy n) (hlen : bitLength x = bitLength (greedy n))
    (hbits : ∀ j, x.testBit j = true → (greedy n).testBit j = true) :
    ∃ i ≤ n, greedy i = x := by
  by_cases hused : ∃ i < n, greedy i = x
  · obtain ⟨i, hi, hix⟩ := hused
    exact ⟨i, hi.le, hix⟩
  · have h := greedy_least hn
    have he := cell_subset hlen hbits h.1 hx (fun i hi he => hused ⟨i, hi, he⟩)
    exact ⟨n, le_rfl, le_antisymm (h.2 he) hxy⟩

private theorem covered_of_ones {x n : ℕ} (hx : 0 < x)
    (h : greedy n = 2^(bitLength x)-1) : ∃ i, greedy i = x := by
  have hk : 0 < bitLength x := by unfold bitLength; omega
  have hy : 0 < 2^(bitLength x)-1 := by
    have hp : 1 < 2^(bitLength x) := Nat.one_lt_pow hk.ne' (by decide)
    omega
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst n
    rw [greedy_base] at h
    omega
  have hxlt : x < 2^(bitLength x) :=
    by simpa only [bitLength, Nat.log2_eq_log_two] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  obtain ⟨i, _, hi⟩ := attained_of_subword hn hx (by rw [h]; omega)
    (by rw [h, bitLength_ones _ hk]) (by
      intro j hj
      rw [h, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      by_contra! hbad
      have hle : 2^(bitLength x) ≤ 2^j := Nat.pow_le_pow_right (by decide) hbad
      rw [Nat.testBit_lt_two_pow (hxlt.trans_le hle)] at hj
      contradiction)
  exact ⟨i, hi⟩

/-- The rule has a well-defined advance at each stage, with an explicit finite search bound. -/
theorem greedy_search_bound {n : ℕ} (hn : 0 < n) :
    greedy n ≤ 2^(4 * (bitOffset greedy n + 3) * (bitOffset greedy n + 4)) := by
  have he (v : ℕ) : Eligible (prefixTable n) n v ↔ Eligible greedy n v :=
    eligible_congr (fun _ hj => prefix_stable hj)
  have ho : bitOffset (prefixTable n) n = bitOffset greedy n :=
    offset_congr (fun _ hj => prefix_stable hj)
  obtain ⟨v, hv, hb⟩ := escape (prefix_safe hn)
  rw [ho] at hb
  exact ((greedy_least hn).2 ((he _).mp hv)).trans hb

private theorem unique_greedy {a : ℕ → ℕ} (h0 : a 0 = 0)
    (ha : ∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) :
    ∀ n, a n = greedy n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact h0.trans greedy_base.symm
    · have hp : 0 < n := Nat.pos_of_ne_zero hn
      have hmem (v : ℕ) :
          Eligible a n v ↔ Eligible greedy n v := eligible_congr ih
      apply le_antisymm
      · exact (ha n hp).2 ((hmem _).mpr (greedy_least hp).1)
      · exact (greedy_least hp).2 ((hmem _).mp (ha n hp).1)

/-- Occurrence of the all-ones words with odd positive length. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, Odd k → ∃ n, a n = 2^k-1

/-- Occurrence of the all-ones words with even positive length. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, 0 < k → Even k → ∃ n, a n = 2^k-1

/-- If the greedy sequence covers all integers, both families of all-ones words occur. -/
theorem necessary (h : ∃ a : ℕ → ℕ, a 0 = 0 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, ∃ n : ℕ, a n = v) : H1 ∧ H2 := by
  obtain ⟨a, h0, ha, hcov⟩ := h
  have hits (v : ℕ) : ∃ n, greedy n = v := by
    obtain ⟨n, hn⟩ := hcov v
    exact ⟨n, (unique_greedy h0 ha n).symm.trans hn⟩
  have hits' (b : ℕ → ℕ) (h0' : b 0 = 0)
      (hb : ∀ n, 0 < n → IsLeast {v | Eligible b n v} (b n)) (v : ℕ) :
      ∃ n, b n = v := by
    obtain ⟨n, hn⟩ := hits v
    exact ⟨n, (unique_greedy h0' hb n).trans hn⟩
  exact ⟨fun b h0' hb k _ => hits' b h0' hb _,
    fun b h0' hb k _ _ => hits' b h0' hb _⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396603.main := by
  intro ho he
  refine ⟨greedy, greedy_base, fun _ hn => greedy_least hn, ?_⟩
  intro v
  by_cases hz : v = 0
  · exact ⟨0, greedy_base.trans hz.symm⟩
  · have hk : 0 < bitLength v := Nat.zero_lt_succ _
    obtain ⟨n, hn⟩ : ∃ n, greedy n = 2^(bitLength v)-1 := by
      rcases Nat.even_or_odd (bitLength v) with hev | hod
      · exact he greedy greedy_base (fun _ hn => greedy_least hn) _ hk hev
      · exact ho greedy greedy_base (fun _ hn => greedy_least hn) _ hod
    exact covered_of_ones (Nat.pos_of_ne_zero hz) hn

end OMA.R_oeis_a396603_R1
