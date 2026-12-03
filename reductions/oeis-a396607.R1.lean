import OMAStatements.S_oeis_a396607
import Mathlib

/-!
An unused power of two can place its only one at the validated start,
and its provisional one at an explicit distant spiral corner. This
proves existence and uniqueness of the exact unbounded greedy sequence.

At the occurrence of an all-ones word, every smaller word of that
binary length could replace it without creating additional conflicts.
Therefore every such word already occurred. It is sufficient to cover
the all-ones words, one per positive length.
-/

namespace OMA.R_oeis_a396607_R1
open OMA.S_oeis_a396607

private theorem segment {m len : ℕ} {f : ℕ → ℤ × ℤ}
    (h₀ : position m = f 0)
    (hs : ∀ i < len, nextPosition (f i).1 (f i).2 = f (i+1)) :
    ∀ i ≤ len, position (m+i) = f i := by
  intro i hi
  induction i with
  | zero => simpa
  | succ i ih =>
    have he := ih (by omega)
    rw [show m + (i + 1) = (m + i) + 1 by omega, position, he]
    exact hs i (by omega)

private theorem one_ring (m r : ℕ)
    (h : position m = ((r : ℤ), (r : ℤ))) :
    position (m + 8*(r+1)) = (((r+1 : ℕ) : ℤ), ((r+1 : ℕ) : ℤ)) := by
  let q := r + 1
  have hq : 0 < q := by omega
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hstart : position (m+1) = ((q : ℤ), (q : ℤ)-1) := by
    rw [position, h]
    have hr : (0 : ℤ) ≤ r := by positivity
    simp [nextPosition, q]
  have hright : position (m+1+(2*q-1)) = ((q : ℤ), -(q : ℤ)) := by
    have hstep (i : ℕ) (hi : i < 2*q-1) :
        nextPosition (q : ℤ) ((q : ℤ)-1-(i : ℤ)) = ((q : ℤ), (q : ℤ)-1-((i+1 : ℕ) : ℤ)) := by
      have hi' : (i : ℤ) + 1 < 2*(q : ℤ) := by exact_mod_cast (show i+1 < 2*q by omega)
      have hi0 : (0 : ℤ) ≤ i := by positivity
      rw [nextPosition, if_pos ⟨hq', by omega, by omega⟩]
      congr 1
      push_cast
      omega
    have hs := segment (m := m+1) (len := 2*q-1)
      (f := fun i => ((q : ℤ), (q : ℤ)-1-(i : ℤ))) (by simpa using hstart) hstep _ le_rfl
    rw [hs]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2*q)]
    push_cast
    omega
  have hbottom : position (m+1+(2*q-1)+2*q) = (-(q : ℤ), -(q : ℤ)) := by
    have hstep (i : ℕ) (hi : i < 2*q) :
        nextPosition ((q : ℤ)-(i : ℤ)) (-(q : ℤ)) = ((q : ℤ)-((i+1 : ℕ) : ℤ), -(q : ℤ)) := by
      have hi' : (i : ℤ) < 2*(q : ℤ) := by exact_mod_cast hi
      have hi0 : (0 : ℤ) ≤ i := by positivity
      rw [nextPosition, if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
      congr 1
      push_cast
      omega
    have hs := segment (m := m+1+(2*q-1)) (len := 2*q)
      (f := fun i => ((q : ℤ)-(i : ℤ), -(q : ℤ))) (by simpa using hright) hstep _ le_rfl
    rw [hs]
    congr 1
    push_cast
    omega
  have hleft : position (m+1+(2*q-1)+2*q+2*q) = (-(q : ℤ), (q : ℤ)) := by
    have hstep (i : ℕ) (hi : i < 2*q) :
        nextPosition (-(q : ℤ)) (-(q : ℤ)+(i : ℤ)) = (-(q : ℤ), -(q : ℤ)+((i+1 : ℕ) : ℤ)) := by
      have hi' : (i : ℤ) < 2*(q : ℤ) := by exact_mod_cast hi
      have hi0 : (0 : ℤ) ≤ i := by positivity
      rw [nextPosition, if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega, by omega⟩]
      congr 1
      push_cast
      omega
    have hs := segment (m := m+1+(2*q-1)+2*q) (len := 2*q)
      (f := fun i => (-(q : ℤ), -(q : ℤ)+(i : ℤ))) (by simpa using hbottom) hstep _ le_rfl
    rw [hs]
    congr 1
    push_cast
    omega
  have htop : position (m+1+(2*q-1)+2*q+2*q+2*q) = ((q : ℤ), (q : ℤ)) := by
    have hstep (i : ℕ) (hi : i < 2*q) :
        nextPosition (-(q : ℤ)+(i : ℤ)) (q : ℤ) = (-(q : ℤ)+((i+1 : ℕ) : ℤ), (q : ℤ)) := by
      have hi' : (i : ℤ) < 2*(q : ℤ) := by exact_mod_cast hi
      have hi0 : (0 : ℤ) ≤ i := by positivity
      rw [nextPosition, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1
      push_cast
      omega
    have hs := segment (m := m+1+(2*q-1)+2*q+2*q) (len := 2*q)
      (f := fun i => (-(q : ℤ)+(i : ℤ), (q : ℤ))) (by simpa using hleft) hstep _ le_rfl
    rw [hs]
    congr 1
    push_cast
    omega
  convert htop using 2
  omega

theorem corner (r : ℕ) : position (4*r*(r+1)) = ((r:ℤ), (r:ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    convert one_ring (4*r*(r+1)) r ih using 2
    ring

private theorem next_x_le (x y : ℤ) : (nextPosition x y).1 ≤ x+1 := by
  unfold nextPosition
  split_ifs <;> simp <;> omega

private theorem position_x_le (i : ℕ) : (position i).1 ≤ (i : ℤ) := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hstep : position (i+1) = nextPosition (position i).1 (position i).2 := by
      rw [position]
    rw [hstep]
    have := next_x_le (position i).1 (position i).2
    omega

private theorem position_far {i r : ℕ} (h : i+2 ≤ r) :
    ¬ DiagonallyAdjacent (position i) (position (4*r*(r+1))) := by
  rw [corner]
  intro ha
  have hx := position_x_le i
  have hh : ((position i).1 - (r : ℤ)).natAbs = 1 := ha.1
  omega

private theorem diagonal_symm {u v : ℤ×ℤ} :
    DiagonallyAdjacent u v ↔ DiagonallyAdjacent v u := by
  unfold DiagonallyAdjacent
  dsimp
  omega

private theorem no_self_diag (v : ℤ×ℤ) : ¬ DiagonallyAdjacent v v := by
  simp [DiagonallyAdjacent]

private def Past (a : ℕ → ℕ) (n i : ℕ) : Prop :=
  ∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i

private def Good (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j : ℕ, (Past a n i ∨ i = bitOffset a n) →
    (Past a n j ∨ j = bitOffset a n) →
    ¬ DiagonallyAdjacent (position i) (position j)

private theorem offset_mono (a : ℕ → ℕ) : Monotone (bitOffset a) :=
  monotone_nat_of_le_succ fun n => by rw [bitOffset]; omega

private theorem past_lt {a : ℕ → ℕ} {n i : ℕ} (hi : Past a n i) :
    i < bitOffset a n := by
  obtain ⟨j, hj, k, hk, hidx, hbit⟩ := hi
  have hbound := offset_mono a (show j+1≤n by omega)
  rw [bitOffset] at hbound
  omega

private theorem one_pow (s k i : ℕ) : OneAt s (2^k) i ↔ i = s := by
  have hl : bitLength (2^k) = k+1 := by simp [bitLength, Nat.log2_two_pow]
  unfold OneAt
  rw [hl]
  constructor
  · rintro ⟨j,hj,rfl,hb⟩
    have heq : k + 1 - 1 - j = k := by
      by_contra! hn
      have hn' : k ≠ k-j := by omega
      have hz := Nat.testBit_two_pow_of_ne hn'
      simpa [show k+1-1-j = k-j by omega, hz] using hb
    omega
  · intro h
    refine ⟨0, by omega, by omega, ?_⟩
    simp

theorem safe_power {a : ℕ → ℕ} {n : ℕ} (h : Good a n) :
    ∃ k ≤ 4*(bitOffset a n+2)*(bitOffset a n+3), Eligible a n (2^k) := by
  let s := bitOffset a n
  let r := s+2
  let b := 4*r*(r+1)
  let k := b-s-1
  have hs : 2*s+1 ≤ b := by
    dsimp [b,r]
    nlinarith
  have hb : s+bitLength (2^k) = b := by
    simp [bitLength, Nat.log2_two_pow]
    dsimp [k]
    omega
  refine ⟨k, (show k ≤ b by exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)), by positivity, ?_, ?_⟩
  · intro j hj he
    have hl := congrArg bitLength he
    simp [bitLength, Nat.log2_two_pow] at hl
    have hbound := offset_mono a (show j+1≤n by omega)
    rw [bitOffset] at hbound
    change bitOffset a j + (a j).log2 + 1 ≤ s at hbound
    dsimp [k] at hl
    omega
  · intro i hi j hj
    change (Past a n i ∨ OneAt s (2^k) i ∨ i=s+bitLength (2^k)) at hi
    change (Past a n j ∨ OneAt s (2^k) j ∨ j=s+bitLength (2^k)) at hj
    rw [one_pow, hb, ← or_assoc] at hi hj
    rcases hi with hi | rfl
    · rcases hj with hj | rfl
      · exact h i j hi hj
      · apply position_far
        rcases hi with hi | hi
        · have := past_lt hi
          dsimp [r,s]
          omega
        · omega
    · rcases hj with hj | rfl
      · rw [diagonal_symm]
        apply position_far
        rcases hj with hj | hj
        · have := past_lt hj
          dsimp [r,s]
          omega
        · omega
      · exact no_self_diag _

private theorem offset_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) :
    bitOffset a n = bitOffset b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitOffset, bitOffset, ih fun i hi => h i (by omega), h n (by omega)]

private theorem past_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) (x : ℕ) :
    Past a n x ↔ Past b n x := by
  unfold Past
  apply exists_congr
  intro i
  by_cases hi : i<n
  · have hoff := offset_congr (a := a) (b := b) (n := i) (fun j hj => h j (by omega))
    rw [hoff, h i hi]
  · simp [hi]

private theorem eligible_congr {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, a i = b i) (x : ℕ) :
    Eligible a n x ↔ Eligible b n x := by
  unfold Eligible
  dsimp only
  change (0<x ∧ (∀ j<n, a j ≠ x) ∧
    ∀ i, (Past a n i ∨ OneAt (bitOffset a n) x i ∨ i=bitOffset a n+bitLength x) →
      ∀ j, (Past a n j ∨ OneAt (bitOffset a n) x j ∨ j=bitOffset a n+bitLength x) →
        ¬ DiagonallyAdjacent (position i) (position j)) ↔
    (0<x ∧ (∀ j<n, b j ≠ x) ∧
    ∀ i, (Past b n i ∨ OneAt (bitOffset b n) x i ∨ i=bitOffset b n+bitLength x) →
      ∀ j, (Past b n j ∨ OneAt (bitOffset b n) x j ∨ j=bitOffset b n+bitLength x) →
        ¬ DiagonallyAdjacent (position i) (position j))
  have hneq : (∀ j<n, a j ≠ x) ↔ (∀ j<n, b j ≠ x) := by
    constructor <;> intro h' j hj
    · rw [← h j hj]; exact h' j hj
    · rw [h j hj]; exact h' j hj
  simp only [offset_congr h, past_congr h, hneq]

private theorem good_extend {a : ℕ → ℕ} {n v : ℕ} (h : Eligible a n v) :
    Good (Function.update a n v) (n+1) := by
  let b := Function.update a n v
  let s := bitOffset a n
  have hsame : ∀ i < n, b i = a i := fun i hi => Function.update_of_ne (by omega) _ _
  have hv : b n = v := Function.update_self _ _ _
  have hs : bitOffset b n = s := offset_congr hsame
  have hnext : bitOffset b (n+1) = s+bitLength v := by rw [bitOffset, hs, hv]
  have hin {i : ℕ} (hi : Past b (n+1) i ∨ i = bitOffset b (n+1)) :
      Past a n i ∨ OneAt s v i ∨ i = s+bitLength v := by
    rcases hi with ⟨q, hq, hbit⟩ | hi
    · by_cases hqn : q=n
      · subst q
        exact Or.inr (Or.inl (by rwa [hs,hv] at hbit))
      · have hq' : q<n := by omega
        have hqo := offset_congr (a := b) (b := a) (n := q) (fun j hj => hsame j (by omega))
        rw [hqo, hsame q hq'] at hbit
        exact Or.inl ⟨q,hq',hbit⟩
    · exact Or.inr (Or.inr (by rwa [hnext] at hi))
  intro i j hi hj
  exact h.2.2 i (hin hi) j (hin hj)

private theorem good_first : Good (fun _ => 0) 1 := by
  have noPast (i : ℕ) : ¬ Past (fun _ => 0) 1 i := by
    intro h
    obtain ⟨j,hj,k,hk,hi,hb⟩ := h
    simp at hb
  intro i j hi hj
  rcases hi.resolve_left (noPast i) with rfl
  rcases hj.resolve_left (noPast j) with rfl
  exact no_self_diag _

private noncomputable def prefixSequence : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 => Function.update (prefixSequence n) (n+1) (sInf {v | Eligible (prefixSequence n) (n+1) v})

private noncomputable def greedy (n : ℕ) : ℕ := prefixSequence n n

private theorem prefix_eq {n i : ℕ} (h : i ≤ n) : prefixSequence n i = greedy i := by
  induction n with
  | zero =>
    have hzero : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h' : i=n+1
    · subst i; rfl
    · rw [prefixSequence, Function.update_of_ne h']
      exact ih (by omega)

private theorem prefix_good (n : ℕ) : Good (prefixSequence n) (n+1) := by
  induction n with
  | zero => exact good_first
  | succ n ih =>
    obtain ⟨k, hk, he⟩ := safe_power ih
    have hne : {v | Eligible (prefixSequence n) (n+1) v}.Nonempty := ⟨_,he⟩
    rw [prefixSequence]
    exact good_extend (csInf_mem hne)

theorem greedy_spec (n : ℕ) (hn : 0<n) : IsLeast {v | Eligible greedy n v} (greedy n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  have eqSet : {v | Eligible greedy (k+1) v} = {v | Eligible (prefixSequence k) (k+1) v} := by
    ext x
    exact eligible_congr (fun i hi => (prefix_eq (by omega)).symm) x
  rw [eqSet]
  have he : greedy (k+1) = sInf {v | Eligible (prefixSequence k) (k+1) v} := by simp [greedy, prefixSequence]
  rw [he]
  obtain ⟨t, _, h⟩ := safe_power (prefix_good k)
  exact isLeast_csInf ⟨_,h⟩

theorem greedy_bound (n : ℕ) (hn : 0<n) :
    greedy n ≤ 2^(4*(bitOffset greedy n+2)*(bitOffset greedy n+3)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  obtain ⟨t, ht, hd⟩ := safe_power (prefix_good k)
  have he : ∀ i < k+1, prefixSequence k i = greedy i := fun i hi => prefix_eq (by omega)
  have hgreedy := (greedy_spec (k+1) (by omega)).2 ((eligible_congr he _).mp hd)
  have ht' : t ≤ 4*(bitOffset greedy (k+1)+2)*(bitOffset greedy (k+1)+3) := by
    rwa [offset_congr he] at ht
  exact hgreedy.trans (Nat.pow_le_pow_right (by decide) ht')

theorem greedy_unique {a : ℕ → ℕ} (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, 0<n → IsLeast {v | Eligible a n v} (a n)) :
    a = greedy := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n=0
    · subst n; exact ha0
    · have hn : 0<n := by omega
      have he : {v | Eligible a n v} = {v | Eligible greedy n v} := by
        ext x
        exact eligible_congr ih x
      have hspec := ha n hn
      rw [he] at hspec
      exact hspec.unique (greedy_spec n hn)

theorem power_occurs_iff_length (k : ℕ) :
    (∃ n : ℕ, greedy n = 2^k) ↔ ∃ n : ℕ, 0<n ∧ bitLength (greedy n) = k+1 := by
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n, ?_, by rw [hn]; simp [bitLength, Nat.log2_two_pow]⟩
    by_contra! hz
    have hzero : n=0 := by omega
    subst n
    change 0 = 2^k at hn
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  · rintro ⟨n,hn,hL⟩
    by_cases hprev : ∃ j : ℕ, j<n ∧ greedy j=2^k
    · obtain ⟨j,_,hj⟩ := hprev
      exact ⟨j,hj⟩
    · have hleast := greedy_spec n hn
      have hp : 0 < greedy n := hleast.1.1
      have hlog : (greedy n).log2 = k := by
        unfold bitLength at hL
        omega
      have hpowL : bitLength (2^k)=bitLength (greedy n) := by
        rw [hL]
        simp [bitLength, Nat.log2_two_pow]
      have hfirst : OneAt (bitOffset greedy n) (greedy n) (bitOffset greedy n) := by
        refine ⟨0, by omega, by simp, ?_⟩
        have he : bitLength (greedy n)-1-0 = (greedy n).log2 := by simp [bitLength]
        rw [he]
        exact Nat.testBit_log2 hp.ne'
      have hminor : Eligible greedy n (2^k) := by
        refine ⟨by positivity, fun i hi he => hprev ⟨i,hi,he⟩, ?_⟩
        have inc {i : ℕ} :
            (Past greedy n i ∨ OneAt (bitOffset greedy n) (2^k) i ∨
              i=bitOffset greedy n+bitLength (2^k)) →
            (Past greedy n i ∨ OneAt (bitOffset greedy n) (greedy n) i ∨
              i=bitOffset greedy n+bitLength (greedy n)) := by
          rw [hpowL, one_pow]
          intro hi
          rcases hi with hi | he | hi
          · exact Or.inl hi
          · rw [he]
            exact Or.inr (Or.inl hfirst)
          · exact Or.inr (Or.inr hi)
        intro i hi j hj
        exact hleast.1.2.2 i (inc hi) j (inc hj)
      have hlow : 2^k ≤ greedy n := by
        rw [← hlog]
        exact (Nat.le_log2 hp.ne').mp le_rfl
      exact ⟨n, le_antisymm (hleast.2 hminor) hlow⟩

private theorem repunit_length (k : ℕ) : bitLength (2^(k+1)-1) = k+1 := by
  have hp : 0 < (2:ℕ)^k := by positivity
  have hlo : 2^k ≤ 2^(k+1)-1 := by rw [pow_succ]; omega
  have hhi : 2^(k+1)-1 < 2^(k+1) := by rw [pow_succ]; omega
  have hn : (2^(k+1)-1 : ℕ) ≠ 0 := by omega
  have hloglo := (Nat.le_log2 hn).mpr hlo
  have hloghi := (Nat.log2_lt hn).mpr hhi
  unfold bitLength
  omega

/-- Once the all-ones word of a given length occurs, all positive words of that
length have occurred. A smaller mask has the same provisional position. -/
theorem repunit_covers_length (n v k : ℕ) (hv : 0<v) (hL : bitLength v = k+1)
    (hrep : greedy n = 2^(k+1)-1) : ∃ j ≤ n, greedy j = v := by
  have hpow : 1 < (2:ℕ)^(k+1) := by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have hn : 0<n := by
    by_contra! hn
    have hz : n=0 := by omega
    subst n
    change 0 = 2^(k+1)-1 at hrep
    omega
  by_cases hearly : ∃ j < n, greedy j=v
  · obtain ⟨j,hj,h⟩ := hearly
    exact ⟨j,hj.le,h⟩
  · have hleast := greedy_spec n hn
    have hminor : Eligible greedy n v := by
      refine ⟨hv,fun i hi h => hearly ⟨i,hi,h⟩,?_⟩
      have hlen : bitLength v = bitLength (greedy n) := by rw [hL,hrep,repunit_length]
      have inc {i : ℕ} :
          (Past greedy n i ∨ OneAt (bitOffset greedy n) v i ∨
            i=bitOffset greedy n+bitLength v) →
          (Past greedy n i ∨ OneAt (bitOffset greedy n) (greedy n) i ∨
            i=bitOffset greedy n+bitLength (greedy n)) := by
        intro hi
        rcases hi with hh | ⟨t,ht,rfl,hbit⟩ | hh
        · exact Or.inl hh
        · apply Or.inr ∘ Or.inl
          refine ⟨t,hlen ▸ ht,rfl,?_⟩
          rw [hlen.symm,hL,hrep,Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        · exact Or.inr (Or.inr (by rwa [← hlen]))
      intro i hi j hj
      exact hleast.1.2.2 i (inc hi) j (inc hj)
    have h := hleast.2 hminor
    have hlog : v.log2 < k+1 := by unfold bitLength at hL; omega
    have hvmax := (Nat.log2_lt hv.ne').mp hlog
    exact ⟨n,le_rfl,by omega⟩


/-- The all-ones words characterize surjectivity for the exact greedy rule. -/
theorem surjective_iff_repunits {a : ℕ → ℕ} (ha0 : a 0 = 0)
    (ha : ∀ n : ℕ, 0<n → IsLeast {v | Eligible a n v} (a n)) :
    (∀ v : ℕ, ∃ n : ℕ, a n = v) ↔ (∀ k : ℕ, ∃ n : ℕ, a n = 2^(k+1)-1) := by
  constructor
  · intro h k
    exact h _
  · rw [greedy_unique ha0 ha]
    intro h v
    by_cases hv : v=0
    · subst v
      exact ⟨0,rfl⟩
    · obtain ⟨n,hn⟩ := h v.log2
      obtain ⟨j,_,hj⟩ := repunit_covers_length n v v.log2 (Nat.pos_of_ne_zero hv) rfl hn
      exact ⟨j,hj⟩

/-- Every positive binary length occurs in the greedy sequence. This is also
equivalent to occurrence of every positive power of two. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0<n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, ∃ n : ℕ, 0<n ∧ bitLength (a n) = k+1

/-- For every length known to occur, the word with all bits one occurs as well. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0<n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, (∃ n : ℕ, 0<n ∧ bitLength (a n) = k+1) → ∃ n : ℕ, a n = 2^(k+1)-1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396607.main := by
  intro lengths repunits
  refine ⟨greedy, rfl, greedy_spec, ?_⟩
  exact (surjective_iff_repunits rfl greedy_spec).mpr fun k =>
    repunits greedy rfl greedy_spec k (lengths greedy rfl greedy_spec k)

end OMA.R_oeis_a396607_R1
