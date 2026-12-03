import OMAStatements.S_oeis_a285332
import Mathlib

/-!
The map used in both hypotheses encodes a number's prime divisors by their
zero-based prime indices as a binary mask. Every positive integer is reached
once its mask is reached. The left branch gives the radical, and the right
branch traverses the higher integers with the same prime divisors.
-/

namespace OMA.R_oeis_a285332_R1
open OMA.S_oeis_a285332

/-- There is no periodic point above one. -/
def H1 : Prop :=
  let f (n : ℕ) := Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime))
  ∀ n > 1, ∀ j > 0, f^[j] n ≠ n

/-- Each orbit is bounded. -/
def H2 : Prop :=
  let f (n : ℕ) := Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime))
  ∀ n, ∃ b, ∀ j, f^[j] n ≤ b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a285332.main := by
  classical
  intro ha hb
  let primeAt := Nat.nth Nat.Prime
  let ancestor (n : ℕ) := Finset.equivBitIndices.symm (n.primeFactors.image (Nat.count Nat.Prime))
  let radical (n : ℕ) := ∏ p ∈ n.primeFactors, p
  have prod_bits (n : ℕ) : binaryPrimeProduct n = (Finset.equivBitIndices n).prod primeAt := by
    unfold binaryPrimeProduct
    congr 1
    ext i
    rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      have hi : i ∈ n.bitIndices := by simpa [Nat.mem_bitIndices, Nat.testBit_eq_decide_div_mod_eq] using h
      exact ⟨Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (Nat.two_pow_le_of_mem_bitIndices hi)), h⟩
  have primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have factors_prod (s : Finset ℕ) : (s.prod primeAt).primeFactors = s.image primeAt := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Nat.primeFactors_mul (primeAt_prime i).ne_zero
        (Finset.prod_ne_zero_iff.mpr fun j _ => (primeAt_prime j).ne_zero), (primeAt_prime i).primeFactors,
        ih, Finset.image_insert, Finset.singleton_union]
  have ancestor_left (n : ℕ) : ancestor (binaryPrimeProduct n) = n := by
    unfold ancestor
    rw [prod_bits, factors_prod, Finset.image_image]
    simp [Function.comp_def, primeAt, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have left_ancestor (n : ℕ) : binaryPrimeProduct (ancestor n) = radical n := by
    rw [prod_bits]
    unfold ancestor radical
    rw [Equiv.apply_symm_apply, Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro p hp
      exact Nat.nth_count (Nat.prime_of_mem_primeFactors hp)
    · intro a ha b hb h
      simpa [primeAt, Nat.nth_count (Nat.prime_of_mem_primeFactors ha), Nat.nth_count (Nat.prime_of_mem_primeFactors hb)]
        using congrArg primeAt h
  have radical_le {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
    Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have factors_radical (n : ℕ) : (radical n).primeFactors = n.primeFactors := by
    rw [← left_ancestor, prod_bits, factors_prod]
    unfold ancestor
    rw [Equiv.apply_symm_apply, Finset.image_image]
    ext p
    simp only [Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [primeAt, Nat.nth_count (Nat.prime_of_mem_primeFactors hq)] using hq
    · intro h
      exact ⟨p,h,Nat.nth_count (Nat.prime_of_mem_primeFactors h)⟩
  have left_zero : binaryPrimeProduct 0 = 1 := by simp [prod_bits]
  have left_one : binaryPrimeProduct 1 = 2 := by simp [prod_bits, primeAt, Nat.nth_prime_zero_eq_two]
  have left_inj : Function.Injective binaryPrimeProduct := fun x y h => by
    simpa only [ancestor_left] using congrArg ancestor h
  have left_pos (x : ℕ) : 0 < binaryPrimeProduct x := by
    rw [prod_bits]; exact Finset.prod_pos fun i _ => (primeAt_prime i).pos
  have left_gt_one {x : ℕ} (hx : 0 < x) : 1 < binaryPrimeProduct x := by
    have := left_pos x
    have : binaryPrimeProduct x ≠ 1 := fun h => (Nat.ne_of_gt hx) (left_inj (h.trans left_zero.symm))
    omega
  have radical_gt_one {x : ℕ} (hx : 1 < x) : 1 < radical x := by
    rw [← Nat.nonempty_primeFactors, factors_radical, Nat.nonempty_primeFactors]
    exact hx
  let sameAbove (x : ℕ) := {k : ℕ | x < k ∧ k.primeFactors = x.primeFactors}
  let next (x : ℕ) := sInf (sameAbove x)
  have next_least {x : ℕ} (hx : 1 < x) : IsLeast (sameAbove x) (next x) := by
    apply isLeast_csInf
    refine ⟨x*x, ?_, ?_⟩
    · nlinarith
    · rw [Nat.primeFactors_mul (by omega) (by omega), Finset.union_idempotent]
  have next_inj {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (h : next x = next y) : x = y := by
    have ord (a b : ℕ) (ha : 1 < a) (hb : 1 < b) (hab : a < b) (he : next a = next b) : False := by
      have fac := (next_least ha).1.2
      rw [he, (next_least hb).1.2] at fac
      exact ((next_least hb).1.1.not_ge) (he ▸ (next_least ha).2 ⟨hab,fac⟩)
    exact le_antisymm (le_of_not_gt fun hl => ord y x hy hx hl h.symm)
      (le_of_not_gt fun hl => ord x y hx hy hl h)
  have disjoint_next {x y : ℕ} (hy : 1 < y) : binaryPrimeProduct x ≠ next y := by
    intro h
    have he : radical (next y) = radical y := by simp only [radical, (next_least hy).1.2]
    rw [← h, ← left_ancestor, ancestor_left] at he
    have := radical_le (show 0 < y by omega)
    have := (next_least hy).1.1
    omega
  change ∀ n > 1, ∀ j > 0, ancestor^[j] n ≠ n at ha
  change ∀ n, ∃ b, ∀ j, ancestor^[j] n ≤ b at hb
  let val : ℕ → ℕ := Nat.binaryRecFromOne (motive := fun _ => ℕ) 1 2
    (fun b _ _ v => if b then next v else binaryPrimeProduct v)
  have val_zero : val 0 = 1 := Nat.binaryRecFromOne_zero _ _ _
  have val_one : val 1 = 2 := by simp [val]
  have val_left {i : ℕ} (hi : 0 < i) : val (2*i) = binaryPrimeProduct (val i) := by
    change val (Nat.bit false i) = _
    exact Nat.binaryRecFromOne_eq false i hi.ne'
  have val_right {i : ℕ} (hi : 0 < i) : val (2*i+1) = next (val i) := by
    change val (Nat.bit true i) = _
    exact Nat.binaryRecFromOne_eq true i hi.ne'
  have val_gt_one {i : ℕ} (hi : 0 < i) : 1 < val i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases e : i = 1
      · simp [e,val_one]
      have hp : 1 < val (i/2) := ih (i/2) (by omega) (by omega)
      by_cases ev : i % 2 = 0
      · rw [show i = 2*(i/2) by omega, val_left (by omega)]
        exact left_gt_one (by omega)
      · rw [show i = 2*(i/2)+1 by omega, val_right (by omega)]
        exact hp.trans (next_least hp).1.1
  have val_large {i : ℕ} (hi : 1 < i) : 2 < val i := by
    have hp := val_gt_one (i := i/2) (by omega)
    by_cases ev : i % 2 = 0
    · rw [show i = 2*(i/2) by omega, val_left (by omega)]
      have := left_gt_one (x := val (i/2)) (by omega)
      have hh : binaryPrimeProduct (val (i/2)) ≠ 2 := fun h => (Nat.ne_of_gt hp) (left_inj (h.trans left_one.symm))
      omega
    · rw [show i = 2*(i/2)+1 by omega, val_right (by omega)]
      have := (next_least hp).1.1
      omega
  -- Distinct tree addresses have distinct values.
  have vals_injective : Function.Injective val := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro j h
      by_cases hi : 1 < i
      · by_cases hj : 1 < j
        · have pi := val_gt_one (i := i/2) (by omega)
          have pj := val_gt_one (i := j/2) (by omega)
          have hrec : val (i/2) = val (j/2) → i/2 = j/2 := fun hh => ih (i/2) (by omega) hh
          by_cases ei : i%2 = 0 <;> by_cases ej : j%2 = 0
          · rw [show i = 2*(i/2) by omega, val_left (by omega), show j = 2*(j/2) by omega, val_left (by omega)] at h
            have := hrec (left_inj h)
            omega
          · rw [show i = 2*(i/2) by omega, val_left (by omega), show j = 2*(j/2)+1 by omega, val_right (by omega)] at h
            exact False.elim (disjoint_next pj h)
          · rw [show i = 2*(i/2)+1 by omega, val_right (by omega), show j = 2*(j/2) by omega, val_left (by omega)] at h
            exact False.elim (disjoint_next pi h.symm)
          · rw [show i = 2*(i/2)+1 by omega, val_right (by omega), show j = 2*(j/2)+1 by omega, val_right (by omega)] at h
            have := hrec (next_inj pi pj h)
            omega
        · have := val_large hi
          interval_cases j <;> simp only [val_zero,val_one] at h <;> omega
      · by_cases hj : 1 < j
        · have := val_large hj
          interval_cases i <;> simp only [val_zero,val_one] at h <;> omega
        · interval_cases i <;> interval_cases j <;> simp only [val_zero,val_one] at h <;> omega
  have enum_val : TreeEnumeration val :=
    ⟨val_zero,val_one,fun _ hn => ⟨val_left hn, val_right hn ▸ next_least (val_gt_one hn)⟩⟩
  let reached (x : ℕ) := ∃ i, val i = x
  have reach_by_next {x y : ℕ} (hx : 1 < x) (hr : reached x) (hle : x ≤ y)
      (hs : y.primeFactors = x.primeFactors) : reached y := by
    generalize hd : y-x = d
    induction d using Nat.strong_induction_on generalizing x with
    | h d ih =>
      by_cases he : x = y
      · rwa [← he]
      have hn := next_least hx
      have hnext : next x ≤ y := hn.2 ⟨by omega,hs⟩
      obtain ⟨i,hi⟩ := hr
      have hip : 0 < i := by
        by_contra! hz
        simp [show i = 0 by omega,val_zero] at hi
        omega
      have hrnext : reached (next x) := ⟨2*i+1, (val_right hip).trans (congrArg next hi)⟩
      exact ih (y - next x) (by have := hn.1.1; omega) (hx.trans hn.1.1) hrnext hnext (hs.trans hn.1.2.symm) rfl
  have reach_from_ancestor {x : ℕ} (hx : 1 < x) (hr : reached (ancestor x)) : reached x := by
    have hrad := radical_gt_one hx
    have hle := radical_le (n := x) (by omega)
    apply reach_by_next hrad _ hle (factors_radical x).symm
    rw [← left_ancestor]
    obtain ⟨i,hi⟩ := hr
    by_cases hz : i = 0
    · rw [hz,val_zero] at hi
      exact ⟨1, by rw [← hi,left_one,val_one]⟩
    · exact ⟨2*i,(val_left (by omega)).trans (congrArg binaryPrimeProduct hi)⟩
  -- A repeated nonterminal iterate would yield a forbidden cycle.
  have orbit_hits (n : ℕ) : ∃ j, ancestor^[j] n ≤ 1 := by
    obtain ⟨b,hb⟩ := hb n
    let f (i : Fin (b+2)) : Fin (b+1) := ⟨ancestor^[i.val] n, Nat.lt_succ_of_le (hb _)⟩
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have repeated (u v : Fin (b+2)) (huv : u < v) (h : f u = f v) : ∃ j, ancestor^[j] n ≤ 1 := by
      refine ⟨u, ?_⟩
      by_contra! hg
      apply ha _ hg (v.val-u.val) (by exact Nat.sub_pos_of_lt huv)
      have hval : ancestor^[u.val] n = ancestor^[v.val] n := congrArg Fin.val h
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt huv), ← hval]
    rcases lt_or_gt_of_ne hij with h|h
    · exact repeated i j h he
    · exact repeated j i h he.symm
  have all_reached {n : ℕ} (hn : 0 < n) : reached n := by
    obtain ⟨j,hj⟩ := orbit_hits n
    induction j generalizing n with
    | zero =>
      have : n ≤ 1 := hj
      exact ⟨0, by rw [val_zero]; omega⟩
    | succ j ih =>
      by_cases he : 1 < n
      · apply reach_from_ancestor he
        have hpos : 0 < ancestor n := by
          by_contra! hz
          have hh := left_ancestor n
          have := radical_gt_one he
          rw [show ancestor n = 0 by omega,left_zero] at hh
          omega
        exact ih hpos (by simpa only [Function.iterate_succ_apply] using hj)
      · exact ⟨0, by rw [val_zero]; omega⟩
  refine ⟨val, enum_val, vals_injective, fun m => ⟨fun h => all_reached h, ?_⟩⟩
  rintro ⟨i,rfl⟩
  by_cases hi : i = 0
  · simp [hi,val_zero]
  · exact Nat.zero_lt_of_lt (val_gt_one (by omega))

end OMA.R_oeis_a285332_R1
