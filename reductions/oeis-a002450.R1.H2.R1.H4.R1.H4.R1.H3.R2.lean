import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1

-- Reduction oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H3.R2 of step oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H3
-- Credit: @Eloitor

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H3_R2

/-!
Use the accelerated map T, with one halving per step, and let C x k
count odd inputs among its first k steps from x.

* The first 128 terms of each of the 75 progressions drop within 223
  accelerated steps. Nevertheless, arbitrarily_long rules out any fixed
  time bound for a whole progression, even for the ordinary map.
* For every remaining start, a non-descending prefix of positive length k
  has more than 11611 k / 18403 odd inputs. The lemma descent_in_block
  bounds the number of exceptions to descent uniformly in the block origin.
* The least counterexample cannot meet any of the first 17 iterates
  of a smaller start in these classes, since none of those steps drops.
* A repeated value forces a cycle with a tightly constrained parity ratio.
  Two adjacent fractions then force a period of at least 19457.
* An orbit with no repeated value escapes to infinity. Its distinct odd
  inputs are spaced at least two apart, giving the polynomial correction
  in parity_growth.

The two remaining questions concern only these long cycles and escaping
orbits among starts satisfying the parity inequalities at every depth.
-/

open OMA.S_oeis_a002450 Function Finset Filter

section
variable (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
variable (C : ℕ → ℕ → ℕ) (hC : ∀ x k, C x k = ∑ i ∈ range k, T^[i] x % 2)

include hC in
lemma count_succ (x k : ℕ) : C x (k+1) = C x k + T^[k] x % 2 := by
  rw [hC, hC, sum_range_succ]

include hT hC in
lemma scaled_bounds (B x k : ℕ) (h : ∀ j < k, B ≤ T^[j] x) :
    3 ^ C x k * x ≤ 2 ^ k * T^[k] x ∧
    B ^ C x k * (2 ^ k * T^[k] x) ≤ (3 * B + 1) ^ C x k * x := by
  induction k with
  | zero => simp [hC]
  | succ k ih =>
    let y := T^[k] x
    have hy : B ≤ y := h k (by omega)
    specialize ih (fun j hj => h j (by omega))
    have hstep : 3 ^ (y % 2) * y ≤ 2 * T y ∧
        B ^ (y % 2) * (2 * T y) ≤ (3 * B + 1) ^ (y % 2) * y := by
      rw [hT]
      rcases Nat.mod_two_eq_zero_or_one y with he | ho
      · simp [he]; omega
      · have ho' : y % 2 ≠ 0 := by omega
        have hdiv : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
        rw [if_neg ho', ho, pow_one, pow_one, pow_one, hdiv]
        exact ⟨by omega, by nlinarith⟩
    rw [count_succ T C hC, iterate_succ_apply', pow_succ (2 : ℕ)]
    change 3 ^ (C x k + y % 2) * x ≤ 2 ^ k * 2 * T y ∧
      B ^ (C x k + y % 2) * (2 ^ k * 2 * T y) ≤ (3 * B + 1) ^ (C x k + y % 2) * x
    simp only [pow_add]
    constructor
    · calc
        _ = 3 ^ (y % 2) * (3 ^ C x k * x) := by ring
        _ ≤ 3 ^ (y % 2) * (2 ^ k * y) := Nat.mul_le_mul_left _ ih.1
        _ = 2 ^ k * (3 ^ (y % 2) * y) := by ring
        _ ≤ 2 ^ k * (2 * T y) := Nat.mul_le_mul_left _ hstep.1
        _ = _ := by ring
    · calc
        _ = B ^ C x k * 2 ^ k * (B ^ (y % 2) * (2 * T y)) := by ring
        _ ≤ B ^ C x k * 2 ^ k * ((3 * B + 1) ^ (y % 2) * y) :=
          Nat.mul_le_mul_left _ hstep.2
        _ = (3 * B + 1) ^ (y % 2) * (B ^ C x k * (2 ^ k * y)) := by ring
        _ ≤ (3 * B + 1) ^ (y % 2) * ((3 * B + 1) ^ C x k * x) :=
          Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring

end

/-- Compare the two exponential bounds without logarithms. -/
lemma lower_ratio {k s A B a b : ℕ} (hk : 0 < k)
    (h : B ^ s * 2 ^ k ≤ A ^ s) (hnum : A ^ a < B ^ a * 2 ^ b) : a * k < b * s := by
  have hs : s ≠ 0 := by
    intro hz
    rw [hz, pow_zero, pow_zero, one_mul] at h
    exact (not_lt_of_ge h) (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hk.ne')
  have ht := Nat.pow_le_pow_left h a
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm s a, Nat.mul_comm k a,
    pow_mul A] at ht
  have hu := ht.trans_lt (Nat.pow_lt_pow_left hnum hs)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hu
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_left hu)

lemma upper_ratio {k s a b : ℕ} (hs : s ≠ 0) (hi : 3 ^ s ≤ 2 ^ k)
    (hnum : 2 ^ b < 3 ^ a) : b * s < a * k := by
  have ht := Nat.pow_le_pow_left hi a
  rw [← pow_mul, ← pow_mul, Nat.mul_comm s a, Nat.mul_comm k a, pow_mul 3] at ht
  have hu := (Nat.pow_lt_pow_left hnum hs).trans_le ht
  rw [← pow_mul] at hu
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu

lemma cycle_size {k s : ℕ} (lo : 11611 * k < 18403 * s)
    (hi : 3 ^ s ≤ 2 ^ k) : 1054 * s < 665 * k ∧ 19457 ≤ k := by
  have hs : s ≠ 0 := by omega
  have hu : 1054 * s < 665 * k := upper_ratio hs hi (by decide +kernel)
  -- 665 * 18403 - 1054 * 11611 = 1, so k is a positive combination of both denominators.
  have he : k = 1054 * (18403 * s - 11611 * k) + 18403 * (665 * k - 1054 * s) := by omega
  exact ⟨hu, by omega⟩

section
variable (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
variable (C : ℕ → ℕ → ℕ) (hC : ∀ x k, C x k = ∑ i ∈ range k, T^[i] x % 2)
include hT hC

/-- Two lifts agree in their first k parities. The odd multiplier of the
difference forces opposite parities at the next step for adjacent lifts. -/
lemma lift_orbit (x d k : ℕ) :
    C (x + 2 ^ k * d) k = C x k ∧
    T^[k] (x + 2 ^ k * d) = T^[k] x + 3 ^ C x k * d := by
  induction k generalizing d with
  | zero => simp [hC]
  | succ k ih =>
    obtain ⟨hc, ht⟩ := ih (2*d)
    rw [pow_succ, Nat.mul_assoc, count_succ T C hC, count_succ T C hC x,
      iterate_succ_apply', iterate_succ_apply' T k x, hc, ht,
      show 3 ^ C x k * (2 * d) = 2 * (3 ^ C x k * d) by ring, Nat.add_mul_mod_self_left]
    refine ⟨rfl, ?_⟩
    rw [hT, hT (T^[k] x), Nat.add_mul_mod_self_left, pow_add]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with he | ho
    · simp [he]; omega
    · simp [ho, Nat.mul_right_comm (3 ^ C x k) 3 d]; omega

lemma lift_pair (x k : ℕ) :
    2 ^ C x (k+1) + 2 ^ C (x + 2 ^ k) (k+1) = 3 * 2 ^ C x k := by
  obtain ⟨hc, ht⟩ := lift_orbit T hT C hC x 1 k
  simp only [mul_one] at hc ht
  rw [count_succ T C hC, count_succ T C hC, hc, ht, pow_add, pow_add]
  have hodd : Odd (3 ^ C x k) := (by decide : Odd 3).pow
  obtain ⟨t, ht'⟩ := hodd
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with he | ho
  · rw [he, show (T^[k] x + 3 ^ C x k) % 2 = 1 by omega]
    ring
  · rw [ho, show (T^[k] x + 3 ^ C x k) % 2 = 0 by omega]
    ring

/-- The sum of the weights over extensions of any fixed parity prefix. -/
lemma parity_mass (r p k : ℕ) :
    ∑ i ∈ range (2 ^ k), 2 ^ C (r + 2 ^ p * i) (p+k) = 3 ^ k * 2 ^ C r p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', two_mul, sum_range_add, ← sum_add_distrib, pow_succ' 3,
      Nat.mul_assoc, ← ih, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show r + 2 ^ p * (2 ^ k + i) = r + 2 ^ p * i + 2 ^ (p+k) by rw [pow_add]; ring,
      ← Nat.add_assoc]
    exact lift_pair T hT C hC _ _

/-- At depth 17 + 8m the surviving fraction is at most
2^(C r 17) / 2048 times (6561 / 8192)^m, even in a block starting at r. -/
lemma sparse_survivors (r m : ℕ) :
    ((range (2 ^ (8*m))).filter (fun i =>
      11611 * (17 + 8*m) < 18403 * C (r + 2 ^ 17 * i) (17 + 8*m))).card *
        (2048 * 32 ^ m) ≤ 6561 ^ m * 2 ^ C r 17 := by
  let S := (range (2 ^ (8*m))).filter (fun i =>
    11611 * (17 + 8*m) < 18403 * C (r + 2 ^ 17 * i) (17 + 8*m))
  calc
    S.card * (2048 * 32 ^ m) = ∑ _i ∈ S, 2048 * 32 ^ m := by simp
    _ ≤ ∑ i ∈ S, 2 ^ C (r + 2 ^ 17 * i) (17 + 8*m) := by
      apply sum_le_sum
      intro i hi
      have hh := (mem_filter.mp hi).2
      have hc : 11 + 5*m ≤ C (r + 2 ^ 17 * i) (17 + 8*m) := by omega
      have hw := Nat.pow_le_pow_right (by decide : 0 < 2) hc
      rw [pow_add, pow_mul] at hw
      exact hw
    _ ≤ ∑ i ∈ range (2 ^ (8*m)), 2 ^ C (r + 2 ^ 17 * i) (17 + 8*m) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [parity_mass T hT C hC, pow_mul]; rfl

end

section
variable (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
variable (C : ℕ → ℕ → ℕ) (hC : ∀ x k, C x k = ∑ i ∈ range k, T^[i] x % 2)
include hT hC

lemma parity_barrier (x k : ℕ) (hk : 0 < k) (hx : 16777216 ≤ x)
    (h : ∀ j < k, 16777216 ≤ T^[j] x) (hfinal : x ≤ T^[k] x) :
    11611 * k < 18403 * C x k := by
  have hb := (scaled_bounds T hT C hC 16777216 x k h).2
  have hi : 16777216 ^ C x k * 2 ^ k ≤ (3 * 16777216 + 1) ^ C x k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfinal)).trans hb
  exact lower_ratio hk hi (by decide +kernel)

/-- In an arbitrary block of 2^(8m) successive members of one of the
progressions, all but an exponentially small fraction drop by step 17 + 8m. -/
lemma descent_in_block (r m : ℕ) (hr : 16777216 ≤ r) :
    ∃ S : Finset ℕ, S.card * (2048 * 32 ^ m) ≤ 6561 ^ m * 2 ^ C r 17 ∧
      ∀ i < 2 ^ (8*m), i ∉ S → ∃ j ≤ 17 + 8*m, T^[j] (r + 2 ^ 17 * i) < r + 2 ^ 17 * i := by
  refine ⟨_, sparse_survivors T hT C hC r m, ?_⟩
  intro i hi hnot
  by_contra! h
  apply hnot
  refine mem_filter.mpr ⟨mem_range.mpr hi, ?_⟩
  apply parity_barrier T hT C hC _ _ (by omega) (by omega) _ (h _ le_rfl)
  intro j hj
  exact hr.trans ((Nat.le_add_right _ _).trans (h j hj.le))

end

/-- The factor from one odd input can be paid for by increasing the
lower bound on the next distinct odd input by two. -/
lemma odd_factor (B y : ℕ) (hy : B < y) :
    (3*y + 1)^6 * B ≤ (3*y)^6 * (B+2) := by
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hy
  rw [hz, Nat.succ_eq_add_one]
  ring_nf
  omega

lemma odd_product (S : Finset ℕ) (B : ℕ) (h : ∀ y ∈ S, B < y ∧ y % 2 = 1) :
    (∏ y ∈ S, (3*y + 1))^6 * B ≤ (∏ y ∈ S, 3*y)^6 * (B + 2*S.card) := by
  induction S using Finset.induction_on_min generalizing B with
  | empty => simp
  | insert y S hmin ih =>
    have hy := h y (mem_insert_self _ _)
    have hnot : y ∉ S := fun hs => (hmin y hs).false
    have hs : ∀ z ∈ S, B + 2 < z ∧ z % 2 = 1 := by
      intro z hz
      have := hmin z hz
      have := h z (mem_insert_of_mem hz)
      omega
    specialize ih (B+2) hs
    rw [prod_insert hnot, prod_insert hnot, card_insert_of_notMem hnot, mul_pow, mul_pow]
    calc
      _ = ((3*y+1)^6 * B) * (∏ z ∈ S, (3*z+1))^6 := by ring
      _ ≤ ((3*y)^6 * (B+2)) * (∏ z ∈ S, (3*z+1))^6 :=
        Nat.mul_le_mul_right _ (odd_factor B y hy.1)
      _ = (3*y)^6 * ((∏ z ∈ S, (3*z+1))^6 * (B+2)) := by ring
      _ ≤ (3*y)^6 * ((∏ z ∈ S, 3*z)^6 * (B+2 + 2*S.card)) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ring

section
variable (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
variable (C : ℕ → ℕ → ℕ) (hC : ∀ x k, C x k = ∑ i ∈ range k, T^[i] x % 2)
include hT hC

lemma parity_product (n k : ℕ) (hinj : Injective (fun i : ℕ => T^[i] n)) :
    ∃ S : Finset ℕ, (∀ y ∈ S, y % 2 = 1 ∧ ∃ i < k, T^[i] n = y) ∧ S.card = C n k ∧
      (2^k * T^[k] n) * (∏ y ∈ S, 3*y) = (3^C n k * n) * (∏ y ∈ S, (3*y+1)) := by
  induction k with
  | zero => exact ⟨∅, by simp [hC]⟩
  | succ k ih =>
    obtain ⟨S, hS, hcard, he⟩ := ih
    let x := T^[k] n
    have old (y : ℕ) (hy : y ∈ S) : y % 2 = 1 ∧ ∃ i < k+1, T^[i] n = y := by
      obtain ⟨ho, i, hi, heq⟩ := hS y hy
      exact ⟨ho, i, by omega, heq⟩
    rw [count_succ T C hC, iterate_succ_apply', pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with heven | hodd
    · have hstep : 2 * T (T^[k] n) = T^[k] n := by rw [hT, if_pos heven]; omega
      refine ⟨S, old, by rw [heven, Nat.add_zero, hcard], ?_⟩
      rw [heven, Nat.add_zero, Nat.mul_assoc (2^k) 2, hstep, he]
    · have hx : x ∉ S := by
        intro hx
        obtain ⟨_, i, hi, hi'⟩ := hS _ hx
        apply hi.ne
        apply hinj
        exact hi'
      refine ⟨insert x S, ?_, ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨hodd, k, by omega, rfl⟩
        · exact old y hy
      · rw [card_insert_of_notMem hx, hcard, hodd]
      · have hstep : 2 * T (T^[k] n) = 3*x+1 := by
          rw [hT, if_neg (show T^[k] n % 2 ≠ 0 by omega)]
          unfold x
          omega
        rw [prod_insert hx, prod_insert hx, hodd, pow_succ, Nat.mul_assoc (2^k) 2, hstep]
        calc
          _ = 3 * (3*x+1) * ((2^k * T^[k] n) * (∏ y ∈ S, 3*y)) := by unfold x; ring
          _ = _ := by rw [he]; ring

/-- For an injective trajectory the correction to the sixth power of
the linear growth estimate is at most linear in the odd count. -/
lemma polynomial_bound (n k : ℕ) (hn : 1 < n) (h : ∀ i, n ≤ T^[i] n)
    (hinj : Injective (fun i : ℕ => T^[i] n)) :
    (2^k * T^[k] n)^6 * (n-1) ≤ (3^C n k * n)^6 * (n-1 + 2*C n k) := by
  obtain ⟨S, hS, hcard, he⟩ := parity_product T hT C hC n k hinj
  have hs (y : ℕ) (hy : y ∈ S) : n-1 < y ∧ y % 2 = 1 := by
    obtain ⟨ho, i, _, rfl⟩ := hS y hy
    have := h i
    exact ⟨by omega, ho⟩
  have hp : 0 < (∏ y ∈ S, 3*y)^6 := by
    apply Nat.pow_pos
    apply prod_pos
    intro y hy
    have := hs y hy
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  have hb := odd_product S (n-1) hs
  rw [hcard] at hb
  calc
    _ = ((2^k * T^[k] n) * (∏ y ∈ S, 3*y))^6 * (n-1) := by ring
    _ = (3^C n k * n)^6 * ((∏ y ∈ S, (3*y+1))^6 * (n-1)) := by
      rw [he, mul_pow, Nat.mul_assoc]
    _ ≤ (3^C n k * n)^6 * ((∏ y ∈ S, 3*y)^6 * (n-1 + 2*C n k)) :=
      Nat.mul_le_mul_left _ hb
    _ = _ := by ring


lemma parity_growth (n d k : ℕ) (hn : 1 < n) (h : ∀ i, n ≤ T^[i] n)
    (hinj : Injective (fun i : ℕ => T^[i] n)) (hd : d*n ≤ T^[k] n) :
    (2^k * d)^6 * (n-1) ≤ (3^C n k)^6 * (n-1 + 2*C n k) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 6) (show 0 < n by omega))
  calc
    _ = (2^k * (d*n))^6 * (n-1) := by ring
    _ ≤ (2^k * T^[k] n)^6 * (n-1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _)
    _ ≤ (3^C n k * n)^6 * (n-1 + 2*C n k) := polynomial_bound T hT C hC n k hn h hinj
    _ = _ := by ring

end

section
variable (T : ℕ → ℕ) (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
variable (C : ℕ → ℕ → ℕ) (hC : ∀ x k, C x k = ∑ i ∈ range k, T^[i] x % 2)
include hT hC

lemma lift_prefix (x j k : ℕ) (hj : j ≤ k) : C (x + 2^k) j = C x j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  rw [hd, pow_add]
  exact (lift_orbit T hT C hC x (2^d) j).1

lemma extend_prefix (r p m : ℕ) (hr : r < 2^p) (hp : ∀ j ≤ p, 2^j ≤ 3^C r j) :
    ∃ x : ℕ, x % 2^p = r ∧ ∀ j ≤ p+m, 2^j ≤ 3^C x j := by
  induction m with
  | zero => exact ⟨r, Nat.mod_eq_of_lt hr, hp⟩
  | succ m ih =>
    obtain ⟨x, hx, hc⟩ := ih
    let k := p+m
    have extend (y : ℕ) (hy : y % 2^p = r) (hcy : ∀ j ≤ k, 2^j ≤ 3^C y j)
        (ho : T^[k] y % 2 = 1) :
        ∃ z, z % 2^p = r ∧ ∀ j ≤ p+(m+1), 2^j ≤ 3^C z j := by
      refine ⟨y, hy, ?_⟩
      intro j hj
      rcases le_or_gt j k with h | h
      · exact hcy j h
      · rw [show j = k+1 by omega, count_succ T C hC, ho, pow_succ, pow_succ]
        exact Nat.mul_le_mul (hcy k le_rfl) (by decide)
    rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with he | ho
    · refine extend (x+2^k) ?_ ?_ ?_
      · unfold k
        rw [pow_add, Nat.add_mul_mod_self_left, hx]
      · intro j hj
        rw [lift_prefix T hT C hC x j k hj]
        exact hc j hj
      · have ht := (lift_orbit T hT C hC x 1 k).2
        simp only [mul_one] at ht
        rw [ht]
        have hp : Odd (3 ^ C x k) := (by decide : Odd 3).pow
        obtain ⟨a, ha⟩ := hp
        omega
    · exact extend x hx hc ho

end

lemma ordinary_prefix (T : ℕ → ℕ)
    (hT : ∀ x, T x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    (n j x : ℕ) (h : ∀ i ≤ j, n ≤ T^[i] x) : n ≤ collatz^[j] x := by
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    cases j with
    | zero => exact h 0 le_rfl
    | succ j =>
      have hnext (i : ℕ) (hi : i ≤ j) : n ≤ T^[i] (T x) := by
        rw [← iterate_succ_apply]
        exact h (i+1) (by omega)
      rw [iterate_succ_apply]
      by_cases he : x % 2 = 0
      · rw [show collatz x = T x by simp [collatz, hT, he]]
        exact ih j (by omega) _ hnext
      · cases j with
        | zero =>
          have hn : n ≤ x := h 0 (by omega)
          simp only [iterate_zero_apply, collatz, if_neg he]
          omega
        | succ j =>
          have he' : (3*x+1) % 2 = 0 := by omega
          rw [iterate_succ_apply, show collatz (collatz x) = T x by simp [collatz, hT, he, he']]
          exact ih j (by omega) _ (fun i hi => hnext i (by omega))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma prefix_certificate (r : ℕ) (hr : r ∈ ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ)) :
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun x k : ℕ => ∑ i ∈ range k, T^[i] x % 2
  r < 2^17 ∧ ∀ j ≤ 17, 2^j ≤ 3^C r j := by
  intro T C
  have check : ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ).all (fun x =>
      decide (x < 2^17) && (List.range 18).all (fun j => decide (2^j ≤ 3^C x j))) = true := by
    unfold C T
    decide +kernel
  obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check r hr)
  have hprefix (j : ℕ) (hj : j ≤ 17) : 2^j ≤ 3^C r j :=
    of_decide_eq_true (List.all_eq_true.mp hp j (List.mem_range.mpr (by omega)))
  exact ⟨of_decide_eq_true hl, hprefix⟩

lemma initial_segment (x : ℕ) (hx : x % 131072 ∈ ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ)) (j : ℕ) (hj : j ≤ 17) :
    let T := fun y : ℕ => if y % 2 = 0 then y / 2 else (3*y+1)/2
    x ≤ T^[j] x := by
  let T := fun y : ℕ => if y % 2 = 0 then y / 2 else (3*y+1)/2
  let C := fun y k : ℕ => ∑ i ∈ range k, T^[i] y % 2
  let r := x % 131072
  have hp : 2^j ≤ 3^C r j := (prefix_certificate r hx).2 j hj
  have he : x = r + 2^j * (2^(17-j) * (x / 131072)) := by
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    exact (Nat.mod_add_div x 131072).symm
  have hc : C x j = C r j := by
    rw [he]
    exact (lift_orbit T (fun _ => rfl) C (fun _ _ => rfl) r _ j).1
  have hb := (scaled_bounds T (fun _ => rfl) C (fun _ _ => rfl) 0 x j
    (fun _ _ => Nat.zero_le _)).1
  rw [hc] at hb
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x hp).trans hb) (by positivity)

/- The same congruences that permit the exponential counting estimate
also obstruct any uniform stopping time for an entire input class. -/
lemma arbitrarily_long (r : ℕ) (hr : r ∈ ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ)) (m : ℕ) :
    ∃ n : ℕ, n % 131072 = r ∧ ∀ j ≤ m, n ≤ collatz^[j] n := by
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun x k : ℕ => ∑ i ∈ range k, T^[i] x % 2
  obtain ⟨hl, hprefix⟩ := prefix_certificate r hr
  obtain ⟨n, hn, hc⟩ := extend_prefix T (fun _ => rfl) C (fun _ _ => rfl) r 17 m
    hl hprefix
  refine ⟨n, hn, ?_⟩
  intro j hj
  apply ordinary_prefix T (fun _ => rfl) n j n
  intro i hi
  have hb := (scaled_bounds T (fun _ => rfl) C (fun _ _ => rfl) 0 n i
    (fun _ _ => Nat.zero_le _)).1
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right n (hc i (by omega))).trans hb)
    (by positivity)

lemma test_sound (T : ℕ → ℕ) (n k x : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
      (fun _ prev y => decide (y < n) || prev (T y)) k x = true) :
    ∃ j, j < k ∧ T^[j] x < n := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0, by omega, of_decide_eq_true h⟩
    · obtain ⟨j, hj, hj'⟩ := ih (T x) h
      exact ⟨j + 1, by omega, by rw [iterate_succ_apply]; exact hj'⟩

lemma block_sound (T : ℕ → ℕ) (L : List ℕ) (k n : ℕ)
    (hmem : n % 131072 ∈ L) (hn : n < 16777216)
    (h : L.all (fun r => (List.range 128).all (fun q =>
      let b := 131072*q + r
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
        (fun _ prev x => decide (x < b) || prev (T x)) k b)) = true) :
    ∃ j, j < k ∧ T^[j] n < n := by
  have hc := List.all_eq_true.mp h (n % 131072) hmem
  have hq := List.all_eq_true.mp hc (n / 131072) (List.mem_range.mpr (by omega))
  let b := 131072 * (n / 131072) + n % 131072
  have result := test_sound T b k b hq
  rw [show b = n from Nat.div_add_mod n 131072] at result
  exact result

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
lemma finite_descent (n : ℕ) (hmem : n % 131072 ∈ ([77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831] : List ℕ)) (hn : n < 16777216) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ j, j < 224 ∧ T^[j] n < n := by
  exact block_sound _ _ 224 n hmem hn (by decide +kernel)

/-- For an eventual cycle in the narrow range of possible parity ratios,
find a drop in the initial segment or the first circuit. -/
def H1 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun x k : ℕ => ∑ i ∈ range k, T^[i] x % 2
  let L : List ℕ := [77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831]
  ∀ n : ℕ, 16777216 ≤ n → n % 131072 ∈ L →
    (∀ b < n, b % 131072 ∈ L → ∀ i ≤ 17, ∀ j : ℕ, T^[i] b ≠ T^[j] n) →
    (∀ j : ℕ, 0 < j → 11611 * j < 18403 * C n j) →
    ∀ a k : ℕ, 19457 ≤ k →
      11611 * k < 18403 * C (T^[a] n) k → 1054 * C (T^[a] n) k < 665 * k →
      T^[k] (T^[a] n) = T^[a] n → ∃ j < a + k, T^[j] n < n

/-- Only the sparse set of seeds with high odd counts at every depth
remains to be considered for trajectories escaping to infinity. -/
def H2 : Prop :=
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun x k : ℕ => ∑ i ∈ range k, T^[i] x % 2
  let L : List ℕ := [77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831]
  ∀ n : ℕ, 16777216 ≤ n → n % 131072 ∈ L →
    (∀ b < n, b % 131072 ∈ L → ∀ i ≤ 17, ∀ j : ℕ, T^[i] b ≠ T^[j] n) →
    (∀ j : ℕ, 0 < j → 11611 * j < 18403 * C n j) →
    Injective (fun j : ℕ => T^[j] n) →
    Tendsto (fun j : ℕ => T^[j] n) atTop atTop →
    (∀ d : ℕ, ∀ᶠ k in atTop,
      (2^k * d)^6 * (n-1) ≤ (3^C n k)^6 * (n-1 + 2*C n k)) →
    ∃ j, T^[j] n < n

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1.H3 := by
  classical
  intro hcycle hescape x _ _ hx
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  let C := fun x k : ℕ => ∑ i ∈ range k, T^[i] x % 2
  let L : List ℕ := [77823, 78063, 78075, 78303, 78319, 78567, 78575, 78591, 78847, 79079, 79087,
      79327, 79359, 79591, 79615, 79867, 79871, 80111, 80123, 80127, 80351, 80367,
      80383, 80615, 80623, 80635, 80863, 80891, 80895, 81147, 81151, 81407, 81647,
      81663, 81903, 81915, 81919, 94207, 94447, 94459, 94687, 94695, 94703, 94719,
      94951, 94959, 94975, 95199, 95231, 95463, 95471, 95487, 95711, 95975, 95999,
      96255, 96495, 96751, 96767, 96999, 97019, 97023, 97275, 97279, 97519, 97531,
      97535, 97791, 98031, 98043, 98047, 98287, 98303, 110591, 110831]
  by_contra! hstay
  have hex : ∃ n : ℕ, n % 131072 ∈ L ∧ ∀ j : ℕ, n ≤ T^[j] n := by
    refine ⟨x, hx, fun j => ?_⟩
    obtain ⟨t, ht⟩ := OMA.R_oeis_a002450_R1_H2_R1.accelerated_iterate T (fun _ => rfl) x j
    rw [← ht]
    exact hstay t
  let n := Nat.find hex
  have hmem : n % 131072 ∈ L := (Nat.find_spec hex).1
  have stay (j : ℕ) : n ≤ T^[j] n := (Nat.find_spec hex).2 j
  have disjoint (b : ℕ) (hb : b < n) (hm : b % 131072 ∈ L)
      (i : ℕ) (hi : i ≤ 17) (j : ℕ) (he : T^[i] b = T^[j] n) : False := by
    apply Nat.find_min hex hb
    refine ⟨hm, fun k => ?_⟩
    rcases le_or_gt k i with h | h
    · exact initial_segment b hm k (h.trans hi)
    · rw [← Nat.sub_add_cancel h.le, iterate_add_apply, he, ← iterate_add_apply]
      exact hb.le.trans (stay _)
  have hn : 16777216 ≤ n := by
    by_contra! hsmall
    obtain ⟨j, _, hj⟩ := finite_descent n hmem hsmall
    exact (stay j).not_gt hj
  have hprefix (j : ℕ) (hj : 0 < j) : 11611 * j < 18403 * C n j :=
    parity_barrier T (fun _ => rfl) C (fun _ _ => rfl) n j hj hn
      (fun i _ => hn.trans (stay i)) (stay j)
  have no_return (a k : ℕ) (hk : 0 < k) (hret : T^[k] (T^[a] n) = T^[a] n) : False := by
    let x := T^[a] n
    have hx : 16777216 ≤ x := hn.trans (stay a)
    have hmin (j : ℕ) (_ : j < k) : 16777216 ≤ T^[j] x := by
      unfold x
      rw [← iterate_add_apply]
      exact hn.trans (stay _)
    have lo := parity_barrier T (fun _ => rfl) C (fun _ _ => rfl) x k hk hx hmin hret.ge
    have hi := (scaled_bounds T (fun _ => rfl) C (fun _ _ => rfl) 16777216 x k hmin).1
    have he : T^[k] x = x := hret
    rw [he] at hi
    obtain ⟨hu, hl⟩ := cycle_size lo (Nat.le_of_mul_le_mul_right hi (by omega))
    obtain ⟨j, _, hj⟩ := hcycle n hn hmem disjoint hprefix a k hl lo hu hret
    exact (stay j).not_gt hj
  have distinct : Injective (fun j : ℕ => T^[j] n) := by
    have aux (a b : ℕ) (hab : a < b) (he : T^[a] n = T^[b] n) : False := by
      apply no_return a (b - a) (by omega)
      rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, he]
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (aux a b h he).elim
    · exact h
    · exact (aux b a h he.symm).elim
  have escapes : Tendsto (fun j : ℕ => T^[j] n) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using distinct.tendsto_cofinite
  have hg (d : ℕ) : ∀ᶠ k in atTop,
      (2^k * d)^6 * (n-1) ≤ (3^C n k)^6 * (n-1 + 2*C n k) := by
    filter_upwards [escapes.eventually (eventually_ge_atTop (d*n))] with k hk
    exact parity_growth T (fun _ => rfl) C (fun _ _ => rfl) n d k (by omega) stay distinct hk
  obtain ⟨j, hj⟩ := hescape n hn hmem disjoint hprefix distinct escapes hg
  exact (stay j).not_gt hj

end OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H3_R2
