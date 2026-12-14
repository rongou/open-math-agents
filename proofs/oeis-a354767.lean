import OMAStatements.S_oeis_a354767
import Mathlib

namespace OMA.P_oeis_a354767

open OMA.S_oeis_a354767

def q5 (a : ℕ → ℕ) (lo hi nb : ℕ) : Finset ℕ :=
  (Finset.range nb).filter (fun b => ∀ i < hi, lo ≤ i → (a i).testBit b = false)

lemma q7 {a : ℕ → ℕ} {lo hi nb b : ℕ} :
    b ∈ q5 a lo hi nb ↔ b < nb ∧ ∀ i, lo ≤ i → i < hi → (a i).testBit b = false := by
  rw [q5, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hlo hhi => h2 i hhi hlo⟩,
         fun ⟨h1, h2⟩ => ⟨h1, fun i hhi hlo => h2 i hlo hhi⟩⟩

lemma digits2_sum_eq_zero_iff (n : ℕ) :
    (Nat.digits 2 n).sum = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hzero : ∀ d ∈ Nat.digits 2 n, d = 0 := by
      intro d hd
      exact Nat.eq_zero_of_le_zero ((List.le_sum_of_mem hd).trans_eq h)
    have hof := Nat.ofDigits_digits 2 n
    have h0 : ∀ l : List ℕ, (∀ d ∈ l, d = 0) → Nat.ofDigits 2 l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons d ds ih =>
        rw [Nat.ofDigits_cons, hl d List.mem_cons_self,
            ih (fun x hx => hl x (List.mem_cons_of_mem d hx))]
    rw [h0 (Nat.digits 2 n) hzero] at hof
    exact hof.symm
  · rintro rfl
    simp

lemma q19 (n : ℕ) :
    (Nat.digits 2 n).sum = 1 ↔ ∃ b, n = 2 ^ b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.digits_zero, List.sum_nil, zero_ne_one, false_iff, not_exists]
      intro b hb
      exact Nat.ne_of_gt (pow_pos (by omega) b) hb.symm
    · have hdig := Nat.digits_def' (by omega : 1 < 2) hn
      rw [hdig, List.sum_cons]
      by_cases hmod : n % 2 = 0
      · rw [hmod, zero_add]
        have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by omega)
        rw [ih (n / 2) hdiv_lt]
        constructor
        · rintro ⟨b, hb⟩
          refine ⟨b + 1, ?_⟩
          omega
        · rintro ⟨b, hb⟩
          cases b with
          | zero =>
            rw [pow_zero] at hb
            omega
          | succ b' =>
            refine ⟨b', ?_⟩
            rw [pow_succ'] at hb
            omega
      · have hmod1 : n % 2 = 1 := by omega
        rw [hmod1]
        constructor
        · intro hsum
          have hzero : (Nat.digits 2 (n / 2)).sum = 0 := by omega
          rw [digits2_sum_eq_zero_iff] at hzero
          refine ⟨0, ?_⟩
          omega
        · rintro ⟨b, hb⟩
          cases b with
          | zero =>
            rw [pow_zero] at hb
            subst hb
            simp
          | succ b' =>
            rw [pow_succ'] at hb
            omega

lemma testBit_or_div_two (x y k : ℕ) :
    ((x ||| y) / 2).testBit k = (x / 2 ||| y / 2).testBit k := by
  rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_or]

lemma testBit_and_div_two (x y k : ℕ) :
    ((x &&& y) / 2).testBit k = (x / 2 &&& y / 2).testBit k := by
  rw [← Nat.testBit_succ, Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_and]

lemma add_eq_or_of_and_eq_zero : ∀ x y : ℕ, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hand
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have hx2 : x / 2 < x := Nat.div_lt_self hx (by omega)
      have hand2 : (x / 2) &&& (y / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hk := congr_arg (fun z => Nat.testBit (z / 2) k) hand
        rw [testBit_and_div_two] at hk
        simpa using hk
      have h0 : x % 2 = 0 ∨ y % 2 = 0 := by
        have hk := congr_arg (fun z => Nat.testBit z 0) hand
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at hk
        by_contra hboth
        have hx1 : x % 2 = 1 := by omega
        have hy1 : y % 2 = 1 := by omega
        simp [hx1, hy1] at hk
      have hrec := ih (x / 2) hx2 (y / 2) hand2
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases h0 with hx0 | hy0
        · have hx' : (x + y) % 2 = y % 2 := by omega
          simp [hx0, hx']
        · have hy' : (x + y) % 2 = x % 2 := by omega
          simp [hy0, hy']
      | succ k' =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
        rw [hdiv, hrec, ← testBit_or_div_two]

lemma two_pow_add_eq_or {u v : ℕ} (huv : u ≠ v) :
    2 ^ u + 2 ^ v = 2 ^ u ||| 2 ^ v := by
  apply add_eq_or_of_and_eq_zero
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hu : u = k <;> by_cases hv : v = k
  · exact absurd (hu.trans hv.symm) huv
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]

lemma q2 {u v k : ℕ} (huv : u ≠ v) :
    (2 ^ u + 2 ^ v).testBit k = (decide (u = k) || decide (v = k)) := by
  rw [two_pow_add_eq_or huv, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]

lemma two_pow_pair_inj {u v u' v' : ℕ} (huv : u < v) (huv' : u' < v')
    (heq : 2 ^ u + 2 ^ v = 2 ^ u' + 2 ^ v') : u = u' ∧ v = v' := by
  have hbit : ∀ k, (decide (u = k) || decide (v = k)) = (decide (u' = k) || decide (v' = k)) := by
    intro k
    have := congr_arg (fun x => Nat.testBit x k) heq
    rwa [q2 huv.ne, q2 huv'.ne] at this
  have hb_u := hbit u
  have hb_v := hbit v
  have hb_u' := (hbit u').symm
  have hb_v' := (hbit v').symm
  simp only [decide_true, Bool.true_or, Bool.or_true] at hb_u hb_v hb_u' hb_v'
  have hu1 : u = u' ∨ u = v' := by
    have h := hb_u.symm
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    omega
  have hv1 : v = u' ∨ v = v' := by
    have h := hb_v.symm
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    omega
  have hu'1 : u' = u ∨ u' = v := by
    have h := hb_u'.symm
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    omega
  have hv'1 : v' = u ∨ v' = v := by
    have h := hb_v'.symm
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    omega
  omega

lemma q12 {u v : ℕ} (huv : u < v) :
    (Nat.digits 2 (2 ^ u + 2 ^ v)).sum = 2 := by
  induction u generalizing v with
  | zero =>
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have z27 : 0 < 2 ^ 0 + 2 ^ (v' + 1) := by positivity
    rw [Nat.digits_def' (by omega) z27, List.sum_cons]
    have hm : (2 ^ 0 + 2 ^ (v' + 1)) % 2 = 1 := by
      rw [pow_zero, pow_succ']
      omega
    have hd : (2 ^ 0 + 2 ^ (v' + 1)) / 2 = 2 ^ v' := by
      rw [pow_zero, pow_succ']
      omega
    rw [hm, hd]
    have hone : (Nat.digits 2 (2 ^ v')).sum = 1 := (q19 _).2 ⟨v', rfl⟩
    omega
  | succ u' ih =>
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    have z27 : 0 < 2 ^ (u' + 1) + 2 ^ (v' + 1) := by positivity
    rw [Nat.digits_def' (by omega) z27, List.sum_cons]
    have hm : (2 ^ (u' + 1) + 2 ^ (v' + 1)) % 2 = 0 := by
      rw [pow_succ', pow_succ']
      omega
    have hd : (2 ^ (u' + 1) + 2 ^ (v' + 1)) / 2 = 2 ^ u' + 2 ^ v' := by
      rw [pow_succ', pow_succ']
      omega
    rw [hm, hd, zero_add]
    exact ih (by omega)

lemma q6 (x y : ℕ) :
    x &&& y = 0 ↔ ∀ b, ¬ (x.testBit b = true ∧ y.testBit b = true) := by
  constructor
  · intro h b ⟨hx, hy⟩
    have := congr_arg (fun z => Nat.testBit z b) h
    rw [Nat.testBit_and, Nat.zero_testBit, hx, hy] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : x.testBit b <;> cases hy : y.testBit b <;> simp
    exact h b ⟨hx, hy⟩

lemma land_two_pow_eq_zero {b y : ℕ} :
    2 ^ b &&& y = 0 ↔ y.testBit b = false := by
  rw [q6]
  constructor
  · intro h
    by_contra hy
    have hy' : y.testBit b = true := by cases h' : y.testBit b <;> simp_all
    exact h b ⟨by simp, hy'⟩
  · intro hy k ⟨hk1, hk2⟩
    rw [Nat.testBit_two_pow] at hk1
    have hbk : b = k := by simpa using hk1
    subst hbk
    simp [hy] at hk2

lemma land_two_pow_pair_eq_zero {u v y : ℕ} (huv : u ≠ v) :
    (2 ^ u + 2 ^ v) &&& y = 0 ↔ y.testBit u = false ∧ y.testBit v = false := by
  rw [q6]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hy
      have hy' : y.testBit u = true := by cases h' : y.testBit u <;> simp_all
      exact h u ⟨by simp [q2 huv], hy'⟩
    · by_contra hy
      have hy' : y.testBit v = true := by cases h' : y.testBit v <;> simp_all
      exact h v ⟨by simp [q2 huv], hy'⟩
  · rintro ⟨hu, hv⟩ k ⟨hk1, hk2⟩
    rw [q2 huv] at hk1
    rcases Bool.or_eq_true_iff.1 hk1 with hku | hkv
    · have : u = k := by simpa using hku
      subst this; simp [hu] at hk2
    · have : v = k := by simpa using hkv
      subst this; simp [hv] at hk2

lemma q21 {x n b : ℕ} (hx : x < 2 ^ n) (hb : n ≤ b) :
    x.testBit b = false := by
  have hlt : x < 2 ^ b := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hb)
  exact Nat.testBit_lt_two_pow hlt

lemma q15 {x n b : ℕ} (hx : x < 2 ^ n) (hb : x.testBit b = true) :
    b < n := by
  by_contra hnb
  have hnb' : n ≤ b := Nat.le_of_not_lt hnb
  have hfalse := q21 hx hnb'
  rw [hfalse] at hb
  contradiction

lemma two_pow_pair_le_of_testBit {m u v : ℕ} (huv : u < v)
    (hu : m.testBit u = true) (hv : m.testBit v = true) :
    2 ^ u + 2 ^ v ≤ m := by
  have hand : m &&& (2 ^ u + 2 ^ v) = 2 ^ u + 2 ^ v := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, q2 huv.ne]
    by_cases hku : u = k
    · subst hku; simp [hu]
    · by_cases hkv : v = k
      · subst hkv; simp [hv]
      · simp [hku, hkv]
  calc 2 ^ u + 2 ^ v = m &&& (2 ^ u + 2 ^ v) := hand.symm
    _ ≤ m := Nat.and_le_left

lemma q13 {m nb : ℕ} (hm0 : m ≠ 0) (hmlt : m < 2 ^ nb)
    (hnpow : ∀ b < nb, m ≠ 2 ^ b) :
    ∃ u v, u < v ∧ u < nb ∧ v < nb ∧ m.testBit u = true ∧ m.testBit v = true := by
  have hex : ∃ b, m.testBit b = true := by
    by_contra hnone
    push Not at hnone
    have hmzero : m = 0 := Nat.eq_of_testBit_eq fun b => by
      rw [Nat.zero_testBit]
      cases hb : m.testBit b
      · rfl
      · exact absurd hb (hnone b)
    exact hm0 hmzero
  obtain ⟨b0, hb0⟩ := hex
  have hb0_lt : b0 < nb := q15 hmlt hb0
  have hex2 : ∃ b1, b1 ≠ b0 ∧ m.testBit b1 = true := by
    by_contra hnone
    push Not at hnone
    have hmeq : m = 2 ^ b0 := Nat.eq_of_testBit_eq fun b => by
      rw [Nat.testBit_two_pow]
      by_cases hb : b0 = b
      · subst hb; simpa using hb0
      · have hne : b ≠ b0 := fun h => hb h.symm
        cases hm : m.testBit b
        · simp [hb]
        · exact absurd hm (hnone b hne)
    exact hnpow b0 hb0_lt hmeq
  obtain ⟨b1, hne, hb1⟩ := hex2
  have hb1_lt : b1 < nb := q15 hmlt hb1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b1, b0, hlt, hb1_lt, hb0_lt, hb1, hb0⟩
  · exact ⟨b0, b1, hgt, hb0_lt, hb1_lt, hb0, hb1⟩

lemma greedy_le_two_pow {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb : ℕ} (hn : 3 ≤ n)
    (hlt : ∀ i < n, a i < 2 ^ nb) : a n ≤ 2 ^ nb := by
  have z9 := ha.2.2.2 n hn
  refine z9.2 ⟨?_, ?_⟩
  · rintro ⟨i, hi, heq⟩
    have := hlt i hi
    omega
  · intro i _ hi
    rw [land_two_pow_eq_zero]
    exact q21 (hlt i hi) le_rfl

lemma greedy_candidate_bits {a : ℕ → ℕ} {n nb m : ℕ} (hn : 3 ≤ n)
    (ha0 : a 0 = 0) (_hlt : ∀ i < n, a i < 2 ^ nb)
    (z29 : ∀ b < nb, UsedBefore a n (2 ^ b))
    (hm_lt : m < 2 ^ nb)
    (hm_mem : ¬ UsedBefore a n m ∧ ∀ i, (n + 1) / 2 ≤ i → i < n → m &&& a i = 0) :
    ∃ u v, u < v ∧ u ∈ q5 a ((n + 1) / 2) n nb ∧ v ∈ q5 a ((n + 1) / 2) n nb ∧
      m.testBit u = true ∧ m.testBit v = true ∧ 2 ^ u + 2 ^ v ≤ m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm_mem.1 ⟨0, by omega, ha0⟩
  have hmnpow : ∀ b < nb, m ≠ 2 ^ b := by
    intro b hb heq
    exact hm_mem.1 (by simpa [heq] using z29 b hb)
  obtain ⟨u, v, huv, hu_lt, z21, hu_t, hv_t⟩ :=
    q13 hm0 hm_lt hmnpow
  have bit_mem_F : ∀ {b}, b < nb → m.testBit b = true → b ∈ q5 a ((n + 1) / 2) n nb := by
    intro b hb hbt
    rw [q7]
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    have z38 := hm_mem.2 i hi1 hi2
    rw [q6] at z38
    cases hbit : (a i).testBit b
    · rfl
    · exact absurd ⟨hbt, hbit⟩ (z38 b)
  exact ⟨u, v, huv, bit_mem_F hu_lt hu_t, bit_mem_F z21 hv_t, hu_t, hv_t,
    two_pow_pair_le_of_testBit huv hu_t hv_t⟩

lemma q11 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb : ℕ}
    (hn : 3 ≤ n) (ha0 : a 0 = 0) (hlt : ∀ i < n, a i < 2 ^ nb)
    (z29 : ∀ b < nb, UsedBefore a n (2 ^ b))
    (hcard : (q5 a ((n + 1) / 2) n nb).card ≤ 1) :
    a n = 2 ^ nb := by
  have hle := greedy_le_two_pow ha hn hlt
  by_contra hne
  have z10 : a n < 2 ^ nb := lt_of_le_of_ne hle hne
  obtain ⟨u, v, huv, huF, hvF, _, _, _⟩ :=
    greedy_candidate_bits hn ha0 hlt z29 z10 (ha.2.2.2 n hn).1
  have htwo : 2 ≤ (q5 a ((n + 1) / 2) n nb).card :=
    Finset.one_lt_card.2 ⟨u, huF, v, hvF, huv.ne⟩
  omega

lemma q20 {m nb u v : ℕ} (huv : u < v) (hmlt : m < 2 ^ nb)
    (hm0 : m ≠ 0) (hmnpow : ∀ b < nb, m ≠ 2 ^ b)
    (hsub : ∀ b, m.testBit b = true → b = u ∨ b = v) :
    m = 2 ^ u + 2 ^ v := by
  obtain ⟨x, y, hxy, _, _, hx_t, hy_t⟩ :=
    q13 hm0 hmlt hmnpow
  have hxuv := hsub x hx_t
  have hyuv := hsub y hy_t
  have hxy_eq : x = u ∧ y = v := by omega
  have hu_t : m.testBit u = true := hxy_eq.1 ▸ hx_t
  have hv_t : m.testBit v = true := hxy_eq.2 ▸ hy_t
  apply Nat.eq_of_testBit_eq
  intro k
  rw [q2 huv.ne]
  by_cases hku : u = k
  · subst hku; simp [hu_t]
  · by_cases hkv : v = k
    · subst hkv; simp [hv_t]
    · have hk_f : m.testBit k = false := by
        cases hmk : m.testBit k
        · rfl
        · exfalso; rcases hsub k hmk with rfl | rfl <;> contradiction
      simp [hk_f, hku, hkv]

lemma q22 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb u v : ℕ}
    (hn : 3 ≤ n) (ha0 : a 0 = 0) (hlt : ∀ i < n, a i < 2 ^ nb)
    (z29 : ∀ b < nb, UsedBefore a n (2 ^ b)) (huv : u < v)
    (hF : q5 a ((n + 1) / 2) n nb = {u, v}) :
    (UsedBefore a n (2 ^ u + 2 ^ v) → a n = 2 ^ nb) ∧
    (¬ UsedBefore a n (2 ^ u + 2 ^ v) → a n = 2 ^ u + 2 ^ v) := by
  have huF : u ∈ q5 a ((n + 1) / 2) n nb := by rw [hF]; simp
  have hvF : v ∈ q5 a ((n + 1) / 2) n nb := by rw [hF]; simp
  have z21 : v < nb := (q7.1 hvF).1
  have hpair_lt : 2 ^ u + 2 ^ v < 2 ^ nb := by
    have h1 : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
    have h2 : 2 ^ (v + 1) ≤ 2 ^ nb := Nat.pow_le_pow_right (by omega) z21
    rw [Nat.pow_succ'] at h2
    omega
  have hpair_disj : ∀ i, (n + 1) / 2 ≤ i → i < n → (2 ^ u + 2 ^ v) &&& a i = 0 := by
    intro i hi1 hi2
    rw [land_two_pow_pair_eq_zero huv.ne]
    exact ⟨(q7.1 huF).2 i hi1 hi2, (q7.1 hvF).2 i hi1 hi2⟩
  constructor
  · intro hused
    have hle := greedy_le_two_pow ha hn hlt
    by_contra hne
    have z10 : a n < 2 ^ nb := lt_of_le_of_ne hle hne
    have han_mem := (ha.2.2.2 n hn).1
    have han0 : a n ≠ 0 := by rintro h0; exact han_mem.1 ⟨0, by omega, by omega⟩
    have hannp : ∀ b < nb, a n ≠ 2 ^ b := by
      intro b hb heq; exact han_mem.1 (by simpa [heq] using z29 b hb)
    have hsub : ∀ b, (a n).testBit b = true → b = u ∨ b = v := by
      intro b hbt
      have z39 : b < nb := q15 z10 hbt
      have hbF : b ∈ q5 a ((n + 1) / 2) n nb := by
        rw [q7]
        refine ⟨z39, fun i hi1 hi2 => ?_⟩
        have hd := han_mem.2 i hi1 hi2
        rw [q6] at hd
        cases hbi : (a i).testBit b
        · rfl
        · exact absurd ⟨hbt, hbi⟩ (hd b)
      rw [hF] at hbF
      simpa using hbF
    have heq := q20 huv z10 han0 hannp hsub
    exact han_mem.1 (heq ▸ hused)
  · intro z23
    have z9 := ha.2.2.2 n hn
    have hle_pair : a n ≤ 2 ^ u + 2 ^ v := z9.2 ⟨z23, hpair_disj⟩
    have z10 : a n < 2 ^ nb := lt_of_le_of_lt hle_pair hpair_lt
    obtain ⟨x, y, hxy, hxF, hyF, _, _, hxy_le⟩ :=
      greedy_candidate_bits hn ha0 hlt z29 z10 z9.1
    rw [hF] at hxF hyF
    have hxuv : x = u ∨ x = v := by simpa using hxF
    have hyuv : y = u ∨ y = v := by simpa using hyF
    have hxe : x = u ∧ y = v := by omega
    rw [hxe.1, hxe.2] at hxy_le
    exact le_antisymm hle_pair hxy_le

lemma q16 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb b0 b1 b2 : ℕ}
    (hn : 3 ≤ n) (ha0 : a 0 = 0) (hlt : ∀ i < n, a i < 2 ^ nb)
    (z29 : ∀ b < nb, UsedBefore a n (2 ^ b)) (h01 : b0 < b1) (h12 : b1 < b2)
    (hF : q5 a ((n + 1) / 2) n nb = {b0, b1, b2}) :
    (¬ UsedBefore a n (2 ^ b0 + 2 ^ b1) → a n = 2 ^ b0 + 2 ^ b1) ∧
    (UsedBefore a n (2 ^ b0 + 2 ^ b1) → ¬ UsedBefore a n (2 ^ b0 + 2 ^ b2) →
      a n = 2 ^ b0 + 2 ^ b2) ∧
    (UsedBefore a n (2 ^ b0 + 2 ^ b1) → UsedBefore a n (2 ^ b0 + 2 ^ b2) →
      ¬ UsedBefore a n (2 ^ b1 + 2 ^ b2) → a n = 2 ^ b1 + 2 ^ b2) := by
  have hb0F : b0 ∈ q5 a ((n + 1) / 2) n nb := by rw [hF]; simp
  have hb1F : b1 ∈ q5 a ((n + 1) / 2) n nb := by rw [hF]; simp
  have hb2F : b2 ∈ q5 a ((n + 1) / 2) n nb := by rw [hF]; simp
  have hb2_lt : b2 < nb := (q7.1 hb2F).1
  have z38 : ∀ {x y}, x ≠ y →
      x ∈ q5 a ((n + 1) / 2) n nb →
      y ∈ q5 a ((n + 1) / 2) n nb →
      ∀ i, (n + 1) / 2 ≤ i → i < n → (2 ^ x + 2 ^ y) &&& a i = 0 := by
    intro x y hxy hxF hyF i hi1 hi2
    rw [land_two_pow_pair_eq_zero hxy]
    exact ⟨(q7.1 hxF).2 i hi1 hi2, (q7.1 hyF).2 i hi1 hi2⟩
  have hpow01 : 2 ^ b0 < 2 ^ b1 := Nat.pow_lt_pow_right (by omega) h01
  have hpow12 : 2 ^ b1 < 2 ^ b2 := Nat.pow_lt_pow_right (by omega) h12
  have hle_lt : 2 ^ b1 + 2 ^ b2 < 2 ^ nb := by
    have h2 : 2 ^ (b2 + 1) ≤ 2 ^ nb := Nat.pow_le_pow_right (by omega) hb2_lt
    rw [Nat.pow_succ'] at h2
    omega
  have hsub_all : a n < 2 ^ nb →
      (∀ b, (a n).testBit b = true → b = b0 ∨ b = b1 ∨ b = b2) := by
    intro z10 b hbt
    have z39 : b < nb := q15 z10 hbt
    have hbF : b ∈ q5 a ((n + 1) / 2) n nb := by
      rw [q7]
      refine ⟨z39, fun i hi1 hi2 => ?_⟩
      have hd := (ha.2.2.2 n hn).1.2 i hi1 hi2
      rw [q6] at hd
      cases hbi : (a i).testBit b
      · rfl
      · exact absurd ⟨hbt, hbi⟩ (hd b)
    rw [hF] at hbF
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hbF
  have hmin_bound : ∀ {m}, m < 2 ^ nb →
      (¬ UsedBefore a n m ∧ ∀ i, (n + 1) / 2 ≤ i → i < n → m &&& a i = 0) →
      ∃ x y, x < y ∧ (x = b0 ∨ x = b1 ∨ x = b2) ∧ (y = b0 ∨ y = b1 ∨ y = b2) ∧
        2 ^ x + 2 ^ y ≤ m := by
    intro m hm_lt hm_mem
    obtain ⟨x, y, hxy, hxF, hyF, _, _, hle⟩ :=
      greedy_candidate_bits hn ha0 hlt z29 hm_lt hm_mem
    rw [hF] at hxF hyF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxF hyF
    exact ⟨x, y, hxy, hxF, hyF, hle⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hu01
    have z9 := ha.2.2.2 n hn
    have hle := z9.2 ⟨hu01, z38 h01.ne hb0F hb1F⟩
    have z10 : a n < 2 ^ nb := by omega
    obtain ⟨x, y, hxy, hx, hy, hxy_le⟩ := hmin_bound z10 z9.1
    have : 2 ^ b0 + 2 ^ b1 ≤ 2 ^ x + 2 ^ y := by
      rcases hx with h | h | h <;> rcases hy with k | k | k <;> simp only [h, k] at hxy ⊢ <;> omega
    omega
  · intro hu01 hu02
    have z9 := ha.2.2.2 n hn
    have hle := z9.2 ⟨hu02, z38 (lt_trans h01 h12).ne hb0F hb2F⟩
    have z10 : a n < 2 ^ nb := by omega
    have han0 : a n ≠ 0 := by rintro h0; exact z9.1.1 ⟨0, by omega, by omega⟩
    have hannp : ∀ b < nb, a n ≠ 2 ^ b := by
      intro b hb heq; exact z9.1.1 (by simpa [heq] using z29 b hb)
    have hsub := hsub_all z10
    cases hb2t : (a n).testBit b2 with
    | false =>
      have hsub01 : ∀ b, (a n).testBit b = true → b = b0 ∨ b = b1 := by
        intro b hbt
        rcases hsub b hbt with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hb2t] at hbt; contradiction
      have heq := q20 h01 z10 han0 hannp hsub01
      exact absurd (heq ▸ hu01) z9.1.1
    | true =>
      obtain ⟨x, y, hxy, _, _, hxt, hyt⟩ :=
        q13 han0 z10 hannp
      have hother : ∃ z, z < b2 ∧ (z = b0 ∨ z = b1) ∧ (a n).testBit z = true := by
        by_cases hx2 : x = b2
        · have hyne : y ≠ b2 := by omega
          rcases hsub y hyt with hy0 | hy1 | hy2
          · exact ⟨y, by omega, Or.inl hy0, hyt⟩
          · exact ⟨y, by omega, Or.inr hy1, hyt⟩
          · exact absurd hy2 hyne
        · rcases hsub x hxt with hx0 | hx1 | hx2'
          · exact ⟨x, by omega, Or.inl hx0, hxt⟩
          · exact ⟨x, by omega, Or.inr hx1, hxt⟩
          · exact absurd hx2' hx2
      obtain ⟨z, hzb2, hz01, hzt⟩ := hother
      have hple := two_pow_pair_le_of_testBit hzb2 hzt hb2t
      have hzpow : 2 ^ b0 ≤ 2 ^ z := by
        rcases hz01 with rfl | rfl
        · exact le_rfl
        · exact le_of_lt hpow01
      omega
  · intro hu01 hu02 hu12
    have z9 := ha.2.2.2 n hn
    have hle := z9.2 ⟨hu12, z38 h12.ne hb1F hb2F⟩
    have z10 : a n < 2 ^ nb := by omega
    have han0 : a n ≠ 0 := by rintro h0; exact z9.1.1 ⟨0, by omega, by omega⟩
    have hannp : ∀ b < nb, a n ≠ 2 ^ b := by
      intro b hb heq; exact z9.1.1 (by simpa [heq] using z29 b hb)
    have hsub := hsub_all z10
    cases hb2t : (a n).testBit b2 with
    | false =>
      have hsub01 : ∀ b, (a n).testBit b = true → b = b0 ∨ b = b1 := by
        intro b hbt
        rcases hsub b hbt with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hb2t] at hbt; contradiction
      have heq := q20 h01 z10 han0 hannp hsub01
      exact absurd (heq ▸ hu01) z9.1.1
    | true =>
      cases hb1t : (a n).testBit b1 with
      | false =>
        have hsub02 : ∀ b, (a n).testBit b = true → b = b0 ∨ b = b2 := by
          intro b hbt
          rcases hsub b hbt with rfl | rfl | rfl
          · exact Or.inl rfl
          · rw [hb1t] at hbt; contradiction
          · exact Or.inr rfl
        have heq := q20 (lt_trans h01 h12) z10 han0 hannp hsub02
        exact absurd (heq ▸ hu02) z9.1.1
      | true =>
        have hple := two_pow_pair_le_of_testBit h12 hb1t hb2t
        omega

/-! ### Initial 17 terms of A354169 (`0..16`) -/

def q8 : List ℕ :=
  [0, 1, 2, 4, 8, 3, 16, 32, 64, 12, 128, 256, 512, 17, 1024, 34, 2048]

lemma freeBits_congr {a : ℕ → ℕ} {L : List ℕ} {n nb : ℕ}
    (heq : ∀ i < n, a i = L.getD i 0) :
    q5 a ((n + 1) / 2) n nb =
      (Finset.range nb).filter (fun b => ∀ i < n, (n + 1) / 2 ≤ i → (L.getD i 0).testBit b = false) := by
  ext b
  simp only [q5, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    rw [← heq i hi1]
    exact h i hi1 hi2
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    rw [heq i hi1]
    exact h i hi1 hi2

lemma q10 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb : ℕ}
    (hn : 3 ≤ n) (heq : ∀ i < n, a i = q8.getD i 0)
    (hlt : ∀ i < n, q8.getD i 0 < 2 ^ nb)
    (z29 : ∀ b < nb, ∃ i < n, q8.getD i 0 = 2 ^ b)
    (hcard : ((Finset.range nb).filter
      (fun b => ∀ i < n, (n + 1) / 2 ≤ i → (q8.getD i 0).testBit b = false)).card ≤ 1) :
    a n = 2 ^ nb := by
  have ha0 : a 0 = 0 := ha.1
  have hlt' : ∀ i < n, a i < 2 ^ nb := fun i hi => by rw [heq i hi]; exact hlt i hi
  have z29' : ∀ b < nb, UsedBefore a n (2 ^ b) := by
    intro b hb
    obtain ⟨i, hi, hiv⟩ := z29 b hb
    exact ⟨i, hi, by rw [heq i hi, hiv]⟩
  rw [← freeBits_congr heq] at hcard
  exact q11 ha hn ha0 hlt' z29' hcard

lemma init_step_two {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {n nb u v : ℕ}
    (hn : 3 ≤ n) (heq : ∀ i < n, a i = q8.getD i 0)
    (hlt : ∀ i < n, q8.getD i 0 < 2 ^ nb)
    (z29 : ∀ b < nb, ∃ i < n, q8.getD i 0 = 2 ^ b)
    (huv : u < v)
    (hF : (Finset.range nb).filter
      (fun b => ∀ i < n, (n + 1) / 2 ≤ i → (q8.getD i 0).testBit b = false) = {u, v}) :
    ((∃ i < n, q8.getD i 0 = 2 ^ u + 2 ^ v) → a n = 2 ^ nb) ∧
    ((∀ i < n, q8.getD i 0 ≠ 2 ^ u + 2 ^ v) → a n = 2 ^ u + 2 ^ v) := by
  have ha0 : a 0 = 0 := ha.1
  have hlt' : ∀ i < n, a i < 2 ^ nb := fun i hi => by rw [heq i hi]; exact hlt i hi
  have z29' : ∀ b < nb, UsedBefore a n (2 ^ b) := by
    intro b hb
    obtain ⟨i, hi, hiv⟩ := z29 b hb
    exact ⟨i, hi, by rw [heq i hi, hiv]⟩
  have hF' : q5 a ((n + 1) / 2) n nb = {u, v} := by rw [freeBits_congr heq]; exact hF
  have hg := q22 ha hn ha0 hlt' z29' huv hF'
  refine ⟨fun ⟨i, hi, hiv⟩ => hg.1 ⟨i, hi, by rw [heq i hi, hiv]⟩,
          fun hno => hg.2 (fun ⟨i, hi, hiv⟩ => hno i hi (by rw [← heq i hi]; exact hiv))⟩

lemma q9 {a : ℕ → ℕ} {n : ℕ} (hprev : ∀ i < n, a i = q8.getD i 0)
    (hn : a n = q8.getD n 0) : ∀ i < n + 1, a i = q8.getD i 0 := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
  · exact hprev i h
  · exact hn

lemma init_seq_values {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) :
    ∀ i < 17, a i = q8.getD i 0 := by
  have h0 : a 0 = q8.getD 0 0 := ha.1
  have h1 : a 1 = q8.getD 1 0 := ha.2.1
  have h2 : a 2 = q8.getD 2 0 := ha.2.2.1
  have eq3 : ∀ i < 3, a i = q8.getD i 0 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> assumption
  have h3 : a 3 = q8.getD 3 0 :=
    q10 ha (nb := 2) (by decide) eq3 (by decide) (by decide) (by decide)
  have eq4 := q9 eq3 h3
  have h4 : a 4 = q8.getD 4 0 :=
    q10 ha (nb := 3) (by decide) eq4 (by decide) (by decide) (by decide)
  have eq5 := q9 eq4 h4
  have h5 : a 5 = q8.getD 5 0 :=
    (init_step_two ha (nb := 4) (by decide) eq5 (by decide) (by decide) (by decide : 0 < 1)
      (by decide)).2 (by decide)
  have eq6 := q9 eq5 h5
  have h6 : a 6 = q8.getD 6 0 :=
    q10 ha (nb := 4) (by decide) eq6 (by decide) (by decide) (by decide)
  have eq7 := q9 eq6 h6
  have h7 : a 7 = q8.getD 7 0 :=
    q10 ha (nb := 5) (by decide) eq7 (by decide) (by decide) (by decide)
  have eq8 := q9 eq7 h7
  have h8 : a 8 = q8.getD 8 0 :=
    q10 ha (nb := 6) (by decide) eq8 (by decide) (by decide) (by decide)
  have eq9 := q9 eq8 h8
  have h9 : a 9 = q8.getD 9 0 :=
    (init_step_two ha (nb := 7) (by decide) eq9 (by decide) (by decide) (by decide : 2 < 3)
      (by decide)).2 (by decide)
  have eq10 := q9 eq9 h9
  have h10 : a 10 = q8.getD 10 0 :=
    q10 ha (nb := 7) (by decide) eq10 (by decide) (by decide) (by decide)
  have eq11 := q9 eq10 h10
  have h11 : a 11 = q8.getD 11 0 :=
    (init_step_two ha (nb := 8) (by decide) eq11 (by decide) (by decide) (by decide : 0 < 1)
      (by decide)).1 (by decide)
  have eq12 := q9 eq11 h11
  have h12 : a 12 = q8.getD 12 0 :=
    (init_step_two ha (nb := 9) (by decide) eq12 (by decide) (by decide) (by decide : 0 < 1)
      (by decide)).1 (by decide)
  have eq13 := q9 eq12 h12
  have h13 : a 13 = q8.getD 13 0 := by
    have hlt' : ∀ i < 13, a i < 2 ^ 10 := fun i hi => by
      rw [eq13 i hi]; revert i; decide
    have z29' : ∀ b < 10, UsedBefore a 13 (2 ^ b) := by
      intro b hb
      have : ∃ i < 13, q8.getD i 0 = 2 ^ b := by revert b; decide
      obtain ⟨i, hi, hiv⟩ := this
      exact ⟨i, hi, by rw [eq13 i hi, hiv]⟩
    have hF13 : q5 a ((13 + 1) / 2) 13 10 = {0, 1, 4} := by
      rw [freeBits_congr eq13]; decide
    have hg := q16 ha (by decide) ha.1 hlt' z29'
      (by decide : 0 < 1) (by decide : 1 < 4) hF13
    refine hg.2.1 ⟨5, by decide, by rw [eq13 5 (by decide)]; decide⟩ ?_
    rintro ⟨i, hi, hiv⟩
    rw [eq13 i hi] at hiv
    revert i
    decide
  have eq14 := q9 eq13 h13
  have h14 : a 14 = q8.getD 14 0 :=
    q10 ha (nb := 10) (by decide) eq14 (by decide) (by decide) (by decide)
  have eq15 := q9 eq14 h14
  have h15 : a 15 = q8.getD 15 0 :=
    (init_step_two ha (nb := 11) (by decide) eq15 (by decide) (by decide) (by decide : 1 < 5)
      (by decide)).2 (by decide)
  have eq16 := q9 eq15 h15
  have h16 : a 16 = q8.getD 16 0 :=
    q10 ha (nb := 11) (by decide) eq16 (by decide) (by decide) (by decide)
  exact q9 eq16 h16

lemma freeBits_congr_lo {a : ℕ → ℕ} {L : List ℕ} {lo n nb : ℕ}
    (heq : ∀ i < n, a i = L.getD i 0) :
    q5 a lo n nb =
      (Finset.range nb).filter (fun b => ∀ i < n, lo ≤ i → (L.getD i 0).testBit b = false) := by
  ext b
  simp only [q5, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    rw [← heq i hi1]
    exact h i hi1 hi2
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    rw [heq i hi1]
    exact h i hi1 hi2

lemma freeBits_init_F8_empty {a : ℕ → ℕ} (heq : ∀ i < 17, a i = q8.getD i 0) :
    (q5 a 8 17 12).card = 0 := by
  rw [freeBits_congr_lo heq]
  decide

/-! ### Stage C: Dekking word `pw` to Sloane's `b(n) + n` -/

section StageC

open Classical

def inX (m : ℕ) : Prop :=
  ∃ t : ℕ, (1 ≤ t ∧ m = 9 * 2 ^ t - 4) ∨ m = 12 * 2 ^ t - 4

noncomputable def pw (n : ℕ) : ℕ :=
  if n < 8 then [0, 1, 1, 1, 1, 2, 1, 1].getD n 0
  else
    let pos := (n - 2) % 6
    let base := n - pos
    if inX base then [1, 2, 1, 1, 1, 2].getD pos 0
    else [1, 1, 1, 2, 1, 2].getD pos 0

def q3 : ℕ → ℕ
  | 0 => 20
  | i + 1 =>
      if (i + 1) % 2 = 1 then 9 * 2 ^ (i / 2 + 2) - 4
      else 12 * 2 ^ ((i + 1) / 2 + 1) - 4

lemma xIdx_even (t : ℕ) (ht : 1 ≤ t) : q3 (2 * t) = 12 * 2 ^ (t + 1) - 4 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have h1 : 2 * (t' + 1) = (2 * t' + 1) + 1 := by omega
  rw [h1, q3]
  have hm : ((2 * t' + 1) + 1) % 2 = 0 := by omega
  have hd : ((2 * t' + 1) + 1) / 2 = t' + 1 := by omega
  simp [hm, hd]

lemma xIdx_odd (t : ℕ) : q3 (2 * t + 1) = 9 * 2 ^ (t + 2) - 4 := by
  rw [q3]
  have hm : (2 * t + 1) % 2 = 1 := by omega
  have hd : (2 * t) / 2 = t := by omega
  simp [hm, hd]

lemma xIdx_ge_32 {i : ℕ} (hi : 1 ≤ i) : 32 ≤ q3 i := by
  rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, rfl⟩
  · have ht1 : 1 ≤ t := by omega
    rw [show i = 2 * t by omega, xIdx_even t ht1]
    have hp : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [xIdx_odd]
    have hp : 2 ^ 2 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma xIdx_step_gap (i : ℕ) : 12 ≤ q3 (i + 1) - q3 i ∧ q3 i < q3 (i + 1) := by
  rcases i with _ | i
  · simp [q3]
  · rcases Nat.even_or_odd (i + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht1 : 1 ≤ t := by omega
      rw [show (i + 1) + 1 = 2 * t + 1 by omega, show i + 1 = 2 * t by omega,
          xIdx_even t ht1, xIdx_odd]
      have hp : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
      omega
    · rw [show (i + 1) + 1 = 2 * (t + 1) by omega, show i + 1 = 2 * t + 1 by omega,
          xIdx_odd, xIdx_even (t + 1) (by omega), show t + 1 + 1 = t + 2 by omega]
      have hp : 2 ^ 2 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

lemma xIdx_strictMono : StrictMono q3 :=
  strictMono_nat_of_lt_succ fun i => (xIdx_step_gap i).2

lemma xIdx_mod_six (i : ℕ) : q3 i % 6 = 2 := by
  rcases i with _ | i
  · simp [q3]
  · rcases Nat.even_or_odd (i + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht1 : 1 ≤ t := by omega
      rw [show i + 1 = 2 * t by omega, xIdx_even t ht1]
      have hdiv : 2 ^ (t + 1) = 4 * 2 ^ (t - 1) := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        simp [pow_add]
        ring
      rw [hdiv]
      have hp : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
      omega
    · rw [show i + 1 = 2 * t + 1 by omega, xIdx_odd]
      have hdiv : 2 ^ (t + 2) = 4 * 2 ^ t := by ring
      rw [hdiv]
      have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega

lemma inX_iff_xIdx {m : ℕ} (hm : 32 ≤ m) : inX m ↔ ∃ i ≥ 1, m = q3 i := by
  constructor
  · rintro ⟨t, (⟨ht1, rfl⟩ | rfl)⟩
    · have ht2 : 2 ≤ t := by
        by_contra hlt
        have ht' : t = 1 := by omega
        subst ht'
        omega
      refine ⟨2 * (t - 2) + 1, by omega, ?_⟩
      rw [xIdx_odd]
      have hts : t - 2 + 2 = t := by omega
      rw [hts]
    · have ht2 : 2 ≤ t := by
        by_contra hlt
        rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
      refine ⟨2 * (t - 1), by omega, ?_⟩
      rw [xIdx_even (t - 1) (by omega)]
      have hts : t - 1 + 1 = t := by omega
      rw [hts]
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, rfl⟩
    · have ht1 : 1 ≤ t := by omega
      rw [show i = 2 * t by omega, xIdx_even t ht1]
      exact ⟨t + 1, Or.inr rfl⟩
    · rw [xIdx_odd]
      exact ⟨t + 2, Or.inl ⟨by omega, rfl⟩⟩

lemma inX_lt_44 {m : ℕ} (hm : m < 44) :
    inX m ↔ (m = 8 ∨ m = 14 ∨ m = 20 ∨ m = 32) := by
  constructor
  · rintro ⟨t, (⟨ht1, rfl⟩ | rfl)⟩
    · have ht2 : t ≤ 2 := by
        by_contra hlt
        have hp : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases t <;> omega
    · have ht1 : t ≤ 1 := by
        by_contra hlt
        have hp : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases t <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inr (by norm_num)⟩
    · exact ⟨1, Or.inl ⟨by omega, by norm_num⟩⟩
    · exact ⟨1, Or.inr (by norm_num)⟩
    · exact ⟨2, Or.inl ⟨by omega, by norm_num⟩⟩

lemma not_inX_between {i m : ℕ} (hi : 1 ≤ i) (h1 : q3 i < m) (h2 : m < q3 (i + 1)) :
    ¬ inX m := by
  intro hin
  have hm32 : 32 ≤ m := lt_of_le_of_lt (xIdx_ge_32 hi) h1 |>.le
  obtain ⟨j, _, rfl⟩ := (inX_iff_xIdx hm32).1 hin
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · exact absurd (xIdx_strictMono hlt) (by omega)
  · omega
  · have hle : i + 1 ≤ j := hgt
    have := xIdx_strictMono.monotone hle
    omega

lemma not_inX_xIdx_sub_six {i : ℕ} (hi : 1 ≤ i) : ¬ inX (q3 (i + 1) - 6) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp [q3]
    rw [inX_lt_44 (by omega)]
    omega
  · have hm : q3 i < q3 (i + 1) - 6 := by
      have := (xIdx_step_gap i).1
      omega
    have hm2 : q3 (i + 1) - 6 < q3 (i + 1) := by
      have := xIdx_ge_32 (by omega : 1 ≤ i + 1)
      omega
    exact not_inX_between (by omega) hm hm2

def pwInit : List ℕ :=
  [0,1,1,1,1,2, 1,1, 1,2,1,1,1,2, 1,2,1,1,1,2, 1,2,1,1,1,2, 1,1,1,2,1,2, 1,2,1,1,1,2, 1,1,1,2,1,2]

lemma pw_lt_44 {k : ℕ} (hk : k < 44) : pw k = pwInit.getD k 0 := by
  by_cases h8 : k < 8
  · interval_cases k <;> simp [pw, h8, pwInit]
  · have z27 : (k - 2) % 6 < 6 := Nat.mod_lt _ (by omega)
    have hb_ge : 8 ≤ k - (k - 2) % 6 := by omega
    have z39 : k - (k - 2) % 6 < 44 := by omega
    have hx : inX (k - (k - 2) % 6) ↔
        ((k - (k - 2) % 6) = 8 ∨ (k - (k - 2) % 6) = 14 ∨
         (k - (k - 2) % 6) = 20 ∨ (k - (k - 2) % 6) = 32) := inX_lt_44 z39
    simp only [pw, h8, ↓reduceIte, hx]
    interval_cases k <;> simp [pwInit]

lemma count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (N : ℕ)
    (h : ∀ k < N, p k ↔ q k) : Nat.count p N = Nat.count q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    by_cases hp : p N
    · have hq : q N := (h N (Nat.lt_succ_self N)).1 hp
      simp [hp, hq]
    · have hq : ¬ q N := fun hq => hp ((h N (Nat.lt_succ_self N)).2 hq)
      simp [hp, hq]

lemma q14 {d : ℕ} (hd : 8 ≤ d) (hmod : d % 6 = 2) (r : ℕ) (hr : r < 6) :
    pw (d + r) = if inX d then [1, 2, 1, 1, 1, 2].getD r 0 else [1, 1, 1, 2, 1, 2].getD r 0 := by
  have hge8 : ¬ (d + r < 8) := by omega
  have z27 : (d + r - 2) % 6 = r := by omega
  simp only [pw, hge8, ↓reduceIte, z27, show d + r - r = d by omega]

noncomputable def q1 (N : ℕ) : ℕ :=
  Nat.count (fun k => pw k = 1) N

lemma q4 (k : ℕ) :
    q1 (k + 1) = q1 k + if pw k = 1 then 1 else 0 := by
  unfold q1
  by_cases h : pw k = 1
  · simp [Nat.count_succ, h]
  · simp [Nat.count_succ, h]

lemma nth_cntPw {N : ℕ} (h : pw N = 1) :
    Nat.nth (fun k => pw k = 1) (q1 N) = N := by
  unfold q1
  exact Nat.nth_count h

lemma count_pw_block {d : ℕ} (hd : 8 ≤ d) (hmod : d % 6 = 2) :
    q1 (d + 6) = q1 d + 4 := by
  rw [show d + 6 = d + 5 + 1 by omega, q4,
      show d + 5 = d + 4 + 1 by omega, q4,
      show d + 4 = d + 3 + 1 by omega, q4,
      show d + 3 = d + 2 + 1 by omega, q4,
      show d + 2 = d + 1 + 1 by omega, q4, q4]
  have p0 := q14 hd hmod 0 (by omega)
  have p1 := q14 hd hmod 1 (by omega)
  have p2 := q14 hd hmod 2 (by omega)
  have p3 := q14 hd hmod 3 (by omega)
  have p4 := q14 hd hmod 4 (by omega)
  have p5 := q14 hd hmod 5 (by omega)
  simp only [add_zero] at p0
  by_cases hx : inX d <;> simp [hx] at p0 p1 p2 p3 p4 p5 <;> simp [p0, p1, p2, p3, p4, p5]

lemma count_pw_base (q : ℕ) :
    q1 (8 + 6 * q) = 6 + 4 * q := by
  induction q with
  | zero =>
    have h8 : q1 8 = Nat.count (fun k => pwInit.getD k 0 = 1) 8 := by
      unfold q1
      exact count_congr_lt 8 fun k hk => by rw [pw_lt_44 (by omega)]
    rw [show 8 + 6 * 0 = 8 by omega, h8]
    decide
  | succ q ih =>
    have h1 : 8 + 6 * (q + 1) = (8 + 6 * q) + 6 := by omega
    rw [h1, count_pw_block (by omega) (by omega), ih]
    omega

lemma fenceF_even (t : ℕ) (ht : 1 ≤ t) : fenceF (2 * t) = 3 * 2 ^ (t + 3) - 3 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [show 2 * (t' + 1) = (2 * t' + 1) + 1 by omega, fenceF]
  have hm : ((2 * t' + 1) + 1) % 2 = 0 := by omega
  have hd : ((2 * t' + 1) + 1) / 2 = t' + 1 := by omega
  simp [hm, hd]

lemma fenceF_odd (t : ℕ) : fenceF (2 * t + 1) = 2 ^ (t + 5) - 3 := by
  rw [fenceF]
  have hm : (2 * t + 1) % 2 = 1 := by omega
  have hd : (2 * t) / 2 = t := by omega
  simp [hm, hd]

lemma fenceF_strictMono : StrictMono fenceF := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  rcases i with _ | i
  · decide
  · rcases Nat.even_or_odd (i + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht1 : 1 ≤ t := by omega
      rw [show (i + 1) + 1 = 2 * t + 1 by omega, show i + 1 = 2 * t by omega,
          fenceF_even t ht1, fenceF_odd]
      have h2 : 2 ^ (t + 5) = 4 * 2 ^ (t + 3) := by ring
      have hp : 2 ^ 4 ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · rw [show (i + 1) + 1 = 2 * (t + 1) by omega, show i + 1 = 2 * t + 1 by omega,
          fenceF_odd, fenceF_even (t + 1) (by omega), show t + 1 + 3 = t + 4 by omega]
      have h2 : 2 ^ (t + 5) = 2 * 2 ^ (t + 4) := by ring
      have hp : 2 ^ 4 ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

lemma fenceF_gt_self (i : ℕ) : i < fenceF i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := fenceF_strictMono (Nat.lt_add_one i)
    omega

lemma fenceIdx_spec {n : ℕ} (hn : 29 ≤ n) :
    1 ≤ fenceIdx n ∧ fenceF (fenceIdx n) ≤ n ∧ n < fenceF (fenceIdx n + 1) := by
  have h1mem : 1 ∈ {i : ℕ | fenceF i ≤ n} := by
    show fenceF 1 ≤ n
    have : fenceF 1 = 29 := by decide
    omega
  have hne : {i : ℕ | fenceF i ≤ n}.Nonempty := ⟨1, h1mem⟩
  have hbdd : BddAbove {i : ℕ | fenceF i ≤ n} := ⟨n, fun i hi => by
    have := fenceF_gt_self i
    have hi' : fenceF i ≤ n := hi
    omega⟩
  have hmem : fenceF (fenceIdx n) ≤ n := Nat.sSup_mem hne hbdd
  have h1 : 1 ≤ fenceIdx n := by
    change 1 ≤ sSup {i : ℕ | fenceF i ≤ n}
    exact le_csSup hbdd h1mem
  have hlt : n < fenceF (fenceIdx n + 1) := by
    by_contra hle
    have hmem2 : fenceIdx n + 1 ∈ {i : ℕ | fenceF i ≤ n} := by
      show fenceF (fenceIdx n + 1) ≤ n; omega
    have := le_csSup hbdd hmem2
    change fenceIdx n + 1 ≤ fenceIdx n at this
    omega
  exact ⟨h1, hmem, hlt⟩

lemma fenceF_add_fenceV {i : ℕ} (hi : 1 ≤ i) :
    fenceF i + fenceV i = q3 (i + 1) - 4 ∧
    3 * (fenceF i - 1) = 2 * q3 (i + 1) - 4 ∧
    (fenceF (i + 1) - fenceF i) ≤ (2 * (q3 (i + 2) - q3 (i + 1))) / 3 := by
  rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, rfl⟩
  · have ht1 : 1 ≤ t := by omega
    rw [show i = 2 * t by omega, show 2 * t + 2 = 2 * (t + 1) by omega,
        fenceF_even t ht1, fenceF_odd, fenceV, xIdx_odd, xIdx_even (t + 1) (by omega)]
    have hne : 2 * t ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [fenceF_even t ht1]
    have hp3 : 2 ^ 4 ≤ 2 ^ (t + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2_4 : 2 ^ (t + 4) = 2 * 2 ^ (t + 3) := by ring
    have h2_5 : 2 ^ (t + 5) = 4 * 2 ^ (t + 3) := by ring
    have h2_2e : 2 * 2 ^ (t + 2) = 2 ^ (t + 3) := by ring
    have hdivV : (3 * 2 ^ (t + 3) - 3 - 7) / 2 = 3 * 2 ^ (t + 2) - 5 := by
      have : 3 * 2 ^ (t + 3) - 3 - 7 = 2 * (3 * 2 ^ (t + 2) - 5) := by omega
      omega
    rw [hdivV]
    refine ⟨by omega, by omega, ?_⟩
    have hx : 12 * 2 ^ (t + 2) - 4 - (9 * 2 ^ (t + 2) - 4) = 3 * 2 ^ (t + 2) := by omega
    have hf : 2 ^ (t + 5) - 3 - (3 * 2 ^ (t + 3) - 3) = 2 ^ (t + 3) := by omega
    rw [hx, hf]
    omega
  · rw [show (2 * t + 1) + 1 = 2 * (t + 1) by omega,
        show (2 * t + 1) + 2 = 2 * (t + 1) + 1 by omega,
        fenceF_odd, fenceF_even (t + 1) (by omega), fenceV,
        xIdx_even (t + 1) (by omega), xIdx_odd (t + 1),
        show t + 1 + 3 = t + 4 by omega,
        show t + 1 + 1 = t + 2 by omega,
        show t + 1 + 2 = t + 3 by omega]
    have hne : 2 * t + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [fenceF_odd]
    have hp4 : 2 ^ 4 ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ 2 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2_5 : 2 ^ (t + 5) = 2 * 2 ^ (t + 4) := by ring
    have h2_4 : 2 ^ (t + 4) = 4 * 2 ^ (t + 2) := by ring
    have h2_3 : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by ring
    have hdivV : (2 ^ (t + 5) - 3 - 7) / 2 = 2 ^ (t + 4) - 5 := by
      have : 2 ^ (t + 5) - 3 - 7 = 2 * (2 ^ (t + 4) - 5) := by omega
      omega
    rw [hdivV]
    refine ⟨by omega, by omega, ?_⟩
    have hx : 9 * 2 ^ (t + 3) - 4 - (12 * 2 ^ (t + 2) - 4) = 3 * 2 ^ (t + 3) := by omega
    have hf : 3 * 2 ^ (t + 4) - 3 - (2 ^ (t + 5) - 3) = 2 ^ (t + 4) := by omega
    rw [hx, hf]
    omega

lemma count_pw_xIdx_sub_four {i : ℕ} (hi : 1 ≤ i) :
    q1 (q3 (i + 1) - 4) = fenceF i - 1 := by
  have hxge : 44 ≤ q3 (i + 1) := by
    have := xIdx_step_gap 1
    have hle : q3 2 ≤ q3 (i + 1) := xIdx_strictMono.monotone (by omega)
    have h2 : q3 2 = 44 := by decide
    omega
  have hmod : q3 (i + 1) % 6 = 2 := xIdx_mod_six (i + 1)
  have hsplit : q3 (i + 1) - 4 = (q3 (i + 1) - 6) + 2 := by omega
  have hd_ge : 8 ≤ q3 (i + 1) - 6 := by omega
  have hd_mod : (q3 (i + 1) - 6) % 6 = 2 := by omega
  have hq : q3 (i + 1) - 6 = 8 + 6 * ((q3 (i + 1) - 14) / 6) := by omega
  have hcnt_base : q1 (q3 (i + 1) - 6) =
      6 + 4 * ((q3 (i + 1) - 14) / 6) := by
    rw [hq, count_pw_base]
  have hnot := not_inX_xIdx_sub_six hi
  have p0 := q14 hd_ge hd_mod 0 (by omega)
  have p1 := q14 hd_ge hd_mod 1 (by omega)
  simp only [hnot, ↓reduceIte, add_zero] at p0 p1
  have p0' : pw (q3 (i + 1) - 6) = 1 := p0.trans (by decide)
  have p1' : pw ((q3 (i + 1) - 6) + 1) = 1 := p1.trans (by decide)
  have hc2 : q1 ((q3 (i + 1) - 6) + 2) =
      q1 (q3 (i + 1) - 6) + 2 := by
    rw [show (q3 (i + 1) - 6) + 2 = ((q3 (i + 1) - 6) + 1) + 1 by omega,
        q4, q4, p0', p1']
    simp
  have halg := (fenceF_add_fenceV hi).2.1
  rw [hsplit, hc2, hcnt_base]
  omega

lemma nth_pw_ge_29 {n i j F1 V1 F2 : ℕ}
    (hi1 : 1 ≤ i) (hnj : n = F1 + j) (hjn : n < F2) (hF1_eq : F1 = fenceF i)
    (hV1_eq : V1 = fenceV i) (hF2_eq : F2 = fenceF (i + 1)) :
    Nat.nth (fun k => pw k = 1) (n - 1) = (F1 + V1) + (sloaneF j + j) := by
  subst hF1_eq hV1_eq hF2_eq
  have hfv := fenceF_add_fenceV hi1
  rw [hfv.1]
  have hx1ge : 44 ≤ q3 (i + 1) := by
    have hle : q3 2 ≤ q3 (i + 1) := xIdx_strictMono.monotone (by omega)
    have h2 : q3 2 = 44 := by decide
    omega
  have hx1mod : q3 (i + 1) % 6 = 2 := xIdx_mod_six (i + 1)
  have hx2mod : q3 (i + 2) % 6 = 2 := xIdx_mod_six (i + 2)
  have hinX1 : inX (q3 (i + 1)) := (inX_iff_xIdx (by omega)).2 ⟨i + 1, by omega, rfl⟩
  have hnot_pre : ¬ inX (q3 (i + 1) - 6) := not_inX_xIdx_sub_six hi1
  have z34 : q1 (q3 (i + 1) - 4) = fenceF i - 1 :=
    count_pw_xIdx_sub_four hi1
  have hfin1 : 1 ≤ fenceF i := by
    have h0 : fenceF 0 = 1 := rfl
    exact h0 ▸ fenceF_strictMono.monotone (by omega : 0 ≤ i)
  have hpre2 := q14 (by omega : 8 ≤ q3 (i + 1) - 6) (by omega) 2 (by omega)
  have hpre3 := q14 (by omega : 8 ≤ q3 (i + 1) - 6) (by omega) 3 (by omega)
  have hpre4 := q14 (by omega : 8 ≤ q3 (i + 1) - 6) (by omega) 4 (by omega)
  have hpre5 := q14 (by omega : 8 ≤ q3 (i + 1) - 6) (by omega) 5 (by omega)
  simp only [hnot_pre, ↓reduceIte] at hpre2 hpre3 hpre4 hpre5
  rw [show (q3 (i + 1) - 6) + 2 = q3 (i + 1) - 4 by omega] at hpre2
  rw [show (q3 (i + 1) - 6) + 3 = q3 (i + 1) - 3 by omega] at hpre3
  rw [show (q3 (i + 1) - 6) + 4 = q3 (i + 1) - 2 by omega] at hpre4
  rw [show (q3 (i + 1) - 6) + 5 = q3 (i + 1) - 1 by omega] at hpre5
  have z36 : pw (q3 (i + 1) - 4) = 1 := hpre2.trans (by decide)
  have hpre3' : pw (q3 (i + 1) - 3) = 2 := hpre3.trans (by decide)
  have z37 : pw (q3 (i + 1) - 2) = 1 := hpre4.trans (by decide)
  have hpre5' : pw (q3 (i + 1) - 1) = 2 := hpre5.trans (by decide)
  have hp0 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 0 (by omega)
  have hp1 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 1 (by omega)
  have hp2 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 2 (by omega)
  have hp3 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 3 (by omega)
  have hp4 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 4 (by omega)
  have hp5 := q14 (by omega : 8 ≤ q3 (i + 1)) hx1mod 5 (by omega)
  simp only [hinX1, ↓reduceIte, add_zero] at hp0 hp1 hp2 hp3 hp4 hp5
  have hp0' : pw (q3 (i + 1)) = 1 := hp0.trans (by decide)
  have hp1' : pw (q3 (i + 1) + 1) = 2 := hp1.trans (by decide)
  have hp2' : pw (q3 (i + 1) + 2) = 1 := hp2.trans (by decide)
  have hp3' : pw (q3 (i + 1) + 3) = 1 := hp3.trans (by decide)
  have hp4' : pw (q3 (i + 1) + 4) = 1 := hp4.trans (by decide)
  have hp5' : pw (q3 (i + 1) + 5) = 2 := hp5.trans (by decide)
  have z40 : q1 (q3 (i + 1) - 3) = fenceF i := by
    rw [show q3 (i + 1) - 3 = (q3 (i + 1) - 4) + 1 by omega, q4, z34, z36]
    simp; omega
  have z35 : q1 (q3 (i + 1) - 2) = fenceF i := by
    rw [show q3 (i + 1) - 2 = (q3 (i + 1) - 3) + 1 by omega, q4, z40, hpre3']
    simp
  have z41 : q1 (q3 (i + 1) - 1) = fenceF i + 1 := by
    rw [show q3 (i + 1) - 1 = (q3 (i + 1) - 2) + 1 by omega, q4, z35, z37]
    simp
  have hc_0 : q1 (q3 (i + 1)) = fenceF i + 1 := by
    rw [show q3 (i + 1) = (q3 (i + 1) - 1) + 1 by omega, q4, z41, hpre5']
    simp
  have hc_1 : q1 (q3 (i + 1) + 1) = fenceF i + 2 := by
    rw [q4, hc_0, hp0']; simp
  have hc_2 : q1 (q3 (i + 1) + 2) = fenceF i + 2 := by
    rw [show q3 (i + 1) + 2 = (q3 (i + 1) + 1) + 1 by omega, q4, hc_1, hp1']; simp
  have hc_3 : q1 (q3 (i + 1) + 3) = fenceF i + 3 := by
    rw [show q3 (i + 1) + 3 = (q3 (i + 1) + 2) + 1 by omega, q4, hc_2, hp2']; simp
  have hc_4 : q1 (q3 (i + 1) + 4) = fenceF i + 4 := by
    rw [show q3 (i + 1) + 4 = (q3 (i + 1) + 3) + 1 by omega, q4, hc_3, hp3']; simp
  have hc_5 : q1 (q3 (i + 1) + 5) = fenceF i + 5 := by
    rw [show q3 (i + 1) + 5 = (q3 (i + 1) + 4) + 1 by omega, q4, hc_4, hp4']; simp
  have hc_6 : q1 (q3 (i + 1) + 6) = fenceF i + 5 := by
    rw [show q3 (i + 1) + 6 = (q3 (i + 1) + 5) + 1 by omega, q4, hc_5, hp5']; simp
  have hs0 : sloaneF 0 = 0 := by decide
  have hs1 : sloaneF 1 = 1 := by decide
  have hs2 : sloaneF 2 = 2 := by decide
  have hs3 : sloaneF 3 = 3 := by decide
  have hs4 : sloaneF 4 = 3 := by decide
  have hs5 : sloaneF 5 = 3 := by decide
  have ha0 : (q3 (i + 1) - 4) + (0 + 0) = q3 (i + 1) - 4 := by omega
  have ha1 : (q3 (i + 1) - 4) + (1 + 1) = q3 (i + 1) - 2 := by omega
  have ha2 : (q3 (i + 1) - 4) + (2 + 2) = q3 (i + 1) := by omega
  have ha3 : (q3 (i + 1) - 4) + (3 + 3) = q3 (i + 1) + 2 := by omega
  have ha4 : (q3 (i + 1) - 4) + (3 + 4) = q3 (i + 1) + 3 := by omega
  have ha5 : (q3 (i + 1) - 4) + (3 + 5) = q3 (i + 1) + 4 := by omega
  by_cases hj6 : j < 6
  · rw [hnj]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs0, ha0, Nat.add_zero, ← z34]; exact nth_cntPw z36
    · rw [hs1, ha1, Nat.add_sub_cancel, ← z35]; exact nth_cntPw z37
    · rw [hs2, ha2, show fenceF i + 2 - 1 = fenceF i + 1 from rfl, ← hc_0]; exact nth_cntPw hp0'
    · rw [hs3, ha3, show fenceF i + 3 - 1 = fenceF i + 2 from rfl, ← hc_2]; exact nth_cntPw hp2'
    · rw [hs4, ha4, show fenceF i + 4 - 1 = fenceF i + 3 from rfl, ← hc_3]; exact nth_cntPw hp3'
    · rw [hs5, ha5, show fenceF i + 5 - 1 = fenceF i + 4 from rfl, ← hc_4]; exact nth_cntPw hp4'
  · have hj_ge6 : 6 ≤ j := by omega
    let q := (j - 2) / 4
    let r := (j - 2) % 4
    have hq1 : 1 ≤ q := by omega
    have hj_eq : j = 2 + 4 * q + r := by omega
    have hr4 : r < 4 := Nat.mod_lt _ (by omega)
    have hxb : (q3 (i + 1) + 6) + 6 * (q - 1) = q3 (i + 1) + 6 * q := by omega
    have z18 : ∀ s, q1 ((q3 (i + 1) + 6) + 6 * s) =
        fenceF i + 5 + 4 * s := by
      intro s
      induction s with
      | zero => simpa using hc_6
      | succ s ih =>
        rw [show (q3 (i + 1) + 6) + 6 * (s + 1) = ((q3 (i + 1) + 6) + 6 * s) + 6 by omega,
            count_pw_block (by omega) (by omega), ih]
        omega
    have hc_D : q1 (q3 (i + 1) + 6 * q) = fenceF i - 1 + (2 + 4 * q) := by
      have h := z18 (q - 1)
      rw [hxb] at h
      rw [h]
      clear h z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      clear hp0 hp1 hp2 hp3 hp4 hp5 hpre2 hpre3 hpre4 hpre5 hp0' hp1' hp2' hp3' hp4' hp5' z36 hpre3' z37 hpre5'
      omega
    let D := q3 (i + 1) + 6 * q
    have h6q_lt : D < q3 (i + 2) := by
      clear hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      clear hp0 hp1 hp2 hp3 hp4 hp5 hpre2 hpre3 hpre4 hpre5 hp0' hp1' hp2' hp3' hp4' hp5' z36 hpre3' z37 hpre5'
      have hj_lt : j < fenceF (i + 1) - fenceF i := by omega
      have hle := hfv.2.2
      have hx1lt2 : q3 (i + 1) < q3 (i + 2) := xIdx_strictMono (Nat.lt_succ_self (i + 1))
      let k1 := q3 (i + 1) / 6
      let k2 := q3 (i + 2) / 6
      have hk1 : q3 (i + 1) = 6 * k1 + 2 := by omega
      have hk2 : q3 (i + 2) = 6 * k2 + 2 := by omega
      have hdiffX : q3 (i + 2) - q3 (i + 1) = 6 * (k2 - k1) := by omega
      have hdiv3 : (2 * (q3 (i + 2) - q3 (i + 1))) / 3 = 4 * (k2 - k1) := by
        rw [hdiffX]
        have : 2 * (6 * (k2 - k1)) = 3 * (4 * (k2 - k1)) := by omega
        omega
      rw [hdiv3] at hle
      have hq_bound : q < k2 - k1 := by omega
      omega
    have hD_gt : q3 (i + 1) < D := by
      clear hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      clear hp0 hp1 hp2 hp3 hp4 hp5 hpre2 hpre3 hpre4 hpre5 hp0' hp1' hp2' hp3' hp4' hp5' z36 hpre3' z37 hpre5'
      omega
    have hD_notX : ¬ inX D := not_inX_between (by omega) hD_gt h6q_lt
    have hD_mod : D % 6 = 2 := by
      clear hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      clear hp0 hp1 hp2 hp3 hp4 hp5 hpre2 hpre3 hpre4 hpre5 hp0' hp1' hp2' hp3' hp4' hp5' z36 hpre3' z37 hpre5'
      omega
    have d0 := q14 (by omega : 8 ≤ D) hD_mod 0 (by omega)
    have d1 := q14 (by omega : 8 ≤ D) hD_mod 1 (by omega)
    have d2 := q14 (by omega : 8 ≤ D) hD_mod 2 (by omega)
    have d3 := q14 (by omega : 8 ≤ D) hD_mod 3 (by omega)
    have d4 := q14 (by omega : 8 ≤ D) hD_mod 4 (by omega)
    simp only [hD_notX, ↓reduceIte, add_zero] at d0 d1 d2 d3 d4
    have d0' : pw D = 1 := d0.trans (by decide)
    have d1' : pw (D + 1) = 1 := d1.trans (by decide)
    have d2' : pw (D + 2) = 1 := d2.trans (by decide)
    have d3' : pw (D + 3) = 2 := d3.trans (by decide)
    have d4' : pw (D + 4) = 1 := d4.trans (by decide)
    have hc_D1 : q1 (D + 1) = fenceF i - 1 + (2 + 4 * q + 1) := by
      rw [q4, hc_D, d0']; simp
      clear hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      omega
    have hc_D2 : q1 (D + 2) = fenceF i - 1 + (2 + 4 * q + 2) := by
      rw [show D + 2 = (D + 1) + 1 by omega, q4, hc_D1, d1']; simp
      clear hc_D1 hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      omega
    have hc_D3 : q1 (D + 3) = fenceF i - 1 + (2 + 4 * q + 3) := by
      rw [show D + 3 = (D + 2) + 1 by omega, q4, hc_D2, d2']; simp
      clear hc_D2 hc_D1 hc_D z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
      omega
    have hc_D4 : q1 (D + 4) = fenceF i - 1 + (2 + 4 * q + 3) := by
      rw [show D + 4 = (D + 3) + 1 by omega, q4, hc_D3, d3']; simp
    have hsf : sloaneF j = 2 + 2 * q + if r = 3 then 1 else 0 := by
      have hj_not6 : ¬ j < 6 := hj6
      have hmod4 : j % 4 = 1 ↔ r = 3 := by omega
      simp only [sloaneF, hj_not6, ↓reduceIte, q, hmod4]
    clear hc_D3 z18 hc_6 hc_5 hc_4 hc_3 hc_2 hc_1 hc_0 z41 z35 z40 z34
    clear hp0 hp1 hp2 hp3 hp4 hp5 hpre2 hpre3 hpre4 hpre5 hp0' hp1' hp2' hp3' hp4' hp5' z36 hpre3' z37 hpre5'
    clear d0 d1 d2 d3 d4 d3' hfv
    have hl0 : (q3 (i + 1) - 4) + (2 + 2 * q + (2 + 4 * q)) = D := by omega
    have hl1 : (q3 (i + 1) - 4) + (2 + 2 * q + (2 + 4 * q + 1)) = D + 1 := by omega
    have hl2 : (q3 (i + 1) - 4) + (2 + 2 * q + (2 + 4 * q + 2)) = D + 2 := by omega
    have hl3 : (q3 (i + 1) - 4) + (2 + 2 * q + 1 + (2 + 4 * q + 3)) = D + 4 := by omega
    have hn0 : r = 0 → n - 1 = fenceF i - 1 + (2 + 4 * q) := fun hr0 => by omega
    have hn1 : r = 1 → n - 1 = fenceF i - 1 + (2 + 4 * q + 1) := fun hr1 => by omega
    have hn2 : r = 2 → n - 1 = fenceF i - 1 + (2 + 4 * q + 2) := fun hr2 => by omega
    have hn3 : r = 3 → n - 1 = fenceF i - 1 + (2 + 4 * q + 3) := fun hr3 => by omega
    rw [hsf, hj_eq]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr0 | hr1 | hr2 | hr3
    · rw [hn0 hr0, ← hc_D, hr0]
      simp only [OfNat.zero_ne_ofNat, ↓reduceIte, add_zero]
      rw [hl0]
      exact nth_cntPw d0'
    · rw [hn1 hr1, ← hc_D1, hr1]
      simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero]
      rw [hl1]
      exact nth_cntPw d1'
    · rw [hn2 hr2, ← hc_D2, hr2]
      simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
      rw [hl2]
      exact nth_cntPw d2'
    · rw [hn3 hr3, ← hc_D4, hr3]
      simp only [↓reduceIte]
      rw [hl3]
      exact nth_cntPw d4'

lemma nth_pw_eq_sloaneB (n : ℕ) (hn : 1 ≤ n) :
    Nat.nth (fun k => pw k = 1) (n - 1) = sloaneB n + n := by
  by_cases hn28 : n ≤ 28
  · have hbound : sloaneB n + n < 44 := by
      simp only [sloaneB, hn28, ↓reduceIte]
      interval_cases n <;> decide
    have hp1 : pw (sloaneB n + n) = 1 := by
      rw [pw_lt_44 hbound]
      simp only [sloaneB, hn28, ↓reduceIte]
      interval_cases n <;> decide
    have hp2 : Nat.count (fun m => pw m = 1) (sloaneB n + n) = n - 1 := by
      rw [count_congr_lt _ fun k hk => by rw [pw_lt_44 (lt_trans hk hbound)]]
      simp only [sloaneB, hn28, ↓reduceIte]
      interval_cases n <;> decide
    rw [← hp2]
    exact Nat.nth_count (p := fun k => pw k = 1) hp1
  · have hn29 : 29 ≤ n := by omega
    obtain ⟨hi1, hfin, hnfip⟩ := fenceIdx_spec hn29
    have hsb : sloaneB n = fenceV (fenceIdx n) + sloaneF (n - fenceF (fenceIdx n)) := by
      simp only [sloaneB, hn28, ↓reduceIte]
    rw [hsb, show fenceV (fenceIdx n) + sloaneF (n - fenceF (fenceIdx n)) + n =
        (fenceF (fenceIdx n) + fenceV (fenceIdx n)) +
        (sloaneF (n - fenceF (fenceIdx n)) + (n - fenceF (fenceIdx n))) by omega]
    exact nth_pw_ge_29 hi1 (Nat.add_sub_cancel' hfin).symm hnfip rfl rfl rfl

end StageC

/-! ### Stage A + B: Binary two-up sequence `IsBinaryTwoUp a` matches `pw` -/

section StageAB

open Classical

lemma inX_double {m : ℕ} (hm : 8 ≤ m) : inX (2 * m + 4) ↔ inX m := by
  constructor
  · rintro ⟨t, (⟨ht1, he⟩ | he)⟩
    · have ht2 : 2 ≤ t := by
        by_contra hlt
        have ht' : t = 1 := by omega
        subst ht'
        omega
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      refine ⟨s, Or.inl ⟨by omega, ?_⟩⟩
      have hp : 2 ^ s.succ = 2 * 2 ^ s := by rw [Nat.pow_succ]; ring
      have hp2 : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have ht1 : 1 ≤ t := by
        by_contra hlt
        have ht0 : t = 0 := by omega
        subst ht0
        omega
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      refine ⟨s, Or.inr ?_⟩
      have hp : 2 ^ s.succ = 2 * 2 ^ s := by rw [Nat.pow_succ]; ring
      have hp2 : 2 ^ 0 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  · rintro ⟨t, (⟨ht1, rfl⟩ | rfl)⟩
    · refine ⟨t + 1, Or.inl ⟨by omega, ?_⟩⟩
      have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      have hp2 : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht1
      omega
    · refine ⟨t + 1, Or.inr ?_⟩
      have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      have hp2 : 2 ^ 0 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      omega

lemma not_inX_two_mod_twelve {m : ℕ} (hm : 26 ≤ m) (hmod : m % 12 = 2) : ¬ inX m := by
  rintro ⟨t, (⟨ht1, rfl⟩ | rfl)⟩
  · have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht' : t = 1 := by omega
      subst ht'
      omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have z29 : 2 ^ (u + 1 + 1) = 4 * 2 ^ u := by ring
    have hp : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    rw [z29] at hmod
    omega
  · have ht1 : 1 ≤ t := by
      by_contra hlt
      have ht0 : t = 0 := by omega
      subst ht0
      omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have z29 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

lemma pw_vals_of_ge_8 {m : ℕ} (hm : 8 ≤ m) :
    (m % 6 = 0 → pw m = 1) ∧
    (m % 6 = 1 → pw m = 2) ∧
    (m % 6 = 2 → pw m = 1) ∧
    (m % 6 = 3 → pw m = if inX (m - 1) then 2 else 1) ∧
    (m % 6 = 4 → pw m = 1) ∧
    (m % 6 = 5 → pw m = if inX (m - 3) then 1 else 2) := by
  have hge8 : ¬ m < 8 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have z27 : (m - 2) % 6 = 4 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    by_cases hx : inX (m - 4) <;> simp [hx]
  · intro h
    have z27 : (m - 2) % 6 = 5 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    by_cases hx : inX (m - 5) <;> simp [hx]
  · intro h
    have z27 : (m - 2) % 6 = 0 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    simp
  · intro h
    have z27 : (m - 2) % 6 = 1 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    by_cases hx : inX (m - 1) <;> simp [hx]
  · intro h
    have z27 : (m - 2) % 6 = 2 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    by_cases hx : inX (m - 2) <;> simp [hx]
  · intro h
    have z27 : (m - 2) % 6 = 3 := by omega
    simp only [pw, hge8, ↓reduceIte, z27]
    by_cases hx : inX (m - 3) <;> simp [hx]

lemma pw_double_even {k : ℕ} (hk : 4 ≤ k) : pw (2 * k) = 1 := by
  have pv := pw_vals_of_ge_8 (by omega : 8 ≤ 2 * k)
  rcases (by omega : (2 * k) % 6 = 0 ∨ (2 * k) % 6 = 2 ∨ (2 * k) % 6 = 4) with h | h | h
  · exact pv.1 h
  · exact pv.2.2.1 h
  · exact pv.2.2.2.2.1 h

lemma pw_double_odd {k : ℕ} (hk : 9 ≤ k) :
    (k % 6 = 0 → pw (2 * k - 1) = if inX (k - 4) then 1 else 2) ∧
    (k % 6 = 1 → pw (2 * k - 1) = 2) ∧
    (k % 6 = 2 → pw (2 * k - 1) = 1) ∧
    (k % 6 = 3 → pw (2 * k - 1) = if k = 9 then 1 else 2) ∧
    (k % 6 = 4 → pw (2 * k - 1) = 2) ∧
    (k % 6 = 5 → pw (2 * k - 1) = if inX (k - 3) then 2 else 1) := by
  have pv := pw_vals_of_ge_8 (by omega : 8 ≤ 2 * k - 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : (2 * k - 1) % 6 = 5 := by omega
    rw [pv.2.2.2.2.2 hm, show 2 * k - 1 - 3 = 2 * (k - 4) + 4 by omega,
        inX_double (by omega : 8 ≤ k - 4)]
  · intro h
    exact pv.2.1 (by omega)
  · intro h
    have hm : (2 * k - 1) % 6 = 3 := by omega
    rw [pv.2.2.2.1 hm]
    have hnot : ¬ inX (2 * k - 1 - 1) :=
      not_inX_two_mod_twelve (by omega) (by omega)
    simp [hnot]
  · intro h
    have hm : (2 * k - 1) % 6 = 5 := by omega
    rw [pv.2.2.2.2.2 hm]
    by_cases hk9 : k = 9
    · subst hk9
      have hin14 : inX (2 * 9 - 1 - 3) := (inX_lt_44 (by omega)).2 (Or.inr (Or.inl rfl))
      simp [hin14]
    · have hnot : ¬ inX (2 * k - 1 - 3) :=
        not_inX_two_mod_twelve (by omega) (by omega)
      simp [hk9, hnot]
  · intro h
    exact pv.2.1 (by omega)
  · intro h
    have hm : (2 * k - 1) % 6 = 3 := by omega
    rw [pv.2.2.2.1 hm, show 2 * k - 1 - 1 = 2 * (k - 3) + 4 by omega,
        inX_double (by omega : 8 ≤ k - 3)]

lemma q24 {m n : ℕ} (hmn : m ≤ n) : q1 m ≤ q1 n := by
  unfold q1
  exact Nat.count_monotone _ hmn

lemma cntPw_zero : q1 0 = 0 := by
  unfold q1
  simp

noncomputable def pf (k : ℕ) : ℕ :=
  if k = 8 then 0
  else if k % 6 = 0 then 1
  else if k % 6 = 1 then 0
  else if k % 6 = 2 then 2
  else if k % 6 = 3 then 1
  else if k % 6 = 4 then if inX (k - 2) then 1 else 0
  else if inX (k - 3) then 0 else 1

noncomputable def q18 (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  q5 a k (2 * k + 1) (q1 (2 * k + 1))

noncomputable def F_odd (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  q5 a k (2 * k - 1) (q1 (2 * k - 1))

noncomputable def F_mid (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  q5 a k (2 * k) (q1 (2 * k))

lemma window_disj_prev {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {k : ℕ} (hk : 3 ≤ k) :
    ∀ i, k ≤ i → i < 2 * k - 1 → a i &&& a (k - 1) = 0 := by
  intro i hi1 hi2
  exact (ha.2.2.2 i (by omega)).1.2 (k - 1) (by omega) (by omega)

lemma F_odd_of_pow {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {k b : ℕ} (hk : 3 ≤ k)
    (z19 : a (k - 1) = 2 ^ b) (z39 : b < q1 (2 * k - 1)) :
    b ∉ q18 a (k - 1) ∧ F_odd a k = insert b (q18 a (k - 1)) := by
  have heq_hi : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hnb : ¬ b ∈ q18 a (k - 1) := by
    intro hmem
    simp only [q18, heq_hi, q7] at hmem
    have hf := hmem.2 (k - 1) (le_rfl) (by omega)
    simp [z19] at hf
  refine ⟨hnb, ?_⟩
  ext x
  simp only [F_odd, q18, heq_hi, Finset.mem_insert, q7]
  constructor
  · rintro ⟨hx_lt, z28⟩
    by_cases hxb : x = b
    · exact Or.inl hxb
    · right
      refine ⟨hx_lt, fun i hi1 hi2 => ?_⟩
      rcases eq_or_lt_of_le hi1 with rfl | hik
      · rw [z19, Nat.testBit_two_pow]
        simp [Ne.symm hxb]
      · exact z28 i (by omega) hi2
  · rintro (hxb | ⟨hx_lt, z28⟩)
    · rw [hxb]
      refine ⟨z39, fun i hi1 hi2 => ?_⟩
      have hd := window_disj_prev ha hk i hi1 hi2
      rw [z19, q6] at hd
      cases ht : (a i).testBit b
      · rfl
      · exact absurd ⟨ht, by simp⟩ (hd b)
    · exact ⟨hx_lt, fun i hi1 hi2 => z28 i (by omega) hi2⟩

lemma F_odd_of_pair {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {k u v : ℕ} (hk : 3 ≤ k)
    (z19 : a (k - 1) = 2 ^ u + 2 ^ v) (huv : u ≠ v)
    (hu_lt : u < q1 (2 * k - 1)) (z21 : v < q1 (2 * k - 1)) :
    u ∉ q18 a (k - 1) ∧ v ∉ q18 a (k - 1) ∧
    F_odd a k = insert u (insert v (q18 a (k - 1))) := by
  have heq_hi : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hnu : u ∉ q18 a (k - 1) := by
    intro hmem
    simp only [q18, heq_hi, q7] at hmem
    have hf := hmem.2 (k - 1) le_rfl (by omega)
    simp [z19, q2 huv] at hf
  have hnv : v ∉ q18 a (k - 1) := by
    intro hmem
    simp only [q18, heq_hi, q7] at hmem
    have hf := hmem.2 (k - 1) le_rfl (by omega)
    simp [z19, q2 huv] at hf
  refine ⟨hnu, hnv, ?_⟩
  ext x
  simp only [F_odd, q18, heq_hi, Finset.mem_insert, q7]
  constructor
  · rintro ⟨hx_lt, z28⟩
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · right; right
        refine ⟨hx_lt, fun i hi1 hi2 => ?_⟩
        rcases eq_or_lt_of_le hi1 with rfl | hik
        · rw [z19, q2 huv]
          simp [Ne.symm hxu, Ne.symm hxv]
        · exact z28 i (by omega) hi2
  · rintro (hxu | hxv | ⟨hx_lt, z28⟩)
    · rw [hxu]
      refine ⟨hu_lt, fun i hi1 hi2 => ?_⟩
      have hd := window_disj_prev ha hk i hi1 hi2
      rw [z19, q6] at hd
      cases ht : (a i).testBit u
      · rfl
      · exact absurd ⟨ht, by simp [q2 huv]⟩ (hd u)
    · rw [hxv]
      refine ⟨z21, fun i hi1 hi2 => ?_⟩
      have hd := window_disj_prev ha hk i hi1 hi2
      rw [z19, q6] at hd
      cases ht : (a i).testBit v
      · rfl
      · exact absurd ⟨ht, by simp [q2 huv]⟩ (hd v)
    · exact ⟨hx_lt, fun i hi1 hi2 => z28 i (by omega) hi2⟩

lemma freeBits_succ_pow {a : ℕ → ℕ} {lo n : ℕ} (hlo : lo ≤ n)
    (hpw : pw n = 1) (han : a n = 2 ^ q1 n) :
    q5 a lo (n + 1) (q1 (n + 1)) = q5 a lo n (q1 n) := by
  have hcnt : q1 (n + 1) = q1 n + 1 := by rw [q4, hpw]; simp
  rw [hcnt]
  ext b
  simp only [q7]
  constructor
  · rintro ⟨hb, z28⟩
    have hnb : b ≠ q1 n := by
      rintro rfl
      have hf := z28 n hlo (Nat.lt_succ_self n)
      simp [han] at hf
    exact ⟨by omega, fun i hi1 hi2 => z28 i hi1 (Nat.lt_succ_of_lt hi2)⟩
  · rintro ⟨hb, z28⟩
    refine ⟨by omega, fun i hi1 hi2 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi | rfl
    · exact z28 i hi1 hi
    · rw [han, Nat.testBit_two_pow]
      simp [hb.ne.symm]

lemma q23 {a : ℕ → ℕ} {lo n x y : ℕ} (hlo : lo ≤ n)
    (hpw : pw n = 2) (han : a n = 2 ^ x + 2 ^ y) (hxy : x ≠ y) :
    q5 a lo (n + 1) (q1 (n + 1)) = ((q5 a lo n (q1 n)).erase x).erase y := by
  have hcnt : q1 (n + 1) = q1 n := by rw [q4, hpw]; simp
  rw [hcnt]
  ext b
  simp only [Finset.mem_erase, q7]
  constructor
  · rintro ⟨hb, z28⟩
    have hby : b ≠ y := by
      rintro rfl
      have hf := z28 n hlo (Nat.lt_succ_self n)
      simp [han, q2 hxy] at hf
    have hbx : b ≠ x := by
      rintro rfl
      have hf := z28 n hlo (Nat.lt_succ_self n)
      simp [han, q2 hxy] at hf
    exact ⟨hby, hbx, hb, fun i hi1 hi2 => z28 i hi1 (Nat.lt_succ_of_lt hi2)⟩
  · rintro ⟨hby, hbx, hb, z28⟩
    refine ⟨hb, fun i hi1 hi2 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with hi | rfl
    · exact z28 i hi1 hi
    · rw [han, q2 hxy]
      simp [Ne.symm hbx, Ne.symm hby]

structure Inv (a : ℕ → ℕ) (K : ℕ) : Prop where
  hm : ∀ m, 1 ≤ m → m ≤ 2 * K →
    (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
    (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v)
  hcard : (q18 a K).card = pf K
  hpair : 9 ≤ K → K % 6 = 2 →
    ∃ u v, u < v ∧ q18 a K = {u, v} ∧ UsedBefore a (2 * K + 1) (2 ^ u + 2 ^ v)
  hfresh : 11 ≤ K → K % 6 = 5 → ¬ inX (K - 3) →
    ∃ c, q18 a K = {c} ∧ c = q1 (K - 1) ∧
      ∀ i ≤ 2 * K, pw i = 2 → (a i).testBit c = false
  hdeg : ∀ m, 9 ≤ m → m ≤ 2 * K → pw m = 2 → m % 6 ≠ 1 →
    ∃ u v, u < v ∧ a m = 2 ^ u + 2 ^ v ∧
      ∀ i, i ≤ 2 * K → i ≤ 2 * m → i ≠ m → pw i = 2 → (a i).testBit v = false

lemma inv_hlt {a : ℕ → ℕ} {N : ℕ} (ha0 : a 0 = 0)
    (hm : ∀ m, 1 ≤ m → m ≤ N →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v)) :
    ∀ i ≤ N, a i < 2 ^ q1 (N + 1) := by
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · rw [ha0]; positivity
  · rcases hm i hip hi with ⟨hpw, z16⟩ | ⟨hpw, u, v, huv, hv, z16⟩
    · rw [z16]
      have hcnt : q1 (i + 1) = q1 i + 1 := by rw [q4, hpw]; simp
      have hle : q1 i + 1 ≤ q1 (N + 1) := by rw [← hcnt]; exact q24 (by omega)
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    · rw [z16]
      have h1 : 2 ^ u < 2 ^ v := Nat.pow_lt_pow_right (by omega) huv
      have h2 : 2 ^ (v + 1) ≤ 2 ^ q1 i := Nat.pow_le_pow_right (by omega) hv
      rw [Nat.pow_succ'] at h2
      have h3 : 2 ^ q1 i ≤ 2 ^ q1 (N + 1) :=
        Nat.pow_le_pow_right (by omega) (q24 (by omega))
      omega

lemma inv_hpow {a : ℕ → ℕ} {N : ℕ}
    (hm : ∀ m, 1 ≤ m → m ≤ N →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v)) :
    ∀ b < q1 (N + 1), UsedBefore a (N + 1) (2 ^ b) := by
  suffices h : ∀ M ≤ N + 1, ∀ b < q1 M, UsedBefore a M (2 ^ b) from h (N + 1) le_rfl
  intro M hM
  induction M with
  | zero =>
    intro b hb
    rw [cntPw_zero] at hb
    omega
  | succ M ih =>
    intro b hb
    rw [q4] at hb
    by_cases hpw : pw M = 1
    · simp only [hpw, ↓reduceIte] at hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with z39 | rfl
      · obtain ⟨i, hi, hiv⟩ := ih (by omega) b z39
        exact ⟨i, Nat.lt_succ_of_lt hi, hiv⟩
      · have hMp : 1 ≤ M := by
          by_contra h0
          have hM0 : M = 0 := by omega
          subst hM0
          have : pw 0 = 0 := by rw [pw_lt_44 (by omega)]; decide
          omega
        rcases hm M hMp (by omega) with ⟨_, z16⟩ | ⟨z15, _⟩
        · exact ⟨M, Nat.lt_succ_self M, z16⟩
        · omega
    · simp only [hpw, ↓reduceIte, add_zero] at hb
      obtain ⟨i, hi, hiv⟩ := ih (by omega) b hb
      exact ⟨i, Nat.lt_succ_of_lt hi, hiv⟩

lemma q25 {a : ℕ → ℕ} {K b : ℕ} (ha0 : a 0 = 0)
    (hm : ∀ m, 1 ≤ m → m ≤ 2 * K →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v))
    (hb : b ∈ q18 a K) : b < q1 K := by
  have hlt_all := (q7.1 hb).1
  obtain ⟨m, hm_lt, hma⟩ := inv_hpow hm b hlt_all
  have hm_lt_K : m < K := by
    by_contra hm_ge
    have hf := (q7.1 hb).2 m (by omega) hm_lt
    simp [hma] at hf
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    rw [ha0] at hma
    have : 0 < 2 ^ b := by positivity
    omega
  have hp1 : pw m = 1 := by
    rcases hm m hm_pos (by omega) with ⟨h, _⟩ | ⟨z15, u, v, huv, _, z16⟩
    · exact h
    · exfalso
      have hs := congr_arg (fun z => (Nat.digits 2 z).sum) hma
      rw [z16, q12 huv, (q19 _).2 ⟨b, rfl⟩] at hs
      omega
  have hcnt : q1 (m + 1) = q1 m + 1 := by rw [q4, hp1]; simp
  have hcnt_b : q1 m = b := by
    rcases hm m hm_pos (by omega) with ⟨_, z16⟩ | ⟨z15, _⟩
    · rw [z16] at hma
      exact Nat.pow_right_injective (by omega) hma
    · omega
  calc b < q1 (m + 1) := by rw [← hcnt_b, hcnt]; omega
    _ ≤ q1 K := q24 hm_lt_K

lemma q26 {a : ℕ → ℕ} {N c : ℕ} (ha0 : a 0 = 0)
    (hm : ∀ m, 1 ≤ m → m ≤ N →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v))
    (z22 : ∀ i ≤ N, pw i = 2 → (a i).testBit c = false) :
    ∀ x, x ≠ c → ¬ UsedBefore a (N + 1) (2 ^ x + 2 ^ c) := by
  rintro x hxc ⟨i, hi, hiv⟩
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · rw [ha0] at hiv
    have : 0 < 2 ^ x + 2 ^ c := by positivity
    omega
  · rcases hm i hip (by omega) with ⟨_, z16⟩ | ⟨z15, _⟩
    · have hsum := congr_arg (fun z => (Nat.digits 2 z).sum) hiv
      have h1 : (Nat.digits 2 (a i)).sum = 1 := by
        rw [z16]; exact (q19 _).2 ⟨q1 i, rfl⟩
      have h2 : (Nat.digits 2 (2 ^ x + 2 ^ c)).sum = 2 := by
        rcases lt_or_gt_of_ne hxc with hlt | hgt
        · exact q12 hlt
        · rw [add_comm]; exact q12 hgt
      omega
    · have hbit := congr_arg (fun z => Nat.testBit z c) hiv
      simp [z22 i (by omega) z15, q2 hxc] at hbit

lemma unused_pair_of_deg1_except {a : ℕ → ℕ} {N K u v c : ℕ} (ha0 : a 0 = 0)
    (hm : ∀ m, 1 ≤ m → m ≤ N →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u' v', u' < v' ∧ v' < q1 m ∧ a m = 2 ^ u' + 2 ^ v'))
    (hK : K ≤ N) (haK : a K = 2 ^ u + 2 ^ v) (_huv : u < v) (hcu : c ≠ u) (hcv : c ≠ v)
    (hdeg1 : ∀ i ≤ N, i ≠ K → pw i = 2 → (a i).testBit v = false) :
    ¬ UsedBefore a (N + 1) (2 ^ c + 2 ^ v) := by
  rintro ⟨i, hi, hiv⟩
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · rw [ha0] at hiv
    have : 0 < 2 ^ c + 2 ^ v := by positivity
    omega
  · by_cases hiK : i = K
    · subst hiK
      rw [haK] at hiv
      have : 2 ^ u = 2 ^ c := by omega
      exact hcu (Nat.pow_right_injective (by omega) this).symm
    · rcases hm i hip (by omega) with ⟨_, z16⟩ | ⟨z15, _⟩
      · have hsum := congr_arg (fun z => (Nat.digits 2 z).sum) hiv
        have h1 : (Nat.digits 2 (a i)).sum = 1 := by
          rw [z16]; exact (q19 _).2 ⟨q1 i, rfl⟩
        have h2 : (Nat.digits 2 (2 ^ c + 2 ^ v)).sum = 2 := by
          rcases lt_or_gt_of_ne hcv with hlt | hgt
          · exact q12 hlt
          · rw [add_comm]; exact q12 hgt
        omega
      · have hbit := congr_arg (fun z => Nat.testBit z v) hiv
        simp [hdeg1 i (by omega) hiK z15, q2 hcv] at hbit

lemma q17 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {K : ℕ} (hK : 8 ≤ K)
    (hm : ∀ m, 1 ≤ m → m ≤ 2 * K →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v))
    (hpwK : pw K = 1) (haK : a K = 2 ^ q1 K) :
    ∀ i ≤ 2 * K, pw i = 2 → (a i).testBit (q1 K) = false := by
  intro i hi z15
  rcases lt_trichotomy i K with hik | rfl | hki
  · have hlt : a i < 2 ^ q1 K := by
      rw [show K = (K - 1) + 1 by omega]
      exact inv_hlt ha.1 (fun m hm1 hm2 => hm m hm1 (by omega)) i (by omega)
    exact q21 hlt le_rfl
  · rw [hpwK] at z15; omega
  · have hd := (ha.2.2.2 i (by omega)).1.2 K (by omega) hki
    rw [haK, q6] at hd
    cases ht : (a i).testBit (q1 K)
    · rfl
    · exact absurd ⟨ht, by simp⟩ (hd (q1 K))

lemma inv_base_8 {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) : Inv a 8 := by
  have heq := init_seq_values ha
  have hcnt17 : ∀ m ≤ 16, q1 m = Nat.count (fun k => pwInit.getD k 0 = 1) m := by
    intro m hm
    unfold q1
    exact count_congr_lt m fun k hk => by rw [pw_lt_44 (by omega)]
  have hm : ∀ m, 1 ≤ m → m ≤ 16 →
      (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
      (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v) := by
    intro m hm1 hm16
    rw [heq m (by omega), pw_lt_44 (by omega), hcnt17 m hm16]
    interval_cases m
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · right; exact ⟨rfl, 0, 1, by omega, by decide, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · right; exact ⟨rfl, 2, 3, by omega, by decide, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · right; exact ⟨rfl, 0, 4, by omega, by decide, by decide⟩
    · left; refine ⟨rfl, by decide⟩
    · right; exact ⟨rfl, 1, 5, by omega, by decide, by decide⟩
    · left; refine ⟨rfl, by decide⟩
  have hcard : (q18 a 8).card = pf 8 := by
    have h17 : q1 17 = 12 := by
      unfold q1
      rw [count_congr_lt 17 fun k hk => by rw [pw_lt_44 (by omega)]]
      decide
    have hF : (q18 a 8).card = 0 := by
      simp only [q18, show 2 * 8 + 1 = 17 by omega, h17]
      exact freeBits_init_F8_empty heq
    have hpf8 : pf 8 = 0 := by decide
    rw [hF, hpf8]
  have hdeg : ∀ m, 9 ≤ m → m ≤ 16 → pw m = 2 → m % 6 ≠ 1 →
      ∃ u v, u < v ∧ a m = 2 ^ u + 2 ^ v ∧
        ∀ i, i ≤ 16 → i ≤ 2 * m → i ≠ m → pw i = 2 → (a i).testBit v = false := by
    intro m hm9 hm16 z15 hmod1
    rw [pw_lt_44 (by omega)] at z15
    interval_cases m <;> simp_all [pwInit]
    · refine ⟨2, 3, by omega, by decide, ?_⟩
      intro i hi _ him z30
      rw [pw_lt_44 (by omega)] at z30
      rw [heq i (by omega)]
      interval_cases i <;> simp_all [pwInit] <;> decide
    · refine ⟨1, 5, by omega, by decide, ?_⟩
      intro i hi _ him z30
      rw [pw_lt_44 (by omega)] at z30
      rw [heq i (by omega)]
      interval_cases i <;> simp_all [pwInit] <;> decide
  exact ⟨hm, hcard, fun h => by omega, fun h => by omega, hdeg⟩

lemma inv_step {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) {K : ℕ} (hK : 8 ≤ K) (ih : Inv a K) :
    Inv a (K + 1) := by
  let k := K + 1
  have hk9 : 9 ≤ k := by omega
  have ha0 : a 0 = 0 := ha.1
  have z26 : ∀ i < 2 * k - 1, a i < 2 ^ q1 (2 * k - 1) := by
    intro i hi
    rw [show 2 * k - 1 = 2 * K + 1 by omega] at hi ⊢
    exact inv_hlt ha0 ih.hm i (by omega)
  have z17 : ∀ b < q1 (2 * k - 1), UsedBefore a (2 * k - 1) (2 ^ b) := by
    intro b hb
    rw [show 2 * k - 1 = 2 * K + 1 by omega] at hb ⊢
    exact inv_hpow ih.hm b hb
  have z12 := pw_vals_of_ge_8 hK
  have z6 := pw_double_odd hk9
  have z33 : pw (2 * k) = 1 := pw_double_even (by omega)
  -- Helper: given a(2k-1) description & F_mid card/pair/fresh/deg, finish a(2k) and Inv a k
  have finish :
      ((pw (2 * k - 1) = 1 ∧ a (2 * k - 1) = 2 ^ q1 (2 * k - 1)) ∨
       (pw (2 * k - 1) = 2 ∧ ∃ u v, u < v ∧ v < q1 (2 * k - 1) ∧ a (2 * k - 1) = 2 ^ u + 2 ^ v)) →
      (F_mid a k).card = pf k →
      (k % 6 = 2 → ∃ u v, u < v ∧ F_mid a k = {u, v} ∧ UsedBefore a (2 * k) (2 ^ u + 2 ^ v)) →
      (11 ≤ k → k % 6 = 5 → ¬ inX (k - 3) →
        ∃ c, F_mid a k = {c} ∧ c = q1 K ∧ ∀ i ≤ 2 * K + 2, pw i = 2 → (a i).testBit c = false) →
      (pw (2 * k - 1) = 2 → (2 * k - 1) % 6 ≠ 1 →
        ∃ u v, u < v ∧ v < q1 (2 * k - 1) ∧ a (2 * k - 1) = 2 ^ u + 2 ^ v ∧
          ∀ i ≤ 2 * K, pw i = 2 → (a i).testBit v = false) →
      Inv a k := by
    intro hm_mid hmid_card hmid_pair hmid_fresh hnew_deg
    have z24 : ∀ m, 1 ≤ m → m ≤ 2 * k - 1 →
        (pw m = 1 ∧ a m = 2 ^ q1 m) ∨
        (pw m = 2 ∧ ∃ u v, u < v ∧ v < q1 m ∧ a m = 2 ^ u + 2 ^ v) := by
      intro m hm1 hmle
      rcases lt_or_eq_of_le hmle with hm_old | rfl
      · exact ih.hm m hm1 (by omega)
      · exact hm_mid
    have hlt_mid : ∀ i < 2 * k, a i < 2 ^ q1 (2 * k) := by
      intro i hi
      rw [show 2 * k = (2 * k - 1) + 1 by omega] at hi ⊢
      exact inv_hlt ha0 z24 i (by omega)
    have hpow_mid : ∀ b < q1 (2 * k), UsedBefore a (2 * k) (2 ^ b) := by
      intro b hb
      rw [show 2 * k = (2 * k - 1) + 1 by omega] at hb ⊢
      exact inv_hpow z24 b hb
    have ha_2k : a (2 * k) = 2 ^ q1 (2 * k) := by
      by_cases hk2 : k % 6 = 2
      · obtain ⟨u, v, huv, z8, hused⟩ := hmid_pair hk2
        have hF' : q5 a ((2 * k + 1) / 2) (2 * k) (q1 (2 * k)) = {u, v} := by
          rw [show (2 * k + 1) / 2 = k by omega]
          exact z8
        exact (q22 ha (by omega) ha0 hlt_mid hpow_mid huv hF').1 hused
      · have hle1 : (q5 a ((2 * k + 1) / 2) (2 * k) (q1 (2 * k))).card ≤ 1 := by
          rw [show (2 * k + 1) / 2 = k by omega]
          change (F_mid a k).card ≤ 1
          rw [hmid_card]
          unfold pf
          split_ifs <;> omega
        exact q11 ha (by omega) ha0 hlt_mid hpow_mid hle1
    have hFeven_eq : q18 a k = F_mid a k := by
      simp only [q18, F_mid]
      exact freeBits_succ_pow (by omega : k ≤ 2 * k) z33 ha_2k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m hm1 hmle
      rcases lt_or_eq_of_le hmle with hm_old | rfl
      · exact z24 m hm1 (by omega)
      · exact Or.inl ⟨z33, ha_2k⟩
    · rw [hFeven_eq]; exact hmid_card
    · intro hk9' hk2
      obtain ⟨u, v, huv, z8, ⟨i, hi, hiv⟩⟩ := hmid_pair hk2
      exact ⟨u, v, huv, by rw [hFeven_eq, z8], i, by omega, hiv⟩
    · intro hk11 hk5 hnot
      obtain ⟨c, z8, hcc, hbitc⟩ := hmid_fresh hk11 hk5 hnot
      refine ⟨c, by rw [hFeven_eq, z8], ?_, ?_⟩
      · simpa [k] using hcc
      · intro i hi z15
        exact hbitc i (by omega) z15
    · intro m hm9 hm2k z15 hmmod
      rcases lt_or_eq_of_le hm2k with hm_lt2k | rfl
      · rcases lt_or_eq_of_le (by omega : m ≤ 2 * k - 1) with hm_old | rfl
        · obtain ⟨u, v, huv, ham, hold⟩ := ih.hdeg m hm9 (by omega) z15 hmmod
          refine ⟨u, v, huv, ham, ?_⟩
          intro i hi1 hi2 him z30
          rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 2) with hi_lt | rfl
          · rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 1) with hi_old | rfl
            · exact hold i (by omega) hi2 him z30
            · -- i = 2*K + 1 = 2*k - 1
              have z38 := (ha.2.2.2 (2 * K + 1) (by omega)).1.2 m (by omega) (by omega)
              rw [ham, q6] at z38
              cases ht : (a (2 * K + 1)).testBit v
              · rfl
              · exact absurd ⟨ht, by simp [q2 huv.ne]⟩ (z38 v)
          · -- i = 2*K + 2 = 2*k
            rw [show 2 * K + 2 = 2 * k by omega, z33] at z30
            omega
        · obtain ⟨u, v, huv, _, ham, hbefore⟩ := hnew_deg z15 hmmod
          refine ⟨u, v, huv, ham, ?_⟩
          intro i hi1 hi2 him z30
          rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 2) with hi_lt | rfl
          · rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 1) with hi_old | rfl
            · exact hbefore i (by omega) z30
            · exact absurd rfl him
          · rw [show 2 * K + 2 = 2 * k by omega, z33] at z30
            omega
      · rw [z33] at z15
        omega
  -- Now dispatch on k % 6 ∈ {0, 1, 2, 3, 4, 5}!
  have hK8 : K ≥ 8 := hK
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5)
    with hk0 | hk1 | hk2 | hk3 | hk4 | hk5
  · -- k % 6 = 0, so K % 6 = 5, K ≥ 11
    have hk12 : 12 ≤ k := by omega
    have hK11 : 11 ≤ K := by omega
    have hK5 : K % 6 = 5 := by omega
    have z25 : pf k = 1 := by simp [pf, hk0, show k ≠ 8 by omega]
    have z1 : pw (2 * k - 1) = if inX (k - 4) then 1 else 2 := z6.1 hk0
    have z11 : pw K = if inX (K - 3) then 1 else 2 := z12.2.2.2.2.2 hK5
    rw [show K - 3 = k - 4 by omega] at z11
    by_cases hx : inX (k - 4)
    · simp only [hx, ↓reduceIte] at z1 z11
      have hpfK : pf K = 0 := by
        have : pf K = if inX (K - 3) then 0 else 1 := by
          simp [pf, hK5, show K ≠ 8 by omega]
        rw [this, show K - 3 = k - 4 by omega]; simp [hx]
      have z20 : q18 a K = ∅ := Finset.card_eq_zero.1 (ih.hcard.trans hpfK)
      have haK : a K = 2 ^ q1 K := by
        rcases ih.hm K (by omega) (by omega) with ⟨_, z16⟩ | ⟨h2, _⟩
        · exact z16
        · omega
      have hcntK : q1 K < q1 (2 * k - 1) := by
        have hc1 : q1 (K + 1) = q1 K + 1 := by rw [q4, z11]; simp
        have hc2 : q1 (K + 1) ≤ q1 (2 * k - 1) := q24 (by omega)
        omega
      have z3 := (F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) hcntK).2
      rw [show k - 1 = K from rfl, z20] at z3
      have z2 : a (2 * k - 1) = 2 ^ q1 (2 * k - 1) := by
        refine q11 ha (by omega) ha0 z26 z17 ?_
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        change (F_odd a k).card ≤ 1
        rw [z3]
        simp
      have z8 : F_mid a k = {q1 K} := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            freeBits_succ_pow (by omega : k ≤ 2 * k - 1) z1 z2]
        change F_odd a k = {q1 K}
        exact z3
      refine finish (Or.inl ⟨z1, z2⟩) (by rw [z8, z25]; simp)
        (fun h => by omega) (fun _ h => by omega) (fun h => by omega)
    · simp only [hx, ↓reduceIte] at z1 z11
      obtain ⟨c, z4, hc_eq, hfresh_bits⟩ := ih.hfresh hK11 hK5 (by rw [show K - 3 = k - 4 by omega]; exact hx)
      obtain ⟨u, v, huv, haK, hdegK⟩ := ih.hdeg K (by omega) (by omega) z11 (by omega)
      have z21 : v < q1 K := by
        rcases ih.hm K (by omega) (by omega) with ⟨h1, _⟩ | ⟨_, u', v', huv', hv', haK'⟩
        · omega
        · rw [haK] at haK'
          exact (two_pow_pair_inj huv huv' haK').2 ▸ hv'
      have z13 : q1 K = c + 1 := by
        have hK4 : pw (K - 1) = 1 :=
          (pw_vals_of_ge_8 (by omega : 8 ≤ K - 1)).2.2.2.2.1 (by omega)
        have : q1 K = q1 (K - 1) + 1 := by
          rw [show K = (K - 1) + 1 by omega, q4, hK4]; simp
        rw [this, hc_eq]
      have hvc_ne : v ≠ c := by
        intro heq
        have hf := (q7.1 (by rw [z4]; simp : c ∈ q18 a K)).2 K le_rfl (by omega)
        rw [haK, heq, q2 (heq ▸ huv).ne] at hf
        simp at hf
      have hvc : v < c := by omega
      have hcnt_c : c < q1 (2 * k - 1) := by
        have hc := (q7.1 (by rw [z4]; simp : c ∈ q18 a K)).1
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact hc
      have hcnt_u : u < q1 (2 * k - 1) := lt_trans (lt_trans huv hvc) hcnt_c
      have hcnt_v : v < q1 (2 * k - 1) := lt_trans hvc hcnt_c
      have z3 := F_odd_of_pair ha (by omega : 3 ≤ k) (by simpa [k] using haK) huv.ne hcnt_u hcnt_v
      rw [show k - 1 = K from rfl, z4] at z3
      have z5 : F_odd a k = {u, v, c} := by
        rw [z3.2.2]
      have hu_unused_uc : ¬ UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ c) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact q26 ha0 ih.hm hfresh_bits u (by omega)
      have hu_used_uv : UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ v) :=
        ⟨K, by omega, haK⟩
      have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {u, v, c} := by
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        exact z5
      have z2 : a (2 * k - 1) = 2 ^ u + 2 ^ c :=
        (q16 ha (by omega) ha0 z26 z17 huv hvc hF').2.1 hu_used_uv hu_unused_uc
      have z8 : F_mid a k = {v} := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            q23 (by omega : k ≤ 2 * k - 1) z1 z2 (by omega)]
        change ((F_odd a k).erase u).erase c = {v}
        rw [z5]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      refine finish (Or.inr ⟨z1, u, c, by omega, hcnt_c, z2⟩)
        (by rw [z8, z25]; simp) (fun h => by omega) (fun _ h => by omega) ?_
      intro _ _
      exact ⟨u, c, by omega, hcnt_c, z2, fun i hi z15 => hfresh_bits i hi z15⟩
  · -- k % 6 = 1, so K % 6 = 0
    have hk13 : 13 ≤ k := by omega
    have hK12 : 12 ≤ K := by omega
    have hK0 : K % 6 = 0 := by omega
    have z25 : pf k = 0 := by simp [pf, hk1, show k ≠ 8 by omega]
    have z1 : pw (2 * k - 1) = 2 := z6.2.1 hk1
    have z11 : pw K = 1 := z12.1 hK0
    have haK : a K = 2 ^ q1 K := by
      rcases ih.hm K (by omega) (by omega) with ⟨_, z16⟩ | ⟨h2, _⟩
      · exact z16
      · omega
    have hpfK : pf K = 1 := by simp [pf, hK0, show K ≠ 8 by omega]
    obtain ⟨c, z4⟩ := Finset.card_eq_one.1 (ih.hcard.trans hpfK)
    have z14 : c < q1 K := q25 ha0 ih.hm (by rw [z4]; simp)
    have z13 : q1 K < q1 (2 * k - 1) := by
      have hc1 : q1 (K + 1) = q1 K + 1 := by rw [q4, z11]; simp
      have hc2 : q1 (K + 1) ≤ q1 (2 * k - 1) := q24 (by omega)
      omega
    have z3 := F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13
    rw [show k - 1 = K from rfl, z4] at z3
    have z5 : F_odd a k = {c, q1 K} := by
      rw [z3.2]
      ext z; simp [Finset.mem_insert, or_comm]
    have z22 := q17 ha hK ih.hm z11 haK
    have z23 : ¬ UsedBefore a (2 * k - 1) (2 ^ c + 2 ^ q1 K) := by
      rw [show 2 * k - 1 = 2 * K + 1 by omega]
      exact q26 ha0 ih.hm z22 c z14.ne
    have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {c, q1 K} := by
      rw [show (2 * k - 1 + 1) / 2 = k by omega]
      exact z5
    have z2 : a (2 * k - 1) = 2 ^ c + 2 ^ q1 K :=
      (q22 ha (by omega) ha0 z26 z17 z14 hF').2 z23
    have z8 : F_mid a k = ∅ := by
      simp only [F_mid]
      rw [show 2 * k = (2 * k - 1) + 1 by omega,
          q23 (by omega : k ≤ 2 * k - 1) z1 z2 z14.ne]
      change ((F_odd a k).erase c).erase (q1 K) = ∅
      rw [z5]
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨h1, h2, rfl | rfl⟩ <;> contradiction
    refine finish (Or.inr ⟨z1, c, q1 K, z14, z13, z2⟩)
      (by rw [z8, z25]; simp) (fun h => by omega) (fun _ h => by omega) ?_
    intro _ hne
    exfalso
    exact hne (by omega)
  · -- k % 6 = 2, so K % 6 = 1, K ≥ 13
    have hk14 : 14 ≤ k := by omega
    have hK13 : 13 ≤ K := by omega
    have hK1 : K % 6 = 1 := by omega
    have z25 : pf k = 2 := by simp [pf, hk2, show k ≠ 8 by omega]
    have z1 : pw (2 * k - 1) = 1 := z6.2.2.1 hk2
    have z11 : pw K = 2 := z12.2.1 hK1
    have hpfK : pf K = 0 := by simp [pf, hK1, show K ≠ 8 by omega]
    have z20 : q18 a K = ∅ := Finset.card_eq_zero.1 (ih.hcard.trans hpfK)
    obtain ⟨u, v, huv, z21, haK⟩ : ∃ u v, u < v ∧ v < q1 K ∧ a K = 2 ^ u + 2 ^ v := by
      rcases ih.hm K (by omega) (by omega) with ⟨h1, _⟩ | ⟨_, u, v, huv, hv, haK⟩
      · omega
      · exact ⟨u, v, huv, hv, haK⟩
    have hcnt_u : u < q1 (2 * k - 1) := lt_of_lt_of_le (lt_trans huv z21) (q24 (by omega))
    have hcnt_v : v < q1 (2 * k - 1) := lt_of_lt_of_le z21 (q24 (by omega))
    have z3 := (F_odd_of_pair ha (by omega : 3 ≤ k) (by simpa [k] using haK) huv.ne hcnt_u hcnt_v).2.2
    rw [show k - 1 = K from rfl, z20] at z3
    have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {u, v} := by
      rw [show (2 * k - 1 + 1) / 2 = k by omega]
      exact z3
    have z2 : a (2 * k - 1) = 2 ^ q1 (2 * k - 1) :=
      (q22 ha (by omega) ha0 z26 z17 huv hF').1 ⟨K, by omega, haK⟩
    have z8 : F_mid a k = {u, v} := by
      simp only [F_mid]
      rw [show 2 * k = (2 * k - 1) + 1 by omega,
          freeBits_succ_pow (by omega : k ≤ 2 * k - 1) z1 z2]
      exact z3
    refine finish (Or.inl ⟨z1, z2⟩) ?_ ?_ (fun _ h => by omega) (fun h => by omega)
    · rw [z8, z25, Finset.card_pair huv.ne]
    · intro _
      exact ⟨u, v, huv, z8, K, by omega, haK⟩
  · -- k % 6 = 3, so K % 6 = 2 (either K = 8 or K ≥ 14)
    have z25 : pf k = 1 := by simp [pf, hk3, show k ≠ 8 by omega]
    have z11 : pw K = 1 := z12.2.2.1 (by omega)
    have haK : a K = 2 ^ q1 K := by
      rcases ih.hm K (by omega) (by omega) with ⟨_, z16⟩ | ⟨h2, _⟩
      · exact z16
      · omega
    have z13 : q1 K < q1 (2 * k - 1) := by
      have hc1 : q1 (K + 1) = q1 K + 1 := by rw [q4, z11]; simp
      have hc2 : q1 (K + 1) ≤ q1 (2 * k - 1) := q24 (by omega)
      omega
    by_cases hk9_eq : k = 9
    · -- Special base step k = 9 (K = 8): pw 17 = 1, q18 a 8 = ∅
      have hK8_eq : K = 8 := by omega
      have hpw17 : pw (2 * k - 1) = 1 := by
        rw [z6.2.2.2.1 hk3]; simp [hk9_eq]
      have z20 : q18 a K = ∅ := by
        have hpf8 : pf 8 = 0 := by decide
        exact Finset.card_eq_zero.1 (ih.hcard.trans (by rw [hK8_eq, hpf8]))
      have z3 := (F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13).2
      rw [show k - 1 = K from rfl, z20] at z3
      have z2 : a (2 * k - 1) = 2 ^ q1 (2 * k - 1) := by
        refine q11 ha (by omega) ha0 z26 z17 ?_
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        change (F_odd a k).card ≤ 1
        rw [z3]
        simp
      have z8 : F_mid a k = {q1 K} := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            freeBits_succ_pow (by omega : k ≤ 2 * k - 1) hpw17 z2]
        exact z3
      refine finish (Or.inl ⟨hpw17, z2⟩) (by rw [z8, z25]; simp)
        (fun h => by omega) (fun _ h => by omega) (fun h => by omega)
    · -- General k ≥ 15, K ≥ 14, K % 6 = 2
      have hk15 : 15 ≤ k := by omega
      have hK14 : 14 ≤ K := by omega
      have z1 : pw (2 * k - 1) = 2 := by
        rw [z6.2.2.2.1 hk3]; simp [hk9_eq]
      obtain ⟨u, v, huv, z4, z31⟩ := ih.hpair (by omega) (by omega)
      have hu_lt : u < q1 K := q25 ha0 ih.hm (by rw [z4]; simp)
      have z21 : v < q1 K := q25 ha0 ih.hm (by rw [z4]; simp)
      have z3 := (F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13).2
      rw [show k - 1 = K from rfl, z4] at z3
      have z5 : F_odd a k = {u, v, q1 K} := by
        rw [z3]
        ext z; simp [Finset.mem_insert, or_comm, or_assoc]
      have z22 := q17 ha hK ih.hm z11 haK
      have hunused_uc : ¬ UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ q1 K) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact q26 ha0 ih.hm z22 u (by omega)
      have z31' : UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ v) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact z31
      have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {u, v, q1 K} := by
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        exact z5
      have z2 : a (2 * k - 1) = 2 ^ u + 2 ^ q1 K :=
        (q16 ha (by omega) ha0 z26 z17 huv z21 hF').2.1 z31' hunused_uc
      have z8 : F_mid a k = {v} := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            q23 (by omega : k ≤ 2 * k - 1) z1 z2 (by omega)]
        change ((F_odd a k).erase u).erase (q1 K) = {v}
        rw [z5]
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      refine finish (Or.inr ⟨z1, u, q1 K, by omega, z13, z2⟩)
        (by rw [z8, z25]; simp) (fun h => by omega) (fun _ h => by omega) ?_
      intro _ _
      exact ⟨u, q1 K, by omega, z13, z2, fun i hi z15 => z22 i hi z15⟩
  · -- k % 6 = 4, so K % 6 = 3, K ≥ 9
    have hk10 : 10 ≤ k := by omega
    have hK9 : 9 ≤ K := by omega
    have hK3 : K % 6 = 3 := by omega
    have hpfK : pf K = 1 := by simp [pf, hK3, show K ≠ 8 by omega]
    obtain ⟨c, z4⟩ := Finset.card_eq_one.1 (ih.hcard.trans hpfK)
    have z1 : pw (2 * k - 1) = 2 := z6.2.2.2.2.1 hk4
    have z11 : pw K = if inX (K - 1) then 2 else 1 := z12.2.2.2.1 hK3
    have z25 : pf k = if inX (k - 2) then 1 else 0 := by simp [pf, hk4, show k ≠ 8 by omega]
    rw [show K - 1 = k - 2 by omega] at z11
    by_cases hx : inX (k - 2)
    · simp only [hx, ↓reduceIte] at z11 z25
      obtain ⟨u, v, huv, haK, hdegK⟩ := ih.hdeg K hK9 (by omega) z11 (by omega)
      have z21 : v < q1 K := by
        rcases ih.hm K (by omega) (by omega) with ⟨h1, _⟩ | ⟨_, u', v', huv', hv', haK'⟩
        · omega
        · rw [haK] at haK'
          exact (two_pow_pair_inj huv huv' haK').2 ▸ hv'
      have z14 : c < q1 (2 * k - 1) := by
        have hc := (q7.1 (by rw [z4]; simp : c ∈ q18 a K)).1
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact hc
      have hu_lt : u < q1 (2 * k - 1) := lt_of_lt_of_le (lt_trans huv z21) (q24 (by omega))
      have z21' : v < q1 (2 * k - 1) := lt_of_lt_of_le z21 (q24 (by omega))
      have z3 := F_odd_of_pair ha (by omega : 3 ≤ k) (by simpa [k] using haK) huv.ne hu_lt z21'
      rw [show k - 1 = K from rfl, z4] at z3
      have hcu : c ≠ u := fun he => z3.1 (by rw [he]; simp)
      have hcv : c ≠ v := fun he => z3.2.1 (by rw [he]; simp)
      have hunused_cv : ¬ UsedBefore a (2 * k - 1) (2 ^ c + 2 ^ v) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact unused_pair_of_deg1_except ha0 ih.hm (by omega) haK huv hcu hcv
          (fun i hi1 hi2 z30 => hdegK i hi1 (by omega) hi2 z30)
      -- Order {c, u, v} cleanly via cases on c vs u, v!
      have pick_pair : ∃ x y, x < y ∧ x ∈ F_odd a k ∧ y ∈ F_odd a k ∧
          y < q1 (2 * k - 1) ∧ a (2 * k - 1) = 2 ^ x + 2 ^ y ∧
          ((F_odd a k).erase x).erase y = {if (x = c ∧ y = v) ∨ (x = v ∧ y = c) then u else
            if (x = c ∧ y = u) ∨ (x = u ∧ y = c) then v else c} := by
        have z7 : F_odd a k = {c, u, v} := by
          rw [z3.2.2]
          ext z; simp [Finset.mem_insert, or_comm, or_left_comm]
        have hF' : ∀ b0 b1 b2, {b0, b1, b2} = ({c, u, v} : Finset ℕ) →
            q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {b0, b1, b2} := by
          intro b0 b1 b2 heq
          rw [show (2 * k - 1 + 1) / 2 = k by omega]
          change F_odd a k = {b0, b1, b2}
          rw [z7, heq]
        have z31 : UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ v) := ⟨K, by omega, haK⟩
        rcases lt_trichotomy c u with hcu_lt | rfl | huc_lt
        · -- c < u < v
          have hg := q16 ha (by omega) ha0 z26 z17 hcu_lt huv
            (hF' c u v rfl)
          by_cases hu_cu : UsedBefore a (2 * k - 1) (2 ^ c + 2 ^ u)
          · have z32 := hg.2.1 hu_cu hunused_cv
            refine ⟨c, v, lt_trans hcu_lt huv, by rw [z7]; simp, by rw [z7]; simp,
              z21', z32, ?_⟩
            rw [z7, if_pos (Or.inl ⟨rfl, rfl⟩)]
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
          · have z32 := hg.1 hu_cu
            refine ⟨c, u, hcu_lt, by rw [z7]; simp, by rw [z7]; simp,
              hu_lt, z32, ?_⟩
            rw [z7, if_neg (by omega), if_pos (Or.inl ⟨rfl, rfl⟩)]
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
        · exact absurd rfl hcu
        · rcases lt_trichotomy c v with hcv_lt | rfl | hvc_lt
          · -- u < c < v
            have hset : ({u, c, v} : Finset ℕ) = {c, u, v} := by ext z; simp [or_left_comm]
            have hg := q16 ha (by omega) ha0 z26 z17 huc_lt hcv_lt
              (hF' u c v hset)
            by_cases hu_uc : UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ c)
            · have z32 := hg.2.2 hu_uc z31 hunused_cv
              refine ⟨c, v, hcv_lt, by rw [z7]; simp, by rw [z7]; simp,
                z21', z32, ?_⟩
              rw [z7, if_pos (Or.inl ⟨rfl, rfl⟩)]
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
            · have z32 := hg.1 hu_uc
              refine ⟨u, c, huc_lt, by rw [z7]; simp, by rw [z7]; simp,
                z14, z32, ?_⟩
              rw [z7, if_neg (by omega), if_pos (Or.inr ⟨rfl, rfl⟩)]
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
          · exact absurd rfl hcv
          · -- u < v < c
            have hset : ({u, v, c} : Finset ℕ) = {c, u, v} := by ext z; simp [or_comm, or_left_comm]
            have hg := q16 ha (by omega) ha0 z26 z17 huv hvc_lt
              (hF' u v c hset)
            by_cases hu_uc : UsedBefore a (2 * k - 1) (2 ^ u + 2 ^ c)
            · have hunused_vc : ¬ UsedBefore a (2 * k - 1) (2 ^ v + 2 ^ c) := by
                rwa [add_comm]
              have z32 := hg.2.2 z31 hu_uc hunused_vc
              refine ⟨v, c, hvc_lt, by rw [z7]; simp, by rw [z7]; simp,
                z14, z32, ?_⟩
              rw [z7, if_pos (Or.inr ⟨rfl, rfl⟩)]
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
            · have z32 := hg.2.1 z31 hu_uc
              refine ⟨u, c, lt_trans huv hvc_lt, by rw [z7]; simp, by rw [z7]; simp,
                z14, z32, ?_⟩
              rw [z7, if_neg (by omega), if_pos (Or.inr ⟨rfl, rfl⟩)]
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
      obtain ⟨x, y, hxy, _, _, hy_lt, z2, h_erase⟩ := pick_pair
      have hFmid_card : (F_mid a k).card = pf k := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            q23 (by omega : k ≤ 2 * k - 1) z1 z2 hxy.ne]
        change (((F_odd a k).erase x).erase y).card = pf k
        rw [h_erase, z25]; simp
      refine finish (Or.inr ⟨z1, x, y, hxy, hy_lt, z2⟩) hFmid_card
        (fun h => by omega) (fun _ h => by omega) ?_
      intro _ hne
      exfalso
      exact hne (by omega)
    · simp only [hx, ↓reduceIte] at z11 z25
      have haK : a K = 2 ^ q1 K := by
        rcases ih.hm K (by omega) (by omega) with ⟨_, z16⟩ | ⟨h2, _⟩
        · exact z16
        · omega
      have z14 : c < q1 K := q25 ha0 ih.hm (by rw [z4]; simp)
      have z13 : q1 K < q1 (2 * k - 1) := by
        have hc1 : q1 (K + 1) = q1 K + 1 := by rw [q4, z11]; simp
        have hc2 : q1 (K + 1) ≤ q1 (2 * k - 1) := q24 (by omega)
        omega
      have z3 := F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13
      rw [show k - 1 = K from rfl, z4] at z3
      have z5 : F_odd a k = {c, q1 K} := by
        rw [z3.2]
        ext z; simp [Finset.mem_insert, or_comm]
      have z22 := q17 ha hK ih.hm z11 haK
      have z23 : ¬ UsedBefore a (2 * k - 1) (2 ^ c + 2 ^ q1 K) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact q26 ha0 ih.hm z22 c z14.ne
      have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {c, q1 K} := by
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        exact z5
      have z2 : a (2 * k - 1) = 2 ^ c + 2 ^ q1 K :=
        (q22 ha (by omega) ha0 z26 z17 z14 hF').2 z23
      have z8 : F_mid a k = ∅ := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            q23 (by omega : k ≤ 2 * k - 1) z1 z2 z14.ne]
        change ((F_odd a k).erase c).erase (q1 K) = ∅
        rw [z5]
        refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨h1, h2, rfl | rfl⟩ <;> contradiction
      refine finish (Or.inr ⟨z1, c, q1 K, z14, z13, z2⟩)
        (by rw [z8, z25]; simp) (fun h => by omega) (fun _ h => by omega) ?_
      intro _ hne
      exfalso
      exact hne (by omega)
  · -- k % 6 = 5, so K % 6 = 4, K ≥ 10
    have hk11 : 11 ≤ k := by omega
    have hK10 : 10 ≤ K := by omega
    have hK4 : K % 6 = 4 := by omega
    have z11 : pw K = 1 := z12.2.2.2.2.1 hK4
    have haK : a K = 2 ^ q1 K := by
      rcases ih.hm K (by omega) (by omega) with ⟨_, z16⟩ | ⟨h2, _⟩
      · exact z16
      · omega
    have z13 : q1 K < q1 (2 * k - 1) := by
      have hc1 : q1 (K + 1) = q1 K + 1 := by rw [q4, z11]; simp
      have hc2 : q1 (K + 1) ≤ q1 (2 * k - 1) := q24 (by omega)
      omega
    have z1 : pw (2 * k - 1) = if inX (k - 3) then 2 else 1 := z6.2.2.2.2.2 hk5
    have z25 : pf k = if inX (k - 3) then 0 else 1 := by simp [pf, hk5, show k ≠ 8 by omega]
    have hpfK : pf K = if inX (k - 3) then 1 else 0 := by
      have : pf K = if inX (K - 2) then 1 else 0 := by simp [pf, hK4, show K ≠ 8 by omega]
      rw [this, show K - 2 = k - 3 by omega]
    by_cases hx : inX (k - 3)
    · simp only [hx, ↓reduceIte] at z1 z25 hpfK
      obtain ⟨c, z4⟩ := Finset.card_eq_one.1 (ih.hcard.trans hpfK)
      have z14 : c < q1 K := q25 ha0 ih.hm (by rw [z4]; simp)
      have z3 := F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13
      rw [show k - 1 = K from rfl, z4] at z3
      have z5 : F_odd a k = {c, q1 K} := by
        rw [z3.2]
        ext z; simp [Finset.mem_insert, or_comm]
      have z22 := q17 ha hK ih.hm z11 haK
      have z23 : ¬ UsedBefore a (2 * k - 1) (2 ^ c + 2 ^ q1 K) := by
        rw [show 2 * k - 1 = 2 * K + 1 by omega]
        exact q26 ha0 ih.hm z22 c z14.ne
      have hF' : q5 a ((2 * k - 1 + 1) / 2) (2 * k - 1) (q1 (2 * k - 1)) = {c, q1 K} := by
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        exact z5
      have z2 : a (2 * k - 1) = 2 ^ c + 2 ^ q1 K :=
        (q22 ha (by omega) ha0 z26 z17 z14 hF').2 z23
      have z8 : F_mid a k = ∅ := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            q23 (by omega : k ≤ 2 * k - 1) z1 z2 z14.ne]
        change ((F_odd a k).erase c).erase (q1 K) = ∅
        rw [z5]
        refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨h1, h2, rfl | rfl⟩ <;> contradiction
      refine finish (Or.inr ⟨z1, c, q1 K, z14, z13, z2⟩)
        (by rw [z8, z25]; simp) (fun h => by omega) (fun _ _ hn => absurd hx hn) ?_
      intro _ _
      exact ⟨c, q1 K, z14, z13, z2, fun i hi z15 => z22 i hi z15⟩
    · simp only [hx, ↓reduceIte] at z1 z25 hpfK
      have z20 : q18 a K = ∅ := Finset.card_eq_zero.1 (ih.hcard.trans hpfK)
      have z3 := (F_odd_of_pow ha (by omega : 3 ≤ k) (by simpa [k] using haK) z13).2
      rw [show k - 1 = K from rfl, z20] at z3
      have z2 : a (2 * k - 1) = 2 ^ q1 (2 * k - 1) := by
        refine q11 ha (by omega) ha0 z26 z17 ?_
        rw [show (2 * k - 1 + 1) / 2 = k by omega]
        change (F_odd a k).card ≤ 1
        rw [z3]
        simp
      have z8 : F_mid a k = {q1 K} := by
        simp only [F_mid]
        rw [show 2 * k = (2 * k - 1) + 1 by omega,
            freeBits_succ_pow (by omega : k ≤ 2 * k - 1) z1 z2]
        exact z3
      have z22 := q17 ha hK ih.hm z11 haK
      refine finish (Or.inl ⟨z1, z2⟩) (by rw [z8, z25]; simp)
        (fun h => by omega) ?_ (fun h => by omega)
      intro _ _ _
      refine ⟨q1 K, z8, rfl, ?_⟩
      intro i hi z15
      rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 2) with hi1 | rfl
      · rcases lt_or_eq_of_le (by omega : i ≤ 2 * K + 1) with hi2 | rfl
        · exact z22 i (by omega) z15
        · rw [show 2 * K + 1 = 2 * k - 1 by omega, z1] at z15
          omega
      · rw [show 2 * K + 2 = 2 * k by omega, z33] at z15
        omega

lemma inv_forall {a : ℕ → ℕ} (ha : IsBinaryTwoUp a) : ∀ K ≥ 8, Inv a K := by
  intro K hK
  induction K using Nat.strong_induction_on with
  | h K ih =>
    rcases eq_or_lt_of_le hK with rfl | hgt
    · exact inv_base_8 ha
    · have hK1 : 8 ≤ K - 1 := by omega
      have heq : K = (K - 1) + 1 := by omega
      rw [heq]
      exact inv_step ha hK1 (ih (K - 1) (by omega) hK1)

lemma main_proof : ∀ a : ℕ → ℕ, IsBinaryTwoUp a → ∀ n : ℕ, 1 ≤ n →
    Nat.nth (fun k => (Nat.digits 2 (a k)).sum = 1) (n - 1) = sloaneB n + n := by
  intro a ha n hn
  have hpred : ∀ k, (Nat.digits 2 (a k)).sum = 1 ↔ pw k = 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ha.1]
      have hp0 : pw 0 = 0 := by rw [pw_lt_44 (by omega)]; decide
      simp [hp0]
    · have hinv := inv_forall ha (max 8 k) (le_max_left 8 k)
      rcases hinv.hm k hk (by omega) with ⟨hpw1, z16⟩ | ⟨z15, u, v, huv, _, z16⟩
      · rw [hpw1, z16, q19]
        exact iff_of_true ⟨q1 k, rfl⟩ rfl
      · rw [z15, z16, q12 huv]
  have hnth : Nat.nth (fun k => (Nat.digits 2 (a k)).sum = 1) (n - 1) =
      Nat.nth (fun k => pw k = 1) (n - 1) := by
    congr 1
    ext k
    exact hpred k
  rw [hnth]
  exact nth_pw_eq_sloaneB n hn

end StageAB

end OMA.P_oeis_a354767

theorem OMA.solution : type_of% @OMA.S_oeis_a354767.main :=
  OMA.P_oeis_a354767.main_proof
