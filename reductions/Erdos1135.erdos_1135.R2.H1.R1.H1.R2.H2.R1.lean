import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R2.H2.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R2.H2
-- Credit: @Eloitor

/-
## First coefficient crossings for the nineteen surviving residue classes

For a prefix with s odd inputs and length k, write the endpoint as
(3^s n + b) / 2^k. At the first crossing 3^s < 2^k the j-th odd position
(counting from zero) is at most floor(log₂(3^j)). This gives an explicit
upper envelope U for b. Grouping the terms of U by twelves gives
4 U ≤ (s + 1) 3^s, uniformly in s.

If descent fails at this crossing, the endpoint n + e therefore has
4 e < s + 1. The equality b = (2^k - 3^s)n + 2^k e recovers n by division.
For all n > 1, first_crossing_descent proves descent at any first
crossing with at most 1635 odd inputs. The finite and elementary cases cover
every n from 2 through 250000.

We leave a finite arithmetic exclusion at each large s, and existence of
a crossing for unbounded trajectories. Both are open hypotheses.

See R. Terras, Acta Arith. 30
(1976), DOI 10.4064/aa-30-3-241-252, and O. Rozier and C. Terracol,
Paradoxical behavior in Collatz sequences. The affine identity and
parity count lemmas are imported from
the ancestor reduction Erdos1135.erdos_1135.R2 by @ubuwaits.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1

open Function Finset

/-- Only unbounded trajectories require an existence argument for
Terras' coefficient stopping time. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 250000 < n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ i : ℕ, B < T^[i] n) →
    ∃ k : ℕ, 3 ^ ((range k).filter fun i => T^[i] n % 2 = 1).card < 2 ^ k

/-- A finite divisibility test at each odd count. S is the set of odd
positions, b the affine intercept and e the possible excess at crossing.
The candidate start, if integral, is uniquely determined by S and e. -/
def H2 : Prop :=
  ∀ s : ℕ, 1636 ≤ s →
    let k := (3 ^ s).log2 + 1
    let D := 2 ^ k - 3 ^ s
    let U := ∑ r ∈ range s, 2 ^ (3 ^ r).log2 * 3 ^ (s - 1 - r)
    ∀ e : ℕ, 4 * e < s + 1 → 250001 * D + 2 ^ k * e ≤ U →
      ∀ S : Finset ℕ, S ⊆ range k → S.card = s →
        (∀ i < k, 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card) →
        let b := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
        let r := b - 2 ^ k * e
        D ∣ r → 250000 < r / D →
        (r / D) % 256 ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159,
          167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)

lemma first_bound (j s : ℕ) (h : 2 ^ j ≤ 3 ^ s) : j ≤ (3 ^ s).log2 :=
  Nat.le_of_not_gt fun hlt => (Nat.not_lt_of_le h) ((Nat.log2_lt (by positivity)).mp hlt)

/- At the index of the largest term, align all dyadic scales with that
term. There are just twelve choices of the reference index. -/
set_option maxRecDepth 8000 in
lemma block_table : ∀ i : Fin 12,
    (∑ j ∈ range 12, 2 ^ (2 ^ 18 * 3 ^ (11 - i.val) / 3 ^ (11 - j) : ℕ).log2 *
      3 ^ (11 - j)) ≤ 9 * 2 ^ 18 * 3 ^ (11 - i.val) := by
  decide +kernel

lemma dyadic_compare (u v a b : ℕ) (hb : 0 < b) (h : 2 ^ u * b ≤ 2 ^ v * a) :
    2 ^ 18 * 2 ^ u ≤ 2 ^ v * 2 ^ (2 ^ 18 * a / b).log2 := by
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hv : 18 + u ≤ v
  · omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : v ≤ 18 + u)
  rw [hd, Nat.add_le_add_iff_left]
  have hh : 2 ^ d ≤ 2 ^ 18 * a / b := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ v)
    calc
      _ = 2 ^ (v + d) * b := by rw [pow_add, mul_assoc]
      _ = 2 ^ 18 * (2 ^ u * b) := by rw [← hd, pow_add, mul_assoc]
      _ ≤ 2 ^ 18 * (2 ^ v * a) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  exact Nat.le_of_not_gt fun hlt => (Nat.not_lt_of_le hh)
    ((Nat.log2_lt (by have := Nat.two_pow_pos d; omega)).mp hlt)

lemma twelve (s : ℕ) :
    (∑ j ∈ range 12, 2 ^ (3 ^ (s + j)).log2 * 3 ^ (11 - j)) ≤ 9 * 3 ^ (s + 11) := by
  let p := fun j : ℕ => 2 ^ (3 ^ (s + j)).log2
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range 12)
    (fun j => p j * 3 ^ (11 - j)) (by simp)
  have hi' := mem_range.mp hi
  have hp : p i * 3 ^ (11 - i) ≤ 3 ^ (s + 11) := by
    calc
      _ ≤ 3 ^ (s + i) * 3 ^ (11 - i) := Nat.mul_le_mul_right _
        (Nat.log2_self_le (by positivity))
      _ = _ := by rw [← pow_add, show s + i + (11 - i) = s + 11 by omega]
  apply le_of_mul_le_mul_left _ (by decide : 0 < (2 : ℕ) ^ 18)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ range 12, p i *
        (2 ^ (2 ^ 18 * 3 ^ (11 - i) / 3 ^ (11 - j) : ℕ).log2 * 3 ^ (11 - j)) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (dyadic_compare _ _ _ _ (by positivity) (hmax j hj))
    _ ≤ p i * (9 * 2 ^ 18 * 3 ^ (11 - i)) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (block_table ⟨i, hi'⟩)
    _ = 2 ^ 18 * (9 * (p i * 3 ^ (11 - i))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)

set_option maxRecDepth 8000 in
lemma tail_table : ∀ s : Fin 12,
    4 * (∑ i ∈ range s.val, 2 ^ (3 ^ i).log2 * 3 ^ (s.val - 1 - i)) ≤
      (s.val + 1) * 3 ^ s.val := by
  decide +kernel

/-- Uniform bound for the largest possible intercept at a first crossing. -/
lemma envelope (s : ℕ) :
    4 * (∑ i ∈ range s, 2 ^ (3 ^ i).log2 * 3 ^ (s - 1 - i)) ≤ (s + 1) * 3 ^ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 12
    · exact tail_table ⟨s,h⟩
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 12 ≤ s)
    rw [add_comm 12 u, sum_range_add]
    have hfirst : (∑ i ∈ range u, 2 ^ (3 ^ i).log2 * 3 ^ (u + 12 - 1 - i)) =
        (∑ i ∈ range u, 2 ^ (3 ^ i).log2 * 3 ^ (u - 1 - i)) * 3 ^ 12 := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [mul_assoc, ← pow_add, show u + 12 - 1 - i = u - 1 - i + 12 by omega]
    have hlast : (∑ i ∈ range 12, 2 ^ (3 ^ (u + i)).log2 * 3 ^ (u + 12 - 1 - (u + i))) ≤
        9 * 3 ^ (u + 11) := by
      simpa only [show ∀ i : ℕ, u + 12 - 1 - (u + i) = 11 - i by intro i; omega] using twelve u
    rw [hfirst, mul_add, ← mul_assoc]
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (ih u (by omega)))
      (Nat.mul_le_mul_left _ hlast)) ?_
    rw [pow_add, pow_add]
    exact le_of_eq (by ring)

/-- Number the odd positions in increasing order. The position of odd
input number r cannot exceed the integer part of log base two of 3^r. -/
lemma rank_bound (S : Finset ℕ)
    (h : ∀ i ∈ S, 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card) :
    (∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card) ≤
      ∑ r ∈ range S.card, 2 ^ (3 ^ r).log2 * 3 ^ (S.card - 1 - r) := by
  let rank := fun i => (S.filter fun j => j < i).card
  have hstrict (i j : ℕ) (hi : i ∈ S) (hij : i < j) : rank i < rank j := by
    apply card_lt_card
    refine ⟨monotone_filter_right S (fun _ _ hx => lt_trans hx hij), ?_⟩
    intro he
    exact (lt_irrefl i) (mem_filter.mp (he (mem_filter.mpr ⟨hi,hij⟩))).2
  have hinj : Set.InjOn rank S := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((hstrict i j hi hij).ne he)
    · exact hij
    · exact False.elim ((hstrict j i hj hij).ne he.symm)
  have hc (i : ℕ) (hi : i ∈ S) :
      rank i + ((S.filter fun j => i < j).card + 1) = S.card := by
    have he : (S.filter fun j => ¬ j < i) = insert i (S.filter fun j => i < j) := by
      ext j
      simp only [mem_filter, mem_insert]
      rcases lt_trichotomy j i with hj | rfl | hj
      · simp [hj, hj.ne, not_lt_of_ge hj.le]
      · simp [hi]
      · simp [hj, hj.ne', not_lt_of_ge hj.le]
    have ha := card_filter_add_card_filter_not (s := S) (fun j => j < i)
    rw [he, card_insert_of_notMem (by simp)] at ha
    exact ha
  have hsub : S.image rank ⊆ range S.card := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have := hc i hi
    exact mem_range.mpr (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hinj]
  apply sum_le_sum
  intro i hi
  have := hc i hi
  rw [show S.card - 1 - rank i = (S.filter fun j => i < j).card by omega]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (first_bound _ _ (h i hi)))

open OMA.R_Erdos1135_erdos_1135_R2

/-- Until the first crossing the normalized affine numerator grows by
at least n/(3B) at every odd input if the orbit is bounded by B. -/
lemma prefix_growth (x : ℕ → ℕ) (o : ℕ → ℕ) (B : ℕ) (hB : ∀ i, x i ≤ B)
    (hx : ∀ i, 2 * x (i + 1) = if x i % 2 = 1 then 3 * x i + 1 else x i)
    (hz : o 0 = 0) (ho : ∀ i, o (i + 1) = o i + x i % 2)
    (k : ℕ) :
    3 ^ o k * (3 * B * x 0 + o k * x 0) ≤ 2 ^ k * x k * (3 * B) := by
  induction k with
  | zero => simp [hz]; exact le_of_eq (by ring)
  | succ k ih =>
    rw [ho, pow_succ, Nat.mul_assoc (2 ^ k) 2, hx]
    rcases Nat.mod_two_eq_zero_or_one (x k) with h | h
    · simpa [h] using ih
    rw [if_pos h, h, pow_succ]
    have hlo : 3 ^ o k * x 0 ≤ 2 ^ k * B := by
      by_cases h0 : B = 0
      · have : x 0 = 0 := by have := hB 0; omega
        simp [this]
      apply le_of_mul_le_mul_right _ (by omega : 0 < 3 * B)
      calc
        _ = 3 ^ o k * (3 * B * x 0) := by ring
        _ ≤ _ := le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) ih
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB k))
    nlinarith only [ih, hlo]

lemma escape (x : ℕ → ℕ) (o : ℕ → ℕ) (hn : 0 < x 0)
    (hx : ∀ i, 2 * x (i + 1) = if x i % 2 = 1 then 3 * x i + 1 else x i)
    (hz : o 0 = 0) (ho : ∀ i, o (i + 1) = o i + x i % 2)
    (h : ∀ i, 2 ^ i ≤ 3 ^ o i) : ∀ B : ℕ, ∃ i, B < x i := by
  intro B
  by_contra! hB
  let k := 2 * (B * (3 * B)) + 1
  have he := prefix_growth x o B hB hx hz ho k
  have hb : o k ≤ B * (3 * B) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ o k)
    calc
      _ ≤ 3 ^ o k * (3 * B * x 0 + o k * x 0) := by
        apply Nat.mul_le_mul_left
        exact le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_add_left _ _)
      _ ≤ _ := he
      _ ≤ 3 ^ o k * B * (3 * B) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (h k) (hB k))
      _ = _ := by ring
  have hlt : 2 * o k < k := by omega
  have hh : 3 ^ o k < 2 ^ k := calc
    _ ≤ (2 ^ 2) ^ o k := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (2 * o k) := (pow_mul _ _ _).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) hlt
  exact (not_lt_of_ge (h k)) hh

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
lemma gap : ∀ s : Fin 1636,
    (4 * 250000 + (s.val + 1)) * 3 ^ s.val < 4 * 250000 * 2 ^ ((3 ^ s.val).log2 + 1) := by
  decide +kernel

lemma excess_bounds (s n e b U : ℕ) (hn : 250000 < n)
    (heq : 2 ^ ((3 ^ s).log2 + 1) * (n + e) = 3 ^ s * n + b)
    (hb : b ≤ U) (hu : 4 * U ≤ (s + 1) * 3 ^ s) :
    let a := 2 ^ ((3 ^ s).log2 + 1)
    let D := a - 3 ^ s
    1636 ≤ s ∧ 4 * e < s + 1 ∧ 250001 * D + a * e ≤ U ∧
      D ∣ b - a * e ∧ (b - a * e) / D = n := by
  intro a D
  have ha : 3 ^ s < a := Nat.lt_log2_self
  have hd : 0 < D := Nat.sub_pos_of_lt ha
  have hadd : D + 3 ^ s = a := Nat.sub_add_cancel ha.le
  change a * (n + e) = _ at heq
  have hb' : b = n * D + a * e := by
    rw [mul_add, ← hadd, add_mul] at heq
    rw [← hadd, mul_comm n D]
    omega
  have hU : 250001 * D + a * e ≤ U := by
    rw [hb'] at hb
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) hb
  have hlarge : 1636 ≤ s := by
    by_contra! hsmall
    have hg : (4 * 250000 + (s + 1)) * 3 ^ s < 4 * 250000 * a := gap ⟨s,hsmall⟩
    rw [← hadd, mul_add, add_mul] at hg
    omega
  have he : 4 * e < s + 1 := by
    by_contra! h
    have hc : (s + 1) * 3 ^ s ≤ 4 * (a * e) := calc
      _ ≤ 4 * e * a := Nat.mul_le_mul h ha.le
      _ = _ := by ring
    omega
  refine ⟨hlarge, he, hU, ?_⟩
  rw [hb', Nat.add_sub_cancel, Nat.mul_div_cancel _ hd]
  exact ⟨dvd_mul_left _ _, rfl⟩

lemma crossing_length {s k : ℕ} (h : 3 ^ s < 2 ^ k)
    (hprev : ∀ i < k, 2 ^ i ≤ 3 ^ s) : k = (3 ^ s).log2 + 1 := by
  have hlt := (Nat.log2_lt (by positivity : 3 ^ s ≠ 0)).mpr h
  have hle := first_bound _ _ (hprev (k - 1) (by omega))
  omega

set_option maxHeartbeats 128000000 in
set_option maxRecDepth 64000 in
/-- Record the numerator and denominator of the coefficient at the
current input. The test stops at descent, failing if the coefficient
has already gone below one. -/
lemma checked_range (T : ℕ → ℕ)
    (hT : T = fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hF : F = fun n => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun y _ _ => decide (y < n))
      (fun _ f y a c => decide (y < n) || (decide (c ≤ a) &&
        f (T y) (a * 3 ^ (y % 2)) (c * 2)))) :
    ∀ z : Fin 5, ∀ q : Fin 125, ∀ r : Fin 100,
      let n := 4 * (12500 * z.val + 100 * q.val + r.val) + 3
      F n 135 n 1 1 = true := by
  subst F
  subst T
  intro z
  fin_cases z <;> decide +kernel

lemma search_sound {T : ℕ → ℕ} (n : ℕ) (x o : ℕ → ℕ)
    (hx : ∀ i, x (i+1) = T (x i)) (ho : ∀ i, o (i+1) = o i + x i % 2)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hF : F = fun m => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun y _ _ => decide (y < m))
      (fun _ f y a c => decide (y < m) || (decide (c ≤ a) &&
        f (T y) (a * 3 ^ (y % 2)) (c * 2))))
    (fuel i : ℕ) (h : F n fuel (x i) (3 ^ o i) (2 ^ i) = true) :
    ∃ j, x j < n ∧ ∀ l, i ≤ l → l < j → 2 ^ l ≤ 3 ^ o l := by
  subst F
  induction fuel generalizing i with
  | zero => exact ⟨i, of_decide_eq_true h, by intros; omega⟩
  | succ k ih =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, hf⟩
    · exact ⟨i, h, by intros; omega⟩
    rw [← hx, ← pow_add, ← ho, ← pow_succ] at hf
    obtain ⟨j,hj,hp⟩ := ih (i+1) hf
    refine ⟨j,hj,fun l hl hlj => ?_⟩
    rcases eq_or_lt_of_le hl with rfl | hi
    · exact h
    exact hp l hi hlj

lemma small_stop {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 1 < n) (hu : n ≤ 250000)
    (o : ℕ → ℕ) (hz : o 0 = 0) (ho : ∀ i, o (i+1) = o i + T^[i] n % 2) :
    ∃ j, T^[j] n < n ∧ ∀ i < j, 2 ^ i ≤ 3 ^ o i := by
  by_cases he : n % 2 = 0
  · refine ⟨1, ?_, ?_⟩
    · change T n < n
      rw [hT, if_pos he]
      omega
    · intro i hi
      simp [show i = 0 by omega, hz]
  by_cases hr : n % 4 = 1
  · refine ⟨2, ?_, ?_⟩
    · change T (T n) < n
      rw [hT, hT, if_neg he, if_pos (by omega)]
      omega
    · intro i hi
      have h1 : o 1 = 1 := by rw [ho 0, hz, iterate_zero_apply]; omega
      interval_cases i <;> simp [hz, h1]
  let F := fun m : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun y _ _ => decide (y < m))
    (fun _ f y a c => decide (y < m) || (decide (c ≤ a) &&
      f (T y) (a * 3 ^ (y % 2)) (c * 2)))
  have ht := checked_range T (funext hT) F rfl
  have hc : F n 135 n 1 1 = true := by
    let z : Fin 5 := ⟨n / 50000, by omega⟩
    let q : Fin 125 := ⟨n / 400 % 125, by omega⟩
    let r : Fin 100 := ⟨n / 4 % 100, by omega⟩
    have eq : n = 4 * (12500 * z.val + 100 * q.val + r.val) + 3 := by
      dsimp [z,q,r]
      omega
    rw [eq]
    exact ht z q r
  have hs : F n 135 (T^[0] n) (3 ^ o 0) (2 ^ 0) = true := by
    rw [hz, pow_zero, pow_zero, iterate_zero_apply]
    exact hc
  obtain ⟨j, hj, hp⟩ := search_sound n (fun i => T^[i] n) o
    (fun i => iterate_succ_apply' T i n) ho F rfl 135 0 hs
  exact ⟨j, hj, fun i => hp i (Nat.zero_le i)⟩

/-- Necessary conditions for failure of descent at the first coefficient
crossing. This theorem applies to all starting values greater than one. -/
theorem crossing_obstruction {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n k : ℕ) (hn : 1 < n) (odds : ℕ → Finset ℕ)
    (ho : ∀ i, odds i = (range i).filter fun j => T^[j] n % 2 = 1)
    (hk : 3 ^ (odds k).card < 2 ^ k) (hp : ∀ i < k, 2 ^ i ≤ 3 ^ (odds i).card)
    (hnd : n ≤ T^[k] n) :
    let S := odds k
    let s := S.card
    let D := 2 ^ k - 3 ^ s
    let U := ∑ r ∈ range s, 2 ^ (3 ^ r).log2 * 3 ^ (s - 1 - r)
    let b := ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
    250000 < n ∧ 1636 ≤ s ∧ k = (3 ^ s).log2 + 1 ∧ S ⊆ range k ∧
      (∀ i < k, 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card) ∧
      ∃ e : ℕ, T^[k] n = n + e ∧ 4 * e < s + 1 ∧ 250001 * D + 2 ^ k * e ≤ U ∧
        D ∣ b - 2 ^ k * e ∧ (b - 2 ^ k * e) / D = n := by
  intro S s D U b
  have ha := affine_identity (x := fun i => T^[i] n) (odds := odds) (shortcut_rec hT n) ho
  have hn' : 250000 < n := by
    by_contra! hsmall
    have hc : ∀ i, (odds (i+1)).card = (odds i).card + T^[i] n % 2 := by
      intro i
      rw [ho, ho]
      exact ParityDensity.count_last (T := T)
        (oddCount := fun t v => ((range t).filter fun j => T^[j] v % 2 = 1).card)
        (fun _ _ => rfl) i n
    obtain ⟨j,hj,hprev⟩ := small_stop hT n hn hsmall (fun i => (odds i).card)
      (by simp [ho]) hc
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · have hlt := Nat.mul_lt_mul_of_pos_left hj (by positivity : 0 < 2 ^ j)
      have hd := Nat.mul_le_mul_right n (hp j hjk)
      have he := ha j
      rw [iterate_zero_apply] at he
      omega
    · exact (not_lt_of_ge hnd) (hjk ▸ hj)
    · exact (not_lt_of_ge (hprev k hjk)) hk
  have hsub : S ⊆ range k := by unfold S; rw [ho]; exact filter_subset _ _
  have hprev (i : ℕ) (hi : i < k) : 2 ^ i ≤ 3 ^ (S.filter fun j => j < i).card := by
    have he : (S.filter fun j => j < i) = odds i := by
      ext j
      simp only [S, ho, mem_filter, mem_range]
      grind
    rw [he]
    exact hp i hi
  have hlen : k = (3 ^ s).log2 + 1 := crossing_length hk fun i hi =>
    le_trans (hprev i hi) (Nat.pow_le_pow_right (by decide) (card_le_card (filter_subset _ _)))
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hnd
  have heq : 2 ^ k * T^[k] n = 3 ^ s * n + b := ha k
  rw [he, hlen] at heq
  have hb := rank_bound S (fun i hi => hprev i (mem_range.mp (hsub hi)))
  obtain ⟨hs, he', hu, hd, hnq⟩ := excess_bounds s n e b U hn' heq hb (envelope s)
  refine ⟨hn', hs, hlen, hsub, hprev, e, he, he', ?_⟩
  unfold D
  rw [hlen]
  exact ⟨hu, hd, hnq⟩

/-- Terras' first crossing implies strict descent for at most 1635 odd
inputs, with no restriction on the size or residue of the start. -/
theorem first_crossing_descent {T : ℕ → ℕ}
    (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n k : ℕ) (hn : 1 < n) :
    let o := fun i => ((range i).filter fun j => T^[j] n % 2 = 1).card
    o k ≤ 1635 → 3 ^ o k < 2 ^ k → (∀ i < k, 2 ^ i ≤ 3 ^ o i) → T^[k] n < n := by
  intro o hs hk hp
  by_contra! h
  have hb := crossing_obstruction hT n k hn
    (fun i => (range i).filter fun j => T^[j] n % 2 = 1) (fun _ => rfl) hk hp h
  exact (not_lt_of_ge hb.2.1) (Nat.lt_succ_of_le hs)

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 n hn hr
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  have hT (v : ℕ) : T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := rfl
  change ∃ k, T^[k] n < n
  let x := fun i : ℕ => T^[i] n
  let odds := fun k => (range k).filter fun i => x i % 2 = 1
  let o := fun k => (odds k).card
  have hz : o 0 = 0 := by simp [o, odds]
  have ho : ∀ i, o (i+1) = o i + x i % 2 :=
    fun i => ParityDensity.count_last (T := T)
      (oddCount := fun k v => ((range k).filter fun j => T^[j] v % 2 = 1).card)
      (fun _ _ => rfl) i n
  by_cases hsmall : n ≤ 250000
  · obtain ⟨j,hj,_⟩ := small_stop hT n (by omega) hsmall o hz ho
    exact ⟨j,hj⟩
  have hex : ∃ k, 3 ^ o k < 2 ^ k := by
    by_contra! h
    have hu := escape x o (by change 0 < n; omega) (shortcut_rec hT n) hz ho h
    exact (h1 n (by omega) hr hu).elim fun i hi => (not_lt_of_ge (h i)) hi
  let k := Nat.find hex
  refine ⟨k, ?_⟩
  by_contra! hnd
  obtain ⟨hn',hs,hlen,hsub,hp,e,_,he,hu,hd,hq⟩ := crossing_obstruction hT n k
    (by omega) odds (fun _ => rfl) (Nat.find_spec hex)
    (fun i hi => le_of_not_gt (Nat.find_min hex hi)) hnd
  let S := odds k
  have htest := h2 S.card hs
  dsimp only at htest
  change k = (3 ^ S.card).log2 + 1 at hlen
  rw [← hlen] at htest
  exact htest e he hu S hsub rfl hp hd (by rw [hq]; exact hn') (by rw [hq]; exact hr)

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R2_H2_R1
