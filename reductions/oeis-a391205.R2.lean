import OMAStatements.S_oeis_a391205
import Mathlib

/-!
# A391205: decimal gaps in a least counterexample

Trailing zeros can be removed. Every base with two nonzero digits has a seven
by the eighth power, with the equality cases identified below. Independently,
only powers of ten avoid the digit seven forever. For a three-nonzero-digit base we bound either gap in terms of
the opposite two-digit block. For all other bases a least counterexample must
satisfy gap inequalities at every shorter eligible prefix and suffix.
-/

namespace OMA.R_oeis_a391205_R2

/-- Three nonzero digits, after imposing both gap bounds. -/
def H1 : Prop := ∀ a b c p g : ℕ,
    a ∈ Finset.Icc 1 9 → b ∈ Finset.Icc 1 9 → c ∈ Finset.Icc 1 9 →
    0 < p → 0 < g →
    10 ^ (p + g) ≤ (b * 10 ^ p + c) ^ 8 →
    10 ^ p ≤ 8 * c * (a * 10 ^ g + b + 1) ^ 7 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k)

/-- The remaining normalized bases, subject to both gap tests at every cut. -/
def H2 : Prop := ∀ m : ℕ, 10 ≤ m → m % 10 ≠ 0 →
    (¬ ∃ a b d : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
      0 < d ∧ m = a * 10 ^ d + b) →
    (¬ ∃ a b c p g : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧ c ∈ Finset.Icc 1 9 ∧
      0 < p ∧ 0 < g ∧ m = a * 10 ^ (p + g) + b * 10 ^ p + c) →
    (∀ x j : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → m % 10 ^ j = x → 10 ^ j ≤ x ^ 14) →
    (∀ x j r : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → r < 10 ^ j →
      m = x * 10 ^ j + r → 10 ^ j ≤ 14 * r * (x + 1) ^ 13) →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

/- The interval argument for irrational powers adapts the circle argument from Erdos30.erdos_30.R3. -/
open Set

/-- An integral power equal to a power of ten already has a power-of-ten base.
The exponent of two in ten is one. -/
theorem power_of_ten_root {n d e : ℕ} (hd : 0 < d) (h : n ^ d = 10 ^ e) :
    n = 10 ^ (n.factorization 2) := by
  have hval := congrArg (fun m : ℕ => m.factorization 2) h
  have hten : (10 : ℕ).factorization 2 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide, Nat.factorization_mul (by decide) (by decide)]
    norm_num [Nat.Prime.factorization, Nat.prime_two, (by decide : Nat.Prime 5), Finsupp.single_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, hten, mul_one] at hval
  apply Nat.pow_left_injective (by omega : d ≠ 0)
  change n ^ d = (10 ^ (n.factorization 2)) ^ d
  change d * n.factorization 2 = e at hval
  rw [← pow_mul, Nat.mul_comm (n.factorization 2) d, hval]
  exact h

theorem irrational_log_ratio {n : ℕ} (hn : 1 < n) (hex : ¬ ∃ j : ℕ, n = 10 ^ j) :
    Irrational (Real.log n / Real.log 10) := by
  have hten : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hbase : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_eq_div_iff hd.ne' hten.ne'] at hq
  have hnum : (0 : ℝ) < q.num := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hten.le, mul_pos hbase hd]
  have hz : 0 ≤ q.num := by exact_mod_cast hnum.le
  have hc : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hz
  have hl : Real.log ((n : ℝ) ^ q.den) = Real.log ((10 : ℝ) ^ q.num.toNat) := by
    rw [Real.log_pow, Real.log_pow, hc]
    linarith
  have he := Real.log_injOn_pos (by positivity : 0 < (n : ℝ) ^ q.den)
    (by positivity : 0 < (10 : ℝ) ^ q.num.toNat) hl
  have he' : n ^ q.den = 10 ^ q.num.toNat := by exact_mod_cast he
  exact hex ⟨_, power_of_ten_root q.den_pos he'⟩

/-- Powers with leading seven occur beyond every prescribed exponent. -/
theorem leading_seven {n : ℕ} (hn : 1 < n) (hex : ¬ ∃ j : ℕ, n = 10 ^ j) (N : ℕ) :
    ∃ k j : ℕ, N < k ∧ 7 * 10 ^ j < n ^ k ∧ n ^ k < 8 * 10 ^ j := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hnlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  let : Fact (0 < Real.log 10) := ⟨h10⟩
  have dense : DenseRange (fun i : ℕ ↦ i • (Real.log n : AddCircle (Real.log 10))) :=
    denseRange_zsmul_iff_nsmul.mp
      (AddCircle.denseRange_zsmul_coe_iff.mpr (irrational_log_ratio hn hex))
  obtain ⟨t, ht⟩ := exists_nat_gt (max (Real.log 8 / Real.log n) (N : ℝ))
  have htN : N < t := by exact_mod_cast (le_max_right _ _).trans_lt ht
  have ht8 := (div_lt_iff₀ hnlog).mp ((le_max_left _ _).trans_lt ht)
  let l := Real.log 7 - t * Real.log n
  let u := Real.log 8 - t * Real.log n
  have hlu : l < u := sub_lt_sub_right (Real.log_lt_log (by norm_num) (by norm_num : (7:ℝ) < 8)) _
  let Q := fun x : ℝ ↦ (x : AddCircle (Real.log 10))
  have hop : IsOpen (Q '' Ioo l u) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨i, x, hx, hxi⟩ := dense.exists_mem_open hop ((nonempty_Ioo.mpr hlu).image Q)
  have hzero : ((i • Real.log n - x : ℝ) : AddCircle (Real.log 10)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_nsmul, sub_eq_zero]
    exact hxi.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff _).mp hzero
  rw [zsmul_eq_mul, nsmul_eq_mul] at hz
  have hx0 : x < 0 := hx.2.trans (by dsimp [u]; linarith)
  have hzpos : (0 : ℝ) < z := by
    by_contra! h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hnlog.le,
      mul_nonpos_of_nonpos_of_nonneg h h10.le]
  have hzcast : (z.toNat : ℝ) = z := by
    exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hzpos.le)
  refine ⟨i + t, z.toNat, by omega, ?_, ?_⟩
  · have hl : (7 : ℝ) * 10 ^ z.toNat < (n : ℝ) ^ (i + t) := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hzcast,
        Nat.cast_add]
      have hxl := hx.1
      dsimp [l] at hxl
      linarith
    exact_mod_cast hl
  · have hu : (n : ℝ) ^ (i + t) < (8 : ℝ) * 10 ^ z.toNat := by
      apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hzcast,
        Nat.cast_add]
      have hxu := hx.2
      dsimp [u] at hxu
      linarith
    exact_mod_cast hu

/-- The digit at decimal place `j` belongs to the unpadded expansion if it is seven. -/
theorem seven_at {m j : ℕ} (h : m / 10 ^ j % 10 = 7) : 7 ∈ Nat.digits 10 m := by
  induction j generalizing m with
  | zero =>
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at h
    rw [Nat.digits_def' (by decide) hm]
    exact List.mem_cons.mpr (Or.inl (by simpa using h.symm))
  | succ j ih =>
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at h
    rw [Nat.digits_def' (by decide) hm]
    apply List.mem_cons_of_mem _ (ih (m := m / 10) ?_)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

theorem eventual_hit {n : ℕ} (hn : 0 < n) (hex : ¬ ∃ j : ℕ, n = 10 ^ j) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ 7 ∈ Nat.digits 10 (n ^ k) := by
  have h1 : n ≠ 1 := fun h => hex ⟨0, by simpa using h⟩
  obtain ⟨k,j,hk,hl,hu⟩ := leading_seven (by omega) hex N
  have hd : n ^ k / 10 ^ j = 7 := by
    have hpos : 0 < (10 : ℕ) ^ j := by positivity
    have hlow := (Nat.le_div_iff_mul_le hpos).mpr hl.le
    have hhigh := (Nat.div_lt_iff_lt_mul hpos).mpr hu
    omega
  exact ⟨k,hk,seven_at (j := j) (by norm_num [hd])⟩

/-- The negative-one clause of the merged statement, without an exponent cutoff. -/
theorem exceptional_iff {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a391205.a n = -1 ↔ ∃ j : ℕ, n = 10 ^ j := by
  classical
  constructor
  · intro h
    by_contra hex
    obtain ⟨k,_,hk⟩ := eventual_hit hn hex 0
    unfold OMA.S_oeis_a391205.a at h
    rw [dif_pos (show ∃ j : ℕ, 7 ∈ Nat.digits 10 (n ^ j) from ⟨k,hk⟩)] at h
    omega
  · rintro ⟨j,rfl⟩
    have avoid (k : ℕ) : 7 ∉ Nat.digits 10 ((10 ^ j) ^ k) := by
      rw [← pow_mul, ← Nat.mul_one (10 ^ (j * k)),
        Nat.digits_base_pow_mul (by decide) (by decide : 0 < 1)]
      simp
    unfold OMA.S_oeis_a391205.a
    rw [dif_neg (by simpa using avoid)]

/-- Strip a decimal block and retain the digits from either side. -/
lemma append_block {x u d : ℕ} (hx : x < 10 ^ d) :
    7 ∈ Nat.digits 10 (x + 10 ^ d * u) ↔
      7 ∈ Nat.digits 10 x ∨ 7 ∈ Nat.digits 10 u := by
  by_cases hu : u = 0
  · simp [hu]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx
  have hd : (Nat.digits 10 x).length + (d - (Nat.digits 10 x).length) = d := by omega
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (n := x)
    (k := d - (Nat.digits 10 x).length) (by decide) (Nat.pos_of_ne_zero hu)
  rw [hd] at h
  rw [← h]
  simp [List.mem_append]

/-- Nonoverlapping coefficients are genuine decimal blocks. -/
lemma digit_in_sum (d : ℕ) (f : ℕ → ℕ) (l : ℕ) (hf : ∀ i < l, f i < 10 ^ d) :
    (∑ i ∈ Finset.range l, f i * (10 ^ d) ^ i) < (10 ^ d) ^ l ∧
    (7 ∈ Nat.digits 10 (∑ i ∈ Finset.range l, f i * (10 ^ d) ^ i) ↔
      ∃ i < l, 7 ∈ Nat.digits 10 (f i)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨hs, hm⟩ := ih (fun i hi => hf i (by omega))
    rw [Finset.sum_range_succ]
    constructor
    · calc
        _ < (10 ^ d) ^ l + f l * (10 ^ d) ^ l := Nat.add_lt_add_right hs _
        _ = (f l + 1) * (10 ^ d) ^ l := by ring
        _ ≤ 10 ^ d * (10 ^ d) ^ l := Nat.mul_le_mul_right _ (hf l (by omega))
        _ = (10 ^ d) ^ (l + 1) := (pow_succ' _ _).symm
    · rw [mul_comm (f l), ← pow_mul, append_block (by rwa [pow_mul]), hm]
      constructor
      · rintro (⟨i,hi,h7⟩ | h7)
        · exact ⟨i,by omega,h7⟩
        · exact ⟨l,by omega,h7⟩
      · rintro ⟨i,hi,h7⟩
        rcases Nat.eq_or_lt_of_le (by omega : i ≤ l) with rfl | hj
        · exact Or.inr h7
        · exact Or.inl ⟨_,hj,h7⟩

lemma binomial_blocks (a b d k : ℕ) :
    (a * 10 ^ d + b) ^ k =
      ∑ i ∈ Finset.range (k+1), (k.choose i * a^i * b^(k-i)) * (10^d)^i := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  simp only [Nat.cast_id]
  ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma large_gap_certificate : ∀ a b : Fin 9, ∃ k : Fin 8,
    let c := fun i : ℕ => (k.val+1).choose i * (a.val+1)^i * (b.val+1)^(k.val+1-i)
    (∀ i : Fin (k.val+2), c i < 10 ^ 6) ∧ (∃ i : Fin (k.val+2), 7 ∈ Nat.digits 10 (c i)) ∧
      (k.val+1 ≤ 7 ∨ (a.val = 1 ∧ b.val = 1)) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
lemma small_gap_certificate : ∀ a b : Fin 9, ∀ d : Fin 5, ∃ k : Fin 8,
    7 ∈ Nat.digits 10 (((a.val+1) * 10^(d.val+1) + (b.val+1))^(k.val+1)) ∧
    (k.val+1 ≤ 7 ∨ (a.val = 2 ∧ b.val = 3 ∧ d.val = 0) ∨
      (a.val = 0 ∧ b.val = 3 ∧ d.val = 2) ∨ (a.val = 1 ∧ b.val = 1 ∧ 2 ≤ d.val)) := by
  decide +kernel

lemma two_digits_sharp_hit (a b d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 8 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ d + b) ^ k) ∧
      (k ≤ 7 ∨ ((a = 3 ∧ b = 4 ∧ d = 1) ∨ (a = 1 ∧ b = 4 ∧ d = 3) ∨ (a = 2 ∧ b = 2 ∧ 3 ≤ d))) := by
  obtain ⟨ha1,ha9⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1,hb9⟩ := Finset.mem_Icc.mp hb
  let i : Fin 9 := ⟨a-1, by omega⟩
  let j : Fin 9 := ⟨b-1, by omega⟩
  have hi : i.val+1 = a := by dsimp [i]; omega
  have hj : j.val+1 = b := by dsimp [j]; omega
  by_cases hl : 6 ≤ d
  · obtain ⟨k,hbound,⟨t,hit⟩,hcase⟩ := large_gap_certificate i j
    dsimp only at hbound hit
    rw [hi,hj] at hbound hit
    refine ⟨k.val+1, by omega, by omega, ?_, by omega⟩
    let f := fun u : ℕ => (k.val+1).choose u * a^u * b^(k.val+1-u)
    rw [binomial_blocks]
    exact (digit_in_sum d f _ (fun u hu =>
      (hbound ⟨u,hu⟩).trans_le (Nat.pow_le_pow_right (by decide) hl))).2.mpr ⟨t,t.isLt,hit⟩
  · let e : Fin 5 := ⟨d-1, by omega⟩
    have he : e.val+1 = d := by dsimp [e]; omega
    obtain ⟨k,hk,hcase⟩ := small_gap_certificate i j e
    rw [hi,hj,he] at hk
    exact ⟨k.val+1, by omega, by omega, hk, by omega⟩

lemma two_digits (a b d : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 8 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ d + b) ^ k) := by
  obtain ⟨k,hk,hbnd,hit,_⟩ := two_digits_sharp_hit a b d ha hb hd
  exact ⟨k,hk,hbnd,hit⟩

set_option maxRecDepth 16000 in
lemma avoid_eight_certificate : ∀ j : Fin 8,
    7 ∉ Nat.digits 10 (34^j.val) ∧ 7 ∉ Nat.digits 10 (1004^j.val) ∧
    7 ∉ Nat.digits 10 (2002^j.val) ∧
    ∀ i : Fin (j.val+1),
      let c := j.val.choose i * 2^i.val * 2^(j.val-i.val)
      c < 10^4 ∧ 7 ∉ Nat.digits 10 c := by
  decide +kernel

lemma last_case_avoids {a b d j : ℕ} (hl : ((a = 3 ∧ b = 4 ∧ d = 1) ∨ (a = 1 ∧ b = 4 ∧ d = 3) ∨ (a = 2 ∧ b = 2 ∧ 3 ≤ d))) (hj : j < 8) :
    7 ∉ Nat.digits 10 ((a*10^d+b)^j) := by
  obtain ⟨h34,h1004,h2002,hcoeff⟩ := avoid_eight_certificate ⟨j,hj⟩
  rcases hl with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hd⟩
  · exact h34
  · exact h1004
  · by_cases he : d = 3
    · subst d; exact h2002
    · let f := fun u : ℕ => j.choose u * 2^u * 2^(j-u)
      have bound (u : ℕ) (hu : u < j+1) : f u < 10^d :=
        (hcoeff ⟨u,hu⟩).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ d))
      rw [binomial_blocks, (digit_in_sum d f _ bound).2]
      rintro ⟨i,hi,hit⟩
      exact (hcoeff ⟨i,hi⟩).2 hit

theorem shift (n s k : ℕ) :
    7 ∈ Nat.digits 10 ((10 ^ s * n) ^ k) ↔ 7 ∈ Nat.digits 10 (n ^ k) := by
  rw [mul_pow, ← pow_mul]
  by_cases h : n ^ k = 0
  · simp [h]
  · rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero h)]
    simp

theorem index_le {n k : ℕ} (hk : 7 ∈ Nat.digits 10 (n ^ k)) : OMA.S_oeis_a391205.a n ≤ k := by
  classical
  unfold OMA.S_oeis_a391205.a
  rw [dif_pos (show ∃ j : ℕ, 7 ∈ Nat.digits 10 (n ^ j) from ⟨k, hk⟩)]
  exact_mod_cast Nat.find_min' (show ∃ j : ℕ, 7 ∈ Nat.digits 10 (n ^ j) from ⟨k,hk⟩) hk

/-- The sharp first-occurrence bound for two nonzero digits, including trailing zeros. -/
theorem two_digit_index (a b d s : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hd : 0 < d) :
    let n := 10 ^ s * (a * 10 ^ d + b)
    OMA.S_oeis_a391205.a n ≤ 8 ∧ (OMA.S_oeis_a391205.a n = 8 ↔ ((a = 3 ∧ b = 4 ∧ d = 1) ∨ (a = 1 ∧ b = 4 ∧ d = 3) ∨ (a = 2 ∧ b = 2 ∧ 3 ≤ d))) := by
  dsimp only
  let n := 10 ^ s * (a * 10 ^ d + b)
  obtain ⟨k, _, hk8, hit, hcase⟩ := two_digits_sharp_hit a b d ha hb hd
  have h7 : 7 ∈ Nat.digits 10 (n^k) := (shift _ s k).mpr hit
  have hle : OMA.S_oeis_a391205.a n ≤ k := index_le h7
  have hle8 : OMA.S_oeis_a391205.a n ≤ 8 := by omega
  refine ⟨hle8, ?_, ?_⟩
  · intro h
    change OMA.S_oeis_a391205.a n = 8 at h
    exact hcase.resolve_left (by omega)
  · intro hlast
    classical
    have hhit : ∃ j : ℕ, 7 ∈ Nat.digits 10 (n ^ j) := ⟨k,h7⟩
    change OMA.S_oeis_a391205.a n = 8
    unfold OMA.S_oeis_a391205.a at hle8 ⊢
    rw [dif_pos hhit] at hle8 ⊢
    have hmin := Nat.find_spec hhit
    have h8 : 8 ≤ Nat.find hhit := by
      by_contra! hlt
      exact last_case_avoids hlast hlt ((shift _ s _).mp hmin)
    omega

lemma suffix_hit {m x k j : ℕ} (hs : m % 10 ^ j = x) (hb : x ^ k < 10 ^ j)
    (h7 : 7 ∈ Nat.digits 10 (x ^ k)) : 7 ∈ Nat.digits 10 (m ^ k) := by
  have h := Nat.pow_mod m k (10 ^ j)
  rw [hs, Nat.mod_eq_of_lt hb] at h
  have he := Nat.mod_add_div (m ^ k) (10 ^ j)
  rw [h] at he
  rw [← he]
  exact (append_block hb).mpr (Or.inl h7)

/-- A one-sided bound for the change in a natural power. -/
lemma power_increment (A r t : ℕ) :
    (A+r)^(t+1) ≤ A^(t+1) + (t+1)*r*(A+r)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (A+r)^(t+1+1) = (A+r)^(t+1)*A + r*(A+r)^(t+1) := by ring
      _ ≤ (A^(t+1)+(t+1)*r*(A+r)^t)*A + r*(A+r)^(t+1) := by gcongr
      _ = A^(t+1+1) + (t+1)*r*(A+r)^t*A + r*(A+r)^(t+1) := by ring
      _ ≤ A^(t+1+1) + (t+1)*r*(A+r)^t*(A+r) + r*(A+r)^(t+1) := by gcongr; omega
      _ = A^(t+1+1) + (t+1+1)*r*(A+r)^(t+1) := by ring

/-- A sufficiently small tail preserves the full leading power, including its seven. -/
lemma prefix_hit {x j r k K : ℕ} (hk : 0 < k) (hkK : k ≤ K) (hr : r < 10 ^ j)
    (hgap : K*r*(x+1)^(K-1) < 10 ^ j) (h7 : 7 ∈ Nat.digits 10 (x ^ k)) :
    7 ∈ Nat.digits 10 ((x*10^j+r)^k) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let B := 10 ^ j
  have harg : x*B+r ≤ (x+1)*B := by
    dsimp [B]
    rw [Nat.add_mul]
    omega
  have hcoef : (t+1)*r*(x+1)^t < B := by
    apply lt_of_le_of_lt _ hgap
    gcongr <;> omega
  have hlo : x^(t+1)*B^(t+1) ≤ (x*B+r)^(t+1) := by
    rw [← mul_pow]
    gcongr; omega
  have hhi : (x*B+r)^(t+1) < (x^(t+1)+1)*B^(t+1) := by
    calc
      _ ≤ (x*B)^(t+1) + (t+1)*r*(x*B+r)^t := power_increment _ _ _
      _ ≤ (x*B)^(t+1) + (t+1)*r*((x+1)*B)^t := by gcongr
      _ = (x*B)^(t+1) + ((t+1)*r*(x+1)^t)*B^t := by rw [mul_pow (x+1)]; ring
      _ < (x*B)^(t+1) + B*B^t := by gcongr
      _ = (x^(t+1)+1)*B^(t+1) := by rw [mul_pow]; ring
  have hpos : 0 < B^(t+1) := by dsimp [B]; positivity
  have he : (x*B+r)^(t+1) / B^(t+1) = x^(t+1) := by
    have hl := (Nat.le_div_iff_mul_le hpos).mpr hlo
    have hh := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
    omega
  have hsplit := Nat.mod_add_div ((x*B+r)^(t+1)) (B^(t+1))
  rw [he] at hsplit
  change 7 ∈ Nat.digits 10 ((x*B+r)^(t+1))
  rw [← hsplit]
  dsimp [B]
  rw [← pow_mul]
  exact (append_block (Nat.mod_lt _ (by positivity))).mpr (Or.inr h7)

lemma three_hit (h : H1) (a b c p g : ℕ) (ha : a ∈ Finset.Icc 1 9)
    (hb : b ∈ Finset.Icc 1 9) (hc : c ∈ Finset.Icc 1 9) (hp : 0 < p) (hg : 0 < g) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((a * 10 ^ (p + g) + b * 10 ^ p + c) ^ k) := by
  by_cases hs : 10 ^ (p+g) ≤ (b * 10 ^ p+c)^8
  · by_cases hl : 10 ^ p ≤ 8*c*(a*10^g+b+1)^7
    · exact h a b c p g ha hb hc hp hg hs hl
    · obtain ⟨k,hk0,hk8,hit⟩ := two_digits a b g ha hb hg
      have hten : 10^1 ≤ (10:ℕ)^p := Nat.pow_le_pow_right (by decide) hp
      have hr : c < 10^p := by have := (Finset.mem_Icc.mp hc).2; omega
      have he : a*10^(p+g)+b*10^p+c = (a*10^g+b)*10^p+c := by rw [pow_add]; ring
      refine ⟨k,by omega,?_⟩
      rw [he]
      exact prefix_hit (K := 8) hk0 hk8 hr (by simpa using lt_of_not_ge hl) hit
  · obtain ⟨k,hk0,hk8,hit⟩ := two_digits b c p hb hc hp
    let x := b*10^p+c
    have hx : 0 < x := by dsimp [x]; have := (Finset.mem_Icc.mp hc).1; omega
    have gap : x^8 < 10^(p+g) := Nat.lt_of_not_ge hs
    have hsmall : x < 10^(p+g) := calc
      x = x^1 := by simp
      _ ≤ x^8 := Nat.pow_le_pow_right hx (by decide)
      _ < _ := gap
    have hmod : (a*10^(p+g)+b*10^p+c) % 10^(p+g) = x := by
      rw [Nat.add_assoc]
      change (a*10^(p+g)+x) % 10^(p+g) = x
      simp [Nat.mod_eq_of_lt hsmall]
    exact ⟨k,by omega,suffix_hit hmod ((Nat.pow_le_pow_right hx hk8).trans_lt gap) hit⟩

lemma normalized (h1 : H1) (h2 : H2) (m : ℕ) (hm : 3 ≤ m) (ht : m % 10 ≠ 0) :
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 10
    · have finite : ∀ i : Fin 7, ∃ k : Fin 14,
          7 ∈ Nat.digits 10 ((i.val+3)^(k.val+1)) := by decide +kernel
      let i : Fin 7 := ⟨m-3,by omega⟩
      have he : i.val+3 = m := by dsimp [i]; omega
      obtain ⟨k,hit⟩ := finite i
      exact ⟨k.val+1,by omega,by rwa [he] at hit⟩
    by_cases two : ∃ a b d : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
        0 < d ∧ m = a * 10^d+b
    · obtain ⟨a,b,d,ha,hb,hd,rfl⟩ := two
      obtain ⟨k,_,hk,hit⟩ := two_digits a b d ha hb hd
      exact ⟨k,by omega,hit⟩
    by_cases three : ∃ a b c p g : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
        c ∈ Finset.Icc 1 9 ∧ 0 < p ∧ 0 < g ∧ m = a*10^(p+g)+b*10^p+c
    · obtain ⟨a,b,c,p,g,ha,hb,hc,hp,hg,rfl⟩ := three
      exact three_hit h1 a b c p g ha hb hc hp hg
    by_contra miss
    apply miss
    apply h2 m (by omega) ht two three
    · intro x j hx hxm hxt hmod
      by_contra! gap
      obtain ⟨k,hk,hit⟩ := ih x hxm hx hxt
      exact miss ⟨k,hk,suffix_hit hmod ((Nat.pow_le_pow_right (by omega) hk).trans_lt gap) hit⟩
    · intro x j r hx hxm hxt hr he
      by_contra! gap
      obtain ⟨k,hk,hit⟩ := ih x hxm hx hxt
      have hk0 : 0 < k := by
        by_contra! hz
        have he0 : k = 0 := by omega
        rw [he0, pow_zero] at hit
        exact (by decide : 7 ∉ Nat.digits 10 1) hit
      exact miss ⟨k,hk,by rw [he]; exact prefix_hit (K := 14) hk0 hk hr gap hit⟩

/- The following normalization and least-exponent argument are adapted from R1. -/
lemma dz (j m : ℕ) (hm : 0 < m) :
    7 ∈ Nat.digits 10 (10 ^ j * m) ↔ 7 ∈ Nat.digits 10 m := by
  rw [Nat.digits_base_pow_mul (by norm_num) hm]
  simp [List.mem_append, List.mem_replicate]

lemma F1 (j k : ℕ) : 7 ∉ Nat.digits 10 ((10 ^ j) ^ k) := by
  intro h
  rw [← pow_mul] at h
  have h' : 7 ∈ Nat.digits 10 (10 ^ (j * k) * 1) := by rwa [mul_one]
  have := (dz (j * k) 1 one_pos).mp h'
  revert this
  norm_num

lemma two_small : ∀ k : ℕ, k < 15 → 7 ∉ Nat.digits 10 (2 ^ k) := by
  intro k hk
  interval_cases k <;> norm_num

lemma F2a (j k : ℕ) (hk : k < 15) : 7 ∉ Nat.digits 10 ((2 * 10 ^ j) ^ k) := by
  intro h
  rw [mul_pow, ← pow_mul, mul_comm (2 ^ k) _] at h
  exact two_small k hk ((dz (j * k) (2 ^ k) (by positivity)).mp h)

lemma F2b (j : ℕ) : 7 ∈ Nat.digits 10 ((2 * 10 ^ j) ^ 15) := by
  rw [mul_pow, ← pow_mul, mul_comm (2 ^ 15) _]
  exact (dz (j * 15) (2 ^ 15) (by positivity)).mpr (by decide)

open Classical in
lemma a_spec (n : ℕ) :
    ((¬ ∃ k : ℕ, 7 ∈ Nat.digits 10 (n ^ k)) ∧ OMA.S_oeis_a391205.a n = -1) ∨
    (∃ k : ℕ, OMA.S_oeis_a391205.a n = (k : ℤ) ∧ 7 ∈ Nat.digits 10 (n ^ k) ∧
      ∀ j, j < k → 7 ∉ Nat.digits 10 (n ^ j)) := by
  unfold OMA.S_oeis_a391205.a
  split_ifs with h
  · right
    refine ⟨_, rfl, ?_, ?_⟩
    · exact Nat.find_spec h
    · intro j hj
      exact Nat.find_min h hj
  · left
    exact ⟨h, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391205.main := by
  intro h1 h2 n hn
  have key : (∃ j : ℕ, n = 10 ^ j) ∨ (∃ j : ℕ, n = 2 * 10 ^ j) ∨
      (∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (n ^ k)) := by
    obtain ⟨j, m, hm, rfl⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by norm_num)
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hm
      · exact h
    by_cases m1 : m = 1
    · left; exact ⟨j, by rw [m1, mul_one]⟩
    by_cases m2 : m = 2
    · right; left; exact ⟨j, by rw [m2, mul_comm]⟩
    right; right
    have hm3 : 3 ≤ m := by omega
    have hm10 : m % 10 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
    have red : (∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)) →
        ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((10 ^ j * m) ^ k) := by
      rintro ⟨k, hk, h7⟩
      refine ⟨k, hk, ?_⟩
      rw [mul_pow, ← pow_mul]
      exact (dz _ _ (by positivity)).mpr h7
    exact red (normalized h1 h2 m hm3 hm10)
  rcases a_spec n with ⟨hP, ha⟩ | ⟨k, ha, hk7, hkmin⟩
  · have hpow := (exceptional_iff hn).mp ha
    refine ⟨by rw [ha]; norm_num, ⟨fun _ => hpow, fun _ => ha⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [ha] at h; norm_num at h
    · obtain ⟨j, rfl⟩ := h
      exact absurd ⟨15, F2b j⟩ hP
  · have hnp : ¬ ∃ j : ℕ, n = 10 ^ j := by
      rintro ⟨j, rfl⟩
      exact F1 j k hk7
    have hcase : (k = 15 ∧ ∃ j : ℕ, n = 2 * 10 ^ j) ∨ (k ≤ 14 ∧ ¬ ∃ j : ℕ, n = 2 * 10 ^ j) := by
      rcases key with h | ⟨j, rfl⟩ | ⟨k', hk', h⟩
      · exact absurd h hnp
      · left
        refine ⟨?_, j, rfl⟩
        have h1' : ¬ k < 15 := fun hlt => F2a j k hlt hk7
        have h2' : ¬ 15 < k := fun hlt => hkmin 15 hlt (F2b j)
        omega
      · right
        have hkk : k ≤ k' := by
          by_contra hc
          exact hkmin k' (by omega) h
        refine ⟨by omega, ?_⟩
        rintro ⟨j, rfl⟩
        exact F2a j k' (by omega) h
    rcases hcase with ⟨hk15, hj⟩ | ⟨hk14, hnj⟩
    · refine ⟨by rw [ha, hk15]; norm_num, ⟨fun h => ?_, fun h => absurd h hnp⟩,
        ⟨fun _ => hj, fun _ => by rw [ha, hk15]; norm_num⟩⟩
      rw [ha] at h; omega
    · refine ⟨by rw [ha]; omega, ⟨fun h => ?_, fun h => absurd h hnp⟩,
        ⟨fun h => ?_, fun h => absurd h hnj⟩⟩
      · rw [ha] at h; omega
      · rw [ha] at h; omega

end OMA.R_oeis_a391205_R2
