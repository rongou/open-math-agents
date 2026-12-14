-- Credit: @MBimrose
import OMAStatements.S_erdos_271

/-!
# Erdős 271: the Odlyzko–Stanley growth dichotomy — reduction R2

Target (exactly):  `OMA.S_erdos_271.main`.
The literature (Odlyzko–Stanley 1978, Moy 2011, Rolnick–Venkataramana 2014) says that a Stanley
sequence is expected to be of exactly one of two types:

* Type 1 ("regular", Cantor-like): `a k ≍ k ^ (log₂ 3)`; all known examples are digit sets in
  base 3 (e.g. `n = 1` gives the numbers with no 2 in base 3, `A(3^j)`, `A(2·3^j)`).
* Type 2 ("chaotic"): `a k ≍ k^2 / log k`;

and that no intermediate growth occurs.  Nobody knows the dichotomy; only the upper bound
`a k ≤ ((k-1)(k+2))/2 + n` is known (Moy 2011; explicit form by van Doorn–Sothanaphan).

This file is a *reduction* of the target to two open bounds, `H1` (the conjectured upper bound
`a k = O(k^2 / log k)`, a logarithmic gain over Moy's `k^2/2`) and `H2` (a sequence that is not
of Type 1 grows at least like `k^2 / log k` for `n ≥ 2`).

It has no gaps.  Everything else is proved here, in particular the whole base case `n = 1`, from
the digit structure: the Stanley sequence of `1` is the ternary Cantor set, and its `k`-th element
is squeezed between `3^j` and `3^(j+1)` when `2^j ≤ k < 2^(j+1)`, so it grows like
`k^(log_2 3)` (`cantorSeq_growth`), and the sequence is unique (`isStanleySeq_unique`).
-/

namespace OMA.R_erdos_271_R2

open Filter Asymptotics
open OMA.S_erdos_271

/-! ### The ternary Cantor set -/

/-- `InCantor x`: every base-3 digit of `x` is `0` or `1`.  (Private helper: it is data for the
proved base case, not part of the reduction's statement.) -/
private def InCantor (x : ℕ) : Prop := (Nat.digits 3 x).all (fun d => d ≤ 1) = true

private instance : DecidablePred InCantor := fun x => by unfold InCantor; infer_instance

/-- The `k`-th element of the ternary Cantor set. -/
private noncomputable def cantorSeq (k : ℕ) : ℕ := Nat.nth InCantor k

/-! ### The proved base case `n = 1` (digit recursion, AP-freeness, greedy completeness) -/

lemma cantor_iff (x : ℕ) : InCantor x ↔ x = 0 ∨ (x % 3 ≤ 1 ∧ InCantor (x / 3)) := by
  unfold InCantor
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp
  · rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 3) hx]
    have hx0 : x ≠ 0 := by omega
    simp [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, hx0]

lemma cantor_mod_le (x : ℕ) (h : InCantor x) : x % 3 ≤ 1 := by
  rcases (cantor_iff x).mp h with rfl | ⟨h1, _⟩
  · simp
  · exact h1

lemma cantor_div (x : ℕ) (h : InCantor x) : InCantor (x / 3) := by
  rcases (cantor_iff x).mp h with rfl | ⟨_, h2⟩
  · simp [InCantor]
  · exact h2

lemma cantor_zero : InCantor 0 := by simp [InCantor]

lemma cantor_mul3 (x : ℕ) (h : InCantor x) : InCantor (3 * x) := by
  rw [cantor_iff]
  rcases Nat.eq_zero_or_pos x with hx | hx
  · left; omega
  · right
    have h1 : 3 * x / 3 = x := by omega
    refine ⟨by omega, ?_⟩
    rwa [h1]

lemma cantor_mul3_add_one (x : ℕ) (h : InCantor x) : InCantor (3 * x + 1) := by
  rw [cantor_iff]
  right
  have h1 : (3 * x + 1) / 3 = x := by omega
  refine ⟨by omega, ?_⟩
  rwa [h1]

/-! ### modular test -/

example (x z y : ℕ) (hx : x % 3 = 0) (hz : z % 3 = 1) (hy : y % 3 ≤ 1) (heq : x + z = 2 * y) : False := by
  omega

example (x z y : ℕ) (hx : x % 3 = 0) (hz : z % 3 = 0) (hy : y % 3 ≤ 1) (heq : x + z = 2 * y) : y % 3 = 0 := by
  omega

example (x z y : ℕ) (hx : x % 3 = 1) (hz : z % 3 = 1) (hy : y % 3 ≤ 1) (heq : x + z = 2 * y) : y % 3 = 1 := by
  omega

example (x z y : ℕ) (hx : x % 3 = 0) (hz : z % 3 = 0) (hy : y % 3 = 0) (heq : x + z = 2 * y) :
    x / 3 + z / 3 = 2 * (y / 3) := by
  omega

example (x z : ℕ) (hx : x % 3 = 0) (hz : z % 3 = 0) (h : 0 < x + z) : x / 3 + z / 3 < x + z := by
  omega

example (x z y : ℕ) (hx : x % 3 = 1) (hz : z % 3 = 1) (hy : y % 3 = 1) (heq : x + z = 2 * y) :
    x / 3 + z / 3 = 2 * (y / 3) := by
  omega

example (x y : ℕ) (hx : x % 3 = 0) (hy : y % 3 = 0) (h : x / 3 = y / 3) : x = y := by
  omega

example (x y : ℕ) (hx : x % 3 = 1) (hy : y % 3 = 1) (h : x / 3 = y / 3) : x = y := by
  omega

/-! ### L3: AP-freeness -/

lemma cantor_ap_aux : ∀ N : ℕ, ∀ x z y : ℕ, x + z = N → InCantor x → InCantor z →
    InCantor y → x + z = 2 * y → x = y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x z y hN hx hz hy heq
    have hxr : x % 3 ≤ 1 := cantor_mod_le x hx
    have hzr : z % 3 ≤ 1 := cantor_mod_le z hz
    have hyr : y % 3 ≤ 1 := cantor_mod_le y hy
    have hx3 : x % 3 = 0 ∨ x % 3 = 1 := by omega
    have hz3 : z % 3 = 0 ∨ z % 3 = 1 := by omega
    rcases hx3 with hx0 | hx1 <;> rcases hz3 with hz0 | hz1
    · -- residues (0,0): divide by 3
      have hy0 : y % 3 = 0 := by omega
      rcases Nat.eq_zero_or_pos (x + z) with h0 | hpos
      · have hx' : x = 0 := by omega
        have hy' : y = 0 := by omega
        omega
      · have hlt : x / 3 + z / 3 < N := by omega
        have hred : x / 3 + z / 3 = 2 * (y / 3) := by omega
        have hxx : InCantor (x / 3) := cantor_div x hx
        have hzz : InCantor (z / 3) := cantor_div z hz
        have hyy : InCantor (y / 3) := cantor_div y hy
        have he : x / 3 = y / 3 :=
          ih (x / 3 + z / 3) hlt (x / 3) (z / 3) (y / 3) rfl hxx hzz hyy hred
        omega
    · -- residues (0,1): impossible modulo 3
      omega
    · -- residues (1,0): impossible modulo 3
      omega
    · -- residues (1,1): divide by 3
      have hy1 : y % 3 = 1 := by omega
      have hlt : x / 3 + z / 3 < N := by omega
      have hred : x / 3 + z / 3 = 2 * (y / 3) := by omega
      have hxx : InCantor (x / 3) := cantor_div x hx
      have hzz : InCantor (z / 3) := cantor_div z hz
      have hyy : InCantor (y / 3) := cantor_div y hy
      have he : x / 3 = y / 3 :=
        ih (x / 3 + z / 3) hlt (x / 3) (z / 3) (y / 3) rfl hxx hzz hyy hred
      omega

lemma cantor_threeAPFree : ThreeAPFree {x : ℕ | InCantor x} := by
  intro x hx y hy z hz heq
  have heq' : x + z = 2 * y := by omega
  exact cantor_ap_aux (x + z) x z y rfl hx hz hy heq'

/-! ### L4: greedy completeness -/

lemma cantor_extend : ∀ m : ℕ, 1 ≤ m → ¬ InCantor m →
    ∃ x y : ℕ, InCantor x ∧ InCantor y ∧ x < y ∧ y < m ∧ x + m = 2 * y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hmc
    have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    -- ¬InCantor m gives ¬InCantor (m/3) whenever m % 3 ≤ 1
    have hnot : m % 3 ≤ 1 → ¬ InCantor (m / 3) := by
      intro hle hq
      exact hmc ((cantor_iff m).mpr (Or.inr ⟨hle, hq⟩))
    rcases hm3 with h0 | h1 | h2
    · -- m = 3q, m >= 3, q >= 1, q not in C
      have hmq : ¬ InCantor (m / 3) := hnot (by omega)
      have hqpos : 1 ≤ m / 3 := by omega
      have hqlt : m / 3 < m := by omega
      obtain ⟨x', y', hx', hy', hxy, hyq, heq⟩ := ih (m / 3) hqlt hqpos hmq
      refine ⟨3 * x', 3 * y', cantor_mul3 x' hx', cantor_mul3 y' hy', by omega,
        by omega, by omega⟩
    · -- m = 3q + 1, q >= 1 (m = 1 would be in C)
      have hm1 : m ≠ 1 := by
        intro h
        subst h
        exact hmc (by decide)
      have hmq : ¬ InCantor (m / 3) := hnot (by omega)
      have hqpos : 1 ≤ m / 3 := by omega
      have hqlt : m / 3 < m := by omega
      obtain ⟨x', y', hx', hy', hxy, hyq, heq⟩ := ih (m / 3) hqlt hqpos hmq
      refine ⟨3 * x' + 1, 3 * y' + 1, cantor_mul3_add_one x' hx',
        cantor_mul3_add_one y' hy', by omega, by omega, by omega⟩
    · -- m = 3q + 2
      have hmq : m = 3 * (m / 3) + 2 := by omega
      rcases Nat.eq_zero_or_pos (m / 3) with hq0 | hqpos
      · -- m = 2
        have hm2 : m = 2 := by omega
        exact ⟨0, 1, cantor_zero, by decide, by omega, by omega, by omega⟩
      · rcases Decidable.em (InCantor (m / 3)) with hqC | hqC
        · -- q in C: x = 3q, y = 3q + 1
          exact ⟨3 * (m / 3), 3 * (m / 3) + 1, cantor_mul3 _ hqC,
            cantor_mul3_add_one _ hqC, by omega, by omega, by omega⟩
        · -- q not in C: scale the induction hypothesis from q
          have hqlt : m / 3 < m := by omega
          obtain ⟨x', y', hx', hy', hxy, hyq, heq⟩ := ih (m / 3) hqlt hqpos hqC
          exact ⟨3 * x', 3 * y' + 1, cantor_mul3 x' hx', cantor_mul3_add_one y' hy',
            by omega, by omega, by omega⟩


/-- L5: the Cantor set is infinite.  (Proved by the lead: the powers `3^j` are all in it.) -/
lemma cantor_infinite : {x : ℕ | InCantor x}.Infinite := by
  have hpow : ∀ j : ℕ, InCantor (3 ^ j) := by
    intro j
    induction j with
    | zero => simpa using (cantor_mul3_add_one 0 cantor_zero)
    | succ j ih => rw [pow_succ']; exact cantor_mul3 _ ih
  refine Set.Infinite.mono (Set.range_subset_iff.mpr hpow) ?_
  exact Set.infinite_range_of_injective (fun a b h => Nat.pow_right_injective (by norm_num) h)

/-- L6: the set is strictly increasing along `cantorSeq`.  (Proved by the lead: `Nat.nth` of an
infinite set is strictly monotone.) -/
lemma cantorSeq_strictMono : StrictMono cantorSeq :=
  Nat.nth_strictMono (p := InCantor) cantor_infinite

lemma cantorSeq_zero : cantorSeq 0 = 0 := by
  change Nat.nth InCantor 0 = 0
  simp [cantor_zero]

lemma cantorSeq_one : cantorSeq 1 = 1 := by
  have hc : Nat.count InCantor 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ InCantor 0, Nat.count_zero]
    simp [cantor_zero]
  change Nat.nth InCantor 1 = 1
  rw [show (1 : ℕ) = Nat.count InCantor 1 from hc.symm]
  exact Nat.nth_count (p := InCantor) (by decide : InCantor 1)

lemma cantor_mem_range {x : ℕ} (hx : InCantor x) : ∃ j, cantorSeq j = x := by
  have hr : Set.range cantorSeq = {x : ℕ | InCantor x} :=
    Nat.range_nth_of_infinite cantor_infinite
  exact (Set.ext_iff.mp hr x).mpr hx

lemma cantor_image_Iic (k : ℕ) :
    cantorSeq '' Set.Iic k = {x : ℕ | InCantor x} ∩ Set.Iic (cantorSeq k) := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.nth_mem_of_infinite cantor_infinite j, cantorSeq_strictMono.monotone hj⟩
  · rintro ⟨hx, hle⟩
    obtain ⟨j, hj⟩ := cantor_mem_range hx
    refine ⟨j, Set.mem_Iic.mpr ?_, hj⟩
    rw [← cantorSeq_strictMono.le_iff_le, hj]
    exact hle

lemma cantorSeq_image_le {z : ℕ} (hz : InCantor z) {k : ℕ} (hk : z < cantorSeq (k + 1)) :
    z ∈ cantorSeq '' Set.Iic k := by
  rw [cantor_image_Iic]
  refine ⟨hz, ?_⟩
  obtain ⟨j, hj⟩ := cantor_mem_range hz
  have hlt : j < k + 1 := by
    have h' : cantorSeq j < cantorSeq (k + 1) := by rw [hj]; exact hk
    exact cantorSeq_strictMono.lt_iff_lt.mp h'
  rw [← hj]
  exact cantorSeq_strictMono.monotone (by omega)

/-- L7: the greedy sequence of `n = 1` is the ternary Cantor set.  (Proved by the lead: the
one-term extension lemma `cantor_extend` supplies, for every `m` strictly between two terms, a
three-term progression inside the prefix, which is exactly the greedy minimality clause.) -/
theorem isStanleySeq_one : IsStanleySeq 1 cantorSeq := by
  refine ⟨cantorSeq_zero, cantorSeq_one, cantorSeq_strictMono, ?_⟩
  intro k hk
  constructor
  · have hsub : cantorSeq '' Set.Iic (k + 1) ⊆ {x : ℕ | InCantor x} := by
      rintro x ⟨j, -, rfl⟩
      exact Nat.nth_mem_of_infinite cantor_infinite j
    intro a ha b hb c hc heq
    exact cantor_threeAPFree (hsub ha) (hsub hb) (hsub hc) heq
  · intro m hkm hmlt hfree
    have hm1 : 1 ≤ m := by
      have h0 : cantorSeq 0 ≤ cantorSeq k := cantorSeq_strictMono.monotone (Nat.zero_le k)
      rw [cantorSeq_zero] at h0
      omega
    have hm_notC : ¬ InCantor m := by
      intro hmC
      have h2 := cantorSeq_image_le hmC hmlt
      rw [cantor_image_Iic] at h2
      have h2' : m ≤ cantorSeq k := h2.2
      omega
    obtain ⟨x, y, hxC, hyC, hxy, hym, hxm⟩ := cantor_extend m hm1 hm_notC
    have hx' : x ∈ insert m (cantorSeq '' Set.Iic k) := by
      rw [Set.mem_insert_iff]
      exact Or.inr (cantorSeq_image_le hxC (by omega))
    have hy' : y ∈ insert m (cantorSeq '' Set.Iic k) := by
      rw [Set.mem_insert_iff]
      exact Or.inr (cantorSeq_image_le hyC (by omega))
    have hm' : m ∈ insert m (cantorSeq '' Set.Iic k) := Set.mem_insert_iff.mpr (Or.inl rfl)
    have heq : x + m = y + y := by omega
    exact absurd (hfree hx' hy' hm' heq) (by omega)

/-! ### Growth of the base case -/

/-- L8: counting recursion of the Cantor set.  (Proved by the lead.) -/
lemma cantor_three_mul_iff (N : ℕ) : InCantor (3 * N) ↔ InCantor N := by
  rw [cantor_iff (3 * N)]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [cantor_zero]
  · have h1 : (3 * N) % 3 = 0 := by omega
    have h2 : 3 * N / 3 = N := by omega
    rw [h1, h2]
    constructor
    · rintro (h | ⟨-, h⟩)
      · omega
      · exact h
    · intro h; exact Or.inr ⟨by norm_num, h⟩

lemma cantor_three_mul_add_one_iff (N : ℕ) : InCantor (3 * N + 1) ↔ InCantor N := by
  rw [cantor_iff (3 * N + 1)]
  have h1 : (3 * N + 1) % 3 = 1 := by omega
  have h2 : (3 * N + 1) / 3 = N := by omega
  rw [h1, h2]
  constructor
  · rintro (h | ⟨-, h⟩)
    · omega
    · exact h
  · intro h; exact Or.inr ⟨by norm_num, h⟩

lemma cantor_three_mul_add_two (N : ℕ) : ¬ InCantor (3 * N + 2) := by
  rw [cantor_iff (3 * N + 2)]
  have h1 : (3 * N + 2) % 3 = 2 := by omega
  rw [h1]
  rintro (h | ⟨h4, -⟩)
  · omega
  · omega

lemma count_mul_three (N : ℕ) : Nat.count InCantor (3 * N) = 2 * Nat.count InCantor N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e0 : InCantor (3 * n) ↔ InCantor n := cantor_three_mul_iff n
    have e1 : InCantor (3 * n + 1) ↔ InCantor n := cantor_three_mul_add_one_iff n
    have e2 : ¬ InCantor (3 * n + 2) := cantor_three_mul_add_two n
    have hcs : Nat.count InCantor (n + 1) = Nat.count InCantor n + (if InCantor n then 1 else 0) :=
      Nat.count_succ InCantor n
    rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, Nat.count_succ,
      show 3 * n + 2 = (3 * n + 1) + 1 by omega, Nat.count_succ,
      show 3 * n + 1 = 3 * n + 1 by rfl, Nat.count_succ,
      if_neg e2]
    rw [ih, hcs]
    simp only [e0, e1]
    omega

lemma cantor_count_three_pow (j : ℕ) : Nat.count InCantor (3 ^ j) = 2 ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ InCantor 0,
      Nat.count_zero]
    simp [cantor_zero]
  | succ j ih =>
    rw [pow_succ', count_mul_three, ih]
    ring

/-- L9: squeeze: `3^j ≤ cantorSeq k < 3^(j+1)` when `2^j ≤ k < 2^(j+1)`.
(Proved by the lead from the counting recursion and the Galois connection `count ⊣ nth`.) -/
lemma cantorSeq_squeeze {j k : ℕ} (h1 : 2 ^ j ≤ k) (h2 : k < 2 ^ (j + 1)) :
    3 ^ j ≤ cantorSeq k ∧ cantorSeq k < 3 ^ (j + 1) := by
  have hc : Nat.count InCantor (3 ^ j) = 2 ^ j := cantor_count_three_pow j
  have hc2 : Nat.count InCantor (3 ^ (j + 1)) = 2 ^ (j + 1) := cantor_count_three_pow (j + 1)
  constructor
  · have h2' : Nat.count InCantor (3 ^ j) ≤ k := by rw [hc]; exact h1
    exact (Nat.gc_count_nth (p := InCantor) cantor_infinite).le_iff_le (a := 3 ^ j) (b := k)
      |>.mp h2'
  · have h1' : k < Nat.count InCantor (3 ^ (j + 1)) := by rw [hc2]; exact h2
    exact Nat.nth_lt_of_lt_count h1'

lemma rpow_logb_three : (2 : ℝ) ^ Real.logb 2 3 = 3 := by
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- `(2^m)^logb 2 3 = 3^m`: the integer-indexed form of `2^logb 2 3 = 3`. -/
lemma rpow_logb_pow (m : ℕ) : ((2 : ℝ) ^ m) ^ Real.logb 2 3 = (3 : ℝ) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_logb_three, Real.rpow_natCast]

/-- L10: the base case has Type 1 growth.  (Proved by the lead from the squeeze `L9` and the
identity `(2^j)^logb 2 3 = 3^j`.) -/
theorem cantorSeq_growth :
    (fun k : ℕ => (cantorSeq k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
  set L : ℝ := Real.logb 2 3 with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3)
  have hpow : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ L = (3 : ℝ) ^ m := by
    intro m
    rw [hL]
    exact rpow_logb_pow m
  have h2L : (2 : ℝ) ^ L = 3 := by rw [hL]; exact rpow_logb_three
  have key : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ L ≤ 3 * (cantorSeq k : ℝ) ∧ (cantorSeq k : ℝ) ≤ 3 * (k : ℝ) ^ L := by
    intro k hk
    have hp1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hp2 : k < 2 ^ (Nat.log 2 k + 1) := by
      have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
      simpa [Nat.succ_eq_add_one] using h
    obtain ⟨hs1, hs2⟩ := cantorSeq_squeeze hp1 hp2
    have hr1 : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hp1
    have hr2 : (k : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) := by exact_mod_cast hp2.le
    have hs1' : ((3 : ℝ) ^ Nat.log 2 k) ≤ (cantorSeq k : ℝ) := by exact_mod_cast hs1
    have hs2' : (cantorSeq k : ℝ) ≤ ((3 : ℝ) ^ (Nat.log 2 k + 1)) := by exact_mod_cast hs2.le
    have hnd : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hatop : (0 : ℝ) ≤ (cantorSeq k : ℝ) := by positivity
    have h3j : (0 : ℝ) ≤ (3 : ℝ) ^ Nat.log 2 k := by positivity
    constructor
    · calc (k : ℝ) ^ L ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ L :=
            Real.rpow_le_rpow hnd hr2 hLpos.le
        _ = ((2 : ℝ) ^ Nat.log 2 k * 2) ^ L := by rw [pow_succ]
        _ = ((2 : ℝ) ^ Nat.log 2 k) ^ L * (2 : ℝ) ^ L :=
            Real.mul_rpow (by positivity) (by norm_num)
        _ = (3 : ℝ) ^ Nat.log 2 k * 3 := by rw [hpow, h2L]
        _ = 3 * (3 : ℝ) ^ Nat.log 2 k := by ring
        _ ≤ 3 * (cantorSeq k : ℝ) := by linarith
    · calc (cantorSeq k : ℝ) ≤ ((3 : ℝ) ^ (Nat.log 2 k + 1)) := hs2'
        _ = 3 * (3 : ℝ) ^ Nat.log 2 k := by rw [pow_succ]; ring
        _ = 3 * (((2 : ℝ) ^ Nat.log 2 k) ^ L) := by rw [hpow]
        _ ≤ 3 * (k : ℝ) ^ L := by
            have := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^Nat.log 2 k) hr1 hLpos.le
            linarith
  have hfac : ∀ᶠ k : ℕ in atTop,
      ‖(cantorSeq k : ℝ)‖ ≤ 3 * ‖(k : ℝ) ^ L‖ ∧
      ‖(k : ℝ) ^ L‖ ≤ 3 * ‖(cantorSeq k : ℝ)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h := key k hk
    have ha : (0 : ℝ) ≤ (cantorSeq k : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ (k : ℝ) ^ L := Real.rpow_nonneg (by positivity) L
    simp only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact ⟨h.2, h.1⟩
  constructor
  · exact IsBigO.of_bound 3 (hfac.mono fun k h => h.1)
  · exact IsBigO.of_bound 3 (hfac.mono fun k h => h.2)

/-! ### The two open bounds (the Odlyzko–Stanley dichotomy, split as in the literature) -/

/-- H1: universal upper bound — every Stanley sequence grows at most like `k^2 / log k`.
(The conjectured logarithmic gain over the known `a k ≤ k^2/2 + O(k)` of Moy 2011.) -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), IsStanleySeq n a →
    (fun k : ℕ => (a k : ℝ)) =O[atTop] fun k : ℕ => (k : ℝ) ^ 2 / Real.log k

/-- H2: Type 2 lower bound, for `n ≥ 2` (the case `n = 1` is proved below, so it is deliberately
excluded here) — a Stanley sequence which is not of Type 1 grows at least like `k^2 / log k`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), IsStanleySeq n a → 2 ≤ n →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

/-- Uniqueness of the greedy sequence: the two minimality clauses pin every term.  (Proved by the
lead: at the first index where the two sequences differ, the smaller value lies in the other
sequence's gap, so the other minimality clause forbids inserting it — contradicting the
AP-freeness clause of the first sequence.) -/
lemma isStanleySeq_unique {n : ℕ} {a b : ℕ → ℕ} (ha : IsStanleySeq n a)
    (hb : IsStanleySeq n b) : a = b := by
  obtain ⟨ha0, ha1, hamono, hrest⟩ := ha
  obtain ⟨hb0, hb1, hbmono, hbrest⟩ := hb
  have haap : ∀ k, 1 ≤ k → ThreeAPFree (a '' Set.Iic (k + 1)) := fun k hk => (hrest k hk).1
  have hbap : ∀ k, 1 ≤ k → ThreeAPFree (b '' Set.Iic (k + 1)) := fun k hk => (hbrest k hk).1
  have hamin : ∀ (k m : ℕ), 1 ≤ k → a k < m → m < a (k + 1) →
      ¬ ThreeAPFree (insert m (a '' Set.Iic k)) :=
    fun k m hk h1 h2 => (hrest k hk).2 m h1 h2
  have hbmin : ∀ (k m : ℕ), 1 ≤ k → b k < m → m < b (k + 1) →
      ¬ ThreeAPFree (insert m (b '' Set.Iic k)) :=
    fun k m hk h1 h2 => (hbrest k hk).2 m h1 h2
  have hins : ∀ (f : ℕ → ℕ), StrictMono f → ∀ j : ℕ,
      insert (f (j + 1)) (f '' Set.Iic j) = f '' Set.Iic (j + 1) := by
    intro f hf j
    ext x
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_Iic]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨j + 1, le_refl _, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (j + 1) with h' | h'
      · exact Or.inr ⟨i, by omega, rfl⟩
      · refine Or.inl ?_
        have : i = j + 1 := by omega
        rw [this]
  funext k
  have key : ∀ k, a k = b k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [ha0, hb0]
      · rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
        · subst hk1; rw [ha1, hb1]
        · have hkk : k - 1 + 1 = k := by omega
          have hj : 1 ≤ k - 1 := by omega
          have hagree : ∀ i, i ≤ k - 1 → a i = b i := fun i hi => ih i (by omega)
          have himg : a '' Set.Iic (k - 1) = b '' Set.Iic (k - 1) := by
            ext x
            constructor
            · rintro ⟨i, hi, rfl⟩
              exact ⟨i, hi, (hagree i hi).symm⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨i, hi, hagree i hi⟩
          have hap : ThreeAPFree (a '' Set.Iic k) := by
            have h := haap (k - 1) hj
            rwa [hkk] at h
          have hbp : ThreeAPFree (b '' Set.Iic k) := by
            have h := hbap (k - 1) hj
            rwa [hkk] at h
          rcases lt_trichotomy (a k) (b k) with hlt | heq | hgt
          · exfalso
            have h1 : b (k - 1) < a k := by
              have h' : b (k - 1) = a (k - 1) := (hagree (k - 1) le_rfl).symm
              have h2 : a (k - 1) < a k := hamono (by omega)
              omega
            have h2 : a k < b ((k - 1) + 1) := by rw [hkk]; exact hlt
            have hcontra := hbmin (k - 1) (a k) hj h1 h2
            have e : insert (a k) (a '' Set.Iic (k - 1)) = a '' Set.Iic k := by
              have h := hins a hamono (k - 1)
              rwa [hkk] at h
            rw [← himg, e] at hcontra
            exact hcontra hap
          · exact heq
          · exfalso
            have h1 : a (k - 1) < b k := by
              have h' : a (k - 1) = b (k - 1) := hagree (k - 1) le_rfl
              have h2 : b (k - 1) < b k := hbmono (by omega)
              omega
            have h2 : b k < a ((k - 1) + 1) := by rw [hkk]; exact hgt
            have hcontra := hamin (k - 1) (b k) hj h1 h2
            have e : insert (b k) (b '' Set.Iic (k - 1)) = b '' Set.Iic k := by
              have h := hins b hbmono (k - 1)
              rwa [hkk] at h
            rw [himg, e] at hcontra
            exact hcontra hbp
  exact key k

/-- The `n = 1` case of the target: the greedy sequence of `1` is the ternary Cantor set, which is
of Type 1.  (Needs: `isStanleySeq_unique`, `isStanleySeq_one`, `cantorSeq_growth`.) -/
theorem one_case (a : ℕ → ℕ) (ha : IsStanleySeq 1 a) :
    (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
  have h : a = cantorSeq := isStanleySeq_unique ha isStanleySeq_one
  rw [h]
  exact cantorSeq_growth

/-- The dichotomy follows from the two bounds, the case `n = 1` being proved outright. -/
theorem main_of_bounds (h1 : H1) (h2 : H2) : type_of% @OMA.S_erdos_271.main := by
  intro n hn a ha
  rcases Nat.eq_or_lt_of_le hn with h1n | h1n
  · subst h1n
    exact Or.inl (one_case a ha)
  · by_cases hA : (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3
    · exact Or.inl hA
    · exact Or.inr ⟨h1 n a ha, h2 n a ha (by omega) hA⟩

/-- The reduction: the dichotomy follows from `H1` and `H2`; the case `n = 1` is proved outright
above (the Stanley sequence of `1` is the ternary Cantor set, of Type 1). -/
theorem main : H1 → H2 → type_of% @OMA.S_erdos_271.main := main_of_bounds

end OMA.R_erdos_271_R2
