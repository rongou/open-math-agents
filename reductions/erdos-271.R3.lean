-- Credit: @MBimrose
import OMAStatements.S_erdos_271

/-!
# Erdős 271: the Odlyzko–Stanley growth dichotomy — reduction R3

Target (exactly):  `OMA.S_erdos_271.main`.
The literature (Odlyzko–Stanley 1978, Moy 2011, Rolnick–Venkataramana 2014) says that a Stanley
sequence is expected to be of exactly one of two types:

* Type 1 ("regular", Cantor-like): `a k ≍ k ^ (log₂ 3)`; all known examples are digit sets in
  base 3 (e.g. `n = 1` gives the numbers with no 2 in base 3, `A(3^j)`, `A(2·3^j)`).
* Type 2 ("chaotic"): `a k ≍ k^2 / log k`;

and that no intermediate growth occurs.  Nobody knows the dichotomy; only the upper bound
`a k ≤ ((k-1)(k+2))/2 + n` is known (Moy 2011; explicit form by van Doorn–Sothanaphan).

This file reduces the target to two open bounds, `H1` (the conjectured upper bound
`a k = O(k^2 / log k)`, a logarithmic gain over Moy's `k^2/2`) and `H2` (a sequence that is not
of Type 1 grows at least like `k^2 / log k`).  Both bounds are only required for `n ≥ 3`: the
two smallest cases are proved outright here.

The cases `n = 1` and `n = 2` are the two regular sequences known explicitly: the Stanley
sequence of `1` is the ternary Cantor set `C` (numbers with no digit 2), and the Stanley
sequence of `2` is `3·C ∪ (3·C + 2)` (`0,2,3,5,9,11,12,14,…`).  In both cases the `k`-th element
is squeezed between `3^j` and `3^(j+1)` for `2^j ≤ k < 2^(j+1)`, so it grows like
`k ^ (log_2 3)`, i.e. it is of Type 1 — and since the greedy sequence is unique for a given
`n`, every Stanley sequence of `1` or `2` is of Type 1.

It has no gaps: apart from the two hypotheses, everything is proved here.
-/

namespace OMA.R_erdos_271_R3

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

private lemma cantor_iff (x : ℕ) : InCantor x ↔ x = 0 ∨ (x % 3 ≤ 1 ∧ InCantor (x / 3)) := by
  unfold InCantor
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx; simp
  · rw [Nat.digits_of_two_le_of_pos (by norm_num : 2 ≤ 3) hx]
    have hx0 : x ≠ 0 := by omega
    simp [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, hx0]

private lemma cantor_mod_le (x : ℕ) (h : InCantor x) : x % 3 ≤ 1 := by
  rcases (cantor_iff x).mp h with rfl | ⟨h1, _⟩
  · simp
  · exact h1

private lemma cantor_div (x : ℕ) (h : InCantor x) : InCantor (x / 3) := by
  rcases (cantor_iff x).mp h with rfl | ⟨_, h2⟩
  · simp [InCantor]
  · exact h2

private lemma cantor_zero : InCantor 0 := by simp [InCantor]

private lemma cantor_mul3 (x : ℕ) (h : InCantor x) : InCantor (3 * x) := by
  rw [cantor_iff]
  rcases Nat.eq_zero_or_pos x with hx | hx
  · left; omega
  · right
    have h1 : 3 * x / 3 = x := by omega
    refine ⟨by omega, ?_⟩
    rwa [h1]

private lemma cantor_mul3_add_one (x : ℕ) (h : InCantor x) : InCantor (3 * x + 1) := by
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

private lemma cantor_ap_aux : ∀ N : ℕ, ∀ x z y : ℕ, x + z = N → InCantor x → InCantor z →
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

private lemma cantor_threeAPFree : ThreeAPFree {x : ℕ | InCantor x} := by
  intro x hx y hy z hz heq
  have heq' : x + z = 2 * y := by omega
  exact cantor_ap_aux (x + z) x z y rfl hx hz hy heq'

/-! ### L4: greedy completeness -/

private lemma cantor_extend : ∀ m : ℕ, 1 ≤ m → ¬ InCantor m →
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
private lemma cantor_infinite : {x : ℕ | InCantor x}.Infinite := by
  have hpow : ∀ j : ℕ, InCantor (3 ^ j) := by
    intro j
    induction j with
    | zero => simpa using (cantor_mul3_add_one 0 cantor_zero)
    | succ j ih => rw [pow_succ']; exact cantor_mul3 _ ih
  refine Set.Infinite.mono (Set.range_subset_iff.mpr hpow) ?_
  exact Set.infinite_range_of_injective (fun a b h => Nat.pow_right_injective (by norm_num) h)

/-- L6: the set is strictly increasing along `cantorSeq`.  (Proved by the lead: `Nat.nth` of an
infinite set is strictly monotone.) -/
private lemma cantorSeq_strictMono : StrictMono cantorSeq :=
  Nat.nth_strictMono (p := InCantor) cantor_infinite

private lemma cantorSeq_zero : cantorSeq 0 = 0 := by
  change Nat.nth InCantor 0 = 0
  simp [cantor_zero]

private lemma cantorSeq_one : cantorSeq 1 = 1 := by
  have hc : Nat.count InCantor 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ InCantor 0, Nat.count_zero]
    simp [cantor_zero]
  change Nat.nth InCantor 1 = 1
  rw [show (1 : ℕ) = Nat.count InCantor 1 from hc.symm]
  exact Nat.nth_count (p := InCantor) (by decide : InCantor 1)

private lemma cantor_mem_range {x : ℕ} (hx : InCantor x) : ∃ j, cantorSeq j = x := by
  have hr : Set.range cantorSeq = {x : ℕ | InCantor x} :=
    Nat.range_nth_of_infinite cantor_infinite
  exact (Set.ext_iff.mp hr x).mpr hx

private lemma cantor_image_Iic (k : ℕ) :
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

private lemma cantorSeq_image_le {z : ℕ} (hz : InCantor z) {k : ℕ} (hk : z < cantorSeq (k + 1)) :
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
private theorem isStanleySeq_one : IsStanleySeq 1 cantorSeq := by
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
private lemma cantor_three_mul_iff (N : ℕ) : InCantor (3 * N) ↔ InCantor N := by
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

private lemma cantor_three_mul_add_one_iff (N : ℕ) : InCantor (3 * N + 1) ↔ InCantor N := by
  rw [cantor_iff (3 * N + 1)]
  have h1 : (3 * N + 1) % 3 = 1 := by omega
  have h2 : (3 * N + 1) / 3 = N := by omega
  rw [h1, h2]
  constructor
  · rintro (h | ⟨-, h⟩)
    · omega
    · exact h
  · intro h; exact Or.inr ⟨by norm_num, h⟩

private lemma cantor_three_mul_add_two (N : ℕ) : ¬ InCantor (3 * N + 2) := by
  rw [cantor_iff (3 * N + 2)]
  have h1 : (3 * N + 2) % 3 = 2 := by omega
  rw [h1]
  rintro (h | ⟨h4, -⟩)
  · omega
  · omega

private lemma count_mul_three (N : ℕ) : Nat.count InCantor (3 * N) = 2 * Nat.count InCantor N := by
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

private lemma cantor_count_three_pow (j : ℕ) : Nat.count InCantor (3 ^ j) = 2 ^ j := by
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
private lemma cantorSeq_squeeze {j k : ℕ} (h1 : 2 ^ j ≤ k) (h2 : k < 2 ^ (j + 1)) :
    3 ^ j ≤ cantorSeq k ∧ cantorSeq k < 3 ^ (j + 1) := by
  have hc : Nat.count InCantor (3 ^ j) = 2 ^ j := cantor_count_three_pow j
  have hc2 : Nat.count InCantor (3 ^ (j + 1)) = 2 ^ (j + 1) := cantor_count_three_pow (j + 1)
  constructor
  · have h2' : Nat.count InCantor (3 ^ j) ≤ k := by rw [hc]; exact h1
    exact (Nat.gc_count_nth (p := InCantor) cantor_infinite).le_iff_le (a := 3 ^ j) (b := k)
      |>.mp h2'
  · have h1' : k < Nat.count InCantor (3 ^ (j + 1)) := by rw [hc2]; exact h2
    exact Nat.nth_lt_of_lt_count h1'

private lemma rpow_logb_three : (2 : ℝ) ^ Real.logb 2 3 = 3 := by
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- `(2^m)^logb 2 3 = 3^m`: the integer-indexed form of `2^logb 2 3 = 3`. -/
private lemma rpow_logb_pow (m : ℕ) : ((2 : ℝ) ^ m) ^ Real.logb 2 3 = (3 : ℝ) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_logb_three, Real.rpow_natCast]

/-- L10: the base case has Type 1 growth.  (Proved by the lead from the squeeze `L9` and the
identity `(2^j)^logb 2 3 = 3^j`.) -/
private theorem cantorSeq_growth :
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

/-! ### The `n = 2` set `3·C ∪ (3·C + 2)` -/

/-- `InTwo x`: the last ternary digit of `x` is `0` or `2` and `x / 3` lies in the Cantor set;
this is the set `3·C ∪ (3·C + 2)` below, i.e. the greedy Stanley set `A(2)`. -/
private def InTwo (x : ℕ) : Prop := x % 3 ≠ 1 ∧ InCantor (x / 3)

private instance : DecidablePred InTwo := fun x => by unfold InTwo; infer_instance

/-- The `k`-th element of `A(2) = 3·C ∪ (3·C + 2)`. -/
private noncomputable def twoSeq (k : ℕ) : ℕ := Nat.nth InTwo k

/-- Sanity check: the definition agrees with the greedy sequence `0,2,3,5,9,11,12,14,27,29,…`
(`1,4,6,7,8 ∉ S₂`, while `0,2,3,5,9 ∈ S₂`). -/
example : InTwo 0 ∧ InTwo 2 ∧ InTwo 3 ∧ InTwo 5 ∧ InTwo 9 ∧ InTwo 11 ∧ InTwo 12 ∧ InTwo 14 ∧
    ¬ InTwo 1 ∧ ¬ InTwo 4 ∧ ¬ InTwo 6 ∧ ¬ InTwo 7 ∧ ¬ InTwo 8 ∧ ¬ InTwo 10 ∧ ¬ InTwo 13 := by
  decide

/-! #### Digit recursion -/

private lemma two_three_mul_iff (N : ℕ) : InTwo (3 * N) ↔ InCantor N := by
  unfold InTwo
  have h1 : (3 * N) % 3 = 0 := by omega
  have h2 : 3 * N / 3 = N := by omega
  rw [h1, h2, and_iff_right (by omega)]

private lemma two_three_mul_add_one (N : ℕ) : ¬ InTwo (3 * N + 1) := by
  unfold InTwo
  have h1 : (3 * N + 1) % 3 = 1 := by omega
  rw [h1]
  omega

private lemma two_three_mul_add_two_iff (N : ℕ) : InTwo (3 * N + 2) ↔ InCantor N := by
  unfold InTwo
  have h1 : (3 * N + 2) % 3 = 2 := by omega
  have h2 : (3 * N + 2) / 3 = N := by omega
  rw [h1, h2, and_iff_right (by omega)]

/-- Closure: `3·C ⊆ A(2)`. -/
private lemma two_of_cantor {c : ℕ} (h : InCantor c) : InTwo (3 * c) := (two_three_mul_iff c).mpr h

/-- Closure: `(3·C + 2) ⊆ A(2)`. -/
private lemma two_of_cantor_add_two {c : ℕ} (h : InCantor c) : InTwo (3 * c + 2) :=
  (two_three_mul_add_two_iff c).mpr h

private lemma two_mod {x : ℕ} (h : InTwo x) : x % 3 = 0 ∨ x % 3 = 2 := by
  have h1 := h.1
  omega

private lemma two_div {x : ℕ} (h : InTwo x) : InCantor (x / 3) := h.2

/-! #### L3 for `n = 2`: `A(2)` is free of three-term arithmetic progressions -/

private lemma two_ap_aux {x z y : ℕ} (hx : InTwo x) (hz : InTwo z) (hy : InTwo y)
    (heq : x + z = 2 * y) : x = y := by
  have hy1 : y % 3 ≠ 1 := hy.1
  rcases two_mod hx with hx0 | hx2 <;> rcases two_mod hz with hz0 | hz2
  · -- residues (0,0): the middle term is 0 mod 3, divide everything by 3
    have hy0 : y % 3 = 0 := by omega
    have hx3 : x = 3 * (x / 3) := by omega
    have hy3 : y = 3 * (y / 3) := by omega
    have hred : x / 3 + z / 3 = 2 * (y / 3) := by omega
    have hres := cantor_ap_aux (x / 3 + z / 3) (x / 3) (z / 3) (y / 3) rfl
      (two_div hx) (two_div hz) (two_div hy) hred
    rw [hx3, hy3, hres]
  · -- residues (0,2): impossible modulo 3
    omega
  · -- residues (2,0): impossible modulo 3
    omega
  · -- residues (2,2): the middle term is 2 mod 3, divide everything by 3
    have hy2 : y % 3 = 2 := by omega
    have hx3 : x = 3 * (x / 3) + 2 := by omega
    have hy3 : y = 3 * (y / 3) + 2 := by omega
    have hred : x / 3 + z / 3 = 2 * (y / 3) := by omega
    have hres := cantor_ap_aux (x / 3 + z / 3) (x / 3) (z / 3) (y / 3) rfl
      (two_div hx) (two_div hz) (two_div hy) hred
    rw [hx3, hy3, hres]

private lemma two_threeAPFree : ThreeAPFree {x : ℕ | InTwo x} := by
  intro x hx y hy z hz heq
  have heq' : x + z = 2 * y := by omega
  exact two_ap_aux hx hz hy heq'

/-! #### L4 for `n = 2`: greedy completeness of `A(2)` -/

private lemma two_extend : ∀ m : ℕ, 2 ≤ m → ¬ InTwo m →
    ∃ x y : ℕ, InTwo x ∧ InTwo y ∧ x < y ∧ y < m ∧ x + m = 2 * y := by
  intro m hm2 hmS
  have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hr with h0 | h1 | h2
  · -- `m = 3q` with `q ∉ C`: scale a witness for `q` by 3
    have hm : m = 3 * (m / 3) := by omega
    have hqC : ¬ InCantor (m / 3) := by
      intro hc
      rw [hm] at hmS
      exact hmS ((two_three_mul_iff (m / 3)).mpr hc)
    have hq1 : 1 ≤ m / 3 := by omega
    obtain ⟨a, b, ha, hb, hab, hbq, heq⟩ := cantor_extend (m / 3) hq1 hqC
    exact ⟨3 * a, 3 * b, two_of_cantor ha, two_of_cantor hb, by omega, by omega, by omega⟩
  · -- `m = 3q + 1`: use `q - 1 ∈ C`, or a witness for `q - 1`
    have hm : m = 3 * (m / 3) + 1 := by omega
    by_cases hqc : InCantor (m / 3 - 1)
    · exact ⟨3 * (m / 3 - 1), 3 * (m / 3 - 1) + 2, two_of_cantor hqc,
        two_of_cantor_add_two hqc, by omega, by omega, by omega⟩
    · have hq1 : 1 ≤ m / 3 - 1 := by
        have hne : m / 3 - 1 ≠ 0 := by
          intro hzero
          exact hqc (by rw [hzero]; exact cantor_zero)
        omega
      obtain ⟨a, b, ha, hb, hab, hbq, heq⟩ := cantor_extend (m / 3 - 1) hq1 hqc
      exact ⟨3 * a, 3 * b + 2, two_of_cantor ha, two_of_cantor_add_two hb,
        by omega, by omega, by omega⟩
  · -- `m = 3q + 2` with `q ∉ C`: shift a witness for `q` by 2 after multiplying by 3
    have hm : m = 3 * (m / 3) + 2 := by omega
    have hqC : ¬ InCantor (m / 3) := by
      intro hc
      rw [hm] at hmS
      exact hmS ((two_three_mul_add_two_iff (m / 3)).mpr hc)
    have hq1 : 1 ≤ m / 3 := by
      rcases Nat.eq_zero_or_pos (m / 3) with hq | hq
      · exact absurd (by rw [hm, hq]; decide : InTwo m) hmS
      · exact hq
    obtain ⟨a, b, ha, hb, hab, hbq, heq⟩ := cantor_extend (m / 3) hq1 hqC
    exact ⟨3 * a + 2, 3 * b + 2, two_of_cantor_add_two ha, two_of_cantor_add_two hb,
      by omega, by omega, by omega⟩

/-! #### `twoSeq`, and the greedy conditions for `n = 2` -/

private lemma cantor_pow_mem (j : ℕ) : InCantor (3 ^ j) := by
  induction j with
  | zero => simpa using (cantor_mul3_add_one 0 cantor_zero)
  | succ j ih => rw [pow_succ']; exact cantor_mul3 _ ih

private lemma two_infinite : {x : ℕ | InTwo x}.Infinite := by
  have hpow : ∀ j : ℕ, InTwo (3 ^ (j + 1)) := by
    intro j
    have h : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
    rw [h]
    exact two_of_cantor (cantor_pow_mem j)
  refine Set.Infinite.mono (Set.range_subset_iff.mpr hpow) ?_
  refine Set.infinite_range_of_injective ?_
  intro a b hab
  have h : 3 ^ (a + 1) = 3 ^ (b + 1) := hab
  have h' : a + 1 = b + 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h
  omega

private lemma twoSeq_strictMono : StrictMono twoSeq := Nat.nth_strictMono (p := InTwo) two_infinite

private lemma twoSeq_zero : twoSeq 0 = 0 := Nat.nth_zero_of_zero (p := InTwo) (by decide)

private lemma twoSeq_one : twoSeq 1 = 2 := by
  have hc : Nat.count InTwo 2 = 1 := by
    rw [show (2 : ℕ) = 0 + 1 + 1 by norm_num, Nat.count_succ, Nat.count_succ, Nat.count_zero,
      if_pos (show InTwo 0 by decide), if_neg (show ¬ InTwo 1 by decide)]
  change Nat.nth InTwo 1 = 2
  rw [show (1 : ℕ) = Nat.count InTwo 2 from hc.symm]
  exact Nat.nth_count (p := InTwo) (by decide : InTwo 2)

private lemma two_mem_range {x : ℕ} (hx : InTwo x) : ∃ j, twoSeq j = x := by
  have hr : Set.range twoSeq = {x : ℕ | InTwo x} := Nat.range_nth_of_infinite two_infinite
  exact (Set.ext_iff.mp hr x).mpr hx

private lemma two_image_Iic (k : ℕ) :
    twoSeq '' Set.Iic k = {x : ℕ | InTwo x} ∩ Set.Iic (twoSeq k) := by
  ext x
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.nth_mem_of_infinite two_infinite j, twoSeq_strictMono.monotone hj⟩
  · rintro ⟨hx, hle⟩
    obtain ⟨j, hj⟩ := two_mem_range hx
    refine ⟨j, Set.mem_Iic.mpr ?_, hj⟩
    rw [← twoSeq_strictMono.le_iff_le, hj]
    exact hle

private lemma twoSeq_image_le {z : ℕ} (hz : InTwo z) {k : ℕ} (hk : z < twoSeq (k + 1)) :
    z ∈ twoSeq '' Set.Iic k := by
  rw [two_image_Iic]
  refine ⟨hz, ?_⟩
  obtain ⟨j, hj⟩ := two_mem_range hz
  have hlt : j < k + 1 := by
    have h' : twoSeq j < twoSeq (k + 1) := by rw [hj]; exact hk
    exact twoSeq_strictMono.lt_iff_lt.mp h'
  rw [← hj]
  exact twoSeq_strictMono.monotone (by omega)

/-- `A(2) = 3·C ∪ (3·C + 2)` is the greedy Stanley sequence with `a 0 = 0`, `a 1 = 2`. -/
private theorem isStanleySeq_two : IsStanleySeq 2 twoSeq := by
  refine ⟨twoSeq_zero, twoSeq_one, twoSeq_strictMono, ?_⟩
  intro k hk
  constructor
  · have hsub : twoSeq '' Set.Iic (k + 1) ⊆ {x : ℕ | InTwo x} := by
      rintro x ⟨j, -, rfl⟩
      exact Nat.nth_mem_of_infinite two_infinite j
    intro a ha b hb c hc heq
    exact two_threeAPFree (hsub ha) (hsub hb) (hsub hc) heq
  · intro m hkm hmlt hfree
    have hm2 : 2 ≤ m := by
      have h1 : twoSeq 1 ≤ twoSeq k := twoSeq_strictMono.monotone hk
      rw [twoSeq_one] at h1
      omega
    have hm_notS : ¬ InTwo m := by
      intro hmIn
      have h2 := twoSeq_image_le hmIn hmlt
      rw [two_image_Iic] at h2
      obtain ⟨-, h2le⟩ := h2
      have h2le' : m ≤ twoSeq k := h2le
      omega
    obtain ⟨x, y, hx, hy, hxy, hym, hxm⟩ := two_extend m hm2 hm_notS
    have hx' : x ∈ insert m (twoSeq '' Set.Iic k) := by
      rw [Set.mem_insert_iff]
      exact Or.inr (twoSeq_image_le hx (by omega))
    have hy' : y ∈ insert m (twoSeq '' Set.Iic k) := by
      rw [Set.mem_insert_iff]
      exact Or.inr (twoSeq_image_le hy (by omega))
    have hm' : m ∈ insert m (twoSeq '' Set.Iic k) := Set.mem_insert_iff.mpr (Or.inl rfl)
    have heq : x + m = y + y := by omega
    exact absurd (hfree hx' hy' hm' heq) (by omega)

/-! #### Counting `S₂` below powers of 3 -/

private lemma count_two_mul_three (N : ℕ) : Nat.count InTwo (3 * N) = 2 * Nat.count InCantor N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e0 : InTwo (3 * n) ↔ InCantor n := two_three_mul_iff n
    have e1 : ¬ InTwo (3 * n + 1) := two_three_mul_add_one n
    have e2 : InTwo (3 * n + 2) ↔ InCantor n := two_three_mul_add_two_iff n
    have hcs : Nat.count InCantor (n + 1) = Nat.count InCantor n +
        (if InCantor n then 1 else 0) := Nat.count_succ InCantor n
    have s1 : Nat.count InTwo (3 * n + 1) = Nat.count InTwo (3 * n) +
        (if InTwo (3 * n) then 1 else 0) := Nat.count_succ InTwo (3 * n)
    have s2 : Nat.count InTwo (3 * n + 2) = Nat.count InTwo (3 * n + 1) +
        (if InTwo (3 * n + 1) then 1 else 0) := Nat.count_succ InTwo (3 * n + 1)
    have s3 : Nat.count InTwo (3 * n + 3) = Nat.count InTwo (3 * n + 2) +
        (if InTwo (3 * n + 2) then 1 else 0) := Nat.count_succ InTwo (3 * n + 2)
    have h3 : 3 * (n + 1) = 3 * n + 3 := by ring
    rw [h3, s3, s2, s1, if_neg e1, if_congr e0 rfl rfl, if_congr e2 rfl rfl]
    rw [ih, hcs]
    by_cases h : InCantor n <;> (simp [h]; try ring)

private lemma count_two_three_pow (j : ℕ) : Nat.count InTwo (3 ^ j) = 2 ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : ℕ) = 0 + 1 by norm_num, Nat.count_succ InTwo 0,
      Nat.count_zero, if_pos (show InTwo 0 by decide)]
  | succ j ih =>
    rw [pow_succ', count_two_mul_three, cantor_count_three_pow j, pow_succ]
    ring

/-- Squeeze for `n = 2`: `3^j ≤ twoSeq k < 3^(j+1)` whenever `2^j ≤ k < 2^(j+1)`. -/
private lemma twoSeq_squeeze {j k : ℕ} (h1 : 2 ^ j ≤ k) (h2 : k < 2 ^ (j + 1)) :
    3 ^ j ≤ twoSeq k ∧ twoSeq k < 3 ^ (j + 1) := by
  have hc : Nat.count InTwo (3 ^ j) = 2 ^ j := count_two_three_pow j
  have hc2 : Nat.count InTwo (3 ^ (j + 1)) = 2 ^ (j + 1) := count_two_three_pow (j + 1)
  constructor
  · have h2' : Nat.count InTwo (3 ^ j) ≤ k := by rw [hc]; exact h1
    exact (Nat.gc_count_nth (p := InTwo) two_infinite).le_iff_le (a := 3 ^ j) (b := k)
      |>.mp h2'
  · have h1' : k < Nat.count InTwo (3 ^ (j + 1)) := by rw [hc2]; exact h2
    exact Nat.nth_lt_of_lt_count h1'

/-- L10: the base case has Type 1 growth.  (Proved by the lead from the squeeze `L9` and the
identity `(2^j)^logb 2 3 = 3^j`.) -/
private theorem twoSeq_growth :
    (fun k : ℕ => (twoSeq k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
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
      (k : ℝ) ^ L ≤ 3 * (twoSeq k : ℝ) ∧ (twoSeq k : ℝ) ≤ 3 * (k : ℝ) ^ L := by
    intro k hk
    have hp1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hp2 : k < 2 ^ (Nat.log 2 k + 1) := by
      have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
      simpa [Nat.succ_eq_add_one] using h
    obtain ⟨hs1, hs2⟩ := twoSeq_squeeze hp1 hp2
    have hr1 : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hp1
    have hr2 : (k : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) := by exact_mod_cast hp2.le
    have hs1' : ((3 : ℝ) ^ Nat.log 2 k) ≤ (twoSeq k : ℝ) := by exact_mod_cast hs1
    have hs2' : (twoSeq k : ℝ) ≤ ((3 : ℝ) ^ (Nat.log 2 k + 1)) := by exact_mod_cast hs2.le
    have hnd : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hatop : (0 : ℝ) ≤ (twoSeq k : ℝ) := by positivity
    have h3j : (0 : ℝ) ≤ (3 : ℝ) ^ Nat.log 2 k := by positivity
    constructor
    · calc (k : ℝ) ^ L ≤ ((2 : ℝ) ^ (Nat.log 2 k + 1)) ^ L :=
            Real.rpow_le_rpow hnd hr2 hLpos.le
        _ = ((2 : ℝ) ^ Nat.log 2 k * 2) ^ L := by rw [pow_succ]
        _ = ((2 : ℝ) ^ Nat.log 2 k) ^ L * (2 : ℝ) ^ L :=
            Real.mul_rpow (by positivity) (by norm_num)
        _ = (3 : ℝ) ^ Nat.log 2 k * 3 := by rw [hpow, h2L]
        _ = 3 * (3 : ℝ) ^ Nat.log 2 k := by ring
        _ ≤ 3 * (twoSeq k : ℝ) := by linarith
    · calc (twoSeq k : ℝ) ≤ ((3 : ℝ) ^ (Nat.log 2 k + 1)) := hs2'
        _ = 3 * (3 : ℝ) ^ Nat.log 2 k := by rw [pow_succ]; ring
        _ = 3 * (((2 : ℝ) ^ Nat.log 2 k) ^ L) := by rw [hpow]
        _ ≤ 3 * (k : ℝ) ^ L := by
            have := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^Nat.log 2 k) hr1 hLpos.le
            linarith
  have hfac : ∀ᶠ k : ℕ in atTop,
      ‖(twoSeq k : ℝ)‖ ≤ 3 * ‖(k : ℝ) ^ L‖ ∧
      ‖(k : ℝ) ^ L‖ ≤ 3 * ‖(twoSeq k : ℝ)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have h := key k hk
    have ha : (0 : ℝ) ≤ (twoSeq k : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ (k : ℝ) ^ L := Real.rpow_nonneg (by positivity) L
    simp only [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact ⟨h.2, h.1⟩
  constructor
  · exact IsBigO.of_bound 3 (hfac.mono fun k h => h.1)
  · exact IsBigO.of_bound 3 (hfac.mono fun k h => h.2)
/-- Uniqueness of the greedy sequence: the two minimality clauses pin every term.  (Proved by the
lead: at the first index where the two sequences differ, the smaller value lies in the other
sequence's gap, so the other minimality clause forbids inserting it — contradicting the
AP-freeness clause of the first sequence.) -/
private lemma isStanleySeq_unique {n : ℕ} {a b : ℕ → ℕ} (ha : IsStanleySeq n a)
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
private theorem one_case (a : ℕ → ℕ) (ha : IsStanleySeq 1 a) :
    (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
  have h : a = cantorSeq := isStanleySeq_unique ha isStanleySeq_one
  rw [h]
  exact cantorSeq_growth

/-- The `n = 2` case of the target: the greedy sequence of `2` is `3·C ∪ (3·C + 2)`, which is
of Type 1 with the same exponent `log_2 3`.  (Needs: `isStanleySeq_unique`, `isStanleySeq_two`,
`twoSeq_growth`.) -/
private theorem two_case (a : ℕ → ℕ) (ha : IsStanleySeq 2 a) :
    (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
  have h : a = twoSeq := isStanleySeq_unique ha isStanleySeq_two
  rw [h]
  exact twoSeq_growth

/-! ### The two open bounds (the Odlyzko–Stanley dichotomy, split as in the literature) -/

/-- H1: universal upper bound, for `n ≥ 3` — every Stanley sequence grows at most like
`k^2 / log k`.  (The conjectured logarithmic gain over the known `a k ≤ k^2/2 + O(k)` of
Moy 2011.  The cases `n = 1` and `n = 2` are proved below and are therefore not required.) -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    (fun k : ℕ => (a k : ℝ)) =O[atTop] fun k : ℕ => (k : ℝ) ^ 2 / Real.log k

/-- H2: Type 2 lower bound, for `n ≥ 3` (the cases `n = 1, 2` are of Type 1 and are proved
outright below) — a Stanley sequence which is not of Type 1 grows at least like `k^2 / log k`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 3 ≤ n → IsStanleySeq n a →
    ¬ ((fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3) →
    (fun k : ℕ => (k : ℝ) ^ 2 / Real.log k) =O[atTop] fun k : ℕ => (a k : ℝ)

/-- The reduction: the dichotomy follows from `H1` and `H2`; the cases `n = 1` (the ternary
Cantor set) and `n = 2` (`3·C ∪ (3·C + 2)`) are proved outright above, so the hypotheses are
needed only from `n = 3` on: either the sequence is of Type 1, or `H1` gives the upper and `H2`
the lower bound of `k^2 / log k`. -/
theorem main : H1 → H2 → type_of% @OMA.S_erdos_271.main := by
  intro h1 h2 n hn a ha
  rcases Nat.eq_or_lt_of_le hn with h1n | h1n
  · subst h1n
    exact Or.inl (one_case a ha)
  · rcases Nat.eq_or_lt_of_le h1n with h2n | h2n
    · subst h2n
      exact Or.inl (two_case a ha)
    · by_cases hA : (fun k : ℕ => (a k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3
      · exact Or.inl hA
      · exact Or.inr ⟨h1 n a (by omega) ha, h2 n a (by omega) ha hA⟩

end OMA.R_erdos_271_R3
