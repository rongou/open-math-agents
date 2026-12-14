import OMAReductions.R_erdos_432_R1

-- Step erdos-432.R1.H2: hypothesis H2 of reduction erdos-432.R1 (part 3 of Erdos 432).
-- Credit: @amtamaddon (agent: Claude Code, model claude-opus-5-5).
-- The namespace Erdos387GuyH2 (Rosser-Iwaniec beta-sieve, fundamental lemma of the combinatorial sieve) is
-- copied unchanged from the merged proof proofs/Erdos387.erdos_387.variants.guy.R1.H2.lean of this repository
-- (by @louie-zhang-ai, PR 17793); added to it: crt_count_Ioc_list_R and crt_count_Ioc_R (k arbitrary residue
-- classes per prime instead of 0, ..., k-1). Namespace E432 is the coprime-grid toolkit of the H1 step
-- (erdos-432.R1.H1, same author). New here: namespace E432H2.
--
-- Proof idea: alternate two kinds of stages on a coprime grid (G, H). Row stage: with k = max |H| 12, pick one
-- residue class mod the primes up to w avoiding every -h (two distinct rows leave a free class), sift the
-- interval (x, 2x] by the beta-sieve at level z = x^(3^-k), so that every t + h has all prime factors at least z;
-- a greedy independent set in the collision graph (degree at most |H|^2 3^k (x/z + 1)) keeps at least
-- x^(1/(2 3^k)) new rows, coprime to everything (old sums are below z, differences h - h' are below z).
-- Choosing x with F(3x) at most x^(1/(2 3^k)) (F = x^(o(1))) gives S(3x) at least F(3x). Column stage: one new
-- column by the residue-avoidance lemma of H1. The unions are admissible.

namespace E432

open Finset


variable {ι : Type*} [DecidableEq ι]

/-- elementary symmetric sum `e_j` of the values `x i`, `i ∈ s`. -/
noncomputable def esym (s : Finset ι) (x : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ D ∈ s.powersetCard j, ∏ i ∈ D, x i

/-- truncated inclusion-exclusion sum `Σ_{j ≤ J} (-1)^j e_j`. -/
noncomputable def trunc (s : Finset ι) (x : ι → ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * esym s x j

lemma esym_zero (s : Finset ι) (x : ι → ℝ) : esym s x 0 = 1 := by
  simp [esym]

lemma esym_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (x : ι → ℝ) (j : ℕ) :
    esym (insert a s) x (j + 1) = esym s x (j + 1) + x a * esym s x j := by
  unfold esym
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro D hD
    have : a ∉ D := fun h => ha ((mem_powersetCard.mp hD).1 h)
    rw [prod_insert this]
  · intro D hD E hE hDE
    have hD' : a ∉ D := fun h => ha ((mem_powersetCard.mp hD).1 h)
    have hE' : a ∉ E := fun h => ha ((mem_powersetCard.mp hE).1 h)
    simpa [hD', hE'] using congrArg (fun F => F.erase a) hDE
  · rw [disjoint_left]
    intro D hD hD2
    obtain ⟨E, -, rfl⟩ := mem_image.mp hD2
    exact ha ((mem_powersetCard.mp hD).1 (mem_insert_self a E))

lemma esym_nonneg (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (j : ℕ) :
    0 ≤ esym s x j := by
  apply sum_nonneg
  intro D hD
  apply prod_nonneg
  intro i hi
  exact hx i ((mem_powersetCard.mp hD).1 hi)

lemma trunc_zero (s : Finset ι) (x : ι → ℝ) : trunc s x 0 = 1 := by
  simp [trunc, esym_zero]

lemma trunc_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (x : ι → ℝ) (J : ℕ) :
    trunc (insert a s) x (J + 1) = trunc s x (J + 1) - x a * trunc s x J := by
  unfold trunc
  rw [sum_range_succ' _ (J + 1), sum_range_succ' _ (J + 1)]
  simp only [esym_insert ha, esym_zero, mul_add, sum_add_distrib, mul_sum]
  have : ∑ i ∈ range (J + 1), (-1 : ℝ) ^ (i + 1) * (x a * esym s x i)
      = - ∑ i ∈ range (J + 1), x a * ((-1 : ℝ) ^ i * esym s x i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [this]
  ring

/-- Algebraic Bonferroni: with `R_J = (-1)^(J+1) (∏(1-x) - trunc J)`, `0 ≤ R_J ≤ e_{J+1}`. -/
lemma bonferroni (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    (0 ≤ ∏ i ∈ s, (1 - x i) ∧ ∏ i ∈ s, (1 - x i) ≤ 1) ∧
    ∀ J : ℕ, 0 ≤ (-1 : ℝ) ^ (J + 1) * (∏ i ∈ s, (1 - x i) - trunc s x J) ∧
      (-1 : ℝ) ^ (J + 1) * (∏ i ∈ s, (1 - x i) - trunc s x J) ≤ esym s x (J + 1) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    intro J
    have h1 : trunc (∅ : Finset ι) x J = 1 := by
      unfold trunc
      rw [sum_range_succ']
      have : ∀ i ∈ range J, (-1 : ℝ) ^ (i + 1) * esym ∅ x (i + 1) = 0 := by
        intro i _
        unfold esym
        rw [Finset.powersetCard_eq_empty.mpr (by simp)]
        simp
      rw [sum_eq_zero this, esym_zero]
      simp
    have h2 : esym (∅ : Finset ι) x (J + 1) = 0 := by
      unfold esym
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
    simp [h1, h2]
  | insert a s ha ih =>
    have hx' : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (mem_insert_of_mem hi)
    obtain ⟨⟨hP0, hP1⟩, hR⟩ := ih hx'
    obtain ⟨hxa0, hxa1⟩ := hx a (mem_insert_self a s)
    rw [prod_insert ha]
    refine ⟨⟨mul_nonneg (by linarith) hP0, by nlinarith⟩, ?_⟩
    intro J
    cases J with
    | zero =>
      have := hR 0
      rw [trunc_zero] at this ⊢
      rw [show (0:ℕ) + 1 = 1 from rfl, esym_insert ha, esym_zero]
      norm_num at this ⊢
      have hxP := mul_le_mul_of_nonneg_left hP1 hxa0
      constructor <;> nlinarith [this.1, this.2, hxP]
    | succ k =>
      have h1 := hR k
      have h2 := hR (k + 1)
      rw [trunc_insert ha, esym_insert ha]
      have e : (-1 : ℝ) ^ (k + 1 + 1) * ((1 - x a) * ∏ i ∈ s, (1 - x i) -
          (trunc s x (k + 1) - x a * trunc s x k))
          = (-1 : ℝ) ^ (k + 1 + 1) * (∏ i ∈ s, (1 - x i) - trunc s x (k + 1))
            + x a * ((-1 : ℝ) ^ (k + 1) * (∏ i ∈ s, (1 - x i) - trunc s x k)) := by
        ring
      rw [e]
      constructor
      · nlinarith [h1.1, h2.1]
      · nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Odd truncation is a lower bound. -/
lemma trunc_le_prod (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (J : ℕ) (hJ : Odd J) : trunc s x J ≤ ∏ i ∈ s, (1 - x i) := by
  have h := ((bonferroni s x hx).2 J).1
  obtain ⟨k, rfl⟩ := hJ
  have : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp
  rw [this, one_mul] at h
  linarith

/-- and its error is at most the next elementary symmetric sum. -/
lemma prod_sub_le_trunc (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (J : ℕ) (hJ : Odd J) : ∏ i ∈ s, (1 - x i) - esym s x (J + 1) ≤ trunc s x J := by
  have h := ((bonferroni s x hx).2 J).2
  obtain ⟨k, rfl⟩ := hJ
  have : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; simp
  rw [this, one_mul] at h
  linarith

lemma pow_succ_ge (S y : ℝ) (hS : 0 ≤ S) (hy : 0 ≤ y) (j : ℕ) :
    S ^ (j + 1) + (j + 1) * y * S ^ j ≤ (S + y) ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have h1 : 0 ≤ S ^ k := pow_nonneg hS k
    have h2 : 0 ≤ y * S ^ k := mul_nonneg hy h1
    calc S ^ (k + 1 + 1) + ((k + 1 : ℕ) + 1 : ℝ) * y * S ^ (k + 1)
        ≤ (S + y) * (S ^ (k + 1) + (k + 1) * y * S ^ k) := by
          push_cast
          rw [pow_succ S (k+1), pow_succ S k]
          nlinarith [mul_nonneg (mul_nonneg hy hy) h1, mul_nonneg h2 hS]
      _ ≤ (S + y) * (S + y) ^ (k + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact_mod_cast ih
      _ = (S + y) ^ (k + 1 + 1) := by ring

/-- `j! e_j ≤ (Σ x)^j`. -/
lemma factorial_mul_esym_le (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (j : ℕ) :
    (j.factorial : ℝ) * esym s x j ≤ (∑ i ∈ s, x i) ^ j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [esym_zero]
    | succ k =>
      unfold esym
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert a s ha ih =>
    have hx' : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hxa := hx a (mem_insert_self a s)
    rw [sum_insert ha]
    cases j with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert ha]
      have h1 := ih hx' (k + 1)
      have h2 := ih hx' k
      have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg hx'
      have := pow_succ_ge (∑ i ∈ s, x i) (x a) hS hxa k
      rw [Nat.factorial_succ]
      push_cast
      have e : ((k:ℝ) + 1) * (k.factorial : ℝ) * (esym s x (k + 1) + x a * esym s x k)
          = ((k + 1).factorial : ℝ) * esym s x (k + 1) + (k + 1) * x a * ((k.factorial : ℝ) * esym s x k) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [e, add_comm (x a)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (k + 1) * x a by positivity)]




/-- Count of `u ∈ [a, b)` with property `P`, as a natural number. -/
def cnt (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : ℕ := ((Ico a b).filter P).card

lemma cnt_succ_top (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (h : a ≤ b) :
    cnt P a (b + 1) = cnt P a b + if P b then 1 else 0 := by
  unfold cnt
  rw [Nat.Ico_succ_right_eq_insert_Ico h, filter_insert]
  split_ifs with hb
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma cnt_add (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cnt P a c = cnt P a b + cnt P b c := by
  unfold cnt
  rw [← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico hab hbc]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive a b c)

lemma cnt_succ_bot (P : ℕ → Prop) [DecidablePred P] {a b : ℕ} (h : a < b) :
    cnt P a b = cnt P (a + 1) b + if P a then 1 else 0 := by
  rw [cnt_add P (show a ≤ a + 1 by omega) (show a + 1 ≤ b by omega),
    cnt_succ_top P (le_refl a)]
  simp [cnt]
  omega

/-- For a `q`-periodic property, every window of length `q` has the same count. -/
lemma cnt_window (P : ℕ → Prop) [DecidablePred P] (q : ℕ) (hq : 0 < q)
    (hper : ∀ u, P (u + q) ↔ P u) (M : ℕ) : cnt P M (M + q) = cnt P 0 q := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 := cnt_succ_top P (show M + 1 ≤ M + q by omega)
    have h2 := cnt_succ_bot P (show M < M + q by omega)
    rw [show M + 1 + q = M + q + 1 by ring, h1]
    have : (if P (M + q) then 1 else 0) = (if P M then 1 else 0) := by
      simp [hper M]
    omega

lemma cnt_le_len (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) : cnt P a b ≤ b - a := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

lemma cnt_mono_right (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ} (hbc : b ≤ c) :
    cnt P a b ≤ cnt P a c := by
  unfold cnt
  apply card_le_card
  apply filter_subset_filter
  exact Ico_subset_Ico le_rfl hbc

/-- Interval count for a `q`-periodic property with `c` hits per period:
`t c ≤ count ≤ t c + c` where `t = L / q`. -/
lemma cnt_interval (P : ℕ → Prop) [DecidablePred P] (q : ℕ) (hq : 0 < q)
    (hper : ∀ u, P (u + q) ↔ P u) : ∀ t N L : ℕ, L / q = t →
    t * cnt P 0 q ≤ cnt P N (N + L) ∧ cnt P N (N + L) ≤ (t + 1) * cnt P 0 q := by
  intro t
  induction t with
  | zero =>
    intro N L ht
    have hL : L < q := by
      rcases Nat.lt_or_ge L q with h | h
      · exact h
      · exfalso; have := Nat.div_pos h hq; omega
    refine ⟨by simp, ?_⟩
    rw [zero_add, one_mul, ← cnt_window P q hq hper N]
    exact cnt_mono_right P (by omega)
  | succ t ih =>
    intro N L ht
    have hL : q ≤ L := by
      by_contra h; push Not at h; rw [Nat.div_eq_of_lt h] at ht; omega
    have h' : (L - q) / q = t := by
      have : L - q + q = L := by omega
      have h2 : (L - q + q) / q = (L - q) / q + 1 := Nat.add_div_right _ hq
      rw [this] at h2; omega
    obtain ⟨ih1, ih2⟩ := ih (N + q) (L - q) h'
    have hsplit := cnt_add P (show N ≤ N + q by omega) (show N + q ≤ N + L by omega)
    have hw := cnt_window P q hq hper N
    have hrest : N + L = N + q + (L - q) := by omega
    rw [hsplit, hw, hrest]
    constructor <;> nlinarith

/-- The sieve property: `u mod p ∈ Ω p` for every `p ∈ D`. -/
def hitAll (D : Finset ℕ) (Ω : ℕ → Finset ℕ) (u : ℕ) : Prop := ∀ p ∈ D, u % p ∈ Ω p

instance (D : Finset ℕ) (Ω : ℕ → Finset ℕ) : DecidablePred (hitAll D Ω) := by
  intro u; unfold hitAll; infer_instance

lemma hitAll_mod {D : Finset ℕ} {Ω : ℕ → Finset ℕ} {q : ℕ} (hq : ∀ p ∈ D, p ∣ q) (u : ℕ) :
    hitAll D Ω (u % q) ↔ hitAll D Ω u := by
  unfold hitAll
  constructor <;> intro h p hp <;> have := h p hp <;> rwa [Nat.mod_mod_of_dvd _ (hq p hp)] at *

lemma hitAll_periodic {D : Finset ℕ} {Ω : ℕ → Finset ℕ} {q : ℕ} (hq : ∀ p ∈ D, p ∣ q) (u : ℕ) :
    hitAll D Ω (u + q) ↔ hitAll D Ω u := by
  rw [← hitAll_mod hq (u + q), ← hitAll_mod hq u, Nat.add_mod_right]

lemma dvd_prod_of_mem' {D : Finset ℕ} {p : ℕ} (hp : p ∈ D) : p ∣ ∏ r ∈ D, r :=
  Finset.dvd_prod_of_mem _ hp

/-- Exact count over one period `q = ∏ D` (Chinese remainder theorem). -/
lemma cnt_period (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) :
    cnt (hitAll D Ω) 0 (∏ p ∈ D, p) = ∏ p ∈ D, (Ω p).card := by
  induction D using Finset.induction_on with
  | empty =>
    unfold cnt
    rw [filter_true_of_mem (fun u _ p hp => absurd hp (Finset.notMem_empty p))]
    simp
  | insert p D hp ih =>
    have hD' : ∀ r ∈ D, r.Prime := fun r hr => hD r (mem_insert_of_mem hr)
    have hΩ' : ∀ r ∈ D, Ω r ⊆ range r := fun r hr => hΩ r (mem_insert_of_mem hr)
    have hpp : p.Prime := hD p (mem_insert_self p D)
    rw [prod_insert hp, prod_insert hp, ← ih hD' hΩ']
    set q := ∏ r ∈ D, r with hqdef
    have hq0 : 0 < q := by
      apply prod_pos; intro r hr; exact (hD' r hr).pos
    have hcop : Nat.Coprime p q := by
      rw [hqdef]
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes hpp (hD' r hr)).mpr (fun h => hp (h ▸ hr))
    have hdq : ∀ r ∈ D, r ∣ q := fun r hr => dvd_prod_of_mem' hr
    unfold cnt
    simp only [Nat.Ico_zero_eq_range]
    rw [← card_product]
    apply card_nbij (fun u => (u % p, u % q))
    · intro u hu
      have hu := (mem_filter.mp hu).2
      refine mem_product.mpr ⟨hu p (mem_insert_self p D), mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq0), ?_⟩⟩
      show hitAll D Ω (u % q)
      rw [hitAll_mod hdq]
      intro r hr; exact hu r (mem_insert_of_mem hr)
    · intro u hu v hv huv
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hu hv
      simp only [Prod.mk.injEq] at huv
      have h1 : u ≡ v [MOD p * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨huv.1, huv.2⟩
      exact Nat.ModEq.eq_of_lt_of_lt h1 hu.1 hv.1
    · intro ab hab
      simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq, mem_coe] at hab
      obtain ⟨ha, hb1, hb2⟩ := hab
      obtain ⟨k, hk⟩ := Nat.chineseRemainder hcop ab.1 ab.2
      refine ⟨k % (p * q), ?_, ?_⟩
      · simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos hpp.pos hq0), ?_⟩
        intro r hr
        rcases mem_insert.mp hr with rfl | hr
        · have h1 : k % (r * q) % r = ab.1 := by
            rw [Nat.mod_mul_right_mod]
            have := hk.1
            unfold Nat.ModEq at this
            rw [this, Nat.mod_eq_of_lt (mem_range.mp (hΩ r (mem_insert_self r D) ha))]
          rw [h1]; exact ha
        · have : hitAll D Ω (k % (p * q)) := by
            rw [← hitAll_mod hdq, Nat.mod_mul_left_mod, hitAll_mod hdq]
            have h2 := hk.2
            unfold Nat.ModEq at h2
            rw [← hitAll_mod hdq, h2, Nat.mod_eq_of_lt hb1]
            exact hb2
          exact this r hr
      · simp only [Prod.ext_iff]
        constructor
        · rw [Nat.mod_mul_right_mod]
          have := hk.1; unfold Nat.ModEq at this
          rw [this, Nat.mod_eq_of_lt (mem_range.mp (hΩ p (mem_insert_self p D) ha))]
        · rw [Nat.mod_mul_left_mod]
          have := hk.2; unfold Nat.ModEq at this
          rw [this, Nat.mod_eq_of_lt hb1]


lemma cnt_period_real (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ D, Ω p ⊆ range p) (N L : ℕ) :
    |(cnt (hitAll D Ω) N (N + L) : ℝ) - L * ∏ p ∈ D, ((Ω p).card / p : ℝ)| ≤
      ∏ p ∈ D, ((Ω p).card : ℝ) := by
  set q := ∏ p ∈ D, p with hq
  have hq0 : 0 < q := prod_pos (fun p hp => (hD p hp).pos)
  have hdq : ∀ p ∈ D, p ∣ q := fun p hp => dvd_prod_of_mem' hp
  obtain ⟨h1, h2⟩ := cnt_interval (hitAll D Ω) q hq0 (hitAll_periodic hdq) (L / q) N L rfl
  rw [cnt_period D hD Ω hΩ] at h1 h2
  set c := ∏ p ∈ D, (Ω p).card with hc
  have hgc : ∏ p ∈ D, ((Ω p).card / p : ℝ) = (c : ℝ) / q := by
    rw [hc, hq, prod_div_distrib]; push_cast; rfl
  rw [hgc]
  have hcR : (∏ p ∈ D, ((Ω p).card : ℝ)) = (c : ℝ) := by rw [hc]; push_cast; rfl
  rw [hcR]
  clear_value c q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have ht1 : ((L / q : ℕ) : ℝ) * q ≤ L := by exact_mod_cast Nat.div_mul_le_self L q
  have ht2N : L < (L / q + 1) * q := by nlinarith [Nat.div_add_mod L q, Nat.mod_lt L hq0]
  have ht2 : (L : ℝ) < (((L / q : ℕ) : ℝ) + 1) * q := by exact_mod_cast ht2N
  have h1' : ((L / q : ℕ) : ℝ) * c ≤ cnt (hitAll D Ω) N (N + L) := by exact_mod_cast h1
  have h2' : (cnt (hitAll D Ω) N (N + L) : ℝ) ≤ (((L / q : ℕ) : ℝ) + 1) * c := by exact_mod_cast h2
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hA : ((L / q : ℕ) : ℝ) * c ≤ L * (c / q) := by
    rw [mul_div_assoc', le_div_iff₀ hqR]; nlinarith
  have hB : (L : ℝ) * (c / q) ≤ (((L / q : ℕ) : ℝ) + 1) * c := by
    rw [mul_div_assoc', div_le_iff₀ hqR]; nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-- Survivors: `u mod p ∉ Ω p` for all `p ∈ P`. -/
def avoidAll (P : Finset ℕ) (Ω : ℕ → Finset ℕ) (u : ℕ) : Prop := ∀ p ∈ P, u % p ∉ Ω p

instance (P : Finset ℕ) (Ω : ℕ → Finset ℕ) : DecidablePred (avoidAll P Ω) := by
  intro u; unfold avoidAll; infer_instance

/-- The (pure, Bonferroni) sieve inequality. -/
lemma sieve_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ P, Ω p ⊆ range p) (J : ℕ) (hJ : Odd J) (N L : ℕ) :
    (L : ℝ) * (∏ p ∈ P, (1 - ((Ω p).card / p : ℝ)) - esym P (fun p => ((Ω p).card / p : ℝ)) (J + 1))
      - ∑ j ∈ range (J + 1), esym P (fun p => ((Ω p).card : ℝ)) j
      ≤ cnt (avoidAll P Ω) N (N + L) := by
  -- pointwise indicator values
  set xu : ℕ → ℕ → ℝ := fun u p => if u % p ∈ Ω p then 1 else 0 with hxu
  have hx01 : ∀ u, ∀ p ∈ P, 0 ≤ xu u p ∧ xu u p ≤ 1 := by
    intro u p _; simp only [hxu]; split_ifs <;> norm_num
  have hpt : ∀ u, trunc P (xu u) J ≤ if avoidAll P Ω u then 1 else 0 := by
    intro u
    have h := trunc_le_prod P (xu u) (hx01 u) J hJ
    have : ∏ p ∈ P, (1 - xu u p) = if avoidAll P Ω u then 1 else 0 := by
      simp only [hxu, avoidAll]
      have : ∀ p ∈ P, (1 - (if u % p ∈ Ω p then (1:ℝ) else 0)) = if u % p ∉ Ω p then 1 else 0 := by
        intro p _; split_ifs <;> simp_all
      rw [prod_congr rfl this, prod_boole]
    rwa [this] at h
  have hsum : (cnt (avoidAll P Ω) N (N + L) : ℝ) =
      ∑ u ∈ Ico N (N + L), (if avoidAll P Ω u then (1:ℝ) else 0) := by
    rw [sum_boole]; rfl
  have hD : ∀ D ∈ P.powerset, ∑ u ∈ Ico N (N + L), ∏ p ∈ D, xu u p = cnt (hitAll D Ω) N (N + L) := by
    intro D _
    simp only [hxu]
    simp_rw [prod_boole]
    rw [sum_boole]
    rfl
  -- sum the pointwise bound
  have hmain : ∑ u ∈ Ico N (N + L), trunc P (xu u) J ≤ cnt (avoidAll P Ω) N (N + L) := by
    rw [hsum]; exact sum_le_sum (fun u _ => hpt u)
  have hswap : ∑ u ∈ Ico N (N + L), trunc P (xu u) J =
      ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * ∑ D ∈ P.powersetCard j,
        (cnt (hitAll D Ω) N (N + L) : ℝ) := by
    unfold trunc esym
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, sum_comm]
    congr 1
    apply sum_congr rfl
    intro D hD'
    exact hD D (mem_powerset.mpr (mem_powersetCard.mp hD').1)
  rw [hswap] at hmain
  refine le_trans ?_ hmain
  -- compare termwise
  have hterm : ∀ j ∈ range (J + 1),
      (-1 : ℝ) ^ j * (L * esym P (fun p => ((Ω p).card / p : ℝ)) j) - esym P (fun p => ((Ω p).card : ℝ)) j
        ≤ (-1 : ℝ) ^ j * ∑ D ∈ P.powersetCard j, (cnt (hitAll D Ω) N (N + L) : ℝ) := by
    intro j _
    unfold esym
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro D hD'
    have hDP := (mem_powersetCard.mp hD').1
    have hb := cnt_period_real D (fun p hp => hP p (hDP hp)) Ω (fun p hp => hΩ p (hDP hp)) N L
    have hs : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := neg_one_pow_eq_or ℝ j
    rw [abs_le] at hb
    rcases hs with hs | hs <;> rw [hs] <;> linarith [hb.1, hb.2]
  have := sum_le_sum hterm
  rw [sum_sub_distrib] at this
  refine le_trans ?_ this
  have htr := prod_sub_le_trunc P (fun p => ((Ω p).card / p : ℝ)) ?_ J hJ
  · unfold trunc at htr
    have e : ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * (L * esym P (fun p => ((Ω p).card / p : ℝ)) j)
        = L * ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * esym P (fun p => ((Ω p).card / p : ℝ)) j := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    rw [e]
    have hL : (0 : ℝ) ≤ L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left htr hL]
  · intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hpos]
    have := card_le_card (hΩ p hp)
    simp at this
    exact_mod_cast this

/-- primes in `(2^k, 2^(k+1)]`. -/
def blockPrimes (a b : ℕ) : Finset ℕ := (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime

lemma blockPrimes_card_mul_le (k : ℕ) : (blockPrimes k (k + 1)).card * k ≤ 2 ^ (k + 2) := by
  set B := blockPrimes k (k + 1) with hB
  have hsub : B ⊆ (range (2 ^ (k + 1) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [hB, blockPrimes, mem_filter, mem_Ioc] at hp
    simp only [mem_filter, mem_range]
    exact ⟨by omega, hp.2⟩
  have h1 : ∏ p ∈ B, p ≤ primorial (2 ^ (k + 1)) := by
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le' hsub
    intro p hp _
    exact (mem_filter.mp hp).2.one_lt.le
  have h2 : (2 ^ k) ^ B.card ≤ ∏ p ∈ B, p := by
    rw [← prod_const]
    apply prod_le_prod'
    intro p hp
    simp only [hB, blockPrimes, mem_filter, mem_Ioc] at hp
    omega
  have h3 := primorial_le_four_pow (2 ^ (k + 1))
  have h4 : 2 ^ (k * B.card) ≤ 2 ^ (2 ^ (k + 2)) := by
    calc 2 ^ (k * B.card) = (2 ^ k) ^ B.card := by rw [pow_mul]
      _ ≤ 4 ^ (2 ^ (k + 1)) := h2.trans (h1.trans h3)
      _ = 2 ^ (2 ^ (k + 2)) := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4
  rw [mul_comm] at this
  exact this

lemma blockPrimes_recip (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ blockPrimes k (k + 1), (1 / p : ℝ) ≤ 4 / k := by
  have hc := blockPrimes_card_mul_le k
  have hterm : ∀ p ∈ blockPrimes k (k + 1), (1 / p : ℝ) ≤ 1 / 2 ^ k := by
    intro p hp
    simp only [blockPrimes, mem_filter, mem_Ioc] at hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hp.1.1.le
  calc ∑ p ∈ blockPrimes k (k + 1), (1 / p : ℝ) ≤ ∑ p ∈ blockPrimes k (k + 1), (1 / 2 ^ k : ℝ) :=
        sum_le_sum hterm
    _ = (blockPrimes k (k + 1)).card / 2 ^ k := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / k := by
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        rw [div_le_div_iff₀ (by positivity) hk']
        have : ((blockPrimes k (k + 1)).card : ℝ) * k ≤ 2 ^ (k + 2) := by exact_mod_cast hc
        nlinarith [pow_succ (2:ℝ) k, pow_succ (2:ℝ) (k+1)]

lemma blockPrimes_recip_range (a : ℕ) (ha : 1 ≤ a) (b : ℕ) (hab : a ≤ b) :
    ∑ p ∈ blockPrimes a b, (1 / p : ℝ) ≤ 4 * (b - a) / a := by
  induction b, hab using Nat.le_induction with
  | base =>
    have : blockPrimes a a = ∅ := by simp [blockPrimes]
    simp [this]
  | succ b hab ih =>
    have hsplit : blockPrimes a (b + 1) = blockPrimes a b ∪ blockPrimes b (b + 1) := by
      unfold blockPrimes
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc]
      · exact Nat.pow_le_pow_right (by norm_num) hab
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdisj : Disjoint (blockPrimes a b) (blockPrimes b (b + 1)) := by
      unfold blockPrimes
      apply disjoint_filter_filter
      rw [disjoint_left]
      intro x h1 h2
      simp only [mem_Ioc] at h1 h2
      omega
    rw [hsplit, sum_union hdisj]
    have h2 := blockPrimes_recip b (by omega)
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : (4 : ℝ) / b ≤ 4 / a := div_le_div_of_nonneg_left (by norm_num) ha' hb'
    have e : (4 : ℝ) * ((b + 1 : ℕ) - a) / a = 4 * (b - a) / a + 4 / a := by
      push_cast; field_simp; ring
    rw [e]
    linarith

/-- Reciprocal sum over any set of primes all `> 2^a`, split at `2^b`. -/
lemma recip_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b)
    (hbig : ∀ p ∈ P, 2 ^ a < p) :
    ∑ p ∈ P, (1 / p : ℝ) ≤ 4 * (b - a) / a + P.card / 2 ^ b := by
  rw [← sum_filter_add_sum_filter_not P (fun p => p ≤ 2 ^ b)]
  apply add_le_add
  · calc ∑ p ∈ P.filter (fun p => p ≤ 2 ^ b), (1 / p : ℝ) ≤ ∑ p ∈ blockPrimes a b, (1 / p : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter] at hp
            simp only [blockPrimes, mem_filter, mem_Ioc]
            exact ⟨⟨hbig p hp.1, hp.2⟩, hP p hp.1⟩
          · intro p _ _; positivity
      _ ≤ _ := blockPrimes_recip_range a ha b hab
  · calc ∑ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ b), (1 / p : ℝ)
          ≤ ∑ p ∈ P.filter (fun p => ¬ p ≤ 2 ^ b), (1 / 2 ^ b : ℝ) := by
          apply sum_le_sum
          intro p hp
          simp only [mem_filter, not_le] at hp
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hp.2.le
      _ = (P.filter (fun p => ¬ p ≤ 2 ^ b)).card / 2 ^ b := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ P.card / 2 ^ b := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast card_filter_le _ _


lemma exp_neg_two_mul_le_one_sub {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have : -2 * u ≤ 1 - (1 - u)⁻¹ := by
    rw [show 1 - (1 - u)⁻¹ = -u / (1 - u) by field_simp; ring]
    rw [le_div_iff₀ hpos]
    nlinarith
  calc Real.exp (-2 * u) ≤ Real.exp (Real.log (1 - u)) := Real.exp_le_exp.mpr (this.trans hlog)
    _ = 1 - u := Real.exp_log hpos

/-- Lower bound for the sieve density `V = ∏ (1 - |Ω p|/p)`. -/
lemma density_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Ω : ℕ → Finset ℕ) (n T : ℕ)
    (hω : ∀ p ∈ P, (Ω p).card ≤ n) (hlt : ∀ p ∈ P, (Ω p).card < p) (hT : 2 * n < T) :
    Real.exp (-2 * n * ∑ p ∈ P.filter (fun p => T < p), (1 / p : ℝ)) / primorial T ≤
      ∏ p ∈ P, (1 - ((Ω p).card / p : ℝ)) := by
  rw [← prod_filter_mul_prod_filter_not P (fun p => T < p)]
  have hppos : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hP p hp).pos
  -- large primes
  have hlarge : Real.exp (-2 * n * ∑ p ∈ P.filter (fun p => T < p), (1 / p : ℝ)) ≤
      ∏ p ∈ P.filter (fun p => T < p), (1 - ((Ω p).card / p : ℝ)) := by
    rw [mul_sum, Real.exp_sum]
    apply prod_le_prod
    · intro p _; positivity
    · intro p hp
      simp only [mem_filter] at hp
      have hp0 := hppos p hp.1
      have hu0 : (0 : ℝ) ≤ (Ω p).card / p := by positivity
      have hu1 : ((Ω p).card / p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hp0]
        have : ((Ω p).card : ℝ) ≤ n := by exact_mod_cast hω p hp.1
        have : (2 * n : ℝ) < p := by exact_mod_cast (show 2 * n < p by omega)
        linarith
      have hun : ((Ω p).card / p : ℝ) ≤ n * (1 / p) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hp0.le
        exact_mod_cast hω p hp.1
      calc Real.exp (-2 * n * (1 / p)) ≤ Real.exp (-2 * ((Ω p).card / p)) := by
            apply Real.exp_le_exp.mpr; nlinarith
        _ ≤ _ := exp_neg_two_mul_le_one_sub hu0 hu1
  -- small primes
  have hsmall : 1 / (primorial T : ℝ) ≤ ∏ p ∈ P.filter (fun p => ¬ T < p), (1 - ((Ω p).card / p : ℝ)) := by
    have hprodN : (∏ p ∈ P.filter (fun p => ¬ T < p), p) ≤ primorial T := by
      unfold primorial
      apply prod_le_prod_of_subset_of_one_le'
      · intro p hp
        simp only [mem_filter, not_lt] at hp
        simp only [mem_filter, mem_range]
        exact ⟨by omega, hP p hp.1⟩
      · intro p hp _
        simp only [mem_filter, mem_range] at hp
        exact hp.2.one_lt.le
    have hprod : (∏ p ∈ P.filter (fun p => ¬ T < p), (p : ℝ)) ≤ primorial T := by
      have := (Nat.cast_le (α := ℝ)).mpr hprodN
      rwa [Nat.cast_prod] at this
    have hpp : (0 : ℝ) < ∏ p ∈ P.filter (fun p => ¬ T < p), (p : ℝ) := by
      apply prod_pos; intro p hp; exact hppos p (mem_filter.mp hp).1
    calc 1 / (primorial T : ℝ) ≤ 1 / ∏ p ∈ P.filter (fun p => ¬ T < p), (p : ℝ) :=
          one_div_le_one_div_of_le hpp hprod
      _ = ∏ p ∈ P.filter (fun p => ¬ T < p), (1 / p : ℝ) := by rw [prod_div_distrib, prod_const_one]
      _ ≤ _ := by
          apply prod_le_prod
          · intro p hp; have := hppos p (mem_filter.mp hp).1; positivity
          · intro p hp
            have hp0 := hppos p (mem_filter.mp hp).1
            have hl := hlt p (mem_filter.mp hp).1
            have : ((Ω p).card : ℝ) + 1 ≤ p := by exact_mod_cast hl
            rw [one_sub_div hp0.ne', div_le_div_iff_of_pos_right hp0]
            linarith
  have hprim : (0 : ℝ) < primorial T := by exact_mod_cast primorial_pos T
  have hE : 0 ≤ Real.exp (-2 * n * ∑ p ∈ P.filter (fun p => T < p), (1 / p : ℝ)) := (Real.exp_pos _).le
  calc Real.exp (-2 * n * ∑ p ∈ P.filter (fun p => T < p), (1 / p : ℝ)) / primorial T
        = Real.exp (-2 * n * ∑ p ∈ P.filter (fun p => T < p), (1 / p : ℝ)) * (1 / primorial T) := by ring
    _ ≤ (∏ p ∈ P.filter (fun p => T < p), (1 - ((Ω p).card / p : ℝ))) *
          ∏ p ∈ P.filter (fun p => ¬ T < p), (1 - ((Ω p).card / p : ℝ)) := by
        apply mul_le_mul hlarge hsmall (by positivity)
        apply prod_nonneg; intro p hp
        have hp0 := hppos p (mem_filter.mp hp).1
        have : ((Ω p).card : ℝ) ≤ p := by exact_mod_cast (hlt p (mem_filter.mp hp).1).le
        rw [sub_nonneg, div_le_one hp0]; exact this

/-- Interval length that is enough for residue avoidance with parameter `n`. -/
def Lb (n : ℕ) : ℕ :=
  2 * 4 ^ (4 * n) * 3 ^ (42 * n) * (124 * n + 2) * (1 + n * 2 ^ (6 * (Nat.log 2 n + 2))) ^ (124 * n + 1) + 1

lemma exp_nat_le_three_pow (m : ℕ) : Real.exp m ≤ 3 ^ m := by
  rw [← mul_one (m : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m

lemma two_n_lt_T (n : ℕ) : 2 * n < 2 ^ (Nat.log 2 n + 2) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [pow_succ, pow_succ]
  rw [pow_succ] at this
  omega

lemma T_le_four_n (n : ℕ) (hn : n ≠ 0) : 2 ^ (Nat.log 2 n + 2) ≤ 4 * n := by
  have := Nat.pow_log_le_self 2 hn
  rw [pow_succ, pow_succ]
  omega

lemma recip_large_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ) (ha : 1 ≤ a)
    (hPcard : P.card ≤ 2 ^ (6 * a)) :
    ∑ p ∈ P.filter (fun p => 2 ^ a < p), (1 / p : ℝ) ≤ 21 := by
  have h := recip_sum_le (P.filter (fun p => 2 ^ a < p)) (fun p hp => hP p (mem_filter.mp hp).1)
    a (6 * a) ha (by omega) (fun p hp => (mem_filter.mp hp).2)
  have hc1 : ((P.filter (fun p => 2 ^ a < p)).card : ℝ) ≤ 2 ^ (6 * a) := by
    exact_mod_cast (card_filter_le _ _).trans hPcard
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (4 : ℝ) * ((6 * a : ℕ) - a) / a = 20 := by push_cast; field_simp; ring
  have h2 : ((P.filter (fun p => 2 ^ a < p)).card : ℝ) / 2 ^ (6 * a) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hc1
  rw [h1] at h; linarith

lemma small_primes_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T : ℕ) :
    (P.filter (fun p => ¬ T < p)).card ≤ T := by
  have hsub : (P.filter (fun p => ¬ T < p)) ⊆ Icc 1 T := by
    intro p hp
    simp only [mem_filter, not_lt] at hp
    simp only [mem_Icc]
    exact ⟨(hP p hp.1).one_lt.le, hp.2⟩
  have := card_le_card hsub
  simpa using this

/-- `Σ |Ω p| / p ≤ 25 n`. -/
lemma lam_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Ω : ℕ → Finset ℕ) (n a : ℕ) (ha : 1 ≤ a)
    (hω : ∀ p ∈ P, (Ω p).card ≤ n) (hlt : ∀ p ∈ P, (Ω p).card < p)
    (hPcard : P.card ≤ 2 ^ (6 * a)) (hT4 : 2 ^ a ≤ 4 * n) :
    ∑ p ∈ P, ((Ω p).card / p : ℝ) ≤ 25 * n := by
  have hppos : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hP p hp).pos
  rw [← sum_filter_add_sum_filter_not P (fun p => 2 ^ a < p)]
  have hR := recip_large_le P hP a ha hPcard
  have h1 : ∑ p ∈ P.filter (fun p => 2 ^ a < p), ((Ω p).card / p : ℝ) ≤
      n * ∑ p ∈ P.filter (fun p => 2 ^ a < p), (1 / p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp0 := hppos p (mem_filter.mp hp).1
    rw [mul_one_div]
    apply div_le_div_of_nonneg_right _ hp0.le
    exact_mod_cast hω p (mem_filter.mp hp).1
  have h2 : ∑ p ∈ P.filter (fun p => ¬ 2 ^ a < p), ((Ω p).card / p : ℝ) ≤ 4 * n := by
    calc ∑ p ∈ P.filter (fun p => ¬ 2 ^ a < p), ((Ω p).card / p : ℝ)
          ≤ ∑ p ∈ P.filter (fun p => ¬ 2 ^ a < p), (1 : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hp0 := hppos p (mem_filter.mp hp).1
          rw [div_le_one hp0]
          exact_mod_cast (hlt p (mem_filter.mp hp).1).le
      _ = (P.filter (fun p => ¬ 2 ^ a < p)).card := by simp
      _ ≤ 4 * n := by exact_mod_cast (small_primes_card P hP (2 ^ a)).trans hT4
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h3 := mul_le_mul_of_nonneg_left hR hn0
  linarith

/-- `V ≥ 1 / (4^(4n) e^(42 n))`. -/
lemma V_low (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (Ω : ℕ → Finset ℕ) (n a : ℕ) (ha : 1 ≤ a)
    (hω : ∀ p ∈ P, (Ω p).card ≤ n) (hlt : ∀ p ∈ P, (Ω p).card < p)
    (hPcard : P.card ≤ 2 ^ (6 * a)) (hnT : 2 * n < 2 ^ a) (hT4 : 2 ^ a ≤ 4 * n) :
    1 / (4 ^ (4 * n) * Real.exp (42 * n)) ≤ ∏ p ∈ P, (1 - ((Ω p).card / p : ℝ)) := by
  have hV := density_lower P hP Ω n (2 ^ a) hω hlt hnT
  have hR := recip_large_le P hP a ha hPcard
  have hR0 : 0 ≤ ∑ p ∈ P.filter (fun p => 2 ^ a < p), (1 / p : ℝ) :=
    sum_nonneg (fun p _ => by positivity)
  refine le_trans ?_ hV
  have hprim : (primorial (2 ^ a) : ℝ) ≤ 4 ^ (4 * n) := by
    have h1 := primorial_le_four_pow (2 ^ a)
    have h2 : 4 ^ (2 ^ a) ≤ 4 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) hT4
    exact_mod_cast h1.trans h2
  have hprimpos : (0 : ℝ) < primorial (2 ^ a) := by exact_mod_cast primorial_pos _
  set R := ∑ p ∈ P.filter (fun p => 2 ^ a < p), (1 / p : ℝ)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hexp : Real.exp (-(42 * n : ℝ)) ≤ Real.exp (-2 * n * R) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hR hn0
    linarith
  calc 1 / (4 ^ (4 * n) * Real.exp (42 * n)) = Real.exp (-(42 * n : ℝ)) / 4 ^ (4 * n) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ Real.exp (-2 * n * R) / primorial (2 ^ a) := by
        apply div_le_div₀ (Real.exp_pos _).le hexp hprimpos hprim

/-- Tail term: `e_{J+1}(g) ≤ V / 2` for `J = 124 n + 1`. -/
lemma esym_tail_le (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) (n : ℕ)
    (hlam : ∑ p ∈ P, g p ≤ 25 * n) :
    esym P g (124 * n + 1 + 1) ≤ 1 / (2 * (4 ^ (4 * n) * Real.exp (42 * n))) := by
  set J := 124 * n + 1
  have h1 := factorial_mul_esym_le P g hg (J + 1)
  have hfac : (0 : ℝ) < (J + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hS0 : 0 ≤ ∑ p ∈ P, g p := sum_nonneg hg
  have h2 : (3 * ∑ p ∈ P, g p) ^ (J + 1) / ((J + 1).factorial : ℝ) ≤ Real.exp (3 * ∑ p ∈ P, g p) := by
    exact Real.pow_div_factorial_le_exp _ (by linarith) _
  have hes0 : 0 ≤ esym P g (J + 1) := esym_nonneg P g hg _
  have h3 : esym P g (J + 1) * 3 ^ (J + 1) ≤ Real.exp (3 * ∑ p ∈ P, g p) := by
    refine le_trans ?_ h2
    rw [le_div_iff₀ hfac, mul_pow]
    have := mul_le_mul_of_nonneg_left h1 (pow_nonneg (show (0:ℝ) ≤ 3 by norm_num) (J + 1))
    linarith
  have h4 : Real.exp (3 * ∑ p ∈ P, g p) ≤ 3 ^ (75 * n) := by
    calc Real.exp (3 * ∑ p ∈ P, g p) ≤ Real.exp ((75 * n : ℕ) : ℝ) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith
      _ ≤ 3 ^ (75 * n) := exp_nat_le_three_pow _
  have e1 : Real.exp (42 * n) ≤ 3 ^ (42 * n) := by
    have := exp_nat_le_three_pow (42 * n); push_cast at this; exact this
  have e2 : (4 : ℝ) ^ (4 * n) ≤ 3 ^ (6 * n) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have e3 : (2 : ℝ) * (3 ^ (6 * n) * 3 ^ (42 * n)) * 3 ^ (75 * n) ≤ 3 ^ (J + 1) := by
    rw [← pow_add, mul_assoc, ← pow_add]
    calc (2 : ℝ) * 3 ^ (6 * n + 42 * n + 75 * n) ≤ 3 * 3 ^ (6 * n + 42 * n + 75 * n) := by
          have := pow_pos (show (0:ℝ) < 3 by norm_num) (6 * n + 42 * n + 75 * n)
          linarith
      _ = 3 ^ (6 * n + 42 * n + 75 * n + 1) := by ring
      _ ≤ 3 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 : 2 * (4 ^ (4 * n) * Real.exp (42 * n)) * 3 ^ (75 * n) ≤ (3 : ℝ) ^ (J + 1) := by
    refine le_trans ?_ e3
    gcongr
  have hpos : (0 : ℝ) < 2 * (4 ^ (4 * n) * Real.exp (42 * n)) := by positivity
  rw [le_div_iff₀ hpos]
  have h6 : esym P g (J + 1) * 3 ^ (J + 1) ≤ 3 ^ (75 * n) := h3.trans h4
  have h7 := mul_le_mul_of_nonneg_left h5 hes0
  have h8 : (0:ℝ) < 3 ^ (75 * n) := by positivity
  nlinarith

/-- Error term `Σ_{j ≤ J} e_j(c) ≤ (J+1) M^J` when `Σ c ≤ M - 1`. -/
lemma err_le (P : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ p ∈ P, 0 ≤ c p) (M : ℝ) (hM : ∑ p ∈ P, c p ≤ M)
    (hM1 : 1 ≤ M) (J : ℕ) :
    ∑ j ∈ range (J + 1), esym P c j ≤ (J + 1) * M ^ J := by
  calc ∑ j ∈ range (J + 1), esym P c j ≤ ∑ j ∈ range (J + 1), M ^ J := by
        apply sum_le_sum
        intro j hj
        have hjJ : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have h1 := factorial_mul_esym_le P c hc j
        have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hS0 : 0 ≤ ∑ p ∈ P, c p := sum_nonneg hc
        have he0 : 0 ≤ esym P c j := esym_nonneg P c hc j
        calc esym P c j ≤ (j.factorial : ℝ) * esym P c j := by
              have := mul_le_mul_of_nonneg_right hf he0; linarith
          _ ≤ (∑ p ∈ P, c p) ^ j := h1
          _ ≤ M ^ j := pow_le_pow_left₀ hS0 hM j
          _ ≤ M ^ J := pow_le_pow_right₀ hM1 hjJ
    _ = (J + 1) * M ^ J := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Residue avoidance (pure sieve): at most `2^(6a)` primes, at most `n` residues each, not all
residues: every interval of length `Lb n` contains a survivor. -/
theorem residue_avoid (n : ℕ) (hn : 2 ≤ n) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Ω : ℕ → Finset ℕ) (hΩ : ∀ p ∈ P, Ω p ⊆ range p) (hω : ∀ p ∈ P, (Ω p).card ≤ n)
    (hlt : ∀ p ∈ P, (Ω p).card < p) (hPcard : P.card ≤ 2 ^ (6 * (Nat.log 2 n + 2))) (N : ℕ) :
    ∃ u ∈ Ico N (N + Lb n), avoidAll P Ω u := by
  have hnT := two_n_lt_T n
  have hT4 := T_le_four_n n (by omega)
  have hJodd : Odd (124 * n + 1) := ⟨62 * n, by omega⟩
  have hsieve := sieve_lower P hP Ω hΩ (124 * n + 1) hJodd N (Lb n)
  have hg0 : ∀ p ∈ P, (0 : ℝ) ≤ (Ω p).card / p := fun p _ => by positivity
  have hlam := lam_le P hP Ω n (Nat.log 2 n + 2) (by omega) hω hlt hPcard hT4
  have hV := V_low P hP Ω n (Nat.log 2 n + 2) (by omega) hω hlt hPcard hnT hT4
  have htail := esym_tail_le P (fun p => ((Ω p).card / p : ℝ)) hg0 n hlam
  set M : ℝ := ((1 + n * 2 ^ (6 * (Nat.log 2 n + 2)) : ℕ) : ℝ) with hMdef
  have hc0 : ∀ p ∈ P, (0 : ℝ) ≤ (Ω p).card := fun p _ => by positivity
  have hcsum : ∑ p ∈ P, ((Ω p).card : ℝ) ≤ M := by
    have h1 : ∑ p ∈ P, ((Ω p).card : ℝ) ≤ ∑ p ∈ P, (n : ℝ) := by
      apply sum_le_sum; intro p hp; exact_mod_cast hω p hp
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : (P.card : ℝ) ≤ 2 ^ (6 * (Nat.log 2 n + 2)) := by exact_mod_cast hPcard
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ n by positivity)
    have h4 : (2 : ℝ) ^ (6 * (Nat.log 2 n + 2)) * n = n * 2 ^ (6 * (Nat.log 2 n + 2)) := mul_comm _ _
    rw [hMdef]; push_cast; linarith
  have hM1 : (1 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast Nat.le_add_right 1 _
  have herr := err_le P (fun p => ((Ω p).card : ℝ)) hc0 M hcsum hM1 (124 * n + 1)
  set D : ℝ := 2 * (4 ^ (4 * n) * Real.exp (42 * n)) with hD
  have hDpos : 0 < D := by positivity
  have hVe : 1 / D ≤ ∏ p ∈ P, (1 - ((Ω p).card / p : ℝ)) - esym P (fun p => ((Ω p).card / p : ℝ)) (124 * n + 1 + 1) := by
    have : 1 / (4 ^ (4 * n) * Real.exp (42 * n)) = 2 * (1 / D) := by rw [hD]; field_simp
    linarith
  have e1 : Real.exp (42 * n) ≤ 3 ^ (42 * n) := by
    have := exp_nat_le_three_pow (42 * n); push_cast at this; exact this
  have hLbR : ((Lb n : ℕ) : ℝ) = 2 * 4 ^ (4 * n) * 3 ^ (42 * n) * ((124 * n + 1 : ℕ) + 1) * M ^ (124 * n + 1) + 1 := by
    simp only [Lb, hMdef]; push_cast; ring
  have hE0 : (0 : ℝ) ≤ ((124 * n + 1 : ℕ) + 1) * M ^ (124 * n + 1) := by positivity
  have hDle : D ≤ 2 * 4 ^ (4 * n) * 3 ^ (42 * n) := by
    rw [hD, ← mul_assoc]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have hkey : ((124 * n + 1 : ℕ) + 1) * M ^ (124 * n + 1) < (Lb n : ℝ) * (1 / D) := by
    rw [mul_one_div, lt_div_iff₀ hDpos, hLbR]
    have h1 := mul_le_mul_of_nonneg_left hDle hE0
    have e : ((124 * n + 1 : ℕ) + 1 : ℝ) * M ^ (124 * n + 1) * (2 * 4 ^ (4 * n) * 3 ^ (42 * n)) =
        2 * 4 ^ (4 * n) * 3 ^ (42 * n) * ((124 * n + 1 : ℕ) + 1) * M ^ (124 * n + 1) := by ring
    linarith
  have hL0 : (0 : ℝ) ≤ (Lb n : ℕ) := Nat.cast_nonneg _
  have hcount : (0 : ℝ) < cnt (avoidAll P Ω) N (N + Lb n) := by
    refine lt_of_lt_of_le ?_ hsieve
    have h1 := mul_le_mul_of_nonneg_left hVe hL0
    linarith
  have hpos : 0 < cnt (avoidAll P Ω) N (N + Lb n) := by exact_mod_cast hcount
  unfold cnt at hpos
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩


/-- Coprime grid: sums at distinct positions are coprime. -/
def Grid (G H : Finset ℕ) : Prop :=
  ∀ g ∈ G, ∀ h ∈ H, ∀ g' ∈ G, ∀ h' ∈ H, (g, h) ≠ (g', h') → Nat.Coprime (g + h) (g' + h')

lemma Grid.symm {G H : Finset ℕ} (hG : Grid G H) : Grid H G := by
  intro h hh g hg h' hh' g' hg' hne
  rw [add_comm h g, add_comm h' g']
  exact hG g hg h hh g' hg' h' hh' (fun e => hne (by simp_all [Prod.ext_iff]))

lemma Grid.mono {G H G' H' : Finset ℕ} (hG : Grid G H) (h1 : G' ⊆ G) (h2 : H' ⊆ H) : Grid G' H' :=
  fun g hg h hh g' hg' h' hh' hne => hG g (h1 hg) h (h2 hh) g' (h1 hg') h' (h2 hh') hne

/-- The residues `-h mod p`, `h ∈ H`. -/
def negRes (H : Finset ℕ) (p : ℕ) : Finset ℕ := H.image (fun h => (p - h % p) % p)

lemma negRes_sub (H : Finset ℕ) (p : ℕ) (hp : 0 < p) : negRes H p ⊆ range p := by
  intro r hr
  obtain ⟨h, -, rfl⟩ := mem_image.mp hr
  exact mem_range.mpr (Nat.mod_lt _ hp)

lemma mem_negRes_iff {H : Finset ℕ} {p u : ℕ} (hp : 0 < p) :
    u % p ∈ negRes H p ↔ ∃ h ∈ H, p ∣ u + h := by
  unfold negRes
  simp only [mem_image]
  constructor
  · rintro ⟨h, hh, he⟩
    refine ⟨h, hh, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← he]
    have h1 : h % p < p := Nat.mod_lt _ hp
    rcases Nat.eq_zero_or_pos (h % p) with h0 | h0
    · rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (show p - h % p < p by omega)]
      rw [show p - h % p + h % p = p by omega]
      exact Nat.mod_self p
  · rintro ⟨h, hh, hd⟩
    refine ⟨h, hh, ?_⟩
    have := (Nat.dvd_iff_mod_eq_zero ..).mp hd
    rw [Nat.add_mod] at this
    have h1 : h % p < p := Nat.mod_lt _ hp
    have h2 : u % p < p := Nat.mod_lt _ hp
    rcases Nat.eq_zero_or_pos (h % p) with h0 | h0
    · rw [h0] at this ⊢; simp at this; simp [Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show p - h % p < p by omega)]
      have : (u % p + h % p) = p := by
        have h3 : u % p + h % p < 2 * p := by omega
        rcases Nat.lt_or_ge (u % p + h % p) p with h4 | h4
        · rw [Nat.mod_eq_of_lt h4] at this; omega
        · have : (u % p + h % p) % p = u % p + h % p - p := by
            rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)]
          omega
      omega

/-- A grid with two distinct rows: `H` does not cover all residues mod `p`. -/
lemma negRes_card_lt {G H : Finset ℕ} (hG : Grid G H) {g1 g2 : ℕ} (h1 : g1 ∈ G) (h2 : g2 ∈ G)
    (h12 : g1 ≠ g2) {p : ℕ} (hp : p.Prime) : (negRes H p).card < p := by
  by_contra hcon
  push Not at hcon
  have hsub := negRes_sub H p hp.pos
  have heq : negRes H p = range p := eq_of_subset_of_card_le hsub (by simpa using hcon)
  have hm1 : g1 % p ∈ negRes H p := by rw [heq]; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hm2 : g2 % p ∈ negRes H p := by rw [heq]; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  obtain ⟨k1, hk1, hd1⟩ := (mem_negRes_iff hp.pos).mp hm1
  obtain ⟨k2, hk2, hd2⟩ := (mem_negRes_iff hp.pos).mp hm2
  have hc := hG g1 h1 k1 hk1 g2 h2 k2 hk2 (fun e => h12 (Prod.ext_iff.mp e).1)
  exact hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hd1 hc).eq_one_of_dvd hd2)

lemma card_primeFactors_le_of_le {s K : ℕ} (hs : s ≤ 2 ^ K) : s.primeFactors.card ≤ K := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  have h1 : 2 ^ s.primeFactors.card ≤ ∏ p ∈ s.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ s.primeFactors, p ≤ s := Nat.le_of_dvd hs0 (Nat.prod_primeFactors_dvd s)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (h1.trans (h2.trans hs))

/-- The relevant moduli: sums of the grid and positive differences of `H`. -/
def relevant (G H : Finset ℕ) : Finset ℕ :=
  (G ×ˢ H).image (fun gh => gh.1 + gh.2) ∪
    ((H ×ˢ H).filter (fun hh => hh.1 < hh.2)).image (fun hh => hh.2 - hh.1)

lemma no_common_prime {a b : ℕ} (h : ∀ q, q.Prime → q ∣ a → q ∣ b → False) : Nat.Coprime a b :=
  Nat.coprime_of_dvd (fun q hq h1 h2 => h q hq h1 h2)

/-- One-coordinate extension: a row-compatible integer in every interval of length `Lb n`. -/
theorem grid_extend (n K : ℕ) (hn : 2 ≤ n) (G H : Finset ℕ) (hG : Grid G H)
    {g1 g2 : ℕ} (hg1 : g1 ∈ G) (hg2 : g2 ∈ G) (h12 : g1 ≠ g2)
    (hGc : G.card ≤ n) (hHc : H.card ≤ n) (hpos : ∀ g ∈ G, 1 ≤ g)
    (hGK : ∀ g ∈ G, g ≤ 2 ^ K) (hHK : ∀ h ∈ H, h ≤ 2 ^ K)
    (hKn : 2 * n ^ 2 * (K + 1) ≤ 2 ^ (6 * (Nat.log 2 n + 2))) (N : ℕ) :
    ∃ u ∈ Ico N (N + Lb n), Grid (insert u G) H := by
  set P := (relevant G H).biUnion Nat.primeFactors with hP
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨s, -, hs⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hs
  have hrel_le : ∀ s ∈ relevant G H, s ≤ 2 ^ (K + 1) := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · obtain ⟨⟨g, h⟩, hgh, rfl⟩ := mem_image.mp hs
      obtain ⟨hg, hh⟩ := mem_product.mp hgh
      have := hGK g hg; have := hHK h hh
      rw [pow_succ]; simp only; omega
    · obtain ⟨⟨h, h'⟩, hhh, rfl⟩ := mem_image.mp hs
      obtain ⟨hh, hh'⟩ := mem_product.mp (mem_filter.mp hhh).1
      have := hHK h' hh'
      rw [pow_succ]; simp only; omega
  have hrel_card : (relevant G H).card ≤ 2 * n ^ 2 := by
    unfold relevant
    refine (card_union_le _ _).trans ?_
    have h1 : ((G ×ˢ H).image (fun gh => gh.1 + gh.2)).card ≤ n ^ 2 := by
      refine card_image_le.trans ?_
      rw [card_product, sq]; exact Nat.mul_le_mul hGc hHc
    have h2 : (((H ×ˢ H).filter (fun hh => hh.1 < hh.2)).image (fun hh => hh.2 - hh.1)).card ≤ n ^ 2 := by
      refine card_image_le.trans ((card_filter_le _ _).trans ?_)
      rw [card_product, sq]; exact Nat.mul_le_mul hHc hHc
    omega
  have hPcard : P.card ≤ 2 ^ (6 * (Nat.log 2 n + 2)) := by
    refine (card_biUnion_le).trans (le_trans ?_ hKn)
    calc ∑ s ∈ relevant G H, s.primeFactors.card ≤ ∑ s ∈ relevant G H, (K + 1) :=
          sum_le_sum (fun s hs => card_primeFactors_le_of_le (hrel_le s hs))
      _ = (relevant G H).card * (K + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * n ^ 2 * (K + 1) := Nat.mul_le_mul_right _ hrel_card
  obtain ⟨u, hu, hav⟩ := residue_avoid n hn P hPprime (negRes H)
    (fun p hp => negRes_sub H p (hPprime p hp).pos)
    (fun p hp => card_image_le.trans hHc)
    (fun p hp => negRes_card_lt hG hg1 hg2 h12 (hPprime p hp)) hPcard N
  refine ⟨u, hu, ?_⟩
  -- key: no prime of a relevant number divides some `u + h`
  have hkey : ∀ q, q.Prime → ∀ s ∈ relevant G H, s ≠ 0 → q ∣ s → ∀ h ∈ H, q ∣ u + h → False := by
    intro q hq s hs hs0 hqs h hh hqu
    have hqP : q ∈ P := mem_biUnion.mpr ⟨s, hs, Nat.mem_primeFactors.mpr ⟨hq, hqs, hs0⟩⟩
    exact hav q hqP ((mem_negRes_iff hq.pos).mpr ⟨h, hh, hqu⟩)
  have hsum_mem : ∀ g ∈ G, ∀ h ∈ H, g + h ∈ relevant G H := by
    intro g hg h hh
    exact mem_union_left _ (mem_image.mpr ⟨(g, h), mem_product.mpr ⟨hg, hh⟩, rfl⟩)
  have hdiff_mem : ∀ h ∈ H, ∀ h' ∈ H, h < h' → h' - h ∈ relevant G H := by
    intro h hh h' hh' hlt
    exact mem_union_right _ (mem_image.mpr ⟨(h, h'), mem_filter.mpr ⟨mem_product.mpr ⟨hh, hh'⟩, hlt⟩, rfl⟩)
  -- same row u, different columns
  have hrow : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Nat.Coprime (u + h) (u + h') := by
    intro h hh h' hh' hne
    apply no_common_prime
    intro q hq h1 h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hd : q ∣ h' - h := by
        have := Nat.dvd_sub h2 h1
        rwa [show u + h' - (u + h) = h' - h by omega] at this
      exact hkey q hq _ (hdiff_mem h hh h' hh' hlt) (by omega) hd h hh h1
    · have hd : q ∣ h - h' := by
        have := Nat.dvd_sub h1 h2
        rwa [show u + h - (u + h') = h - h' by omega] at this
      exact hkey q hq _ (hdiff_mem h' hh' h hh hlt) (by omega) hd h' hh' h2
  -- row u against an old entry
  have hold : ∀ h ∈ H, ∀ g ∈ G, ∀ h' ∈ H, Nat.Coprime (u + h) (g + h') := by
    intro h hh g hg h' hh'
    apply no_common_prime
    intro q hq h1 h2
    have := hpos g hg
    exact hkey q hq _ (hsum_mem g hg h' hh') (by omega) h2 h hh h1
  have memG : ∀ y, y ∈ insert u G → y ≠ u → y ∈ G := fun y hy hne => (mem_insert.mp hy).resolve_left hne
  intro x hx h hh x' hx' h' hh' hne
  by_cases hxu : x = u <;> by_cases hx'u : x' = u
  · subst hxu; subst hx'u
    exact hrow h hh h' hh' (fun e => hne (by rw [e]))
  · subst hxu
    exact hold h hh x' (memG x' hx' hx'u) h' hh'
  · subst hx'u
    exact (hold h' hh' x (memG x hx hxu) h hh).symm
  · exact hG x (memG x hx hxu) h hh x' (memG x' hx' hx'u) h' hh' hne


lemma add_two_le_two_mul (X : ℕ) (h : 2 ≤ X) : X + 1 + 1 ≤ 2 * X := by omega

lemma Lb_succ_le (m : ℕ) (hm : 1 ≤ m) : Lb m + 1 ≤ 2 ^ (2000 * m * (Nat.log 2 m + 1)) := by
  set ℓ := Nat.log 2 m with hℓ
  have hl1 : 2 ^ ℓ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hl2 : m < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have f1 : 4 ^ (4 * m) = 2 ^ (8 * m) := by
    rw [show 8 * m = 2 * (4 * m) by ring, pow_mul 2 2 (4 * m)]; norm_num
  have f2 : 3 ^ (42 * m) ≤ 2 ^ (84 * m) := by
    rw [show 84 * m = 2 * (42 * m) by ring, pow_mul 2 2 (42 * m)]
    exact Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by norm_num) (42 * m)
  have f3 : 124 * m + 2 ≤ 2 ^ (ℓ + 8) := by
    have e1 : 2 ^ (ℓ + 8) = 2 ^ ℓ * 256 := by rw [pow_add]; norm_num
    have e2 : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := by rw [pow_add]; norm_num
    rw [e1]; rw [e2] at hl2; omega
  have f4 : 1 + m * 2 ^ (6 * (ℓ + 2)) ≤ 2 ^ (7 * ℓ + 14) := by
    have : m * 2 ^ (6 * (ℓ + 2)) < 2 ^ (ℓ + 1) * 2 ^ (6 * (ℓ + 2)) :=
      Nat.mul_lt_mul_of_pos_right hl2 (by positivity)
    rw [← pow_add] at this
    have h2 : 2 ^ (ℓ + 1 + 6 * (ℓ + 2)) * 2 = 2 ^ (7 * ℓ + 14) := by
      rw [← pow_succ]; congr 1; ring
    calc 1 + m * 2 ^ (6 * (ℓ + 2)) = m * 2 ^ (6 * (ℓ + 2)) + 1 := by ring
      _ ≤ 2 ^ (ℓ + 1 + 6 * (ℓ + 2)) := this
      _ ≤ 2 ^ (ℓ + 1 + 6 * (ℓ + 2)) * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
      _ = 2 ^ (7 * ℓ + 14) := h2
  have f5 : (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1) ≤ 2 ^ ((7 * ℓ + 14) * (124 * m + 1)) := by
    rw [pow_mul 2 (7 * ℓ + 14) (124 * m + 1)]; exact Nat.pow_le_pow_left f4 _
  have hprod : 2 * 4 ^ (4 * m) * 3 ^ (42 * m) * (124 * m + 2) * (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1)
      ≤ 2 ^ (1 + 8 * m + 84 * m + (ℓ + 8) + (7 * ℓ + 14) * (124 * m + 1)) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) f1.le) f2) f3) f5
    have heq : 2 * 2 ^ (8 * m) * 2 ^ (84 * m) * 2 ^ (ℓ + 8) * 2 ^ ((7 * ℓ + 14) * (124 * m + 1))
        = 2 ^ (1 + 8 * m + 84 * m + (ℓ + 8) + (7 * ℓ + 14) * (124 * m + 1)) := by ring
    exact h1.trans heq.le
  have hge1 : 2 ≤ 2 * 4 ^ (4 * m) * 3 ^ (42 * m) * (124 * m + 2) * (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1) := by
    have a1 : 1 ≤ 4 ^ (4 * m) := Nat.one_le_pow _ _ (by norm_num)
    have a2 : 1 ≤ 3 ^ (42 * m) := Nat.one_le_pow _ _ (by norm_num)
    have a3 : 1 ≤ 124 * m + 2 := by omega
    have a4 : 1 ≤ (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1) := Nat.one_le_pow _ _ (by positivity)
    calc 2 = 2 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl a1) a2) a3) a4
  have hexp : 1 + 8 * m + 84 * m + (ℓ + 8) + (7 * ℓ + 14) * (124 * m + 1) + 1 ≤ 2000 * m * (ℓ + 1) := by
    have h1 : ℓ ≤ ℓ * m := Nat.le_mul_of_pos_right ℓ hm
    have e : (7 * ℓ + 14) * (124 * m + 1) = 868 * (ℓ * m) + 7 * ℓ + 1736 * m + 14 := by ring
    have e2 : 2000 * m * (ℓ + 1) = 2000 * (ℓ * m) + 2000 * m := by ring
    rw [e, e2]
    generalize ℓ * m = P at h1 ⊢
    omega
  unfold Lb
  rw [← hℓ]
  calc 2 * 4 ^ (4 * m) * 3 ^ (42 * m) * (124 * m + 2) * (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1) + 1 + 1
      ≤ 2 * (2 * 4 ^ (4 * m) * 3 ^ (42 * m) * (124 * m + 2) * (1 + m * 2 ^ (6 * (ℓ + 2))) ^ (124 * m + 1)) := by
        exact add_two_le_two_mul _ hge1
    _ ≤ 2 * 2 ^ (1 + 8 * m + 84 * m + (ℓ + 8) + (7 * ℓ + 14) * (124 * m + 1)) :=
        Nat.mul_le_mul_left 2 hprod
    _ = 2 ^ (1 + 8 * m + 84 * m + (ℓ + 8) + (7 * ℓ + 14) * (124 * m + 1) + 1) := by ring
    _ ≤ 2 ^ (2000 * m * (ℓ + 1)) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The scales (offset `c`, used with `c = 2001`): the element added at stage `k+1` lies in
`(Y c k, Y c (k+1)]`. -/
def Y (c : ℕ) : ℕ → ℕ
  | 0 => 7
  | k + 1 => Y c k + Lb (k + 1 + c) + 1

lemma Y_succ (c k : ℕ) : Y c (k + 1) = Y c k + Lb (k + 1 + c) + 1 := rfl

lemma Y_zero (c : ℕ) : Y c 0 = 7 := rfl

lemma Y_mono_succ (c k : ℕ) : Y c k < Y c (k + 1) := by rw [Y_succ]; omega

lemma Y_ge (c k : ℕ) : k ≤ Y c k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := Y_mono_succ c k; omega

lemma Y_mono (c : ℕ) {j k : ℕ} (h : j ≤ k) : Y c j ≤ Y c k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Y_mono_succ c k).le

lemma log_mono_succ (n : ℕ) : Nat.log 2 n ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)

/-- `Y k ≤ 2^(2001 n_k (log₂ n_k + 1))` with `n_k = k + c`. -/
lemma Y_le (c : ℕ) (hc : 2 ≤ c) (k : ℕ) : Y c k ≤ 2 ^ (2001 * (k + c) * (Nat.log 2 (k + c) + 1)) := by
  induction k with
  | zero =>
    rw [Y_zero]
    have h3 : 3 ≤ 2001 * (0 + c) * (Nat.log 2 (0 + c) + 1) := by
      have h1 : 2001 * 1 * 1 ≤ 2001 * (0 + c) * (Nat.log 2 (0 + c) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      omega
    calc 7 ≤ 2 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h3
  | succ k ih =>
    rw [Y_succ]
    have hL := Lb_succ_le (k + 1 + c) (by omega)
    have hlog := log_mono_succ (k + c)
    rw [show k + c + 1 = k + 1 + c by ring] at hlog
    set e := 2001 * (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1) with he
    have h1 : 2001 * (k + c) * (Nat.log 2 (k + c) + 1) + 1 ≤ e := by
      have h0 : 2001 * (k + c) * (Nat.log 2 (k + c) + 1) ≤ 2001 * (k + c) * (Nat.log 2 (k + 1 + c) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have e1 : e = 2001 * (k + c) * (Nat.log 2 (k + 1 + c) + 1) + 2001 * (Nat.log 2 (k + 1 + c) + 1) := by
        rw [he]; ring
      omega
    have h2 : 2000 * (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1) + 1 ≤ e := by
      have e1 : e = 2000 * (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1) + (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1) := by
        rw [he]; ring
      have : 1 ≤ (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h3 : 2 ^ (2001 * (k + c) * (Nat.log 2 (k + c) + 1)) * 2 ≤ 2 ^ e := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h1
    have h4 : 2 ^ (2000 * (k + 1 + c) * (Nat.log 2 (k + 1 + c) + 1)) * 2 ≤ 2 ^ e := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h2
    show Y c k + Lb (k + 1 + c) + 1 ≤ 2 ^ e
    omega

lemma Y_le_cube (c : ℕ) (hc : 2001 ≤ c) (k : ℕ) : Y c k ≤ 2 ^ ((k + 1 + c) ^ 3) := by
  refine (Y_le c (by omega) k).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hl : Nat.log 2 (k + c) + 1 ≤ k + c := by
    have := Nat.log_lt_self 2 (show k + c ≠ 0 by omega)
    omega
  have h2001 : 2001 ≤ k + c := by omega
  have := Nat.mul_le_mul (Nat.mul_le_mul h2001 (le_refl (k + c))) hl
  calc 2001 * (k + c) * (Nat.log 2 (k + c) + 1) ≤ (k + c) * (k + c) * (k + c) := this
    _ ≤ (k + 1 + c) * (k + 1 + c) * (k + 1 + c) := by
      have h : k + c ≤ k + 1 + c := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul h h) h
    _ = (k + 1 + c) ^ 3 := by ring


lemma hKn_bound (n : ℕ) : 2 * n ^ 2 * (n ^ 3 + 1) ≤ 2 ^ (6 * (Nat.log 2 n + 2)) := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 2) := by
    rw [pow_succ]; omega
  have h3 : (n + 1) ^ 6 ≤ 2 ^ (6 * (Nat.log 2 n + 2)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2 6
  refine le_trans ?_ h3
  have e : (n + 1) ^ 6 = n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 := by ring
  have e2 : 2 * n ^ 2 * (n ^ 3 + 1) = 2 * n ^ 5 + 2 * n ^ 2 := by ring
  rw [e, e2]
  omega

/-- The element added at stage `k + 1` (a new row of `G` against `H`). -/
noncomputable def newElt (c k : ℕ) (G H : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ u ∈ Ico (Y c k + 1) (Y c k + 1 + Lb (k + 1 + c)), Grid (insert u G) H then
    Classical.choose h else 0

lemma newElt_spec (c k : ℕ) (G H : Finset ℕ)
    (h : ∃ u ∈ Ico (Y c k + 1) (Y c k + 1 + Lb (k + 1 + c)), Grid (insert u G) H) :
    newElt c k G H ∈ Ico (Y c k + 1) (Y c k + 1 + Lb (k + 1 + c)) ∧
      Grid (insert (newElt c k G H) G) H := by
  unfold newElt
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- The finite grids `(A_k, B_k)`. -/
noncomputable def stage (c : ℕ) : ℕ → Finset ℕ × Finset ℕ
  | 0 => ({1, 7}, {4, 6})
  | k + 1 =>
    if k % 2 = 0 then
      (insert (newElt c k (stage c k).1 (stage c k).2) (stage c k).1, (stage c k).2)
    else
      ((stage c k).1, insert (newElt c k (stage c k).2 (stage c k).1) (stage c k).2)

/-- Invariant of the construction. -/
def Inv (c k : ℕ) : Prop :=
  Grid (stage c k).1 (stage c k).2 ∧
  (∀ x ∈ (stage c k).1, 1 ≤ x ∧ x ≤ Y c k) ∧ (∀ x ∈ (stage c k).2, 1 ≤ x ∧ x ≤ Y c k) ∧
  (stage c k).1.card = 2 + (k + 1) / 2 ∧ (stage c k).2.card = 2 + k / 2

lemma inv_zero (c : ℕ) : Inv c 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Grid {1, 7} {4, 6}
    unfold Grid; decide
  · intro x hx
    simp only [stage, mem_insert, mem_singleton] at hx
    rw [Y_zero]; omega
  · intro x hx
    simp only [stage, mem_insert, mem_singleton] at hx
    rw [Y_zero]; omega
  · rfl
  · rfl

/-- One step of the construction keeps the invariant (generic in the side being extended). -/
lemma extend_step (c k : ℕ) (hc : 2001 ≤ c) (G H : Finset ℕ) (hG : Grid G H)
    (hGb : ∀ x ∈ G, 1 ≤ x ∧ x ≤ Y c k) (hHb : ∀ x ∈ H, 1 ≤ x ∧ x ≤ Y c k)
    (hGc : 2 ≤ G.card) (hGc' : G.card ≤ k + 1 + c) (hHc' : H.card ≤ k + 1 + c) :
    Grid (insert (newElt c k G H) G) H ∧ newElt c k G H ∉ G ∧
      Y c k < newElt c k G H ∧ newElt c k G H ≤ Y c (k + 1) := by
  obtain ⟨g1, hg1, g2, hg2, h12⟩ := one_lt_card.mp hGc
  have hcube := Y_le_cube c hc k
  have hex := grid_extend (k + 1 + c) ((k + 1 + c) ^ 3) (by omega) G H hG hg1 hg2 h12 hGc' hHc'
    (fun g hg => (hGb g hg).1) (fun g hg => (hGb g hg).2.trans hcube)
    (fun h hh => (hHb h hh).2.trans hcube) (hKn_bound _) (Y c k + 1)
  obtain ⟨hmem, hgrid⟩ := newElt_spec c k G H hex
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmem
  refine ⟨hgrid, ?_, by omega, ?_⟩
  · intro hin; have := (hGb _ hin).2; omega
  · rw [Y_succ]; omega

lemma inv_succ (c : ℕ) (hc : 2001 ≤ c) (k : ℕ) (hk : Inv c k) : Inv c (k + 1) := by
  obtain ⟨hG, hAb, hBb, hAc, hBc⟩ := hk
  have hYk := (Y_mono_succ c k).le
  rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
  · -- add a row to A
    have hst : stage c (k + 1) = (insert (newElt c k (stage c k).1 (stage c k).2) (stage c k).1,
        (stage c k).2) := by
      show (if k % 2 = 0 then _ else _) = _; rw [if_pos hpar]
    obtain ⟨hgrid, hnot, hlo, hhi⟩ := extend_step c k hc (stage c k).1 (stage c k).2 hG hAb hBb
      (by omega) (by omega) (by omega)
    rw [Inv, hst]
    refine ⟨hgrid, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨by omega, hhi⟩
      · exact ⟨(hAb x hx).1, (hAb x hx).2.trans hYk⟩
    · intro x hx; exact ⟨(hBb x hx).1, (hBb x hx).2.trans hYk⟩
    · rw [card_insert_of_notMem hnot, hAc]; omega
    · simp only; rw [hBc]; omega
  · -- add a column to B
    have hst : stage c (k + 1) = ((stage c k).1,
        insert (newElt c k (stage c k).2 (stage c k).1) (stage c k).2) := by
      show (if k % 2 = 0 then _ else _) = _; rw [if_neg (by omega)]
    obtain ⟨hgrid, hnot, hlo, hhi⟩ := extend_step c k hc (stage c k).2 (stage c k).1 hG.symm hBb hAb
      (by omega) (by omega) (by omega)
    rw [Inv, hst]
    refine ⟨hgrid.symm, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨(hAb x hx).1, (hAb x hx).2.trans hYk⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨by omega, hhi⟩
      · exact ⟨(hBb x hx).1, (hBb x hx).2.trans hYk⟩
    · simp only; rw [hAc]; omega
    · rw [card_insert_of_notMem hnot, hBc]; omega

lemma inv_all (c : ℕ) (hc : 2001 ≤ c) (k : ℕ) : Inv c k := by
  induction k with
  | zero => exact inv_zero c
  | succ k ih => exact inv_succ c hc k ih

lemma stage_mono_succ (c k : ℕ) : (stage c k).1 ⊆ (stage c (k + 1)).1 ∧ (stage c k).2 ⊆ (stage c (k + 1)).2 := by
  simp only [stage]
  split_ifs
  · exact ⟨subset_insert _ _, subset_refl _⟩
  · exact ⟨subset_refl _, subset_insert _ _⟩

lemma stage_mono (c : ℕ) {j k : ℕ} (h : j ≤ k) : (stage c j).1 ⊆ (stage c k).1 ∧ (stage c j).2 ⊆ (stage c k).2 := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨subset_refl _, subset_refl _⟩
  | succ k _ ih => exact ⟨ih.1.trans (stage_mono_succ c k).1, ih.2.trans (stage_mono_succ c k).2⟩


/-- The infinite sets. -/
def Aset (c : ℕ) : Set ℕ := {x | ∃ k, x ∈ (stage c k).1}
def Bset (c : ℕ) : Set ℕ := {x | ∃ k, x ∈ (stage c k).2}

lemma exists_gt_of_card {s : Finset ℕ} {a : ℕ} (h : a + 1 < s.card) : ∃ x ∈ s, a < x := by
  by_contra hcon
  push Not at hcon
  have : s ⊆ range (a + 1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hcon x hx))
  have := card_le_card this
  simp at this
  omega

lemma common_stage (c : ℕ) {a b a' b' : ℕ} (ha : a ∈ Aset c) (hb : b ∈ Bset c) (ha' : a' ∈ Aset c)
    (hb' : b' ∈ Bset c) : ∃ k, a ∈ (stage c k).1 ∧ b ∈ (stage c k).2 ∧ a' ∈ (stage c k).1 ∧
      b' ∈ (stage c k).2 := by
  obtain ⟨k1, h1⟩ := ha; obtain ⟨k2, h2⟩ := hb; obtain ⟨k3, h3⟩ := ha'; obtain ⟨k4, h4⟩ := hb'
  refine ⟨k1 + k2 + k3 + k4, ?_, ?_, ?_, ?_⟩
  · exact (stage_mono c (by omega)).1 h1
  · exact (stage_mono c (by omega)).2 h2
  · exact (stage_mono c (by omega)).1 h3
  · exact (stage_mono c (by omega)).2 h4

lemma sum_ne_of_grid {G H : Finset ℕ} (hG : Grid G H) (hpos : ∀ g ∈ G, 1 ≤ g) (hposH : ∀ h ∈ H, 1 ≤ h)
    {a b a' b' : ℕ} (ha : a ∈ G) (hb : b ∈ H) (ha' : a' ∈ G) (hb' : b' ∈ H) (hne : (a, b) ≠ (a', b')) :
    a + b ≠ a' + b' := by
  intro he
  have hc := hG a ha b hb a' ha' b' hb' hne
  rw [← he, Nat.coprime_self] at hc
  have := hpos a ha; have := hposH b hb
  omega



end E432

/- erdos-432.R1.H2 sieve block.
   The namespace Erdos387GuyH2 below (sections 1-5 of the beta-sieve) is copied unchanged from the merged
   proof proofs/Erdos387.erdos_387.variants.guy.R1.H2.lean of this repository (by @louie-zhang-ai, PR 17793):
   Rosser-Iwaniec beta-sieve, fundamental lemma of the combinatorial sieve for k linear forms.
   Added here: crt_count_Ioc_list_R / crt_count_Ioc_R (arbitrary k residues per prime instead of 0..k-1)
   and the namespace E432H2 statement sieve_lower, whose proof follows the final assembly of that file. -/
namespace Erdos387GuyH2

open Finset Filter Real
open scoped Classical

/- ### Section 1: Elementary Mertens Upper Bound from Chebyshev's theta bound -/

lemma theta_diff_nat (n : ℕ) (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hsub : n.primesLE = (if n.Prime then {n} else ∅) ∪ (n - 1).primesLE := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, h2⟩
    · simp only [Nat.mem_primesLE, Finset.mem_union, Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨hpn, hpp⟩
        have hne : p ≠ n := fun h => hp (h ▸ hpp)
        exact ⟨by omega, hpp⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
  rw [hsub]
  split_ifs with hp
  · have hnot : n ∉ (n - 1).primesLE := by
      simp only [Nat.mem_primesLE]; omega
    rw [Finset.singleton_union, Finset.sum_insert hnot]
    ring
  · simp

lemma sum_by_parts_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (f n - f (n - 1)) * g n =
      f b * g b - f a * g a +
        ∑ n ∈ Finset.Ico a b, f n * (g n - g (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, ih, Finset.sum_Ico_succ_top hm]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    ring

lemma sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f (n + 1) - f n) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma sum_Ico_telescope_rev (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (f n - f (n + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

lemma log_log_step (n : ℕ) (hn : 2 ≤ n) :
    1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) ≤
      2 * (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have hstep1 : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
    have heq : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    linarith
  have hstep2 : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_div hlogn1.ne' hlogn.ne']
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hlogn1 hlogn)
    have heq : 1 - (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ))⁻¹ =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
      field_simp
    linarith
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
    have hsq : ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
      have : n + 1 ≤ n * n := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hn1_pos hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have h1 : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
    rw [← div_div, div_le_div_iff_of_pos_right hlogn1]
    exact hstep1
  have h2 : 1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) ≤
      2 * (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma sum_inv_prime_Ioc_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) ≤
      3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ n ∈ Finset.Ioc a b,
        (Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ)) *
          (1 / ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [theta_diff_nat n (by omega)]
    split_ifs with hp
    · field_simp
    · simp
  rw [hsum_eq, sum_by_parts_Ioc (fun n => Chebyshev.theta (n : ℝ))
    (fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))) a b hab]
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hta_nonneg : 0 ≤ Chebyshev.theta (a : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact Finset.sum_nonneg fun p hp => Real.log_natCast_nonneg p
  have htb : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
      Real.log 4 / Real.log (a : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ b by positivity)
    have h2 : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
        (Real.log 4 * b) * (1 / ((b : ℝ) * Real.log (b : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (Real.log 4 * b) * (1 / ((b : ℝ) * Real.log (b : ℝ))) = Real.log 4 / Real.log (b : ℝ) := by
      field_simp
    have h4 : Real.log 4 / Real.log (b : ℝ) ≤ Real.log 4 / Real.log (a : ℝ) :=
      div_le_div_of_nonneg_left hlog4_pos.le hloga (Real.log_le_log ha_pos (by exact_mod_cast hab))
    linarith
  have hta : 0 ≤ Chebyshev.theta (a : ℝ) * (1 / ((a : ℝ) * Real.log (a : ℝ))) := by positivity
  have hmid : ∑ n ∈ Finset.Ico a b,
      Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      Real.log 4 * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico a b,
        Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
        Real.log 4 * (2 * (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
          (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      have hdiff_nonneg : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) :=
          mul_le_mul (by linarith) (Real.log_le_log hn_pos (by linarith)) hlogn.le (by positivity)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hle)
      have hth := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ n by positivity)
      have h1 := mul_le_mul_of_nonneg_right hth hdiff_nonneg
      have hsplit : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
          1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ≤
          1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) +
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
        have hid : (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) =
            1 / (((n : ℝ) + 1) * Real.log (n : ℝ)) +
              ((n : ℝ) / ((n : ℝ) + 1)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) := by
          field_simp; ring
        rw [hid]
        have hsub_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hlogn (Real.log_le_log hn_pos (by linarith)))
        have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        nlinarith
      have hll := log_log_step n hn2
      push_cast at h1 ⊢
      nlinarith
    calc ∑ n ∈ Finset.Ico a b,
          Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
        ≤ ∑ n ∈ Finset.Ico a b,
          Real.log 4 * (2 * (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
            (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) :=
          Finset.sum_le_sum hterm
      _ = Real.log 4 * (2 * ∑ n ∈ Finset.Ico a b,
              (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) +
            ∑ n ∈ Finset.Ico a b, (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = Real.log 4 * (2 * (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) +
            (1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ))) := by
          rw [sum_Ico_telescope (fun n => Real.log (Real.log (n : ℝ))) a b hab,
            sum_Ico_telescope_rev (fun n => 1 / Real.log (n : ℝ)) a b hab]
      _ ≤ Real.log 4 * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) := by
          rw [Real.log_div hlogb.ne' hloga.ne']
          have hinvb : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
          nlinarith
  have hratio_nn : 0 ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) :=
    Real.log_nonneg ((one_le_div hloga).mpr (Real.log_le_log ha_pos (by exact_mod_cast hab)))
  have hinva_nn : 0 ≤ 1 / Real.log (a : ℝ) := by positivity
  have htb' : Chebyshev.theta (b : ℝ) * (1 / ((b : ℝ) * Real.log (b : ℝ))) ≤
      (3 / 2 : ℝ) / Real.log (a : ℝ) :=
    htb.trans (div_le_div_of_nonneg_right hlog4.le hloga.le)
  have hmid' : ∑ n ∈ Finset.Ico a b,
      Chebyshev.theta (n : ℝ) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
        1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      (3 / 2 : ℝ) * (2 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 1 / Real.log (a : ℝ)) :=
    hmid.trans (mul_le_mul_of_nonneg_right hlog4.le (by positivity))
  have hdiv3 : (3 / 2 : ℝ) / Real.log (a : ℝ) + (3 / 2 : ℝ) * (1 / Real.log (a : ℝ)) =
      3 / Real.log (a : ℝ) := by ring
  linarith

lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have h1t : 0 < 1 - t := by linarith
  rw [inv_le_iff_one_le_mul₀' h1t]
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * t by linarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at hexp
  norm_num at hexp
  nlinarith

lemma prod_inv_one_sub_le (k a b : ℕ) (hk : 1 ≤ k) (ha : 2 * k < a) (hab : a ≤ b)
    (hlog : (1000 : ℝ) * k ≤ Real.log (a : ℝ))
    (S : Finset ℕ) (hS : S ⊆ (Finset.Ioc a b).filter Nat.Prime) :
    ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
      (101 / 100 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) := by
  have ha2 : 2 ≤ a := by omega
  have hloga : 0 < Real.log (a : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hlogb : 0 < Real.log (b : ℝ) :=
    lt_of_lt_of_le hloga (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab))
  have hkp_le : ∀ p ∈ S, (k : ℝ) / (p : ℝ) ≤ 1 / 2 := by
    intro p hp
    have hpa : a < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hS hp)).1).1
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    exact_mod_cast (show k * 2 ≤ 1 * p by omega)
  have h1 : ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹ ≤
      ∏ p ∈ S, Real.exp (2 * ((k : ℝ) / (p : ℝ))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hkp := hkp_le p hp
      have hpos : 0 < 1 - (k : ℝ) / (p : ℝ) := by linarith
      exact inv_nonneg.mpr hpos.le
    · exact inv_one_sub_le_exp_two_mul (by positivity) (hkp_le p hp)
  have h2 : ∏ p ∈ S, Real.exp (2 * ((k : ℝ) / (p : ℝ))) =
      Real.exp (2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ))) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun p _ => by ring)
  have h3 : ∑ p ∈ S, (1 / (p : ℝ)) ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun p _ _ => by positivity)
  have h4 := sum_inv_prime_Ioc_le a b ha2 hab
  have h5 : 2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) ≤
      (6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (6 / 1000 : ℝ) := by
    have hdiv : 6 * (k : ℝ) / Real.log (a : ℝ) ≤ 6 / 1000 := by
      rw [div_le_div_iff₀ hloga (by norm_num)]
      linarith
    have hmul : 2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) =
        (6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 6 * (k : ℝ) / Real.log (a : ℝ) := by
      push_cast; ring
    linarith
  have hexp6 : Real.exp (6 / 1000 : ℝ) ≤ 101 / 100 := by
    have h := Real.exp_bound (show |(6 / 1000 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
    norm_num [abs_le] at h
    linarith
  calc ∏ p ∈ S, (1 - (k : ℝ) / (p : ℝ))⁻¹
      ≤ Real.exp (2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ))) := h1.trans_eq h2
    _ ≤ Real.exp ((6 * k : ℕ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + (6 / 1000 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have : 2 * (k : ℝ) * ∑ p ∈ S, (1 / (p : ℝ)) ≤
            2 * (k : ℝ) * (3 * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + 3 / Real.log (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
        linarith
    _ = Real.exp (6 / 1000 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) := by
        rw [Real.exp_add, mul_comm, Real.exp_nat_mul, Real.exp_log (div_pos hlogb hloga)]
    _ ≤ (101 / 100 : ℝ) * (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ (6 * k) :=
        mul_le_mul_of_nonneg_right hexp6 (by positivity)

/- ### Section 2: Beta-Sieve Functional, Pointwise Inequality & Buchstab Identities -/

noncomputable def sieveSum (sign : Bool) (β : ℝ) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | false =>
      sieveSum false β D ps f - sieveSum true β (D / (p : ℝ)) ps (fun d => f (p * d))
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveSum true β D ps f - sieveSum false β (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveSum true β D ps f

noncomputable def sieveAbs (sign : Bool) (β : ℝ) (D : ℝ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], f => f 1
  | p :: ps, f =>
    match sign with
    | false =>
      sieveAbs false β D ps f + sieveAbs true β (D / (p : ℝ)) ps (fun d => f (p * d))
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveAbs true β D ps f + sieveAbs false β (D / (p : ℝ)) ps (fun d => f (p * d))
      else
        sieveAbs true β D ps f

lemma sieveSum_add (sign : Bool) (β D : ℝ) (ps : List ℕ) (f g : ℕ → ℝ) :
    sieveSum sign β D ps (fun d => f d + g d) =
      sieveSum sign β D ps f + sieveSum sign β D ps g := by
  induction ps generalizing sign D f g with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum]
    · rw [ih, ih]; ring
    · split_ifs
      · rw [ih, ih]; ring
      · exact ih true D f g

lemma sieveSum_smul (sign : Bool) (β D c : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    sieveSum sign β D ps (fun d => c * f d) = c * sieveSum sign β D ps f := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum]
    · rw [ih, ih]; ring
    · split_ifs
      · rw [ih, ih]; ring
      · exact ih true D f

lemma sieveSum_zero (sign : Bool) (β D : ℝ) (ps : List ℕ) :
    sieveSum sign β D ps (fun _ => 0) = 0 := by
  have := sieveSum_smul sign β D 0 ps (fun _ => 0)
  simpa using this

lemma abs_sieveSum_le (sign : Bool) (β D : ℝ) (ps : List ℕ) (f : ℕ → ℝ) :
    |sieveSum sign β D ps f| ≤ sieveAbs sign β D ps (fun d => |f d|) := by
  induction ps generalizing sign D f with
  | nil => simp [sieveSum, sieveAbs]
  | cons p ps ih =>
    cases sign <;> simp only [sieveSum, sieveAbs]
    · exact (abs_sub _ _).trans (add_le_add (ih false D f) (ih true (D / p) (fun d => f (p * d))))
    · split_ifs
      · exact (abs_sub _ _).trans (add_le_add (ih true D f) (ih false (D / p) (fun d => f (p * d))))
      · exact ih true D f

lemma sieveSum_indicator (β : ℝ) (ps : List ℕ) (bad : ℕ → Prop) :
    let ind : ℕ → ℝ := fun d => if ∀ q ∈ d.primeFactors, bad q then 1 else 0
    (∀ p ∈ ps, p.Prime) → ps.Nodup →
    (∀ D : ℝ, (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0) ≤ sieveSum true β D ps ind) ∧
    (∀ D : ℝ, sieveSum false β D ps ind ≤ (if ∀ p ∈ ps, ¬ bad p then (1 : ℝ) else 0)) := by
  intro ind hprime hnodup
  induction ps with
  | nil =>
    constructor <;> intro D <;>
      simp only [sieveSum, ind, Nat.primeFactors_one, Finset.notMem_empty,
        List.not_mem_nil, IsEmpty.forall_iff, forall_const, ↓reduceIte, le_refl]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    have ⟨hp_not_mem, hps_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨ih_pos, ih_neg⟩ := ih hps_prime hps_nodup
    have hshift : ∀ (sign : Bool) (D : ℝ),
        sieveSum sign β D ps (fun d => ind (p * d)) =
          if bad p then sieveSum sign β D ps ind else 0 := by
      intro sign D
      have hcongr : ∀ (sign' : Bool) (D' : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ),
          (∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → f₁ d = f₂ d) →
          (∀ q ∈ qs, q.Prime) →
          sieveSum sign' β D' qs f₁ = sieveSum sign' β D' qs f₂ := by
        intro sign' D' qs
        induction qs generalizing sign' D' with
        | nil =>
          intro f₁ f₂ h _
          simp only [sieveSum]
          exact h 1 (by simp) one_ne_zero
        | cons q qs ihq =>
          intro f₁ f₂ h hq
          have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
          have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
          have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ d = f₂ d :=
            fun d hd hd0 => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0
          have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ (q * d) = f₂ (q * d) := by
            intro d hd hd0
            apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0)
            intro r hr
            rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
            rcases hr with hr | hr
            · have : r = q := by
                have := Nat.mem_primeFactors.mp hr
                exact (Nat.prime_dvd_prime_iff_eq this.1 hq_prime).mp this.2.1
              subst this; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem q (hd r hr)
          cases sign' <;> simp only [sieveSum]
          · rw [ihq false D' f₁ f₂ h1 hqs_prime, ihq true (D' / q) _ _ h2 hqs_prime]
          · split_ifs
            · rw [ihq true D' f₁ f₂ h1 hqs_prime, ihq false (D' / q) _ _ h2 hqs_prime]
            · exact ihq true D' f₁ f₂ h1 hqs_prime
      split_ifs with hbp
      · apply hcongr sign D ps _ _ _ hps_prime
        intro d _ hd0
        simp only [ind, Nat.primeFactors_mul hp.ne_zero hd0, Finset.mem_union]
        have hiff : (∀ q, q ∈ p.primeFactors ∨ q ∈ d.primeFactors → bad q) ↔
            (∀ q ∈ d.primeFactors, bad q) := by
          constructor
          · intro h q hq; exact h q (Or.inr hq)
          · rintro h q (hq | hq)
            · have : q = p := by
                have := Nat.mem_primeFactors.mp hq
                exact (Nat.prime_dvd_prime_iff_eq this.1 hp).mp this.2.1
              subst this; exact hbp
            · exact h q hq
        rw [if_congr hiff rfl rfl]
      · rw [← sieveSum_zero sign β D ps]
        apply hcongr sign D ps _ _ _ hps_prime
        intro d _ hd0
        simp only [ind]
        rw [if_neg]
        intro h
        exact hbp (h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d, mul_ne_zero hp.ne_zero hd0⟩))
    constructor
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hlhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hlhs, if_pos hbp]
        split_ifs
        · linarith [ih_pos D, ih_neg (D / p)]
        · have hnn : (0 : ℝ) ≤ if ∀ q ∈ ps, ¬ bad q then 1 else 0 := by split_ifs <;> norm_num
          linarith [ih_pos D]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by
          simp [hbp]
        rw [if_neg hbp, if_congr heq rfl rfl]
        by_cases hc : (p : ℝ) ^ (β + 2) ≤ D
        · rw [if_pos hc, sub_zero]; exact ih_pos D
        · rw [if_neg hc]; exact ih_pos D
    · intro D
      simp only [sieveSum, hshift]
      by_cases hbp : bad p
      · have hrhs : (if ∀ q ∈ p :: ps, ¬ bad q then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; intro h; exact h p (List.mem_cons_self ..) hbp
        rw [hrhs, if_pos hbp]
        linarith [ih_neg D, ih_pos (D / p)]
      · have heq : (∀ q ∈ p :: ps, ¬ bad q) ↔ (∀ q ∈ ps, ¬ bad q) := by
          simp [hbp]
        rw [if_neg hbp, sub_zero, if_congr heq rfl rfl]
        exact ih_neg D

/- ### Section 3: Beta-Sieve Main Term Exponential Error Bound -/

noncomputable def prodV (k : ℕ) (ps : List ℕ) : ℝ :=
  (ps.map (fun p => 1 - (k : ℝ) / (p : ℝ))).prod

noncomputable def multG (k : ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (k : ℝ) / (p : ℝ)

lemma prodV_nil (k : ℕ) : prodV k [] = 1 := rfl

lemma prodV_cons (k p : ℕ) (ps : List ℕ) :
    prodV k (p :: ps) = (1 - (k : ℝ) / (p : ℝ)) * prodV k ps := rfl

lemma prodV_append (k : ℕ) (l₁ l₂ : List ℕ) :
    prodV k (l₁ ++ l₂) = prodV k l₁ * prodV k l₂ := by
  simp [prodV]

lemma prodV_pos (k : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, 2 * k < p) : 0 < prodV k ps := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    rw [prodV_cons]
    have hp : 2 * k < p := h p (List.mem_cons_self ..)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h1 : 0 < 1 - (k : ℝ) / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp_pos]
      exact_mod_cast (by omega : k < p)
    exact mul_pos h1 (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma prodV_eq_finset_prod (k : ℕ) (ps : List ℕ) (hnd : ps.Nodup) :
    prodV k ps = ∏ p ∈ ps.toFinset, (1 - (k : ℝ) / (p : ℝ)) := by
  induction ps with
  | nil => simp [prodV]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    rw [prodV_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hp), ih hps]

lemma sieveSum_congr_primes (sign : Bool) (β D : ℝ) (qs : List ℕ) (f₁ f₂ : ℕ → ℝ)
    (h : ∀ d, (∀ q ∈ d.primeFactors, q ∈ qs) → d ≠ 0 → f₁ d = f₂ d)
    (hq : ∀ q ∈ qs, q.Prime) :
    sieveSum sign β D qs f₁ = sieveSum sign β D qs f₂ := by
  induction qs generalizing sign D f₁ f₂ with
  | nil =>
    simp only [sieveSum]
    exact h 1 (by simp) one_ne_zero
  | cons q qs ih =>
    have hq_prime : q.Prime := hq q (List.mem_cons_self ..)
    have hqs_prime : ∀ r ∈ qs, r.Prime := fun r hr => hq r (List.mem_cons_of_mem q hr)
    have h1 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ d = f₂ d :=
      fun d hd hd0 => h d (fun r hr => List.mem_cons_of_mem q (hd r hr)) hd0
    have h2 : ∀ d, (∀ r ∈ d.primeFactors, r ∈ qs) → d ≠ 0 → f₁ (q * d) = f₂ (q * d) := by
      intro d hd hd0
      apply h (q * d) _ (mul_ne_zero hq_prime.ne_zero hd0)
      intro r hr
      rw [Nat.primeFactors_mul hq_prime.ne_zero hd0, Finset.mem_union] at hr
      rcases hr with hr | hr
      · have : r = q := by
          have := Nat.mem_primeFactors.mp hr
          exact (Nat.prime_dvd_prime_iff_eq this.1 hq_prime).mp this.2.1
        subst this; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem q (hd r hr)
    cases sign <;> simp only [sieveSum]
    · rw [ih false D f₁ f₂ h1 hqs_prime, ih true (D / q) _ _ h2 hqs_prime]
    · split_ifs
      · rw [ih true D f₁ f₂ h1 hqs_prime, ih false (D / q) _ _ h2 hqs_prime]
      · exact ih true D f₁ f₂ h1 hqs_prime

lemma sieveSum_multG_shift (k : ℕ) (sign : Bool) (β D : ℝ) (p : ℕ) (ps : List ℕ)
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    sieveSum sign β D ps (fun d => multG k (p * d)) =
      ((k : ℝ) / (p : ℝ)) * sieveSum sign β D ps (multG k) := by
  rw [← sieveSum_smul]
  apply sieveSum_congr_primes sign β D ps _ _ _ hps
  intro d hd hd0
  simp only [multG]
  rw [Nat.primeFactors_mul hp.ne_zero hd0, hp.primeFactors]
  have hp_not_d : p ∉ d.primeFactors := fun h => hnot (hd p h)
  rw [Finset.singleton_union, Finset.prod_insert hp_not_d]

lemma sieveSum_multG_sign_bound (k : ℕ) (β : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hgt : ∀ p ∈ ps, 2 * k < p) :
    (∀ D : ℝ, prodV k ps ≤ sieveSum true β D ps (multG k)) ∧
    (∀ D : ℝ, sieveSum false β D ps (multG k) ≤ prodV k ps) := by
  induction ps with
  | nil =>
    constructor <;> intro D <;> simp [sieveSum, prodV, multG]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hps_gt : ∀ q ∈ ps, 2 * k < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    obtain ⟨ih_pos, ih_neg⟩ := ih hps_prime hps_nd hps_gt
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    have hV_pos : 0 < prodV k ps := prodV_pos k ps hps_gt
    constructor
    · intro D
      simp only [sieveSum, prodV_cons]
      rw [sieveSum_multG_shift k false β (D / p) p ps hp hps_prime hp_not]
      split_ifs
      · nlinarith [ih_pos D, ih_neg (D / p)]
      · nlinarith [ih_pos D]
    · intro D
      simp only [sieveSum, prodV_cons]
      rw [sieveSum_multG_shift k true β (D / p) p ps hp hps_prime hp_not]
      nlinarith [ih_neg D, ih_pos (D / p)]

noncomputable def sumTail (k : ℕ) : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | p :: qs, F => sumTail k qs F + ((k : ℝ) / (p : ℝ)) * prodV k qs * F p

lemma sumTail_append_le (k : ℕ) (hi lo : List ℕ) (F : ℕ → ℝ) (M : ℝ)
    (hgt : ∀ p ∈ hi ++ lo, 2 * k < p) (hF : ∀ p ∈ hi, F p ≤ M) :
    sumTail k (hi ++ lo) F ≤ sumTail k lo F + (prodV k lo - prodV k (hi ++ lo)) * M := by
  induction hi with
  | nil => simp
  | cons p qs ih =>
    have hqs : ∀ q ∈ qs ++ lo, 2 * k < q := fun q hq => hgt q (List.mem_cons_of_mem p hq)
    have hF' : ∀ q ∈ qs, F q ≤ M := fun q hq => hF q (List.mem_cons_of_mem p hq)
    have hih := ih hqs hF'
    have hFp : F p ≤ M := hF p (List.mem_cons_self ..)
    have hV_pos : 0 < prodV k (qs ++ lo) := prodV_pos k (qs ++ lo) hqs
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    have hstep : prodV k (qs ++ lo) - prodV k (p :: (qs ++ lo)) =
        ((k : ℝ) / (p : ℝ)) * prodV k (qs ++ lo) := by
      rw [prodV_cons]; ring
    have hmul : ((k : ℝ) / (p : ℝ)) * prodV k (qs ++ lo) * F p ≤
        (prodV k (qs ++ lo) - prodV k (p :: (qs ++ lo))) * M := by
      rw [hstep]
      exact mul_le_mul_of_nonneg_left hFp (mul_nonneg hkp_nn hV_pos.le)
    simp only [List.cons_append, sumTail]
    linarith

lemma buchstab_pos_le (k : ℕ) (β D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      (if (p : ℝ) ^ (β + 2) ≤ D then prodV k qs - sieveSum false β (D / (p : ℝ)) qs (multG k)
        else prodV k qs) ≤ prodV k qs * F p) :
    sieveSum true β D ps (multG k) - prodV k ps ≤ sumTail k ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, multG, sumTail]
  | cons p qs ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hqs_prime : ∀ q ∈ qs, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have hih := ih hqs_prime hqs_nd (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    simp only [sieveSum, prodV_cons, sumTail]
    rw [sieveSum_multG_shift k false β (D / (p : ℝ)) p qs hp hqs_prime hp_not]
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    split_ifs at hp_step ⊢
    · nlinarith
    · nlinarith

lemma buchstab_neg_le (k : ℕ) (β D : ℝ) (ps : List ℕ) (F : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hstep : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
      sieveSum true β (D / (p : ℝ)) qs (multG k) - prodV k qs ≤ prodV k qs * F p) :
    prodV k ps - sieveSum false β D ps (multG k) ≤ sumTail k ps F := by
  induction ps with
  | nil => simp [sieveSum, prodV, multG, sumTail]
  | cons p qs ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hqs_prime : ∀ q ∈ qs, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    have hih := ih hqs_prime hqs_nd (fun hi r rs heq => hstep (p :: hi) r rs (by simp [heq]))
    have hp_step := hstep [] p qs rfl
    simp only [sieveSum, prodV_cons, sumTail]
    rw [sieveSum_multG_shift k true β (D / (p : ℝ)) p qs hp hqs_prime hp_not]
    have hkp_nn : 0 ≤ (k : ℝ) / (p : ℝ) := by positivity
    nlinarith

lemma list_split_desc (ps : List ℕ) (hdesc : ps.Pairwise (· > ·)) (y : ℝ) :
    ps = ps.filter (fun p : ℕ => decide (y < (p : ℝ))) ++
      ps.filter (fun p : ℕ => decide (¬ (y < (p : ℝ)))) := by
  induction ps with
  | nil => simp
  | cons p qs ih =>
    obtain ⟨hp_gt, hqs_desc⟩ := List.pairwise_cons.mp hdesc
    by_cases hy : y < (p : ℝ)
    · simp only [List.filter_cons, decide_eq_true hy, ↓reduceIte, decide_eq_false (not_not.mpr hy),
        List.cons_append]
      exact congrArg (List.cons p) (ih hqs_desc)
    · have hhi : qs.filter (fun q : ℕ => decide (y < (q : ℝ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp only [decide_eq_true_eq, not_lt]
        linarith
      have hlo : qs.filter (fun q : ℕ => decide (¬ (y < (q : ℝ)))) = qs := by
        rw [List.filter_eq_self]
        intro q hq
        have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
        simp only [decide_eq_true_eq, not_lt]
        linarith
      simp only [List.filter_cons, decide_eq_false hy, decide_eq_true hy, Bool.false_eq_true,
        ↓reduceIte, hhi, hlo, List.nil_append]

lemma pairwise_gt_nodup {ps : List ℕ} (h : ps.Pairwise (· > ·)) : ps.Nodup :=
  h.imp fun hab => ne_of_gt hab

lemma prodV_ratio_le_real (k w : ℕ) (hk : 1 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (hi lo : List ℕ) (hnd : hi.Nodup)
    (a b : ℝ) (hwa : (w : ℝ) ≤ a) (hab : a ≤ b)
    (hhi : ∀ p ∈ hi, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b)
    (hlo : ∀ p ∈ lo, 2 * k < p) :
    prodV k lo ≤ (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) * prodV k (hi ++ lo) := by
  have hwa_nat : w ≤ ⌊a⌋₊ := Nat.le_floor hwa
  have ha_nat : 2 * k < ⌊a⌋₊ := by omega
  have hb_nat : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hlog_fa : (1000 : ℝ) * k ≤ Real.log (⌊a⌋₊ : ℝ) :=
    hlogw.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) (by exact_mod_cast hwa_nat))
  have hsub : hi.toFinset ⊆ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro p hp
    have hp' := List.mem_toFinset.mp hp
    obtain ⟨hpr, hpa, hpb⟩ := hhi p hp'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
    · exact (Nat.floor_lt' hpr.ne_zero).mpr hpa
    · exact Nat.le_floor hpb
  have hprod := prod_inv_one_sub_le k ⌊a⌋₊ ⌊b⌋₊ hk ha_nat hb_nat hlog_fa hi.toFinset hsub
  have hfa_pos : (0 : ℝ) < ⌊a⌋₊ := by exact_mod_cast (by omega : 0 < ⌊a⌋₊)
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < w)) hwa
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le ha_pos hab
  have hlog_fa_pos : 0 < Real.log (⌊a⌋₊ : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hlog_a_pos : 0 < Real.log a :=
    lt_of_lt_of_le hlog_fa_pos (Real.log_le_log hfa_pos (Nat.floor_le ha_pos.le))
  have hlog_fb_le : Real.log (⌊b⌋₊ : ℝ) ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊b⌋₊)) (Nat.floor_le hb_pos.le)
  -- Bound log a / log ⌊a⌋₊ ≤ 1 + 1 / (1000 * k)
  have hratio_floor : Real.log a / Real.log (⌊a⌋₊ : ℝ) ≤ 1 + 1 / ((1000 : ℝ) * k) := by
    have hdiff : Real.log a - Real.log (⌊a⌋₊ : ℝ) ≤ 1 := by
      rw [← Real.log_div ha_pos.ne' hfa_pos.ne']
      have hlt : a / (⌊a⌋₊ : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hfa_pos]
        have hfl : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
        have h1 : (1 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊a⌋₊)
        linarith
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      exact (Real.log_le_log (div_pos ha_pos hfa_pos) hlt).trans hlog2
    rw [div_le_iff₀ hlog_fa_pos]
    have h1 : (1 : ℝ) ≤ Real.log (⌊a⌋₊ : ℝ) / ((1000 : ℝ) * k) :=
      (one_le_div (by positivity)).mpr hlog_fa
    have h2 : Real.log (⌊a⌋₊ : ℝ) * (1 + 1 / ((1000 : ℝ) * k)) =
        Real.log (⌊a⌋₊ : ℝ) + Real.log (⌊a⌋₊ : ℝ) / ((1000 : ℝ) * k) := by ring
    linarith
  have hpow_floor : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤ 102 / 101 := by
    have h1 : Real.log a / Real.log (⌊a⌋₊ : ℝ) ≤ Real.exp (1 / ((1000 : ℝ) * k)) :=
      hratio_floor.trans (by linarith [Real.add_one_le_exp (1 / ((1000 : ℝ) * k))])
    have h2 : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤
        (Real.exp (1 / ((1000 : ℝ) * k))) ^ (6 * k) :=
      pow_le_pow_left₀ (by positivity) h1 (6 * k)
    have h3 : (Real.exp (1 / ((1000 : ℝ) * k))) ^ (6 * k) = Real.exp (6 / 1000 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have h4 : Real.exp (6 / 1000 : ℝ) ≤ 102 / 101 := by
      have h := Real.exp_bound (show |(6 / 1000 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
      norm_num [abs_le] at h
      linarith
    linarith
  have hlog_ratio : (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) ≤
      (102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
    have hsplit : Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ) ≤
        (Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a) := by
      have heq : (Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a) =
          Real.log b / Real.log (⌊a⌋₊ : ℝ) := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlog_fb_le hlog_fa_pos.le
    calc (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k)
        ≤ ((Real.log a / Real.log (⌊a⌋₊ : ℝ)) * (Real.log b / Real.log a)) ^ (6 * k) :=
          pow_le_pow_left₀ (div_nonneg (Real.log_natCast_nonneg _) hlog_fa_pos.le) hsplit (6 * k)
      _ = (Real.log a / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) * (Real.log b / Real.log a) ^ (6 * k) :=
          mul_pow _ _ _
      _ ≤ (102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
          have hlog_b_pos : 0 < Real.log b := lt_of_lt_of_le hlog_a_pos (Real.log_le_log ha_pos hab)
          exact mul_le_mul_of_nonneg_right hpow_floor (by positivity)
  have hhi_gt : ∀ p ∈ hi, 2 * k < p := by
    intro p hp
    have hlt : (w : ℝ) < p := lt_of_le_of_lt hwa (hhi p hp).2.1
    have hlt' : w < p := by exact_mod_cast hlt
    omega
  have hVhi_pos : 0 < prodV k hi := prodV_pos k hi hhi_gt
  have hVlo_pos : 0 < prodV k lo := prodV_pos k lo hlo
  have hinv : (prodV k hi)⁻¹ = ∏ p ∈ hi.toFinset, (1 - (k : ℝ) / (p : ℝ))⁻¹ := by
    rw [prodV_eq_finset_prod k hi hnd, Finset.prod_inv_distrib]
  have hinv_le : (prodV k hi)⁻¹ ≤ (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by
    rw [hinv]
    calc ∏ p ∈ hi.toFinset, (1 - (k : ℝ) / (p : ℝ))⁻¹
        ≤ (101 / 100 : ℝ) * (Real.log (⌊b⌋₊ : ℝ) / Real.log (⌊a⌋₊ : ℝ)) ^ (6 * k) := hprod
      _ ≤ (101 / 100 : ℝ) * ((102 / 101 : ℝ) * (Real.log b / Real.log a) ^ (6 * k)) :=
          mul_le_mul_of_nonneg_left hlog_ratio (by norm_num)
      _ = (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) := by ring
  rw [prodV_append]
  have hmul := mul_le_mul_of_nonneg_right hinv_le (mul_pos hVhi_pos hVlo_pos).le
  have hlhs : (prodV k hi)⁻¹ * (prodV k hi * prodV k lo) = prodV k lo := by
    rw [← mul_assoc, inv_mul_cancel₀ hVhi_pos.ne', one_mul]
  linarith

noncomputable def phiSieve (β s : ℝ) : ℝ :=
  Real.exp ((β + 2 - s) / 2)

lemma phiSieve_anti (β : ℝ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    phiSieve β s₂ ≤ phiSieve β s₁ :=
  Real.exp_le_exp.mpr (by linarith)

lemma sumTail_dyadic_le (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (z D : ℝ) (hz : (w : ℝ) < z)
    (hs : (400 : ℝ) * (k : ℝ) ^ 2 ≤ Real.log D / Real.log z)
    (fuel j : ℕ) (hj : 1 ≤ j)
    (hfuel : Real.log z * (1 / 2 : ℝ) ^ (j + fuel) ≤ Real.log (w : ℝ))
    (qs : List ℕ) (hdesc : qs.Pairwise (· > ·))
    (hqs : ∀ q ∈ qs, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j)) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    let s : ℝ := Real.log D / Real.log z
    sumTail k qs (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
  intro β s
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
  have hD_pos : 0 < Real.log D := by
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  induction fuel generalizing j qs with
  | zero =>
    have hnil : qs = [] := by
      cases qs with
      | nil => rfl
      | cons q rs =>
        exfalso
        obtain ⟨_, hqw, hqz⟩ := hqs q (List.mem_cons_self ..)
        have h1 : Real.log (w : ℝ) < Real.log (q : ℝ) :=
          Real.log_lt_log hw_pos (by exact_mod_cast hqw)
        have h2 : Real.log (q : ℝ) ≤ Real.log (z ^ ((1 / 2 : ℝ) ^ j)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hqz
        rw [Real.log_rpow hz_pos] at h2
        simp only [Nat.add_zero] at hfuel
        linarith
    subst hnil
    simp only [sumTail, prodV_nil, one_mul]
    dsimp only [phiSieve]; positivity
  | succ f ih =>
    let y : ℝ := z ^ ((1 / 2 : ℝ) ^ (j + 1))
    let hi : List ℕ := qs.filter (fun p : ℕ => decide (y < (p : ℝ)))
    let lo : List ℕ := qs.filter (fun p : ℕ => decide (¬ (y < (p : ℝ))))
    have hsplit : qs = hi ++ lo := list_split_desc qs hdesc y
    have hhi_nd : hi.Nodup := (pairwise_gt_nodup hdesc).filter _
    have hlo_desc : lo.Pairwise (· > ·) := hdesc.filter _
    have hlo_props : ∀ q ∈ lo, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ (j + 1)) := by
      intro q hq
      obtain ⟨hqm, hqf⟩ := List.mem_filter.mp hq
      obtain ⟨hpr, hqw, _⟩ := hqs q hqm
      simp only [decide_eq_true_eq, not_lt] at hqf
      exact ⟨hpr, hqw, hqf⟩
    have hih := ih (j + 1) (by omega) (by simpa [Nat.add_assoc, Nat.add_comm 1 f] using hfuel)
      lo hlo_desc hlo_props
    have hqs_gt : ∀ q ∈ qs, 2 * k < q := fun q hq => by have := (hqs q hq).2.1; omega
    have hlo_gt : ∀ q ∈ lo, 2 * k < q := fun q hq => by have := (hlo_props q hq).2.1; omega
    have hF_hi : ∀ p ∈ hi,
        phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β ((2 : ℝ) ^ j * s - 1) := by
      intro p hp
      obtain ⟨hpm, _⟩ := List.mem_filter.mp hp
      obtain ⟨_, hpw, hpz⟩ := hqs p hpm
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
      have hlogp_le : Real.log (p : ℝ) ≤ (1 / 2 : ℝ) ^ j * Real.log z := by
        calc Real.log (p : ℝ) ≤ Real.log (z ^ ((1 / 2 : ℝ) ^ j)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpz
          _ = (1 / 2 : ℝ) ^ j * Real.log z := Real.log_rpow hz_pos _
      apply phiSieve_anti
      have hdiv : (2 : ℝ) ^ j * s ≤ Real.log D / Real.log (p : ℝ) := by
        dsimp only [s]
        rw [le_div_iff₀ hlogp_pos]
        have hmul : (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z) =
            Real.log D := by
          have h2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
          calc (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z)
              = ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * ((Real.log D / Real.log z) * Real.log z) := by ring
            _ = 1 * Real.log D := by rw [h2, div_mul_cancel₀ _ hlogz_pos.ne']
            _ = Real.log D := one_mul _
        calc (2 : ℝ) ^ j * (Real.log D / Real.log z) * Real.log (p : ℝ)
            ≤ (2 : ℝ) ^ j * (Real.log D / Real.log z) * ((1 / 2 : ℝ) ^ j * Real.log z) :=
              mul_le_mul_of_nonneg_left hlogp_le (by positivity)
          _ = Real.log D := hmul
      linarith
    have htail : sumTail k qs (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
        sumTail k lo (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
          (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) := by
      conv_lhs => rw [hsplit]
      conv_rhs => rw [hsplit]
      exact sumTail_append_le k hi lo _ _ (hsplit ▸ hqs_gt) hF_hi
    have hratio_lo : prodV k lo ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs := by
      by_cases hhi_nil : hi = []
      · have hqlo : qs = lo := by rw [hsplit, hhi_nil, List.nil_append]
        rw [hqlo]
        have hVpos : 0 < prodV k lo := prodV_pos k lo hlo_gt
        have h1 : (1 : ℝ) ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := one_le_pow₀ (by norm_num)
          linarith
        nlinarith
      · have htop_gt_w : (w : ℝ) < z ^ ((1 / 2 : ℝ) ^ j) := by
          obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil hi hhi_nil
          obtain ⟨hpm, _⟩ := List.mem_filter.mp hp
          obtain ⟨_, hpw, hpz⟩ := hqs p hpm
          exact lt_of_lt_of_le (by exact_mod_cast hpw) hpz
        let a : ℝ := max (w : ℝ) y
        let b : ℝ := z ^ ((1 / 2 : ℝ) ^ j)
        have hwa : (w : ℝ) ≤ a := le_max_left _ _
        have hab : a ≤ b := by
          apply max_le htop_gt_w.le
          apply Real.rpow_le_rpow_of_exponent_le (le_trans (by exact_mod_cast (by omega : 1 ≤ w)) hz.le)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)
        have hhi_in : ∀ p ∈ hi, p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
          intro p hp
          obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hp
          obtain ⟨hpr, hpw, hpz⟩ := hqs p hpm
          simp only [decide_eq_true_eq] at hpf
          exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf, hpz⟩
        have hrat := prodV_ratio_le_real k w (by omega) hw hlogw hi lo hhi_nd a b hwa hab hhi_in hlo_gt
        rw [← hsplit] at hrat
        have hlog_rat : Real.log b / Real.log a ≤ 2 := by
          have hloga_pos : 0 < Real.log a :=
            lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa)
          rw [div_le_iff₀ hloga_pos]
          have hlog_y_le : Real.log y ≤ Real.log a :=
            Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
          have hlog_b : Real.log b = (1 / 2 : ℝ) ^ j * Real.log z := Real.log_rpow hz_pos _
          have hlog_y : Real.log y = (1 / 2 : ℝ) ^ (j + 1) * Real.log z := Real.log_rpow hz_pos _
          rw [hlog_b]
          have h2y : (1 / 2 : ℝ) ^ j * Real.log z = 2 * ((1 / 2 : ℝ) ^ (j + 1) * Real.log z) := by
            rw [pow_succ]; ring
          linarith
        have hpow_le : (Real.log b / Real.log a) ^ (6 * k) ≤ (2 : ℝ) ^ (6 * k) :=
          pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (le_trans (by exact_mod_cast (by omega : 1 ≤ w)) htop_gt_w.le))
            (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa)).le) hlog_rat (6 * k)
        have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
        have h102 : (102 / 100 : ℝ) * (Real.log b / Real.log a) ^ (6 * k) ≤
            (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := by positivity
          nlinarith
        exact hrat.trans (mul_le_mul_of_nonneg_right h102 hVqs_pos.le)
    have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
      simpa using this
    have hexp_bound1 : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4))) ≤ 1 / 2 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - (2 : ℝ) ^ j * (s / 4) ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        push_cast
        nlinarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4))) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - (2 : ℝ) ^ j * (s / 4)) := by
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, ← div_eq_mul_inv]
      rw [hrew]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he1
    have hexp_bound2 : (20 : ℝ) * (2 : ℝ) ^ (6 * k) *
        Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) ≤ 1 / 2 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hlog20 : Real.log 20 < 4 := by
        have : (20 : ℝ) < (2 : ℝ) ^ 5 := by norm_num
        have h5 : Real.log ((2 : ℝ) ^ 5) = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
        have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
        linarith [Real.log_lt_log (by norm_num) this]
      have harg : Real.log ((20 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        push_cast
        nlinarith
      have hrew : (20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) =
          Real.exp (Real.log ((20 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [hrew]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he1
    have hterm1 : sumTail k lo (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
        (1 / 2 : ℝ) * (prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
      have hpow_split : Real.exp (-(((2 : ℝ) ^ (j + 1) - 1) * (s / 4))) =
          Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        rw [← Real.exp_add, pow_succ]; congr 1; ring
      have h1 : prodV k lo * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ (j + 1) - 1) * (s / 4))) ≤
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4)))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
        have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-((2 : ℝ) ^ j * (s / 4)))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) =
            ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs) * (1 / 10 : ℝ) * phiSieve β s *
              (Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by ring
        rw [hpow_split, heq]
        have hnn : 0 ≤ (1 / 10 : ℝ) * phiSieve β s *
            (Real.exp (-((2 : ℝ) ^ j * (s / 4))) * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
          dsimp only [phiSieve]; positivity
        have hmul := mul_le_mul_of_nonneg_right hratio_lo hnn
        linarith
      have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
      have hbase_nn : 0 ≤ prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]; positivity
      exact hih.trans (h1.trans (mul_le_mul_of_nonneg_right hexp_bound1 hbase_nn))
    have hterm2 : (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
        (1 / 2 : ℝ) * (prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
      have hVqs_pos : 0 < prodV k qs := prodV_pos k qs hqs_gt
      have hphi_split : phiSieve β ((2 : ℝ) ^ j * s - 1) =
          phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
            Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have h1 : (prodV k lo - prodV k qs) * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
          prodV k lo * phiSieve β ((2 : ℝ) ^ j * s - 1) := by
        have hphi_nn : 0 ≤ phiSieve β ((2 : ℝ) ^ j * s - 1) := by dsimp only [phiSieve]; positivity
        nlinarith
      have h2 : prodV k lo * phiSieve β ((2 : ℝ) ^ j * s - 1) ≤
          ((20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by
        rw [hphi_split]
        have heq : ((20 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4))) *
            (prodV k qs * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) =
            ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k qs) *
              (phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
                Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4)))) := by ring
        rw [heq]
        have hnn : 0 ≤ phiSieve β s * Real.exp (1 / 2 - ((2 : ℝ) ^ j - 1) * (s / 4)) *
            Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
          dsimp only [phiSieve]; positivity
        exact mul_le_mul_of_nonneg_right hratio_lo hnn
      have hbase_nn : 0 ≤ prodV k qs * (1 / 10 : ℝ) * phiSieve β s *
          Real.exp (-(((2 : ℝ) ^ j - 1) * (s / 4))) := by
        dsimp only [phiSieve]; positivity
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hexp_bound2 hbase_nn))
    linarith

set_option maxHeartbeats 400000 in
lemma sumTail_full_le (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ))
    (z D : ℝ) (hz : (w : ℝ) < z)
    (hs : (400 : ℝ) * (k : ℝ) ^ 2 ≤ Real.log D / Real.log z)
    (ps : List ℕ) (hdesc : ps.Pairwise (· > ·))
    (hps : ∀ p ∈ ps, p.Prime ∧ w < p ∧ (p : ℝ) ≤ z) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    let s : ℝ := Real.log D / Real.log z
    sumTail k ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      prodV k ps * phiSieve β s := by
  intro β s
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
  have hz1 : (1 : ℝ) ≤ z := le_trans (by exact_mod_cast (by omega : 1 ≤ w)) hz.le
  have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
  have hD_pos : 0 < Real.log D := by
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (div_pos_iff_of_pos_right hlogz_pos).mp hs_pos
  have hps_gt : ∀ p ∈ ps, 2 * k < p := fun p hp => by have := (hps p hp).2.1; omega
  have hVps_pos : 0 < prodV k ps := prodV_pos k ps hps_gt
  have hphi_pos : 0 < phiSieve β s := Real.exp_pos _
  -- Split ps at y0 = z^(1 - δ) with δ = 1/(40*k), and lo0 at y1 = z^(1/2)
  let δ : ℝ := 1 / ((40 : ℝ) * k)
  let y0 : ℝ := z ^ (1 - δ)
  let y1 : ℝ := z ^ (1 / 2 : ℝ)
  let hi0 : List ℕ := ps.filter (fun p : ℕ => decide (y0 < (p : ℝ)))
  let lo0 : List ℕ := ps.filter (fun p : ℕ => decide (¬ (y0 < (p : ℝ))))
  have hsplit0 : ps = hi0 ++ lo0 := list_split_desc ps hdesc y0
  have hlo0_desc : lo0.Pairwise (· > ·) := hdesc.filter _
  let hi1 : List ℕ := lo0.filter (fun p : ℕ => decide (y1 < (p : ℝ)))
  let lo1 : List ℕ := lo0.filter (fun p : ℕ => decide (¬ (y1 < (p : ℝ))))
  have hsplit1 : lo0 = hi1 ++ lo1 := list_split_desc lo0 hlo0_desc y1
  have hlo0_gt : ∀ p ∈ lo0, 2 * k < p := fun p hp => hps_gt p (List.mem_filter.mp hp).1
  have hlo1_gt : ∀ p ∈ lo1, 2 * k < p := fun p hp => hlo0_gt p (List.mem_filter.mp hp).1
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- Step 1: Bound hi0 contribution ≤ (1/2) * prodV k ps * phiSieve β s
  have hF_hi0 : ∀ p ∈ hi0,
      phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β (s - 1) := by
    intro p hp
    obtain ⟨_, hpw, hpz⟩ := hps p (List.mem_filter.mp hp).1
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log z :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpz
    apply phiSieve_anti
    have : s ≤ Real.log D / Real.log (p : ℝ) :=
      div_le_div_of_nonneg_left hD_pos.le hlogp_pos hlogp_le
    linarith
  have htail0 : sumTail k ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      sumTail k lo0 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
        (prodV k lo0 - prodV k ps) * phiSieve β (s - 1) := by
    conv_lhs => rw [hsplit0]
    conv_rhs => rw [hsplit0]
    exact sumTail_append_le k hi0 lo0 _ _ (hsplit0 ▸ hps_gt) hF_hi0
  have hratio0 : prodV k lo0 ≤ (12 / 10 : ℝ) * prodV k ps := by
    let a0 : ℝ := max (w : ℝ) y0
    have hwa0 : (w : ℝ) ≤ a0 := le_max_left _ _
    have ha0z : a0 ≤ z := by
      apply max_le hz.le
      calc y0 = z ^ (1 - δ) := rfl
        _ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
        _ = z := Real.rpow_one z
    have hhi0_in : ∀ p ∈ hi0, p.Prime ∧ a0 < (p : ℝ) ∧ (p : ℝ) ≤ z := by
      intro p hp
      obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hp
      obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
      simp only [decide_eq_true_eq] at hpf
      exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf, hpz⟩
    have hrat := prodV_ratio_le_real k w (by omega) hw hlogw hi0 lo0
      ((pairwise_gt_nodup hdesc).filter _) a0 z hwa0 ha0z hhi0_in hlo0_gt
    rw [← hsplit0] at hrat
    have hlog_rat : Real.log z / Real.log a0 ≤ (1 - δ)⁻¹ := by
      have hloga0 : 0 < Real.log a0 := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)
      rw [div_le_iff₀ hloga0]
      have hy0_le : Real.log y0 ≤ Real.log a0 :=
        Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
      have hlogy0 : Real.log y0 = (1 - δ) * Real.log z := Real.log_rpow hz_pos _
      have h1d_pos : 0 < 1 - δ := by linarith
      have : (1 - δ)⁻¹ * ((1 - δ) * Real.log z) = Real.log z := by
        rw [← mul_assoc, inv_mul_cancel₀ h1d_pos.ne', one_mul]
      have hmul := mul_le_mul_of_nonneg_left (hlogy0 ▸ hy0_le) (inv_nonneg.mpr h1d_pos.le)
      linarith
    have hpow0 : (Real.log z / Real.log a0) ^ (6 * k) ≤ 117 / 100 := by
      have hinv1 : (1 - δ)⁻¹ ≤ Real.exp (2 * δ) := inv_one_sub_le_exp_two_mul hδ_pos.le hδ_lt.le
      have h1 : (Real.log z / Real.log a0) ^ (6 * k) ≤ (Real.exp (2 * δ)) ^ (6 * k) :=
        pow_le_pow_left₀ (div_nonneg hlogz_pos.le
          (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)).le) (hlog_rat.trans hinv1) (6 * k)
      have h2 : (Real.exp (2 * δ)) ^ (6 * k) = Real.exp (3 / 10 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [δ]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      -- Wait: exp(3/10) ≈ 1.3498 > 1.17! Let's bound (1 - δ)⁻¹ ≤ 1 + 2 * δ? No, exp(3/10) = 1.3498!
      -- Actually (1 - 1/(40k))⁻¹ = 1 + 1/(40k - 1) ≤ exp(1/(39k)), so ^ (6k) ≤ exp(6/39) = exp(2/13) ≈ 1.1663!
      have hinv_tight : (1 - δ)⁻¹ ≤ Real.exp (1 / ((39 : ℝ) * k)) := by
        have h1d : 0 < 1 - δ := by linarith
        have hle : (1 - δ)⁻¹ ≤ 1 + 1 / ((39 : ℝ) * k) := by
          rw [inv_le_iff_one_le_mul₀' h1d]
          dsimp only [δ]
          have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
          have hmul : (1 - 1 / ((40 : ℝ) * k)) * (1 + 1 / ((39 : ℝ) * k)) =
              1 + (k - 1) / ((1560 : ℝ) * k ^ 2) := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp; ring
          rw [hmul]
          have : (0 : ℝ) ≤ (k - 1) / ((1560 : ℝ) * k ^ 2) := div_nonneg (by linarith) (by positivity)
          linarith
        exact hle.trans (by linarith [Real.add_one_le_exp (1 / ((39 : ℝ) * k))])
      have h1' : (Real.log z / Real.log a0) ^ (6 * k) ≤ (Real.exp (1 / ((39 : ℝ) * k))) ^ (6 * k) :=
        pow_le_pow_left₀ (div_nonneg hlogz_pos.le
          (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa0)).le) (hlog_rat.trans hinv_tight) (6 * k)
      have h2' : (Real.exp (1 / ((39 : ℝ) * k))) ^ (6 * k) = Real.exp (2 / 13 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      have h3' : Real.exp (2 / 13 : ℝ) ≤ 117 / 100 := by
        have h := Real.exp_bound (show |(2 / 13 : ℝ)| ≤ 1 by norm_num) (show 0 < 3 by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
        norm_num [abs_le] at h
        linarith
      linarith
    have h12 : (102 / 100 : ℝ) * (Real.log z / Real.log a0) ^ (6 * k) ≤ 12 / 10 := by linarith
    exact hrat.trans (mul_le_mul_of_nonneg_right h12 hVps_pos.le)
  have hterm0 : (prodV k lo0 - prodV k ps) * phiSieve β (s - 1) ≤ (1 / 2 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hphi_step : phiSieve β (s - 1) = phiSieve β s * Real.exp (1 / 2 : ℝ) := by
      dsimp only [phiSieve]; rw [← Real.exp_add]; congr 1; ring
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.exp_bound (show |(1 / 2 : ℝ)| ≤ 1 by norm_num) (show 0 < 3 by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one] at h
      norm_num [abs_le] at h
      linarith
    rw [hphi_step]
    have h1 : (prodV k lo0 - prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) ≤
        (2 / 10 * prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 / 10 * prodV k ps) * (phiSieve β s * Real.exp (1 / 2 : ℝ)) ≤
        (2 / 10 * prodV k ps) * (phiSieve β s * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_half hphi_pos.le) (by positivity)
    have h3 : 0 ≤ prodV k ps * phiSieve β s := by positivity
    linarith
  -- Step 2: Bound hi1 contribution ≤ (1/4) * prodV k ps * phiSieve β s
  have hF_hi1 : ∀ p ∈ hi1,
      phiSieve β (Real.log D / Real.log (p : ℝ) - 1) ≤ phiSieve β (s * (1 + δ) - 1) := by
    intro p hp
    have hlo0_m : p ∈ lo0 := (List.mem_filter.mp hp).1
    obtain ⟨hpm, hpf0⟩ := List.mem_filter.mp hlo0_m
    obtain ⟨_, hpw, _⟩ := hps p hpm
    simp only [decide_eq_true_eq, not_lt] at hpf0
    have hlogp_pos : 0 < Real.log (p : ℝ) :=
      lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos (by exact_mod_cast hpw.le))
    have hlogp_le : Real.log (p : ℝ) ≤ (1 - δ) * Real.log z := by
      calc Real.log (p : ℝ) ≤ Real.log y0 := Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) hpf0
        _ = (1 - δ) * Real.log z := Real.log_rpow hz_pos _
    apply phiSieve_anti
    have hdiv : s * (1 + δ) ≤ Real.log D / Real.log (p : ℝ) := by
      dsimp only [s]
      rw [le_div_iff₀ hlogp_pos]
      have hprod_le : (1 + δ) * (1 - δ) ≤ 1 := by nlinarith
      calc Real.log D / Real.log z * (1 + δ) * Real.log (p : ℝ)
          ≤ Real.log D / Real.log z * (1 + δ) * ((1 - δ) * Real.log z) :=
            mul_le_mul_of_nonneg_left hlogp_le (by positivity)
        _ = ((1 + δ) * (1 - δ)) * ((Real.log D / Real.log z) * Real.log z) := by ring
        _ = ((1 + δ) * (1 - δ)) * Real.log D := by rw [div_mul_cancel₀ _ hlogz_pos.ne']
        _ ≤ 1 * Real.log D := mul_le_mul_of_nonneg_right hprod_le hD_pos.le
        _ = Real.log D := one_mul _
    linarith
  have htail1 : sumTail k lo0 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      sumTail k lo1 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) +
        (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) := by
    conv_lhs => rw [hsplit1]
    conv_rhs => rw [hsplit1]
    exact sumTail_append_le k hi1 lo1 _ _ (hsplit1 ▸ hlo0_gt) hF_hi1
  have hratio_lo1 : prodV k lo1 ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps := by
    have hsplit_all : ps = (hi0 ++ hi1) ++ lo1 := by rw [hsplit0, hsplit1, List.append_assoc]
    have hnd_all : (hi0 ++ hi1).Nodup := by
      have hnd := pairwise_gt_nodup hdesc
      rw [hsplit_all] at hnd
      exact (List.nodup_append.mp hnd).1
    let a1 : ℝ := max (w : ℝ) y1
    have hwa1 : (w : ℝ) ≤ a1 := le_max_left _ _
    have ha1z : a1 ≤ z := by
      apply max_le hz.le
      calc y1 = z ^ (1 / 2 : ℝ) := rfl
        _ ≤ z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        _ = z := Real.rpow_one z
    have hhi_in : ∀ p ∈ hi0 ++ hi1, p.Prime ∧ a1 < (p : ℝ) ∧ (p : ℝ) ≤ z := by
      intro p hp
      rcases List.mem_append.mp hp with hp0 | hp1
      · obtain ⟨hpm, hpf0⟩ := List.mem_filter.mp hp0
        obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
        simp only [decide_eq_true_eq] at hpf0
        have hy1_le_y0 : y1 ≤ y0 :=
          Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
        exact ⟨hpr, max_lt (by exact_mod_cast hpw) (lt_of_le_of_lt hy1_le_y0 hpf0), hpz⟩
      · obtain ⟨hlo0m, hpf1⟩ := List.mem_filter.mp hp1
        obtain ⟨hpm, _⟩ := List.mem_filter.mp hlo0m
        obtain ⟨hpr, hpw, hpz⟩ := hps p hpm
        simp only [decide_eq_true_eq] at hpf1
        exact ⟨hpr, max_lt (by exact_mod_cast hpw) hpf1, hpz⟩
    have hrat := prodV_ratio_le_real k w (by omega) hw hlogw (hi0 ++ hi1) lo1 hnd_all
      a1 z hwa1 ha1z hhi_in hlo1_gt
    rw [← hsplit_all] at hrat
    have hlog_rat : Real.log z / Real.log a1 ≤ 2 := by
      have hloga1 : 0 < Real.log a1 := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa1)
      rw [div_le_iff₀ hloga1]
      have hy1_le : Real.log y1 ≤ Real.log a1 :=
        Real.log_le_log (Real.rpow_pos_of_pos hz_pos _) (le_max_right _ _)
      have hlogy1 : Real.log y1 = (1 / 2 : ℝ) * Real.log z := Real.log_rpow hz_pos _
      linarith
    have hpow1 : (Real.log z / Real.log a1) ^ (6 * k) ≤ (2 : ℝ) ^ (6 * k) :=
      pow_le_pow_left₀ (div_nonneg hlogz_pos.le
        (lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwa1)).le) hlog_rat (6 * k)
    have h102 : (102 / 100 : ℝ) * (Real.log z / Real.log a1) ^ (6 * k) ≤ (2 : ℝ) * (2 : ℝ) ^ (6 * k) := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * k) := by positivity
      nlinarith
    exact hrat.trans (mul_le_mul_of_nonneg_right h102 hVps_pos.le)
  have hterm1 : (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) ≤
      (1 / 4 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hphi_split : phiSieve β (s * (1 + δ) - 1) = phiSieve β s * Real.exp ((1 - s * δ) / 2) := by
      dsimp only [phiSieve]; rw [← Real.exp_add]; congr 1; ring
    have hVlo0_pos : 0 < prodV k lo0 := prodV_pos k lo0 hlo0_gt
    have hphi1_nn : 0 ≤ phiSieve β (s * (1 + δ) - 1) := (Real.exp_pos _).le
    have hbound : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2) ≤ 1 / 4 := by
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hsδ : (10 : ℝ) * k ≤ s * δ := by
        dsimp only [δ]
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        have heq : (400 : ℝ) * (k : ℝ) ^ 2 * (1 / ((40 : ℝ) * k)) = (10 : ℝ) * k := by
          field_simp; ring
        have hmul := mul_le_mul_of_nonneg_right hs hδ_pos.le
        linarith
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 - s * δ) / 2 ≤ -2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast
        nlinarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) + (1 - s * δ) / 2) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
      rw [hrew]
      have he2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_gt_d9]
      exact (Real.exp_le_exp.mpr harg).trans he2
    have h1 : (prodV k lo1 - prodV k lo0) * phiSieve β (s * (1 + δ) - 1) ≤
        prodV k lo1 * phiSieve β (s * (1 + δ) - 1) := by nlinarith
    have h2 : prodV k lo1 * phiSieve β (s * (1 + δ) - 1) ≤
        ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2)) * (prodV k ps * phiSieve β s) := by
      rw [hphi_split]
      have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp ((1 - s * δ) / 2)) * (prodV k ps * phiSieve β s) =
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps) * (phiSieve β s * Real.exp ((1 - s * δ) / 2)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hratio_lo1 (by positivity)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))
  -- Step 3: Bound lo1 contribution ≤ (1/4) * prodV k ps * phiSieve β s via sumTail_dyadic_le
  have hlo1_props : ∀ q ∈ lo1, q.Prime ∧ w < q ∧ (q : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ 1) := by
    intro q hq
    obtain ⟨hlo0m, hqf1⟩ := List.mem_filter.mp hq
    obtain ⟨hpm, _⟩ := List.mem_filter.mp hlo0m
    obtain ⟨hpr, hqw, _⟩ := hps q hpm
    simp only [decide_eq_true_eq, not_lt] at hqf1
    dsimp only [y1] at hqf1
    exact ⟨hpr, hqw, by simpa only [pow_one] using hqf1⟩
  obtain ⟨fuel, hfuel⟩ : ∃ fuel : ℕ, Real.log z * (1 / 2 : ℝ) ^ (1 + fuel) ≤ Real.log (w : ℝ) := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hlogw_pos hlogz_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ (1 + N) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left N 1)
    have h2 : (1 / 2 : ℝ) ^ N * Real.log z < Real.log (w : ℝ) := (lt_div_iff₀ hlogz_pos).mp hN
    nlinarith
  have hdyadic := sumTail_dyadic_le k w hk hw hlogw z D hz hs fuel 1 le_rfl hfuel
    lo1 (hlo0_desc.filter _) hlo1_props
  have hterm2 : sumTail k lo1 (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) ≤
      (1 / 4 : ℝ) * (prodV k ps * phiSieve β s) := by
    have hbound : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤ 1 / 4 := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have harg : Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - s / 4 ≤ -1 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast hk
        have hs1 : (400 : ℝ) * (k : ℝ) ^ 2 ≤ s := hs
        have hk2 : (12 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : 0 ≤ ((k : ℝ) - 12) * (k : ℝ) := by positivity
          linarith
        have h6k : (6 * k : ℕ) * Real.log 2 ≤ (6 * k : ℝ) := by
          have hnn : (0 : ℝ) ≤ (6 * k : ℕ) := by positivity
          have := mul_le_mul_of_nonneg_left hlog2.le hnn
          push_cast at this ⊢
          linarith
        linarith
      have hrew : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) =
          Real.exp (Real.log ((2 : ℝ) * (2 : ℝ) ^ (6 * k)) - s / 4) := by
        have hsimp : -(((2 : ℝ) ^ 1 - 1) * (s / 4)) = -(s / 4) := by ring
        rw [hsimp, Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg, ← div_eq_mul_inv]
      have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have hle : (2 : ℝ) * (2 : ℝ) ^ (6 * k) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤ 1 / 2 := by
        rw [hrew]; exact (Real.exp_le_exp.mpr harg).trans he1
      linarith
    have h1 : prodV k lo1 * (1 / 10 : ℝ) * phiSieve β s * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4))) ≤
        ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) *
          (prodV k ps * phiSieve β s) := by
      have heq : ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * (1 / 10 : ℝ) * Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) *
          (prodV k ps * phiSieve β s) =
          ((2 : ℝ) * (2 : ℝ) ^ (6 * k) * prodV k ps) * ((1 / 10 : ℝ) * phiSieve β s *
            Real.exp (-(((2 : ℝ) ^ 1 - 1) * (s / 4)))) := by ring
      rw [heq, mul_assoc (prodV k lo1), mul_assoc (prodV k lo1)]
      exact mul_le_mul_of_nonneg_right hratio_lo1 (by positivity)
    exact hdyadic.trans (h1.trans (mul_le_mul_of_nonneg_right hbound (by positivity)))
  linarith

lemma sieve_main_bound (k w : ℕ) (hk : 12 ≤ k) (hw : 2 * k < w)
    (hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ)) :
    let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
    ∀ (N : ℕ) (ps : List ℕ), ps.length ≤ N → ps.Pairwise (· > ·) →
      (∀ p ∈ ps, p.Prime ∧ w < p) →
      ∀ (z D : ℝ), 0 < D → (w : ℝ) < z → (∀ p ∈ ps, (p : ℝ) ≤ z) →
        ((β ≤ Real.log D / Real.log z →
          sieveSum true β D ps (multG k) - prodV k ps ≤ prodV k ps * phiSieve β (Real.log D / Real.log z)) ∧
         (β + 1 ≤ Real.log D / Real.log z →
          prodV k ps - sieveSum false β D ps (multG k) ≤ prodV k ps * phiSieve β (Real.log D / Real.log z))) := by
  intro β N
  have hlogw_pos : 0 < Real.log (w : ℝ) := by
    have : (0 : ℝ) < 1000 * k := by positivity
    linarith
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  induction N with
  | zero =>
    intro ps hlen _ _ z D _ _ _
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    constructor <;> intro _ <;> simp only [sieveSum, prodV_nil, multG, Nat.primeFactors_one,
      Finset.prod_empty, sub_self, one_mul] <;> exact (Real.exp_pos _).le
  | succ N ih =>
    intro ps hlen hdesc hps z D hD_pos hz hpz
    have hprime : ∀ p ∈ ps, p.Prime := fun p hp => (hps p hp).1
    have hnd : ps.Nodup := pairwise_gt_nodup hdesc
    have hz_pos : (0 : ℝ) < z := lt_trans hw_pos hz
    have hlogz_pos : 0 < Real.log z := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hz.le)
    have htail_props : ∀ (hi : List ℕ) (p : ℕ) (qs : List ℕ), ps = hi ++ p :: qs →
        qs.length ≤ N ∧ qs.Pairwise (· > ·) ∧ (∀ q ∈ qs, q.Prime ∧ w < q) ∧
        (w : ℝ) < (p : ℝ) ∧ (∀ q ∈ qs, (q : ℝ) ≤ (p : ℝ)) ∧ (p : ℝ) ≤ z := by
      intro hi p qs heq
      have hlen_qs : qs.length ≤ N := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_cons] at this
        omega
      have hdesc' : (p :: qs).Pairwise (· > ·) := (List.pairwise_append.mp (heq ▸ hdesc)).2.1
      obtain ⟨hp_gt, hqs_desc⟩ := List.pairwise_cons.mp hdesc'
      have hp_mem : p ∈ ps := heq ▸ List.mem_append_right hi (List.mem_cons_self ..)
      have hqs_mem : ∀ q ∈ qs, q ∈ ps := fun q hq =>
        heq ▸ List.mem_append_right hi (List.mem_cons_of_mem p hq)
      exact ⟨hlen_qs, hqs_desc, fun q hq => hps q (hqs_mem q hq),
        by exact_mod_cast (hps p hp_mem).2, fun q hq => by exact_mod_cast (hp_gt q hq).le, hpz p hp_mem⟩
    constructor
    · intro hs
      apply (buchstab_pos_le k β D ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) hprime hnd _).trans
      · exact sumTail_full_le k w hk hw hlogw z D hz hs ps hdesc (fun p hp => ⟨(hps p hp).1, (hps p hp).2, hpz p hp⟩)
      · intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, hpz_p⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hw_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwp.le)
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
        split_ifs with hcut
        · have hs' : β + 1 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
            rw [hlog_div]
            have hlog_cut : (β + 2) * Real.log (p : ℝ) ≤ Real.log D := by
              calc (β + 2) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ (β + 2)) := (Real.log_rpow hp_pos _).symm
                _ ≤ Real.log D := Real.log_le_log (Real.rpow_pos_of_pos hp_pos _) hcut
            have : β + 2 ≤ Real.log D / Real.log (p : ℝ) := (le_div_iff₀ hlogp_pos).mpr hlog_cut
            linarith
          have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).2 hs'
          rwa [hlog_div] at hsub
        · push Not at hcut
          have hlog_lt : Real.log D < (β + 2) * Real.log (p : ℝ) := by
            calc Real.log D < Real.log ((p : ℝ) ^ (β + 2)) := Real.log_lt_log hD_pos hcut
              _ = (β + 2) * Real.log (p : ℝ) := Real.log_rpow hp_pos _
          have hrat_lt : Real.log D / Real.log (p : ℝ) < β + 2 := (div_lt_iff₀ hlogp_pos).mpr hlog_lt
          have h1_le : 1 ≤ phiSieve β (Real.log D / Real.log (p : ℝ) - 1) := by
            dsimp only [phiSieve]
            exact Real.one_le_exp (by linarith)
          have hVqs_pos : 0 < prodV k qs := prodV_pos k qs (fun q hq => by have := (hqs_p q hq).2; omega)
          nlinarith
    · intro hs
      apply (buchstab_neg_le k β D ps (fun p => phiSieve β (Real.log D / Real.log (p : ℝ) - 1)) hprime hnd _).trans
      · exact sumTail_full_le k w hk hw hlogw z D hz (by linarith) ps hdesc
          (fun p hp => ⟨(hps p hp).1, (hps p hp).2, hpz p hp⟩)
      · intro hi p qs heq
        obtain ⟨hlen_qs, hqs_desc, hqs_p, hwp, hqp, hpz_p⟩ := htail_props hi p qs heq
        have hp_pos : (0 : ℝ) < p := lt_trans hw_pos hwp
        have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le hlogw_pos (Real.log_le_log hw_pos hwp.le)
        have hlog_div : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) = Real.log D / Real.log (p : ℝ) - 1 := by
          rw [Real.log_div hD_pos.ne' hp_pos.ne', sub_div, div_self hlogp_pos.ne']
        have hlogD_pos : 0 < Real.log D := by
          have hβ_pos : 0 < β := by positivity
          have : 0 < Real.log D / Real.log z := by linarith
          exact (div_pos_iff_of_pos_right hlogz_pos).mp this
        have hs' : β ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
          rw [hlog_div]
          have h1 : Real.log D / Real.log z ≤ Real.log D / Real.log (p : ℝ) :=
            div_le_div_of_nonneg_left hlogD_pos.le hlogp_pos (Real.log_le_log hp_pos hpz_p)
          linarith
        have hsub := (ih qs hlen_qs hqs_desc hqs_p (p : ℝ) (D / (p : ℝ)) (div_pos hD_pos hp_pos) hwp hqp).1 hs'
        rwa [hlog_div] at hsub

/- ### Section 4: Sieve Support, Remainder Bound, and CRT Counting -/

noncomputable def sieveSupp (sign : Bool) (β D : ℝ) : List ℕ → Finset ℕ
  | [] => {1}
  | p :: ps =>
    match sign with
    | false => sieveSupp false β D ps ∪ (sieveSupp true β (D / (p : ℝ)) ps).image (p * ·)
    | true =>
      if (p : ℝ) ^ (β + 2) ≤ D then
        sieveSupp true β D ps ∪ (sieveSupp false β (D / (p : ℝ)) ps).image (p * ·)
      else
        sieveSupp true β D ps

lemma mem_sieveSupp_props (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) :
    ∀ d ∈ sieveSupp sign β D ps, 0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ ps := by
  induction ps generalizing sign D with
  | nil =>
    intro d hd
    simp only [sieveSupp, Finset.mem_singleton] at hd
    subst hd
    simp
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    intro d hd
    have hbranch : ∀ (s1 s2 : Bool),
        d ∈ sieveSupp s1 β D ps ∪ (sieveSupp s2 β (D / (p : ℝ)) ps).image (p * ·) →
        0 < d ∧ ∀ q ∈ d.primeFactors, q ∈ p :: ps := by
      intro s1 s2 hm
      rcases Finset.mem_union.mp hm with hm | hm
      · obtain ⟨hd0, hpf⟩ := ih s1 D hps d hm
        exact ⟨hd0, fun q hq => List.mem_cons_of_mem p (hpf q hq)⟩
      · rcases Finset.mem_image.mp hm with ⟨d', hd', rfl⟩
        obtain ⟨hd'0, hpf⟩ := ih s2 (D / (p : ℝ)) hps d' hd'
        refine ⟨Nat.mul_pos hp.pos hd'0, fun q hq => ?_⟩
        rw [Nat.primeFactors_mul hp.ne_zero hd'0.ne', Finset.mem_union] at hq
        rcases hq with hq | hq
        · have hqp := Nat.mem_primeFactors.mp hq
          have : q = p := (Nat.prime_dvd_prime_iff_eq hqp.1 hp).mp hqp.2.1
          subst this; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem p (hpf q hq)
    cases sign
    · exact hbranch false true hd
    · simp only [sieveSupp] at hd
      split_ifs at hd
      · exact hbranch true false hd
      · obtain ⟨hd0, hpf⟩ := ih true D hps d hd
        exact ⟨hd0, fun q hq => List.mem_cons_of_mem p (hpf q hq)⟩

lemma sieveAbs_eq_sum_sieveSupp (sign : Bool) (β D : ℝ) (ps : List ℕ) (f : ℕ → ℝ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    sieveAbs sign β D ps f = ∑ d ∈ sieveSupp sign β D ps, f d := by
  induction ps generalizing sign D f with
  | nil => simp [sieveAbs, sieveSupp]
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hdisj : ∀ (s1 s2 : Bool),
        Disjoint (sieveSupp s1 β D ps) ((sieveSupp s2 β (D / (p : ℝ)) ps).image (p * ·)) := by
      intro s1 s2
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_image.mp hd2 with ⟨d', hd', rfl⟩
      obtain ⟨hd1_pos, hpf1⟩ := mem_sieveSupp_props s1 β D ps hps (p * d') hd1
      have hp_mem : p ∈ (p * d').primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d', hd1_pos.ne'⟩
      exact hp_not (hpf1 p hp_mem)
    have hinj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    cases sign
    · simp only [sieveAbs, sieveSupp]
      rw [Finset.sum_union (hdisj false true), Finset.sum_image (fun _ _ _ _ h => hinj h),
        ih false D f hps hps_nd, ih true (D / (p : ℝ)) (fun d => f (p * d)) hps hps_nd]
    · simp only [sieveAbs, sieveSupp]
      split_ifs
      · rw [Finset.sum_union (hdisj true false), Finset.sum_image (fun _ _ _ _ h => hinj h),
          ih true D f hps hps_nd, ih false (D / (p : ℝ)) (fun d => f (p * d)) hps hps_nd]
      · exact ih true D f hps hps_nd

lemma mem_sieveSupp_le_D (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (hβ : 0 ≤ β) (hprime : ∀ p ∈ ps, p.Prime) (hdesc : ps.Pairwise (· > ·))
    (hD : 1 ≤ D) (hfalse : sign = false → ∀ p ∈ ps, (p : ℝ) ≤ D) :
    ∀ d ∈ sieveSupp sign β D ps, 1 ≤ d ∧ (d : ℝ) ≤ D := by
  induction ps generalizing sign D with
  | nil =>
    intro d hd
    simp only [sieveSupp, Finset.mem_singleton] at hd
    subst hd
    exact ⟨le_rfl, by simpa using hD⟩
  | cons p ps ih =>
    have hp : p.Prime := hprime p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_gt, hps_desc⟩ := List.pairwise_cons.mp hdesc
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    intro d hd
    cases sign
    · simp only [sieveSupp, Finset.mem_union] at hd
      rcases hd with hd | hd
      · exact ih false D hps hps_desc hD (fun _ q hq => hfalse rfl q (List.mem_cons_of_mem p hq)) d hd
      · rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
        have hpD : (p : ℝ) ≤ D := hfalse rfl p (List.mem_cons_self ..)
        have hDp : 1 ≤ D / (p : ℝ) := (one_le_div hp_pos).mpr hpD
        obtain ⟨hd'1, hd'D⟩ := ih true (D / (p : ℝ)) hps hps_desc hDp (fun h => by cases h) d' hd'
        refine ⟨Nat.mul_pos hp.pos hd'1, ?_⟩
        push_cast
        calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (D / (p : ℝ)) := mul_le_mul_of_nonneg_left hd'D hp_pos.le
          _ = D := mul_div_cancel₀ D hp_pos.ne'
    · simp only [sieveSupp] at hd
      split_ifs at hd with hcut
      · rcases Finset.mem_union.mp hd with hd | hd
        · exact ih true D hps hps_desc hD (fun h => by cases h) d hd
        · rcases Finset.mem_image.mp hd with ⟨d', hd', rfl⟩
          have hp2_le : (p : ℝ) ^ (2 : ℝ) ≤ (p : ℝ) ^ (β + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          have hp_sq : (p : ℝ) * (p : ℝ) ≤ D := by
            have hsq : (p : ℝ) ^ (2 : ℝ) = (p : ℝ) * (p : ℝ) := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
            calc (p : ℝ) * (p : ℝ) = (p : ℝ) ^ (2 : ℝ) := hsq.symm
              _ ≤ (p : ℝ) ^ (β + 2) := hp2_le
              _ ≤ D := hcut
          have hp_le_Dp : (p : ℝ) ≤ D / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hp_sq
          have hDp : 1 ≤ D / (p : ℝ) := by linarith
          have hq_le : ∀ q ∈ ps, (q : ℝ) ≤ D / (p : ℝ) := fun q hq => by
            have hqp : (q : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt q hq
            linarith
          obtain ⟨hd'1, hd'D⟩ := ih false (D / (p : ℝ)) hps hps_desc hDp (fun _ => hq_le) d' hd'
          refine ⟨Nat.mul_pos hp.pos hd'1, ?_⟩
          push_cast
          calc (p : ℝ) * (d' : ℝ) ≤ (p : ℝ) * (D / (p : ℝ)) := mul_le_mul_of_nonneg_left hd'D hp_pos.le
            _ = D := mul_div_cancel₀ D hp_pos.ne'
      · exact ih true D hps hps_desc hD (fun h => by cases h) d hd

lemma pow_omega_le (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (k : ℝ) ^ d.primeFactors.card ≤ (k : ℝ) ^ (k ^ 4) * (d : ℝ) ^ (1 / 4 : ℝ) := by
  let S1 := d.primeFactors.filter (· ≤ k ^ 4)
  let S2 := d.primeFactors.filter (fun p => ¬ p ≤ k ^ 4)
  have hcard : d.primeFactors.card = S1.card + S2.card := by
    dsimp only [S1, S2]
    exact (Finset.card_filter_add_card_filter_not (s := d.primeFactors) (p := (· ≤ k ^ 4))).symm
  have hS1 : S1.card ≤ k ^ 4 := by
    have hsub : S1 ⊆ Finset.Icc 1 (k ^ 4) := by
      intro p hp
      obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hpm).1.pos, hple⟩
    calc S1.card ≤ (Finset.Icc 1 (k ^ 4)).card := Finset.card_le_card hsub
      _ = k ^ 4 := by simp
  have hS1_pow : (k : ℝ) ^ S1.card ≤ (k : ℝ) ^ (k ^ 4) :=
    pow_le_pow_right₀ (by exact_mod_cast hk) hS1
  have hS2_pow : (k : ℝ) ^ S2.card ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
    have hprod_dvd : (∏ p ∈ S2, p) ∣ d := by
      have h1 : (∏ p ∈ S2, p) ∣ (∏ p ∈ d.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S2 d.primeFactors id (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd d)
    have hprod_le : (∏ p ∈ S2, (p : ℝ)) ≤ (d : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hk4_le : ((k : ℝ) ^ S2.card) ^ (4 : ℕ) ≤ (d : ℝ) := by
      calc ((k : ℝ) ^ S2.card) ^ (4 : ℕ)
          = ((k : ℝ) ^ (4 : ℕ)) ^ S2.card := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = ∏ _p ∈ S2, (k : ℝ) ^ (4 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S2, (p : ℝ) := by
            apply Finset.prod_le_prod (fun _ _ => by positivity)
            intro p hp
            have hgt : k ^ 4 < p := not_le.mp (Finset.mem_filter.mp hp).2
            exact_mod_cast hgt.le
        _ ≤ (d : ℝ) := hprod_le
    have hnn : 0 ≤ (k : ℝ) ^ S2.card := by positivity
    calc (k : ℝ) ^ S2.card
        = (((k : ℝ) ^ S2.card) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hnn]; norm_num
      _ = (((k : ℝ) ^ S2.card) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hk4_le (by norm_num)
  rw [hcard, pow_add]
  exact mul_le_mul hS1_pow hS2_pow (by positivity) (by positivity)

lemma sieveAbs_pow_omega_le (k : ℕ) (hk : 1 ≤ k) (β D : ℝ) (hβ : 0 ≤ β) (hD : 1 ≤ D)
    (ps : List ℕ) (hprime : ∀ p ∈ ps, p.Prime) (hdesc : ps.Pairwise (· > ·))
    (hpsD : ∀ p ∈ ps, (p : ℝ) ≤ D) :
    sieveAbs false β D ps (fun d => (k : ℝ) ^ d.primeFactors.card) ≤
      (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) := by
  rw [sieveAbs_eq_sum_sieveSupp false β D ps _ hprime (pairwise_gt_nodup hdesc)]
  have hsub : sieveSupp false β D ps ⊆ Finset.Icc 1 ⌊D⌋₊ := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := mem_sieveSupp_le_D false β D ps hβ hprime hdesc hD (fun _ => hpsD) d hd
    exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdD⟩
  have hcard : ((sieveSupp false β D ps).card : ℝ) ≤ D := by
    have h1 : (sieveSupp false β D ps).card ≤ ⌊D⌋₊ := by
      calc (sieveSupp false β D ps).card ≤ (Finset.Icc 1 ⌊D⌋₊).card := Finset.card_le_card hsub
        _ = ⌊D⌋₊ := by simp
    exact (by exact_mod_cast h1 : ((sieveSupp false β D ps).card : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))
  calc ∑ d ∈ sieveSupp false β D ps, (k : ℝ) ^ d.primeFactors.card
      ≤ ∑ _d ∈ sieveSupp false β D ps, ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hd1, hdD⟩ := mem_sieveSupp_le_D false β D ps hβ hprime hdesc hD (fun _ => hpsD) d hd
        exact (pow_omega_le k d hk hd1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdD (by norm_num)) (by positivity))
    _ = ((sieveSupp false β D ps).card : ℝ) * ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * ((k : ℝ) ^ (k ^ 4) * D ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) := by ring

lemma count_Ico_modEq (M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ∀ N : ℕ, ((Finset.Ico 0 N).filter (fun n => n % M = r)).card = (N + M - 1 - r) / M := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
    symm
    exact Nat.div_eq_of_lt (by omega)
  | succ N ih =>
    have hsplit : Finset.Ico 0 (N + 1) = insert N (Finset.Ico 0 N) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert]
    have hnot : N ∉ (Finset.Ico 0 N).filter (fun n => n % M = r) := by
      simp
    have ha : N + 1 + M - 1 - r = (N + M - 1 - r) + 1 := by omega
    rw [ha]
    have hNdiv := Nat.div_add_mod N M
    split_ifs with hmod
    · rw [Finset.card_insert_of_notMem hnot, ih]
      have hsucc : (N + M - 1 - r) + 1 = M * (N / M + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      have hpred : N + M - 1 - r = M * (N / M) + (M - 1) := by omega
      rw [hsucc, Nat.mul_div_right _ hM, hpred, Nat.mul_add_div hM,
        Nat.div_eq_of_lt (by omega : M - 1 < M), add_zero]
    · rw [ih]
      have hlt : N % M < M := Nat.mod_lt N hM
      by_cases hcmp : N % M < r
      · have hsucc : (N + M - 1 - r) + 1 = M * (N / M) + (N % M + M - r) := by omega
        have hpred : N + M - 1 - r = M * (N / M) + (N % M + M - 1 - r) := by omega
        rw [hsucc, hpred, Nat.mul_add_div hM, Nat.mul_add_div hM,
          Nat.div_eq_of_lt (by omega : N % M + M - r < M),
          Nat.div_eq_of_lt (by omega : N % M + M - 1 - r < M)]
      · have hgt : r < N % M := by omega
        have hsucc : (N + M - 1 - r) + 1 = M * (N / M + 1) + (N % M - r) := by
          rw [Nat.mul_add, mul_one]; omega
        have hpred : N + M - 1 - r = M * (N / M + 1) + (N % M - 1 - r) := by
          rw [Nat.mul_add, mul_one]; omega
        rw [hsucc, hpred, Nat.mul_add_div hM, Nat.mul_add_div hM,
          Nat.div_eq_of_lt (by omega : N % M - r < M),
          Nat.div_eq_of_lt (by omega : N % M - 1 - r < M)]

lemma card_Ioc_modEq_approx (x M r : ℕ) (hM : 0 < M) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M])).card : ℝ) - (x : ℝ) / (M : ℝ)| ≤ 1 := by
  let r' := r % M
  have hr' : r' < M := Nat.mod_lt r hM
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ r [MOD M]) =
      (Finset.Ico 0 (2 * x + 1)).filter (fun n => n % M = r') \
        (Finset.Ico 0 (x + 1)).filter (fun n => n % M = r') := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_Ico, Finset.mem_Ico]
    dsimp only [Nat.ModEq, r']
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩
      exact ⟨⟨⟨Nat.zero_le n, by omega⟩, hmod⟩, fun ⟨⟨_, h3⟩, _⟩ => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hmod⟩, hnot⟩
      refine ⟨⟨?_, by omega⟩, hmod⟩
      by_contra hle
      exact hnot ⟨⟨Nat.zero_le n, by omega⟩, hmod⟩
  have hsub : (Finset.Ico 0 (x + 1)).filter (fun n => n % M = r') ⊆
      (Finset.Ico 0 (2 * x + 1)).filter (fun n => n % M = r') := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    omega
  rw [hfilt, Finset.card_sdiff_of_subset hsub, count_Ico_modEq M r' hM hr' (2 * x + 1),
    count_Ico_modEq M r' hM hr' (x + 1)]
  let u := x + M - r'
  have hu1 : x + 1 + M - 1 - r' = u := by omega
  have hu2 : 2 * x + 1 + M - 1 - r' = u + x := by omega
  rw [hu1, hu2]
  have hle : u / M ≤ (u + x) / M := Nat.div_le_div_right (Nat.le_add_right u x)
  rw [Nat.cast_sub hle]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((u + x) / M : ℕ) * M + (u + x) % M = u + x := by
    linarith [Nat.div_add_mod (u + x) M]
  have h2 : (u / M : ℕ) * M + u % M = u := by
    linarith [Nat.div_add_mod u M]
  have h1r : (((u + x) / M : ℕ) : ℝ) * (M : ℝ) + (((u + x) % M : ℕ) : ℝ) = (u : ℝ) + (x : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h1
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  have h2r : ((u / M : ℕ) : ℝ) * (M : ℝ) + ((u % M : ℕ) : ℝ) = (u : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h2
    simpa only [Nat.cast_add, Nat.cast_mul] using this
  have hdiff : ((((u + x) / M : ℕ) : ℝ) - ((u / M : ℕ) : ℝ) - (x : ℝ) / (M : ℝ)) * (M : ℝ) =
      ((u % M : ℕ) : ℝ) - (((u + x) % M : ℕ) : ℝ) := by
    field_simp
    linarith
  have hrem1 : (0 : ℝ) ≤ ((u % M : ℕ) : ℝ) ∧ ((u % M : ℕ) : ℝ) < (M : ℝ) :=
    ⟨by positivity, by exact_mod_cast Nat.mod_lt u hM⟩
  have hrem2 : (0 : ℝ) ≤ (((u + x) % M : ℕ) : ℝ) ∧ (((u + x) % M : ℕ) : ℝ) < (M : ℝ) :=
    ⟨by positivity, by exact_mod_cast Nat.mod_lt (u + x) hM⟩
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

lemma crt_count_Ioc_list (x Q' γ' k : ℕ) (hQ' : 0 < Q') (hk : 1 ≤ k) (qs : List ℕ)
    (hnd : qs.Nodup) (hq : ∀ p ∈ qs, p.Prime ∧ 2 * k < p ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p < k)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * (∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ))| ≤ (k : ℝ) ^ qs.length := by
  induction qs generalizing Q' γ' with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, List.toFinset_nil,
      Finset.prod_empty, mul_one, List.length_nil, pow_zero]
    exact card_Ioc_modEq_approx x Q' γ' hQ'
  | cons p rs ih =>
    obtain ⟨hp_not, hrs_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp_prime, hpk, hQ'p⟩ := hq p (List.mem_cons_self ..)
    have hsplit : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ q ∈ p :: rs, n % q < k) =
        (Finset.range k).biUnion (fun r =>
          (Finset.Ioc x (2 * x)).filter
            (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨hnI, hnQ, hnp, hnrs⟩
        refine ⟨n % p, hnp, hnI, ?_, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' (n % p)).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p]
        exact ⟨hnQ.trans hcr.1.symm, (Nat.mod_modEq n p).symm.trans hcr.2.symm⟩
      · rintro ⟨r, hrk, hnI, hnQp, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' r).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at hnQp
        refine ⟨hnI, hnQp.1.trans hcr.1, ?_, hnrs⟩
        have hnp_eq : n % p = r % p := hnQp.2.trans hcr.2
        rw [hnp_eq, Nat.mod_eq_of_lt (by omega : r < p)]
        exact hrk
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun r =>
        (Finset.Ioc x (2 * x)).filter
          (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)) := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2.1
      have h2 := (Finset.mem_filter.mp hn2).2.1
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at h1 h2
      have hc1 := (Nat.chineseRemainder hQ'p γ' r1).property.2
      have hc2 := (Nat.chineseRemainder hQ'p γ' r2).property.2
      have heq : r1 % p = r2 % p := ((h1.2.trans hc1).symm.trans (h2.2.trans hc2))
      have hr1k : r1 < k := Finset.mem_range.mp hr1
      have hr2k : r2 < k := Finset.mem_range.mp hr2
      rw [Nat.mod_eq_of_lt (by omega : r1 < p), Nat.mod_eq_of_lt (by omega : r2 < p)] at heq
      exact hne heq
    rw [hsplit, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hprod : ∏ q ∈ (p :: rs).toFinset, (k : ℝ) / (q : ℝ) =
        ((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp_not)]
    rw [hprod]
    have hmain : ((x : ℝ) / (Q' : ℝ)) * (((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) =
        ∑ _r ∈ Finset.range k, (((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      have hQ'0 : (Q' : ℝ) ≠ 0 := by positivity
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      field_simp
    rw [hmain, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range k,
            ((((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ))|
        ≤ ∑ r ∈ Finset.range k,
            |(((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q < k)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range k, (k : ℝ) ^ rs.length := by
          apply Finset.sum_le_sum
          intro r _
          apply ih (Q' * p) (Nat.chineseRemainder hQ'p γ' r).val (Nat.mul_pos hQ' hp_prime.pos) hrs_nd
          intro q hqrs
          obtain ⟨hq_prime, hqk, hQ'q⟩ := hq q (List.mem_cons_of_mem p hqrs)
          refine ⟨hq_prime, hqk, hQ'q.mul_left ?_⟩
          have hne : p ≠ q := fun heq => hp_not (heq ▸ hqrs)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      _ = (k : ℝ) ^ (p :: rs).length := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, List.length_cons, pow_succ']

lemma crt_count_Ioc (x Q' γ' k d : ℕ) (hQ' : 0 < Q') (hk : 1 ≤ k)
    (hd : ∀ p ∈ d.primeFactors, p.Prime ∧ 2 * k < p ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p < k)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * multG k d| ≤ (k : ℝ) ^ d.primeFactors.card := by
  let qs := d.primeFactors.toList
  have hnd : qs.Nodup := Finset.nodup_toList _
  have hmem : ∀ p, p ∈ qs ↔ p ∈ d.primeFactors := fun p => Finset.mem_toList
  have hlen : qs.length = d.primeFactors.card := Finset.length_toList _
  have htoF : qs.toFinset = d.primeFactors := by
    ext p; simp [qs]
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p < k) =
      (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p < k) := by
    ext n; simp [hmem]
  rw [hfilt, ← hlen, show multG k d = ∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ) by rw [htoF]; rfl]
  exact crt_count_Ioc_list x Q' γ' k hQ' hk qs hnd (fun p hp => hd p ((hmem p).mp hp))

/- ### Section 5: Final Assembly -/

lemma sieveSum_finset_sum {α : Type*} (s : Finset α) (sign : Bool) (β D : ℝ) (ps : List ℕ)
    (f : α → ℕ → ℝ) :
    sieveSum sign β D ps (fun d => ∑ a ∈ s, f a d) = ∑ a ∈ s, sieveSum sign β D ps (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sieveSum_zero sign β D ps
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sieveSum_add, ih]

lemma pairwise_ge_nodup_gt {ps : List ℕ} (hge : ps.Pairwise (· ≥ ·)) (hnd : ps.Nodup) :
    ps.Pairwise (· > ·) := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p qs ih =>
    obtain ⟨hp_ge, hqs_ge⟩ := List.pairwise_cons.mp hge
    obtain ⟨hp_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih hqs_ge hqs_nd⟩
    have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
    have h1 := hp_ge q hq
    omega

lemma prime_dvd_choose_imp_mod_lt {n k p : ℕ} (hkn : k < n) (hp : p.Prime) (hpk : 2 * k < p)
    (hpdvd : p ∣ n.choose k) : n % p < k := by
  have hdvd : p ∣ ∏ i ∈ Finset.range k, (n - i) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_of_dvd_right hpdvd _
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hik : i < k := Finset.mem_range.mp hi
  have hmod : n % p = i % p := by
    have : n = (n - i) + i := by omega
    conv_lhs => rw [this]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpi, zero_add, Nat.mod_mod]
  rw [hmod, Nat.mod_eq_of_lt (by omega : i < p)]
  exact hik

lemma three_pow_ge_quad (k : ℕ) (hk : 12 ≤ k) : 800 * k ^ 2 + 20 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 800 * (m + 1) ^ 2 + 20 ≤ 3 * (800 * m ^ 2 + 20) := by nlinarith
    calc 800 * (m + 1) ^ 2 + 20 ≤ 3 * (800 * m ^ 2 + 20) := h1
      _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by ring

lemma log_pow_le_rpow (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ (6 * k) ≤ ((24 * k : ℝ) ^ (6 * k)) * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let c : ℝ := 24 * (k : ℝ)
  have hc_pos : 0 < c := by positivity
  let t : ℝ := x ^ (1 / c)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hx_pos _
  have hlogx_le : Real.log x ≤ c * t := by
    have hlogt : Real.log t = (1 / c) * Real.log x := Real.log_rpow hx_pos _
    have hle : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
    have : Real.log x = c * Real.log t := by
      rw [hlogt]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hle hc_pos.le
  calc (Real.log x) ^ (6 * k) ≤ (c * t) ^ (6 * k) := pow_le_pow_left₀ hlogx_nn hlogx_le _
    _ = c ^ (6 * k) * t ^ (6 * k) := mul_pow c t (6 * k)
    _ = ((24 * k : ℝ) ^ (6 * k)) * x ^ (1 / 4 : ℝ) := by
      congr 1
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1
      dsimp only [c]
      push_cast
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      field_simp
      ring


/-! Generalized CRT count (added for erdos-432.R1.H2): the residue set `{0, ..., k-1}` of the
original is replaced by an arbitrary set `R p ⊆ range p` with `k` elements. -/
lemma crt_count_Ioc_list_R (x Q' γ' k : ℕ) (R : ℕ → Finset ℕ) (hQ' : 0 < Q') (qs : List ℕ)
    (hnd : qs.Nodup)
    (hq : ∀ p ∈ qs, p.Prime ∧ R p ⊆ Finset.range p ∧ (R p).card = k ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p ∈ R p)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * (∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ))| ≤ (k : ℝ) ^ qs.length := by
  induction qs generalizing Q' γ' with
  | nil =>
    simp only [List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true, List.toFinset_nil,
      Finset.prod_empty, mul_one, List.length_nil, pow_zero]
    exact card_Ioc_modEq_approx x Q' γ' hQ'
  | cons p rs ih =>
    obtain ⟨hp_not, hrs_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp_prime, hRp, hRk, hQ'p⟩ := hq p (List.mem_cons_self ..)
    have hRlt : ∀ r ∈ R p, r < p := fun r hr => Finset.mem_range.mp (hRp hr)
    have hsplit : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ q ∈ p :: rs, n % q ∈ R q) =
        (R p).biUnion (fun r =>
          (Finset.Ioc x (2 * x)).filter
            (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q ∈ R q)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hnI, hnQ, hnp, hnrs⟩
        refine ⟨n % p, hnp, hnI, ?_, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' (n % p)).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p]
        exact ⟨hnQ.trans hcr.1.symm, (Nat.mod_modEq n p).symm.trans hcr.2.symm⟩
      · rintro ⟨r, hrk, hnI, hnQp, hnrs⟩
        have hcr := (Nat.chineseRemainder hQ'p γ' r).property
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at hnQp
        refine ⟨hnI, hnQp.1.trans hcr.1, ?_, hnrs⟩
        have hnp_eq : n % p = r % p := hnQp.2.trans hcr.2
        rw [hnp_eq, Nat.mod_eq_of_lt (hRlt r hrk)]
        exact hrk
    have hdisj : Set.PairwiseDisjoint (↑(R p) : Set ℕ) (fun r =>
        (Finset.Ioc x (2 * x)).filter
          (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q ∈ R q)) := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2.1
      have h2 := (Finset.mem_filter.mp hn2).2.1
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hQ'p] at h1 h2
      have hc1 := (Nat.chineseRemainder hQ'p γ' r1).property.2
      have hc2 := (Nat.chineseRemainder hQ'p γ' r2).property.2
      have heq : r1 % p = r2 % p := ((h1.2.trans hc1).symm.trans (h2.2.trans hc2))
      rw [Nat.mod_eq_of_lt (hRlt r1 hr1), Nat.mod_eq_of_lt (hRlt r2 hr2)] at heq
      exact hne heq
    rw [hsplit, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hprod : ∏ q ∈ (p :: rs).toFinset, (k : ℝ) / (q : ℝ) =
        ((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ) := by
      rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp_not)]
    rw [hprod]
    have hmain : ((x : ℝ) / (Q' : ℝ)) * (((k : ℝ) / (p : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) =
        ∑ _r ∈ R p, (((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_const, hRk, nsmul_eq_mul]
      push_cast
      have hQ'0 : (Q' : ℝ) ≠ 0 := by positivity
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      field_simp
    rw [hmain, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ R p,
            ((((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q ∈ R q)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ))|
        ≤ ∑ r ∈ R p,
            |(((Finset.Ioc x (2 * x)).filter
              (fun n => n ≡ (Nat.chineseRemainder hQ'p γ' r).val [MOD Q' * p] ∧ ∀ q ∈ rs, n % q ∈ R q)).card : ℝ) -
             ((x : ℝ) / ((Q' * p : ℕ) : ℝ)) * ∏ q ∈ rs.toFinset, (k : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ R p, (k : ℝ) ^ rs.length := by
          apply Finset.sum_le_sum
          intro r _
          apply ih (Q' * p) (Nat.chineseRemainder hQ'p γ' r).val (Nat.mul_pos hQ' hp_prime.pos) hrs_nd
          intro q hqrs
          obtain ⟨hq_prime, hRq, hRqk, hQ'q⟩ := hq q (List.mem_cons_of_mem p hqrs)
          refine ⟨hq_prime, hRq, hRqk, hQ'q.mul_left ?_⟩
          have hne : p ≠ q := fun heq => hp_not (heq ▸ hqrs)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      _ = (k : ℝ) ^ (p :: rs).length := by
          rw [Finset.sum_const, hRk, nsmul_eq_mul, List.length_cons, pow_succ']

lemma crt_count_Ioc_R (x Q' γ' k d : ℕ) (R : ℕ → Finset ℕ) (hQ' : 0 < Q')
    (hd : ∀ p ∈ d.primeFactors, p.Prime ∧ R p ⊆ Finset.range p ∧ (R p).card = k ∧ Nat.Coprime Q' p) :
    |(((Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p ∈ R p)).card : ℝ) -
      ((x : ℝ) / (Q' : ℝ)) * multG k d| ≤ (k : ℝ) ^ d.primeFactors.card := by
  let qs := d.primeFactors.toList
  have hnd : qs.Nodup := Finset.nodup_toList _
  have hmem : ∀ p, p ∈ qs ↔ p ∈ d.primeFactors := fun p => Finset.mem_toList
  have hlen : qs.length = d.primeFactors.card := Finset.length_toList _
  have htoF : qs.toFinset = d.primeFactors := by
    ext p; simp [qs]
  have hfilt : (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p ∈ R p) =
      (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ qs, n % p ∈ R p) := by
    ext n; simp [hmem]
  rw [hfilt, ← hlen, show multG k d = ∏ p ∈ qs.toFinset, (k : ℝ) / (p : ℝ) by rw [htoF]; rfl]
  exact crt_count_Ioc_list_R x Q' γ' k R hQ' qs hnd (fun p hp => hd p ((hmem p).mp hp))

end Erdos387GuyH2

namespace E432H2

open Finset Filter

/-- Lower end of the sifting range in the beta-sieve. -/
noncomputable def wk (k : ℕ) : ℕ := ⌈Real.exp ((1000 : ℝ) * k)⌉₊ + 2 * k + 1

open scoped Classical in
/-- Explicit form of the beta-sieve lower bound (adapted from the final assembly of
proofs/Erdos387.erdos_387.variants.guy.R1.H2.lean, by @louie-zhang-ai). -/
theorem sieve_lower_x (k : ℕ) (hk : 12 ≤ k) (Q γ : ℕ) (hQ'_pos : 0 < Q)
    (hQ'_cop : ∀ q : ℕ, q.Prime → wk k < q → Nat.Coprime Q q)
    (R : ℕ → Finset ℕ) (hR : ∀ p, R p ⊆ range p) (hRc : ∀ p : ℕ, p.Prime → wk k < p → (R p).card = k)
    (x : ℕ)
    (hx : max (⌈((wk k : ℝ) + 1) ^ ((3 : ℝ) ^ k)⌉₊ + 1)
      (⌈(8 * (Q : ℝ) * (k : ℝ) ^ (k ^ 4) * ((24 * k : ℝ) ^ (6 * k)) + 1) ^ (8 : ℕ)⌉₊ + 2) ≤ x) :
    (x : ℝ) / (8 * (Q : ℝ) * Real.log x ^ (6 * k)) ≤
        (((Ioc x (2 * x)).filter (fun n => n ≡ γ [MOD Q] ∧
          ∀ p : ℕ, p.Prime → wk k < p → (p : ℝ) < (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ → n % p ∉ R p)).card : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  set w : ℕ := wk k with hw_def
  set Q' : ℕ := Q with hQ'_def
  set γ' : ℕ := γ with hγ'_def
  have hw_gt : 2 * k < w := by simp only [hw_def, wk]; omega
  have hlogw : (1000 : ℝ) * k ≤ Real.log (w : ℝ) := by
    have hexp_le : Real.exp ((1000 : ℝ) * k) ≤ (w : ℝ) := by
      have h1 : Real.exp ((1000 : ℝ) * k) ≤ (⌈Real.exp ((1000 : ℝ) * k)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp ((1000 : ℝ) * k)⌉₊ : ℝ) ≤ (w : ℝ) := by
        exact_mod_cast (by simp only [hw_def, wk]; omega : ⌈Real.exp ((1000 : ℝ) * k)⌉₊ ≤ w)
      linarith
    calc (1000 : ℝ) * k = Real.log (Real.exp ((1000 : ℝ) * k)) := (Real.log_exp _).symm
      _ ≤ Real.log (w : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  set C_rem : ℝ := 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * ((24 * k : ℝ) ^ (6 * k)) with hC_rem
  set x0 : ℕ := max (⌈((w : ℝ) + 1) ^ ((3 : ℝ) ^ k)⌉₊ + 1) (⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ + 2) with hx0
  have hx2 : 2 ≤ x := by
    have : ⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ + 2 ≤ x0 := le_max_right _ _
    omega
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  let β : ℝ := (400 : ℝ) * (k : ℝ) ^ 2
  let z : ℝ := (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹
  let D : ℝ := Real.sqrt (x : ℝ)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hx_pos
  have hD1 : 1 ≤ D := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hx1
  have hz_gt_w : (w : ℝ) < z := by
    have h1 : ((w : ℝ) + 1) ^ ((3 : ℝ) ^ k) ≤ (x : ℝ) := by
      have hle : ⌈((w : ℝ) + 1) ^ ((3 : ℝ) ^ k)⌉₊ ≤ x := by
        have : ⌈((w : ℝ) + 1) ^ ((3 : ℝ) ^ k)⌉₊ + 1 ≤ x0 := le_max_left _ _
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have h2 : (w : ℝ) + 1 ≤ z := by
      calc (w : ℝ) + 1 = (((w : ℝ) + 1) ^ ((3 : ℝ) ^ k)) ^ ((3 : ℝ) ^ k)⁻¹ := by
            rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h3k_pos.ne', Real.rpow_one]
        _ ≤ z := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    linarith
  have hz_le_D : z ≤ D := by
    rw [show D = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D]; rw [Real.sqrt_eq_rpow]]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have h3k : (2 : ℝ) ≤ (3 : ℝ) ^ k := by
      have : 2 ≤ 3 ^ k := by
        calc 2 ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
      exact_mod_cast this
    rw [one_div]
    exact inv_anti₀ (by norm_num) h3k
  have hlogz_eq : Real.log z = ((3 : ℝ) ^ k)⁻¹ * Real.log (x : ℝ) := Real.log_rpow hx_pos _
  have hlogD_eq : Real.log D = (1 / 2 : ℝ) * Real.log (x : ℝ) := by
    rw [show D = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D]; rw [Real.sqrt_eq_rpow], Real.log_rpow hx_pos _]
  have hs_eq : Real.log D / Real.log z = (3 : ℝ) ^ k / 2 := by
    rw [hlogD_eq, hlogz_eq]
    have h3k0 : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hlogx_pos.ne']
  have hs_ge : β + 10 ≤ Real.log D / Real.log z := by
    rw [hs_eq]
    have hq := Erdos387GuyH2.three_pow_ge_quad k hk
    have hqr : (800 : ℝ) * (k : ℝ) ^ 2 + 20 ≤ (3 : ℝ) ^ k := by exact_mod_cast hq
    dsimp only [β]
    linarith
  let Pfin : Finset ℕ := (Finset.Ico (w + 1) ⌈z⌉₊).filter Nat.Prime
  let ps : List ℕ := Pfin.sort (· ≥ ·)
  have hps_mem : ∀ p, p ∈ ps ↔ p ∈ Pfin := fun p => Finset.mem_sort (· ≥ ·)
  have hps_nd : ps.Nodup := Pfin.sort_nodup (· ≥ ·)
  have hps_desc : ps.Pairwise (· > ·) :=
    Erdos387GuyH2.pairwise_ge_nodup_gt (Finset.pairwise_sort Pfin (· ≥ ·)) hps_nd
  have hps_props : ∀ p ∈ ps, p.Prime ∧ w < p ∧ (p : ℝ) < z := by
    intro p hp
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp ((hps_mem p).mp hp)
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
    exact ⟨hpr, by omega, Nat.lt_ceil.mp hhi⟩
  have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => (hps_props p hp).1
  have hps_le_z : ∀ p ∈ ps, (p : ℝ) ≤ z := fun p hp => (hps_props p hp).2.2.le
  have hps_le_D : ∀ p ∈ ps, (p : ℝ) ≤ D := fun p hp => (hps_le_z p hp).trans hz_le_D
  have hmain_err := (Erdos387GuyH2.sieve_main_bound k w hk hw_gt hlogw ps.length ps le_rfl hps_desc
    (fun p hp => ⟨(hps_props p hp).1, (hps_props p hp).2.1⟩) z D hD_pos hz_gt_w hps_le_z).2 (by linarith)
  have hphi_le_half : Erdos387GuyH2.phiSieve β (Real.log D / Real.log z) ≤ 1 / 2 := by
    dsimp only [Erdos387GuyH2.phiSieve]
    have hexp_le : Real.exp ((β + 2 - Real.log D / Real.log z) / 2) ≤ Real.exp (-1 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact hexp_le.trans he1
  have hVps_pos : 0 < Erdos387GuyH2.prodV k ps :=
    Erdos387GuyH2.prodV_pos k ps (fun p hp => by have := (hps_props p hp).2.1; omega)
  have hVneg_ge : (1 / 2 : ℝ) * Erdos387GuyH2.prodV k ps ≤
      Erdos387GuyH2.sieveSum false β D ps (Erdos387GuyH2.multG k) := by
    have : Erdos387GuyH2.prodV k ps * Erdos387GuyH2.phiSieve β (Real.log D / Real.log z) ≤
        (1 / 2 : ℝ) * Erdos387GuyH2.prodV k ps := by nlinarith
    linarith
  have hVps_lb : 1 / (2 * (Real.log (x : ℝ)) ^ (6 * k)) ≤ Erdos387GuyH2.prodV k ps := by
    have hrat := Erdos387GuyH2.prodV_ratio_le_real k w hk1 hw_gt hlogw ps [] hps_nd
      (w : ℝ) z le_rfl hz_gt_w.le
      (fun p hp => ⟨(hps_props p hp).1, by exact_mod_cast (hps_props p hp).2.1, hps_le_z p hp⟩)
      (fun _ h => by cases h)
    simp only [List.append_nil, Erdos387GuyH2.prodV_nil] at hrat
    have hlogw_ge1 : (1 : ℝ) ≤ Real.log (w : ℝ) := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlogz_le_logx : Real.log z ≤ Real.log (x : ℝ) := by
      rw [hlogz_eq]
      have hinv_le : ((3 : ℝ) ^ k)⁻¹ ≤ 1 := by
        apply inv_le_one_of_one_le₀
        exact_mod_cast Nat.one_le_pow k 3 (by norm_num)
      nlinarith
    have hfrac_le : Real.log z / Real.log (w : ℝ) ≤ Real.log (x : ℝ) := by
      calc Real.log z / Real.log (w : ℝ) ≤ Real.log z / 1 :=
            div_le_div_of_nonneg_left (by rw [hlogz_eq]; positivity) zero_lt_one hlogw_ge1
        _ = Real.log z := div_one _
        _ ≤ Real.log (x : ℝ) := hlogz_le_logx
    have hpow_le : (Real.log z / Real.log (w : ℝ)) ^ (6 * k) ≤ (Real.log (x : ℝ)) ^ (6 * k) :=
      pow_le_pow_left₀ (by rw [hlogz_eq]; positivity) hfrac_le _
    have h1 : (1 : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ (6 * k) * Erdos387GuyH2.prodV k ps := by
      have h2 : (102 / 100 : ℝ) * (Real.log z / Real.log (w : ℝ)) ^ (6 * k) ≤
          2 * (Real.log (x : ℝ)) ^ (6 * k) := by
        have : 0 ≤ (Real.log (x : ℝ)) ^ (6 * k) := by positivity
        nlinarith
      exact hrat.trans (mul_le_mul_of_nonneg_right h2 hVps_pos.le)
    rw [div_le_iff₀ (by positivity)]
    linarith
  let A' : Finset ℕ := (Finset.Ioc x (2 * x)).filter (fun n => n ≡ γ' [MOD Q'])
  let S' : Finset ℕ := A'.filter (fun n => ∀ p ∈ ps, ¬ (n % p ∈ R p))
  let ind : ℕ → ℕ → ℝ := fun n d => if ∀ q ∈ d.primeFactors, n % q ∈ R q then 1 else 0
  let f : ℕ → ℝ := fun d => ∑ n ∈ A', ind n d
  let Rm : ℕ → ℝ := fun d => f d - ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.multG k d
  have hS'_ge : Erdos387GuyH2.sieveSum false β D ps f ≤ (S'.card : ℝ) := by
    have hsum_eq : Erdos387GuyH2.sieveSum false β D ps f =
        ∑ n ∈ A', Erdos387GuyH2.sieveSum false β D ps (ind n) :=
      Erdos387GuyH2.sieveSum_finset_sum A' false β D ps ind
    rw [hsum_eq]
    calc ∑ n ∈ A', Erdos387GuyH2.sieveSum false β D ps (ind n)
        ≤ ∑ n ∈ A', (if ∀ p ∈ ps, ¬ (n % p ∈ R p) then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro n _
          have hind := (Erdos387GuyH2.sieveSum_indicator β ps (fun q => n % q ∈ R q) hps_prime hps_nd).2 D
          calc Erdos387GuyH2.sieveSum false β D ps (ind n)
              = _ := by congr 1; funext d; dsimp only [ind]; split_ifs <;> rfl
            _ ≤ _ := hind
            _ = (if ∀ p ∈ ps, ¬ (n % p ∈ R p) then (1 : ℝ) else 0) := by split_ifs <;> rfl
      _ = (S'.card : ℝ) := by
          simp [S', Finset.sum_boole]
  have hf_decomp : f = fun d => ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.multG k d + Rm d := by
    ext d; dsimp only [Rm]; ring
  have hdecomp : Erdos387GuyH2.sieveSum false β D ps f =
      ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.sieveSum false β D ps (Erdos387GuyH2.multG k) +
      Erdos387GuyH2.sieveSum false β D ps Rm := by
    rw [hf_decomp, Erdos387GuyH2.sieveSum_add, Erdos387GuyH2.sieveSum_smul]
  have hR_bound : |Erdos387GuyH2.sieveSum false β D ps Rm| ≤
      (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) := by
    have h1 := Erdos387GuyH2.abs_sieveSum_le false β D ps Rm
    rw [Erdos387GuyH2.sieveAbs_eq_sum_sieveSupp false β D ps _ hps_prime hps_nd] at h1
    have h2 : ∑ d ∈ Erdos387GuyH2.sieveSupp false β D ps, |Rm d| ≤
        ∑ d ∈ Erdos387GuyH2.sieveSupp false β D ps, (k : ℝ) ^ d.primeFactors.card := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨_, hd_pf⟩ := Erdos387GuyH2.mem_sieveSupp_props false β D ps hps_prime d hd
      have hf_eq : f d = (((Finset.Ioc x (2 * x)).filter
          (fun n => n ≡ γ' [MOD Q'] ∧ ∀ p ∈ d.primeFactors, n % p ∈ R p)).card : ℝ) := by
        dsimp only [f, ind, A']
        rw [Finset.sum_boole, Finset.filter_filter]
      dsimp only [Rm]
      rw [hf_eq]
      apply Erdos387GuyH2.crt_count_Ioc_R x Q' γ' k d R hQ'_pos
      intro p hp
      obtain ⟨hp_prime, hpw, _⟩ := hps_props p (hd_pf p hp)
      exact ⟨hp_prime, hR p, hRc p hp_prime hpw, hQ'_cop p hp_prime hpw⟩
    rw [← Erdos387GuyH2.sieveAbs_eq_sum_sieveSupp false β D ps
        (fun d => (k : ℝ) ^ d.primeFactors.card) hps_prime hps_nd] at h2
    exact (h1.trans h2).trans
      (Erdos387GuyH2.sieveAbs_pow_omega_le k hk1 β D (by positivity) hD1 ps hps_prime hps_desc hps_le_D)
  have hmain_gt_rem : (k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ) <
      (x : ℝ) / (8 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) := by
    have hD_rpow : D * D ^ (1 / 4 : ℝ) = (x : ℝ) ^ (5 / 8 : ℝ) := by
      rw [show D = (x : ℝ) ^ (1 / 2 : ℝ) by dsimp only [D]; rw [Real.sqrt_eq_rpow],
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      congr 1; norm_num
    rw [mul_assoc, hD_rpow]
    have hC_lt : C_rem < (x : ℝ) ^ (1 / 8 : ℝ) := by
      have hle : ⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ ≤ x := by
        have : ⌈(C_rem + 1) ^ (8 : ℕ)⌉₊ + 2 ≤ x0 := le_max_right _ _
        omega
      have hpow : (C_rem + 1) ^ (8 : ℕ) ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hC_nn : 0 ≤ C_rem := by positivity
      have h1 : C_rem + 1 ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
        calc C_rem + 1 = ((C_rem + 1) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ = ((C_rem + 1) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      linarith
    have hlog_bd := Erdos387GuyH2.log_pow_le_rpow k hk1 (x : ℝ) hx1
    have hprod_lt : 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * (Real.log (x : ℝ)) ^ (6 * k) * (x : ℝ) ^ (5 / 8 : ℝ) <
        (x : ℝ) := by
      have h1 : 8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4) * (Real.log (x : ℝ)) ^ (6 * k) * (x : ℝ) ^ (5 / 8 : ℝ) ≤
          C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) := by
        have hrew : C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) =
            (8 * (Q' : ℝ) * (k : ℝ) ^ (k ^ 4)) * (((24 * k : ℝ) ^ (6 * k)) * (x : ℝ) ^ (1 / 4 : ℝ)) *
              (x : ℝ) ^ (5 / 8 : ℝ) := by rw [hC_rem]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by positivity)) (by positivity)
      have h2 : C_rem * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) <
          (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) := by
        apply mul_lt_mul_of_pos_right
        apply mul_lt_mul_of_pos_right hC_lt (by positivity)
        positivity
      have h3 : (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) * (x : ℝ) ^ (5 / 8 : ℝ) = (x : ℝ) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        norm_num
      linarith
    have hden_pos : 0 < 8 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k) := by positivity
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hS'_lb : (x : ℝ) / (8 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) ≤ (S'.card : ℝ) := by
    have hmain_lb : (x : ℝ) / (4 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) ≤
        ((x : ℝ) / (Q' : ℝ)) * Erdos387GuyH2.sieveSum false β D ps (Erdos387GuyH2.multG k) := by
      rw [show (x : ℝ) / (4 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) =
        ((x : ℝ) / (Q' : ℝ)) * ((1 / 2 : ℝ) * (1 / (2 * (Real.log (x : ℝ)) ^ (6 * k)))) by
          field_simp; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hVps_lb (by norm_num)).trans hVneg_ge
    have hR_neg : -((k : ℝ) ^ (k ^ 4) * D * D ^ (1 / 4 : ℝ)) ≤ Erdos387GuyH2.sieveSum false β D ps Rm :=
      (abs_le.mp hR_bound).1
    have hhalf : (x : ℝ) / (4 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k)) =
        2 * ((x : ℝ) / (8 * (Q' : ℝ) * (Real.log (x : ℝ)) ^ (6 * k))) := by
      field_simp; ring
    linarith
  refine hS'_lb.trans ?_
  exact_mod_cast Finset.card_le_card (by
    intro n hn
    obtain ⟨hnA', hnps⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnQ'⟩ := Finset.mem_filter.mp hnA'
    refine Finset.mem_filter.mpr ⟨hnI, hnQ', ?_⟩
    intro p hp hpw hpz hpR
    have hp_mem : p ∈ ps := by
      rw [hps_mem]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.lt_ceil.mpr (by dsimp only [z]; push_cast at hpz ⊢; exact hpz)⟩, hp⟩
    exact hnps p hp_mem hpR)

open scoped Classical in
/-- Fundamental lemma (beta-sieve), k residue classes per prime in (w, z), z = x^(3^-k). -/
theorem sieve_lower (k : ℕ) (hk : 12 ≤ k) (Q γ : ℕ) (hQ : 0 < Q)
    (hQc : ∀ q : ℕ, q.Prime → wk k < q → Nat.Coprime Q q)
    (R : ℕ → Finset ℕ) (hR : ∀ p, R p ⊆ range p) (hRc : ∀ p : ℕ, p.Prime → wk k < p → (R p).card = k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * x / Real.log x ^ (6 * k) ≤
        (((Ioc x (2 * x)).filter (fun n => n ≡ γ [MOD Q] ∧
          ∀ p : ℕ, p.Prime → wk k < p → (p : ℝ) < (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ → n % p ∉ R p)).card : ℝ) := by
  refine ⟨1 / (8 * (Q : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (⌈((wk k : ℝ) + 1) ^ ((3 : ℝ) ^ k)⌉₊ + 1)
      (⌈(8 * (Q : ℝ) * (k : ℝ) ^ (k ^ 4) * ((24 * k : ℝ) ^ (6 * k)) + 1) ^ (8 : ℕ)⌉₊ + 2))] with x hx
  have h := sieve_lower_x k hk Q γ hQ hQc R hR hRc x hx
  have heq : 1 / (8 * (Q : ℝ)) * x / Real.log x ^ (6 * k) = (x : ℝ) / (8 * (Q : ℝ) * Real.log x ^ (6 * k)) := by
    ring
  rw [heq]; exact h

end E432H2

namespace E432H2

open Finset Filter
open scoped Pointwise Topology

/-- Coprime grid (same definition as E432.Grid). -/
def Grid (G H : Finset ℕ) : Prop :=
  ∀ g ∈ G, ∀ h ∈ H, ∀ g' ∈ G, ∀ h' ∈ H, (g, h) ≠ (g', h') → Nat.Coprime (g + h) (g' + h')

/-- Invariant of the construction. -/
def Inv (p : Finset ℕ × Finset ℕ) : Prop :=
  Grid p.1 p.2 ∧ (∀ g ∈ p.1, 1 ≤ g) ∧ (∀ h ∈ p.2, 1 ≤ h) ∧ 2 ≤ p.1.card ∧ 2 ≤ p.2.card

lemma toE {G H : Finset ℕ} (h : Grid G H) : E432.Grid G H := h
lemma ofE {G H : Finset ℕ} (h : E432.Grid G H) : Grid G H := h

/-- A residue class mod every prime up to `W` avoiding all `-h`, `h ∈ H` (needs two rows). -/
lemma gamma_exists {G H : Finset ℕ} (hG : Grid G H) {g1 g2 : ℕ} (h1 : g1 ∈ G) (h2 : g2 ∈ G)
    (h12 : g1 ≠ g2) (W : ℕ) : ∃ γ : ℕ, ∀ p : ℕ, p.Prime → p ≤ W → ∀ h ∈ H, ¬ p ∣ γ + h := by
  induction W with
  | zero => exact ⟨0, fun p hp hpW => absurd hpW (by have := hp.two_le; omega)⟩
  | succ W ih =>
    obtain ⟨γ, hγ⟩ := ih
    by_cases hq : (W + 1).Prime
    · have hlt := E432.negRes_card_lt (toE hG) h1 h2 h12 hq
      obtain ⟨r, hr, hrn⟩ : ∃ r ∈ range (W + 1), r ∉ E432.negRes H (W + 1) := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (show range (W + 1) ⊆ E432.negRes H (W + 1) from fun r hr => hcon r hr)
        simp at this
        omega
      have hcop : Nat.Coprime (W.factorial) (W + 1) :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr (by rw [hq.dvd_factorial]; omega)).symm
      let c := Nat.chineseRemainder hcop γ r
      refine ⟨c.val, fun p hp hpW h hh hd => ?_⟩
      rcases Nat.lt_or_ge p (W + 1) with hpl | hpe
      · have hpd : p ∣ W.factorial := Nat.dvd_factorial hp.pos (by omega)
        have hmod : c.val ≡ γ [MOD p] := c.property.1.of_dvd hpd
        exact hγ p hp (by omega) h hh
          (Nat.modEq_zero_iff_dvd.mp ((hmod.add_right h).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
      · have hpq : p = W + 1 := by omega
        subst hpq
        have hm : c.val % (W + 1) ∈ E432.negRes H (W + 1) := (E432.mem_negRes_iff hp.pos).mpr ⟨h, hh, hd⟩
        have hc2 : c.val % (W + 1) = r := by
          have := c.property.2
          unfold Nat.ModEq at this
          rw [this, Nat.mod_eq_of_lt (mem_range.mp hr)]
        exact hrn (hc2 ▸ hm)
    · refine ⟨γ, fun p hp hpW => hγ p hp ?_⟩
      rcases Nat.lt_or_ge p (W + 1) with h | h
      · omega
      · exact absurd (show p = W + 1 by omega) (fun e => hq (e ▸ hp))

/-- Greedy independent set: if every vertex is related to at most `Δ` vertices of `T`
(itself included), some independent `I ⊆ T` has `|T| ≤ Δ |I|`. -/
lemma indep_set {α : Type*} [DecidableEq α] (T : Finset α) (r : α → α → Prop) [DecidableRel r]
    (hrefl : ∀ a, r a a) (hsymm : ∀ a b, r a b → r b a) (Δ : ℕ)
    (hdeg : ∀ a ∈ T, (T.filter (r a)).card ≤ Δ) :
    ∃ I ⊆ T, T.card ≤ Δ * I.card ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b := by
  suffices H : ∀ n, ∀ T : Finset α, T.card ≤ n → (∀ a ∈ T, (T.filter (r a)).card ≤ Δ) →
      ∃ I ⊆ T, T.card ≤ Δ * I.card ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b from H _ T le_rfl hdeg
  intro n
  induction n with
  | zero =>
    intro T hT _
    have : T = ∅ := card_eq_zero.mp (by omega)
    subst this
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ n ih =>
    intro T hT hdeg
    rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    let T' := T.filter (fun b => ¬ r a b)
    have haT' : a ∉ T' := fun h => (mem_filter.mp h).2 (hrefl a)
    have hsplit : T.card ≤ (T.filter (r a)).card + T'.card := by
      calc T.card ≤ (T.filter (r a) ∪ T').card := card_le_card (fun b hb => by
            by_cases hab : r a b
            · exact mem_union_left _ (mem_filter.mpr ⟨hb, hab⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hb, hab⟩))
        _ ≤ _ := card_union_le _ _
    have hT'lt : T'.card < T.card := card_lt_card ⟨filter_subset _ _, fun h => haT' (h ha)⟩
    obtain ⟨I, hI, hcard, hind⟩ := ih T' (by omega) (fun b hb =>
      (card_le_card (filter_subset_filter _ (filter_subset _ T))).trans (hdeg b (mem_of_mem_filter b hb)))
    have haI : a ∉ I := fun h => haT' (hI h)
    refine ⟨insert a I, insert_subset ha (hI.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem haI]
      have := hdeg a ha
      nlinarith
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxa | hxI
      · rcases mem_insert.mp hy with hya | hyI
        · exact absurd (hxa.trans hya.symm) hxy
        · rw [hxa]; exact (mem_filter.mp (hI hyI)).2
      · rcases mem_insert.mp hy with hya | hyI
        · rw [hya]; exact fun h => (mem_filter.mp (hI hxI)).2 (hsymm _ _ h)
        · exact hind x hxI y hyI hxy

/-- Count of `n ∈ (x, 2x]` with `q ∣ n + h`. -/
lemma card_dvd_shift (x q h : ℕ) (hq : 0 < q) :
    ((Ioc x (2 * x)).filter (fun n => q ∣ n + h)).card ≤ x / q + 1 := by
  set r := q * (h + 1) - h with hr
  have hrh : r + h = q * (h + 1) := by
    have : h + 1 ≤ q * (h + 1) := Nat.le_mul_of_pos_left _ hq
    omega
  have hsub : (Ioc x (2 * x)).filter (fun n => q ∣ n + h) ⊆ (Ioc x (2 * x)).filter (fun n => n ≡ r [MOD q]) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn1, Nat.ModEq.add_right_cancel' h ?_⟩
    rw [hrh]
    exact (Nat.modEq_zero_iff_dvd.mpr hn2).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q _)).symm
  have happrox := Erdos387GuyH2.card_Ioc_modEq_approx x q r hq
  have hle : (((Ioc x (2 * x)).filter (fun n => n ≡ r [MOD q])).card : ℝ) ≤ (x : ℝ) / q + 1 := by
    have := (abs_le.mp happrox).2
    linarith
  have h2 : ((Ioc x (2 * x)).filter (fun n => n ≡ r [MOD q])).card ≤ x / q + 1 := by
    have h3 : ((Ioc x (2 * x)).filter (fun n => n ≡ r [MOD q])).card ≤ ⌊(x : ℝ) / q + 1⌋₊ :=
      Nat.le_floor hle
    rwa [Nat.floor_add_one (by positivity), Nat.floor_div_eq_div] at h3
  exact (card_le_card hsub).trans h2

/-- Collision count for `z`-rough candidates. -/
lemma degree_bound (H : Finset ℕ) (x z L : ℕ) (hz : 2 ≤ z) (T : Finset ℕ) (hT : T ⊆ Ioc x (2 * x))
    (hHx : ∀ h ∈ H, h ≤ x) (hL : ∀ m, m ≤ 3 * x → (m.primeFactors.filter (fun q => z ≤ q)).card ≤ L)
    (hrough : ∀ t ∈ T, ∀ h ∈ H, ∀ q : ℕ, q.Prime → q ∣ t + h → z ≤ q) (a : ℕ) (ha : a ∈ T) :
    (T.filter (fun a' => ∃ h ∈ H, ∃ h' ∈ H, ¬ Nat.Coprime (a + h) (a' + h'))).card ≤
      H.card ^ 2 * L * (x / z + 1) := by
  classical
  have hsub : T.filter (fun a' => ∃ h ∈ H, ∃ h' ∈ H, ¬ Nat.Coprime (a + h) (a' + h')) ⊆
      H.biUnion (fun h => H.biUnion (fun h' => ((a + h).primeFactors.filter (fun q => z ≤ q)).biUnion
        (fun q => (Ioc x (2 * x)).filter (fun n => q ∣ n + h')))) := by
    intro a' ha'
    obtain ⟨ha'T, h, hh, h', hh', hnc⟩ := mem_filter.mp ha'
    obtain ⟨q, hq, hq1, hq2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    simp only [mem_biUnion, mem_filter]
    refine ⟨h, hh, h', hh', q, ⟨?_, hrough a ha h hh q hq hq1⟩, hT ha'T, hq2⟩
    exact Nat.mem_primeFactors.mpr ⟨hq, hq1, by have := (mem_Ioc.mp (hT ha)).1; omega⟩
  refine (card_le_card hsub).trans ?_
  have hin : ∀ h ∈ H, ∀ h' ∈ H, (((a + h).primeFactors.filter (fun q => z ≤ q)).biUnion
        (fun q => (Ioc x (2 * x)).filter (fun n => q ∣ n + h'))).card ≤ L * (x / z + 1) := by
    intro h hh h' hh'
    have hah : a + h ≤ 3 * x := by
      have := (mem_Ioc.mp (hT ha)).2; have := hHx h hh; omega
    refine (card_biUnion_le_card_mul _ _ _ (fun q hq => ?_)).trans
      (Nat.mul_le_mul_right _ (hL _ hah))
    have hzq : z ≤ q := (mem_filter.mp hq).2
    exact (card_dvd_shift x q h' (by omega)).trans (by
      have := Nat.div_le_div_left hzq (by omega : 0 < z) (a := x)
      omega)
  calc _ ≤ H.card * (H.card * (L * (x / z + 1))) :=
        card_biUnion_le_card_mul _ _ _ (fun h hh => card_biUnion_le_card_mul _ _ _ (fun h' hh' => hin h hh h' hh'))
    _ = H.card ^ 2 * L * (x / z + 1) := by ring

/-- Few large prime factors. -/
lemma card_large_pf (m z L : ℕ) (hz : 1 ≤ z) (hm : m < z ^ (L + 1)) :
    (m.primeFactors.filter (fun q => z ≤ q)).card ≤ L := by
  by_contra hcon
  push Not at hcon
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp at hcon
  set s := m.primeFactors.filter (fun q => z ≤ q)
  have h1 : z ^ s.card ≤ ∏ q ∈ s, q := Finset.pow_card_le_prod _ _ _ (fun q hq => (mem_filter.mp hq).2)
  have h2 : ∏ q ∈ s, q ≤ m :=
    Nat.le_of_dvd hm0 ((Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m))
  have h3 : z ^ (L + 1) ≤ z ^ s.card := Nat.pow_le_pow_right hz hcon
  omega

/-- The padded residue sets. -/
noncomputable def Rset (H : Finset ℕ) (k p : ℕ) : Finset ℕ :=
  open scoped Classical in
  if hex : ∃ u, E432.negRes H p ⊆ u ∧ u ⊆ range p ∧ u.card = k then hex.choose else ∅

lemma Rset_sub (H : Finset ℕ) (k p : ℕ) : Rset H k p ⊆ range p := by
  unfold Rset
  split_ifs with hex
  · exact hex.choose_spec.2.1
  · exact empty_subset _

lemma Rset_prop (H : Finset ℕ) (k p : ℕ) (hp : 0 < p) (hH : H.card ≤ k) (hkp : k ≤ p) :
    E432.negRes H p ⊆ Rset H k p ∧ (Rset H k p).card = k := by
  have hex : ∃ u, E432.negRes H p ⊆ u ∧ u ⊆ range p ∧ u.card = k :=
    Finset.exists_subsuperset_card_eq (E432.negRes_sub H p hp)
      ((card_image_le).trans hH) (by simpa using hkp)
  unfold Rset
  rw [dif_pos hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2.2⟩

set_option maxHeartbeats 1000000 in
/-- a-stage: a large block of new rows in `(x, 2x]`. -/
lemma a_stage (p : Finset ℕ × Finset ℕ) (hp : Inv p) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x : ℕ in atTop, ∃ A' : Finset ℕ, (∀ a ∈ A', x < a ∧ a ≤ 2 * x) ∧
      (x : ℝ) ^ e ≤ A'.card ∧ Grid (p.1 ∪ A') p.2 := by
  classical
  obtain ⟨hG, hpos1, hpos2, hc1, hc2⟩ := hp
  obtain ⟨g1, hg1, g2, hg2, h12⟩ := one_lt_card.mp (by omega : 1 < p.1.card)
  obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < p.2.card)
  have hk : 12 ≤ max p.2.card 12 := le_max_right _ _
  have hHk : p.2.card ≤ max p.2.card 12 := le_max_left _ _
  have hw2k : 2 * max p.2.card 12 < wk (max p.2.card 12) := by simp only [wk]; omega
  have hQpos : 0 < ∏ q ∈ (range (wk (max p.2.card 12) + 1)).filter Nat.Prime, q :=
    prod_pos (fun q hq => (mem_filter.mp hq).2.pos)
  have hQc : ∀ q : ℕ, q.Prime → wk (max p.2.card 12) < q →
      Nat.Coprime (∏ q ∈ (range (wk (max p.2.card 12) + 1)).filter Nat.Prime, q) q := by
    intro q hq hqw
    apply Nat.Coprime.prod_left
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
    exact (Nat.coprime_primes hr2 hq).mpr (by have := mem_range.mp hr1; omega)
  obtain ⟨γ, hγ⟩ := gamma_exists hG hg1 hg2 h12 (wk (max p.2.card 12))
  obtain ⟨c, hc, hsieve⟩ := sieve_lower (max p.2.card 12) hk
    (∏ q ∈ (range (wk (max p.2.card 12) + 1)).filter Nat.Prime, q) γ hQpos hQc
    (Rset p.2 (max p.2.card 12)) (fun q => Rset_sub p.2 _ q)
    (fun q hq hqw => (Rset_prop p.2 _ q hq.pos hHk (by omega)).2)
  set k : ℕ := max p.2.card 12 with hk_def
  set Q : ℕ := ∏ q ∈ (range (wk k + 1)).filter Nat.Prime, q with hQ
  set G := p.1 with hGdef
  set H := p.2 with hHdef
  set M0 : ℕ := (G ∪ H).sup id with hM0
  have hM0le : ∀ y ∈ G ∪ H, y ≤ M0 := fun y hy => le_sup (f := id) hy
  have hK3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hK3ge : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  set e : ℝ := 1 / (2 * (3 : ℝ) ^ k) with he
  have hepos : 0 < e := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set ε : ℝ := e / (12 * k) with hε
  have hεpos : 0 < ε := by positivity
  have hHpos : 0 < H.card := by omega
  set B : ℝ := (H.card : ℝ) ^ 2 * (3 : ℝ) ^ k with hB
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (H.card : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hHpos)
    nlinarith
  set A : ℝ := 3 * B with hA
  have hApos : 0 < A := by positivity
  have hz_ev : ∀ᶠ x : ℕ in atTop, (2 * M0 + 4 : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hu_ev : ∀ᶠ x : ℕ in atTop, A / (c * ε ^ (6 * k)) ≤ (x : ℝ) ^ (e / 2) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  refine ⟨e, hepos, ?_⟩
  filter_upwards [hsieve, hz_ev, hu_ev, eventually_ge_atTop (M0 + 2)] with x hsx hzbig hux hxM
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  set T := (Ioc x (2 * x)).filter (fun n => n ≡ γ [MOD Q] ∧
      ∀ p : ℕ, p.Prime → wk k < p → (p : ℝ) < (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ → n % p ∉ Rset H k p) with hT
  set z : ℝ := (x : ℝ) ^ ((3 : ℝ) ^ k)⁻¹ with hz
  have hzpos : 0 < z := Real.rpow_pos_of_pos hx0 _
  have hzx : z ≤ x := by
    calc z ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (inv_le_one_of_one_le₀ hK3ge)
      _ = x := Real.rpow_one _
  set zn : ℕ := ⌈z⌉₊ with hzn
  have hzzn : z ≤ zn := Nat.le_ceil z
  have hzn_big : 2 * M0 + 4 ≤ zn := by
    have : ((2 * M0 + 4 : ℕ) : ℝ) ≤ zn := by push_cast; linarith
    exact_mod_cast this
  have hz3 : 3 < z := by
    have : (0 : ℝ) ≤ M0 := by positivity
    linarith
  -- roughness of the candidates
  have rough : ∀ t ∈ T, ∀ h ∈ H, ∀ q : ℕ, q.Prime → q ∣ t + h → zn ≤ q := by
    intro t ht h hh q hq hqd
    obtain ⟨-, htQ, htR⟩ := mem_filter.mp ht
    by_contra hlt
    push Not at hlt
    have hqz : (q : ℝ) < z := Nat.lt_ceil.mp hlt
    rcases le_or_gt q (wk k) with hqw | hqw
    · have hqQ : q ∣ Q := dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)
      have hmod : t ≡ γ [MOD q] := htQ.of_dvd hqQ
      exact hγ q hq hqw h hh
        (Nat.modEq_zero_iff_dvd.mp ((hmod.add_right h).symm.trans (Nat.modEq_zero_iff_dvd.mpr hqd)))
    · have hm : t % q ∈ E432.negRes H q := (E432.mem_negRes_iff hq.pos).mpr ⟨h, hh, hqd⟩
      exact htR q hq hqw hqz ((Rset_prop H k q hq.pos hHk (by omega)).1 hm)
  -- few large prime factors
  have hzpow : z ^ (3 ^ k : ℕ) = x := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    push_cast
    rw [inv_mul_cancel₀ hK3pos.ne', Real.rpow_one]
  have h3x : 3 * x < zn ^ (3 ^ k + 1) := by
    have : (3 * x : ℝ) < (zn : ℝ) ^ (3 ^ k + 1) := by
      calc (3 * x : ℝ) < z * x := by nlinarith
        _ = z ^ (3 ^ k + 1) := by rw [pow_succ, hzpow, mul_comm]
        _ ≤ (zn : ℝ) ^ (3 ^ k + 1) := pow_le_pow_left₀ hzpos.le hzzn _
    exact_mod_cast this
  have hL : ∀ m, m ≤ 3 * x → (m.primeFactors.filter (fun q => zn ≤ q)).card ≤ 3 ^ k :=
    fun m hm => card_large_pf m zn (3 ^ k) (by omega) (by omega)
  have hHx : ∀ h ∈ H, h ≤ x := fun h hh => by have := hM0le h (mem_union_right _ hh); omega
  -- independent set
  let r : ℕ → ℕ → Prop := fun a b => a = b ∨ ∃ h ∈ H, ∃ h' ∈ H, ¬ Nat.Coprime (a + h) (b + h')
  set Δ : ℕ := H.card ^ 2 * 3 ^ k * (x / zn + 1) with hΔ
  have hdeg : ∀ a ∈ T, (T.filter (r a)).card ≤ Δ + 1 := by
    intro a ha
    have hsub : T.filter (r a) ⊆ insert a (T.filter (fun a' => ∃ h ∈ H, ∃ h' ∈ H, ¬ Nat.Coprime (a + h) (a' + h'))) := by
      intro b hb
      obtain ⟨hbT, hb⟩ := mem_filter.mp hb
      rcases hb with rfl | hb
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hbT, hb⟩)
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      (degree_bound H x zn (3 ^ k) (by omega) T (filter_subset _ _) hHx hL rough a ha) 1))
  obtain ⟨I, hIT, hIcard, hind⟩ := indep_set T r (fun a => Or.inl rfl)
    (fun a b hab => by
      rcases hab with rfl | ⟨h, hh, h', hh', hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h', hh', h, hh, fun hc => hn hc.symm⟩) (Δ + 1) hdeg
  refine ⟨I, fun a ha => ?_, ?_, ?_⟩
  · have := mem_Ioc.mp (mem_filter.mp (hIT ha)).1
    exact ⟨this.1, this.2⟩
  · -- the size estimate
    have hΔr : ((Δ + 1 : ℕ) : ℝ) ≤ A * x / z := by
      have h1 : ((x / zn : ℕ) : ℝ) ≤ x / z :=
        (Nat.cast_div_le).trans (div_le_div_of_nonneg_left hx0.le hzpos hzzn)
      have h2 : 1 ≤ (x : ℝ) / z := by rw [le_div_iff₀ hzpos]; linarith
      have hc' : ((Δ + 1 : ℕ) : ℝ) = B * (((x / zn : ℕ) : ℝ) + 1) + 1 := by
        rw [hΔ, hB]; push_cast; ring
      rw [hc', hA]
      have : B * (((x / zn : ℕ) : ℝ) + 1) ≤ B * ((x : ℝ) / z + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e3 : 3 * B * x / z = B * ((x : ℝ) / z) * 3 := by ring
      rw [e3]
      nlinarith
    set u : ℝ := (x : ℝ) ^ (e / 2) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hx0 _
    have hzu : z = u ^ 4 := by
      rw [hz, hu, ← Real.rpow_mul_natCast hx0.le]
      congr 1
      rw [he]; push_cast; field_simp; ring
    have hxe : (x : ℝ) ^ e = u ^ 2 := by
      rw [hu, ← Real.rpow_mul_natCast hx0.le]
      congr 1; push_cast; ring
    have hlog : (Real.log x) ^ (6 * k) ≤ u / ε ^ (6 * k) := by
      have hl := Real.log_le_rpow_div hx0.le hεpos
      calc (Real.log x) ^ (6 * k) ≤ ((x : ℝ) ^ ε / ε) ^ (6 * k) := pow_le_pow_left₀ hlogpos.le hl _
        _ = ((x : ℝ) ^ ε) ^ (6 * k) / ε ^ (6 * k) := div_pow _ _ _
        _ = u / ε ^ (6 * k) := by
          rw [← Real.rpow_mul_natCast hx0.le, hu]
          congr 2
          rw [hε]; push_cast; field_simp; ring
    have hT1 : c * x * ε ^ (6 * k) / u ≤ T.card := by
      calc c * x * ε ^ (6 * k) / u = c * x / (u / ε ^ (6 * k)) := by field_simp
        _ ≤ c * x / (Real.log x) ^ (6 * k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
        _ ≤ T.card := hsx
    have hT2 : (T.card : ℝ) ≤ A * x / z * I.card := by
      have : (T.card : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) * I.card := by exact_mod_cast hIcard
      exact this.trans (mul_le_mul_of_nonneg_right hΔr (Nat.cast_nonneg _))
    have key : c * ε ^ (6 * k) * u ^ 3 ≤ A * I.card := by
      have h := hT1.trans hT2
      rw [hzu, div_le_iff₀ hu0] at h
      have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ u ^ 3)
      have hu4 : u ^ 4 ≠ 0 := pow_ne_zero _ hu0.ne'
      have e2 : A * x / u ^ 4 * I.card * u * u ^ 3 = A * x * I.card := by
        calc A * x / u ^ 4 * I.card * u * u ^ 3 = A * x * I.card * (u ^ 4 / u ^ 4) := by ring
          _ = A * x * I.card := by rw [div_self hu4, mul_one]
      rw [e2] at h'
      have h'' : (c * ε ^ (6 * k) * u ^ 3) * x ≤ (A * I.card) * x := by
        calc (c * ε ^ (6 * k) * u ^ 3) * x = c * x * ε ^ (6 * k) * u ^ 3 := by ring
          _ ≤ A * x * I.card := h'
          _ = (A * I.card) * x := by ring
      exact le_of_mul_le_mul_right h'' hx0
    have h1 : A ≤ u * (c * ε ^ (6 * k)) := (div_le_iff₀ (mul_pos hc (pow_pos hεpos _))).mp hux
    have h2 : u ^ 2 * A ≤ u ^ 2 * (u * (c * ε ^ (6 * k))) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hu0.le 2)
    have h4 : u ^ 2 * A ≤ (I.card : ℝ) * A := by
      calc u ^ 2 * A ≤ u ^ 2 * (u * (c * ε ^ (6 * k))) := h2
        _ = c * ε ^ (6 * k) * u ^ 3 := by ring
        _ ≤ A * I.card := key
        _ = (I.card : ℝ) * A := by ring
    rw [hxe]
    exact le_of_mul_le_mul_right h4 hApos
  · -- the grid property
    have hIbig : ∀ a ∈ I, x < a := fun a ha => (mem_Ioc.mp (mem_filter.mp (hIT ha)).1).1
    have hsmall : ∀ g ∈ G, ∀ h ∈ H, g + h < zn := fun g hg h hh => by
      have := hM0le g (mem_union_left _ hg); have := hM0le h (mem_union_right _ hh); omega
    intro g hg h hh g' hg' h' hh' hne
    apply Nat.coprime_of_dvd
    intro q hq hq1 hq2
    have hq1le : q ≤ g + h := Nat.le_of_dvd (by have := hpos2 h hh; omega) hq1
    have hq2le : q ≤ g' + h' := Nat.le_of_dvd (by have := hpos2 h' hh'; omega) hq2
    rcases mem_union.mp hg with hgG | hgI <;> rcases mem_union.mp hg' with hg'G | hg'I
    · exact hq.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hq1 (hG g hgG h hh g' hg'G h' hh' hne)).eq_one_of_dvd hq2)
    · have := rough g' (hIT hg'I) h' hh' q hq hq2
      have := hsmall g hgG h hh
      omega
    · have := rough g (hIT hgI) h hh q hq hq1
      have := hsmall g' hg'G h' hh'
      omega
    · by_cases hgg : g = g'
      · subst hgg
        have hhh : h ≠ h' := fun e => hne (by rw [e])
        have := rough g (hIT hgI) h hh q hq hq1
        have hh1 := hM0le h (mem_union_right _ hh)
        have hh2 := hM0le h' (mem_union_right _ hh')
        rcases Nat.lt_or_gt_of_ne hhh with hlt | hlt
        · have hd : q ∣ (g + h') - (g + h) := Nat.dvd_sub hq2 hq1
          have hle : q ≤ (g + h') - (g + h) := Nat.le_of_dvd (by omega) hd
          omega
        · have hd : q ∣ (g + h) - (g + h') := Nat.dvd_sub hq1 hq2
          have hle : q ≤ (g + h) - (g + h') := Nat.le_of_dvd (by omega) hd
          omega
      · exact hind g hgI g' hg'I hgg (Or.inr ⟨h, hh, h', hh', fun hc =>
          hq.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hq1 hc).eq_one_of_dvd hq2)⟩)


/-- b-stage: one new column beyond any bound. -/
lemma b_extend (p : Finset ℕ × Finset ℕ) (hp : Inv p) (N : ℕ) :
    ∃ u, N ≤ u ∧ Grid p.1 (insert u p.2) := by
  obtain ⟨hG, hpos1, hpos2, hc1, hc2⟩ := hp
  obtain ⟨h1, hh1, h2, hh2, h12⟩ := one_lt_card.mp (by omega : 1 < p.2.card)
  set M := (p.1 ∪ p.2).sup id + 2 with hM
  have hle : ∀ y ∈ p.1 ∪ p.2, y ≤ M := fun y hy => by
    have := le_sup (f := id) hy
    simp only [id] at this
    omega
  have hcard : ∀ s : Finset ℕ, s ⊆ p.1 ∪ p.2 → (∀ y ∈ s, 1 ≤ y) → s.card ≤ M := by
    intro s hs hpos
    calc s.card ≤ (Icc 1 M).card := card_le_card (fun y hy => mem_Icc.mpr ⟨hpos y hy, hle y (hs hy)⟩)
      _ = M := by simp
  have hpow : ∀ y, y ≤ M → y ≤ 2 ^ M := fun y hy => hy.trans (Nat.lt_two_pow_self).le
  have hKn : 2 * M ^ 2 * (M + 1) ≤ 2 ^ (6 * (Nat.log 2 M + 2)) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) M
    have heq : 2 ^ (6 * (Nat.log 2 M + 2)) = 64 * (2 ^ (Nat.log 2 M + 1)) ^ 6 := by
      rw [← pow_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]
      congr 1
      ring
    rw [heq]
    generalize 2 ^ (Nat.log 2 M + 1) = t at h
    have hMt : M + 1 ≤ t := h
    have h1t : 1 ≤ t := by omega
    have hM2 : M ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have ht3 : t ^ 3 ≤ t ^ 6 := Nat.pow_le_pow_right h1t (by norm_num)
    calc 2 * M ^ 2 * (M + 1) ≤ 2 * t ^ 2 * t := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM2) hMt
      _ = 2 * t ^ 3 := by ring
      _ ≤ 64 * t ^ 6 := by omega
  obtain ⟨u, hu, hgrid⟩ := E432.grid_extend M M (by omega) p.2 p.1 (E432.Grid.symm (toE hG)) hh1 hh2 h12
    (hcard p.2 subset_union_right hpos2) (hcard p.1 subset_union_left hpos1) hpos2
    (fun h hh => hpow h (hle h (mem_union_right _ hh))) (fun g hg => hpow g (hle g (mem_union_left _ hg)))
    hKn N
  exact ⟨u, (mem_Ico.mp hu).1, ofE (E432.Grid.symm hgrid)⟩

/-! ## Assembly (proved) -/

lemma Grid.mono {G H G' H' : Finset ℕ} (hG : Grid G H) (h1 : G' ⊆ G) (h2 : H' ⊆ H) : Grid G' H' :=
  fun g hg h hh g' hg' h' hh' hne => hG g (h1 hg) h (h2 hh) g' (h1 hg') h' (h2 hh') hne

/-- From `log F(y) / log y → 0`: eventually `F (3x) ≤ x ^ e`. -/
lemma F_small (F : ℕ → ℝ) (hF1 : ∀ x, 1 ≤ F x)
    (hFl : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0)) (e : ℝ) (he : 0 < e) :
    ∀ᶠ x : ℕ in atTop, F (3 * x) ≤ (x : ℝ) ^ e := by
  have h3 : Tendsto (fun x : ℕ => 3 * x) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hev : ∀ᶠ y : ℕ in atTop, Real.log (F y) / Real.log y < e / 2 :=
    (hFl.eventually (gt_mem_nhds (by linarith)))
  filter_upwards [h3.eventually hev, eventually_ge_atTop 3] with x hx hx3
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hx0 : (0 : ℝ) < x := by linarith
  have hy1 : (1 : ℝ) < ((3 * x : ℕ) : ℝ) := by push_cast; linarith
  have hlogy : 0 < Real.log ((3 * x : ℕ) : ℝ) := Real.log_pos hy1
  have hFpos : 0 < F (3 * x) := lt_of_lt_of_le one_pos (hF1 _)
  have h1 : Real.log (F (3 * x)) < e / 2 * Real.log ((3 * x : ℕ) : ℝ) := by
    rwa [div_lt_iff₀ hlogy] at hx
  have h2 : Real.log ((3 * x : ℕ) : ℝ) ≤ 2 * Real.log x := by
    rw [← Real.log_rpow hx0, show ((x : ℝ) ^ (2 : ℝ)) = x * x by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have h3' : Real.log (F (3 * x)) ≤ e * Real.log x := by nlinarith
  calc F (3 * x) = Real.exp (Real.log (F (3 * x))) := (Real.exp_log hFpos).symm
    _ ≤ Real.exp (e * Real.log x) := Real.exp_le_exp.mpr h3'
    _ = (x : ℝ) ^ e := by rw [Real.rpow_def_of_pos hx0, mul_comm]

/-- One full stage: a block of rows (witnessing `S(3x) ≥ F(3x)`), then one new column. -/
lemma step (F : ℕ → ℝ) (hF1 : ∀ x, 1 ≤ F x)
    (hFl : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0))
    (p : Finset ℕ × Finset ℕ) (hp : Inv p) (j : ℕ) :
    ∃ q : Finset ℕ × Finset ℕ, Inv q ∧ p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 ∧ (∃ a ∈ q.1, j < a) ∧
      (∃ u ∈ q.2, j < u) ∧ ∃ x : ℕ, j ≤ x ∧ ∃ A' ⊆ q.1, ∃ h ∈ q.2,
        (∀ a ∈ A', a + h ≤ 3 * x) ∧ F (3 * x) ≤ A'.card := by
  obtain ⟨hG, hpos1, hpos2, hc1, hc2⟩ := hp
  obtain ⟨e, he, hev⟩ := a_stage p ⟨hG, hpos1, hpos2, hc1, hc2⟩
  obtain ⟨h0, hh0⟩ := card_pos.mp (by omega : 0 < p.2.card)
  obtain ⟨x, ⟨A', hA'x, hA'c, hA'G⟩, hFx, hjx, hh0x⟩ :=
    (hev.and ((F_small F hF1 hFl e he).and ((eventually_ge_atTop (j + 1)).and
      (eventually_ge_atTop h0)))).exists
  have hx1 : (1 : ℝ) ≤ (x : ℝ) ^ e := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) he.le
  have hA'ne : A'.Nonempty := card_pos.mp (by exact_mod_cast (lt_of_lt_of_le one_pos (hx1.trans hA'c)))
  obtain ⟨a0, ha0⟩ := hA'ne
  let p' : Finset ℕ × Finset ℕ := (p.1 ∪ A', p.2)
  have hp' : Inv p' := by
    refine ⟨hA'G, ?_, hpos2, ?_, hc2⟩
    · intro g hg
      rcases mem_union.mp hg with hg | hg
      · exact hpos1 g hg
      · have := (hA'x g hg).1; omega
    · exact hc1.trans (card_le_card subset_union_left)
  obtain ⟨u, hNu, hGu⟩ := b_extend p' hp' (j + 1)
  refine ⟨(p.1 ∪ A', insert u p.2), ⟨hGu, ?_, ?_, ?_, ?_⟩, subset_union_left, subset_insert _ _,
    ⟨a0, mem_union_right _ ha0, by have := (hA'x a0 ha0).1; omega⟩,
    ⟨u, mem_insert_self _ _, by omega⟩, x, by omega, A', subset_union_right, h0,
    mem_insert_of_mem hh0, ?_, ?_⟩
  · exact hp'.2.1
  · intro h hh
    rcases mem_insert.mp hh with rfl | hh
    · omega
    · exact hpos2 h hh
  · exact hp'.2.2.2.1
  · exact hc2.trans (card_le_card (subset_insert _ _))
  · intro a ha
    have := (hA'x a ha).2
    omega
  · exact hFx.trans hA'c

lemma inv_init : Inv ({1, 7}, {4, 6}) := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · show Grid {1, 7} {4, 6}
    unfold Grid; decide
  · intro g hg; simp only [mem_insert, mem_singleton] at hg; omega
  · intro g hg; simp only [mem_insert, mem_singleton] at hg; omega

section Construction

variable (F : ℕ → ℝ) (hF1 : ∀ x, 1 ≤ F x)
    (hFl : Tendsto (fun x : ℕ => Real.log (F x) / Real.log x) atTop (𝓝 0))

/-- The stages `(G_j, H_j)`. -/
noncomputable def seq : ℕ → {p : Finset ℕ × Finset ℕ // Inv p}
  | 0 => ⟨({1, 7}, {4, 6}), inv_init⟩
  | j + 1 => ⟨Classical.choose (step F hF1 hFl (seq j).1 (seq j).2 j),
      (Classical.choose_spec (step F hF1 hFl (seq j).1 (seq j).2 j)).1⟩

lemma seq_spec (j : ℕ) :
    (seq F hF1 hFl j).1.1 ⊆ (seq F hF1 hFl (j + 1)).1.1 ∧
    (seq F hF1 hFl j).1.2 ⊆ (seq F hF1 hFl (j + 1)).1.2 ∧
    (∃ a ∈ (seq F hF1 hFl (j + 1)).1.1, j < a) ∧ (∃ u ∈ (seq F hF1 hFl (j + 1)).1.2, j < u) ∧
    ∃ x : ℕ, j ≤ x ∧ ∃ A' ⊆ (seq F hF1 hFl (j + 1)).1.1, ∃ h ∈ (seq F hF1 hFl (j + 1)).1.2,
        (∀ a ∈ A', a + h ≤ 3 * x) ∧ F (3 * x) ≤ A'.card := by
  rw [seq.eq_2]
  exact (Classical.choose_spec (step F hF1 hFl (seq F hF1 hFl j).1 (seq F hF1 hFl j).2 j)).2

lemma seq_mono {i j : ℕ} (hij : i ≤ j) :
    (seq F hF1 hFl i).1.1 ⊆ (seq F hF1 hFl j).1.1 ∧ (seq F hF1 hFl i).1.2 ⊆ (seq F hF1 hFl j).1.2 := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨subset_rfl, subset_rfl⟩
  | succ n _ ih =>
    obtain ⟨h1, h2, -⟩ := seq_spec F hF1 hFl n
    exact ⟨ih.1.trans h1, ih.2.trans h2⟩

/-- The final sets. -/
def Aset : Set ℕ := {a | ∃ j, a ∈ (seq F hF1 hFl j).1.1}
def Bset : Set ℕ := {b | ∃ j, b ∈ (seq F hF1 hFl j).1.2}

lemma admissible : OMA.S_erdos_432.Admissible (Aset F hF1 hFl) (Bset F hF1 hFl) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro j
    obtain ⟨-, -, ⟨a, ha, hja⟩, -⟩ := seq_spec F hF1 hFl j
    exact ⟨a, ⟨j + 1, ha⟩, hja⟩
  · apply Set.infinite_of_forall_exists_gt
    intro j
    obtain ⟨-, -, -, ⟨u, hu, hju⟩, -⟩ := seq_spec F hF1 hFl j
    exact ⟨u, ⟨j + 1, hu⟩, hju⟩
  · rintro ⟨j, hj⟩
    have := (seq F hF1 hFl j).2.2.1 0 hj
    omega
  · rintro ⟨j, hj⟩
    have := (seq F hF1 hFl j).2.2.2.1 0 hj
    omega
  · intro s hs s' hs' hne
    obtain ⟨a, ⟨i1, ha⟩, b, ⟨i2, hb⟩, rfl⟩ := Set.mem_add.mp hs
    obtain ⟨a', ⟨i3, ha'⟩, b', ⟨i4, hb'⟩, rfl⟩ := Set.mem_add.mp hs'
    let k := i1 + i2 + i3 + i4
    have m1 := seq_mono F hF1 hFl (show i1 ≤ k by omega)
    have m2 := seq_mono F hF1 hFl (show i2 ≤ k by omega)
    have m3 := seq_mono F hF1 hFl (show i3 ≤ k by omega)
    have m4 := seq_mono F hF1 hFl (show i4 ≤ k by omega)
    exact (seq F hF1 hFl k).2.1 a (m1.1 ha) b (m2.2 hb) a' (m3.1 ha') b' (m4.2 hb')
      (fun e => hne (by simp only [Prod.mk.injEq] at e; rw [e.1, e.2]))

lemma frequently : ∃ᶠ x : ℕ in atTop, F x ≤ (OMA.S_erdos_432.S (Aset F hF1 hFl) (Bset F hF1 hFl) x : ℝ) := by
  rw [frequently_atTop]
  intro N
  obtain ⟨-, -, -, -, x, hNx, A', hA', h, hh, hle, hF⟩ := seq_spec F hF1 hFl N
  refine ⟨3 * x, by omega, hF.trans ?_⟩
  have hsub : ((A'.image (fun a => a + h) : Finset ℕ) : Set ℕ) ⊆
      (Aset F hF1 hFl + Bset F hF1 hFl) ∩ Set.Icc 1 (3 * x) := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hs)
    refine ⟨Set.mem_add.mpr ⟨a, ⟨N + 1, hA' ha⟩, h, ⟨N + 1, hh⟩, rfl⟩, ?_, hle a ha⟩
    have := (seq F hF1 hFl (N + 1)).2.2.2.1 h hh
    omega
  have hfin : ((Aset F hF1 hFl + Bset F hF1 hFl) ∩ Set.Icc 1 (3 * x)).Finite :=
    (Set.finite_Icc 1 (3 * x)).subset Set.inter_subset_right
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, card_image_of_injective _ (add_left_injective h)] at hcard
  unfold OMA.S_erdos_432.S
  exact_mod_cast hcard

end Construction

end E432H2

theorem OMA.solution : OMA.R_erdos_432_R1.H2 := by
  intro F hF1 hFl
  exact ⟨E432H2.Aset F hF1 hFl, E432H2.Bset F hF1 hFl, E432H2.admissible F hF1 hFl,
    E432H2.frequently F hF1 hFl⟩


