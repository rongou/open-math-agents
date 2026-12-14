import OMAReductions.R_erdos_432_R1

/-! Erdős 432 long-haul lemma file (compile with .oma/rlean.sh; plain `import Mathlib`).
Section E432: pure (Bonferroni) sieve toolkit for part 2.
Section OMA.S_erdos_432: the construction for part 2 (step H1 of reduction erdos-432.R1). -/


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



namespace OMA.S_erdos_432
open Finset E432 Filter
open scoped Pointwise Topology

lemma admissible_construction (c : ℕ) (hc : 2001 ≤ c) : Admissible (Aset c) (Bset c) := by
  have hinv := inv_all c hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    have hcard := (hinv (2 * a + 1)).2.2.2.1
    obtain ⟨x, hx, hax⟩ := exists_gt_of_card (s := (stage c (2 * a + 1)).1) (a := a) (by omega)
    exact ⟨x, ⟨_, hx⟩, hax⟩
  · apply Set.infinite_of_forall_exists_gt
    intro a
    have hcard := (hinv (2 * a)).2.2.2.2
    obtain ⟨x, hx, hax⟩ := exists_gt_of_card (s := (stage c (2 * a)).2) (a := a) (by omega)
    exact ⟨x, ⟨_, hx⟩, hax⟩
  · rintro ⟨k, hk⟩
    have := ((hinv k).2.1 0 hk).1
    omega
  · rintro ⟨k, hk⟩
    have := ((hinv k).2.2.1 0 hk).1
    omega
  · intro s hs s' hs' hne
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hs
    obtain ⟨a', ha', b', hb', rfl⟩ := Set.mem_add.mp hs'
    obtain ⟨k, h1, h2, h3, h4⟩ := common_stage c ha hb ha' hb'
    exact (hinv k).1 a h1 b h2 a' h3 b' h4 (fun e => hne (by simp only [Prod.mk.injEq] at e; rw [e.1, e.2]))

lemma S_lower (c : ℕ) (hc : 2001 ≤ c) (m x : ℕ) (hx : 2 * Y c (2 * m) ≤ x) :
    (m + 2) ^ 2 ≤ S (Aset c) (Bset c) x := by
  obtain ⟨hG, hAb, hBb, hAc, hBc⟩ := inv_all c hc (2 * m)
  set G := (stage c (2 * m)).1
  set H := (stage c (2 * m)).2
  set F := (G ×ˢ H).image (fun p => p.1 + p.2) with hF
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) ↑(G ×ˢ H) := by
    intro p hp q hq hpq
    by_contra hne
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    exact sum_ne_of_grid hG (fun g hg => (hAb g hg).1) (fun h hh => (hBb h hh).1) hp.1 hp.2 hq.1 hq.2
      (by simpa using hne) hpq
  have hFcard : F.card = (m + 2) ^ 2 := by
    rw [hF, card_image_of_injOn hinj, card_product, hAc, hBc]
    have : (2 * m + 1) / 2 = m := by omega
    rw [this, show 2 * m / 2 = m by omega]; ring
  have hsub : (F : Set ℕ) ⊆ (Aset c + Bset c) ∩ Set.Icc 1 x := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hs
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    refine ⟨Set.mem_add.mpr ⟨a, ⟨2 * m, ha⟩, b, ⟨2 * m, hb⟩, rfl⟩, ?_, ?_⟩
    · have := (hAb a ha).1; simp only; omega
    · have := (hAb a ha).2; have := (hBb b hb).2; simp only; omega
  have hfin : ((Aset c + Bset c) ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hFcard] at this
  exact this

end OMA.S_erdos_432



namespace OMA.S_erdos_432
open Finset E432 Filter
open scoped Pointwise Topology

lemma Lb_ge_two_pow (n : ℕ) : 2 ^ n ≤ Lb n := by
  unfold Lb
  have a1 : 2 ^ n ≤ 4 ^ (4 * n) := by
    calc 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ ≤ 4 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 1 ≤ 3 ^ (42 * n) := Nat.one_le_pow _ _ (by norm_num)
  have a3 : 1 ≤ 124 * n + 2 := by omega
  have a4 : 1 ≤ (1 + n * 2 ^ (6 * (Nat.log 2 n + 2))) ^ (124 * n + 1) := Nat.one_le_pow _ _ (by omega)
  have : 1 * 4 ^ (4 * n) * 1 * 1 * 1 ≤ 2 * 4 ^ (4 * n) * 3 ^ (42 * n) * (124 * n + 2) *
      (1 + n * 2 ^ (6 * (Nat.log 2 n + 2))) ^ (124 * n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) a2) a3) a4
  omega

/-- Ratio estimate, in real numbers. -/
lemma ratio_le (L n' m : ℝ) (hn' : 2001 ≤ n') (hm : n' ≤ 2001 * (m + 2))
    (hlow : n' / 2 ≤ L) (hup : L ≤ 4003 * (n' + 2) * Real.log (n' + 2)) :
    L / Real.log L ≤ 100000000 * (m + 2) := by
  have hn0 : 0 < n' := by linarith
  have hlogn : 2 ≤ Real.log n' := by
    rw [Real.le_log_iff_exp_le hn0]
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log (n' + 2) ≤ 2 log n'
  have hlogup : Real.log (n' + 2) ≤ 2 * Real.log n' := by
    have h1 : Real.log (n' + 2) ≤ Real.log (2 * n') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hn0.ne'] at h1
    linarith
  -- log L ≥ log n' / 2
  have hL0 : 0 < L := by linarith
  have hloglow : Real.log n' / 2 ≤ Real.log L := by
    have h1 : Real.log (n' / 2) ≤ Real.log L := Real.log_le_log (by linarith) hlow
    rw [Real.log_div hn0.ne' (by norm_num)] at h1
    linarith
  have hlogL : 0 < Real.log L := by linarith
  rw [div_le_iff₀ hlogL]
  have hlogn0 : 0 ≤ Real.log (n' + 2) := Real.log_nonneg (by linarith)
  calc L ≤ 4003 * (n' + 2) * Real.log (n' + 2) := hup
    _ ≤ 4003 * (n' + 2) * (2 * Real.log n') := by
        apply mul_le_mul_of_nonneg_left hlogup; positivity
    _ ≤ 4003 * (2 * n') * (2 * Real.log n') := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
    _ = 32024 * n' * (Real.log n' / 2) := by ring
    _ ≤ 32024 * n' * Real.log L := by
        apply mul_le_mul_of_nonneg_left hloglow; positivity
    _ ≤ 100000000 * (m + 2) * Real.log L := by
        apply mul_le_mul_of_nonneg_right _ hlogL.le
        nlinarith

lemma part2 : ∃ A B : Set ℕ, Admissible A B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ x : ℕ in atTop, c * (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (S A B x : ℝ) := by
  set c0 : ℕ := 2001 with hc0
  refine ⟨Aset c0, Bset c0, admissible_construction c0 le_rfl, 1 / (100000000 : ℝ) ^ 2,
    by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨2 * Y c0 2, fun x hx => ?_⟩
  -- the scale index
  set m := Nat.findGreatest (fun m => 2 * Y c0 (2 * m) ≤ x) x with hmdef
  have hx1 : 1 ≤ x := by have := Y_ge c0 2; omega
  have hP1 : 2 * Y c0 (2 * 1) ≤ x := by simpa using hx
  have hm1 : 1 ≤ m := Nat.le_findGreatest (P := fun m => 2 * Y c0 (2 * m) ≤ x) hx1 hP1
  have hmx : 2 * Y c0 (2 * m) ≤ x := Nat.findGreatest_spec (P := fun m => 2 * Y c0 (2 * m) ≤ x) hx1 hP1
  have hmx' : x < 2 * Y c0 (2 * (m + 1)) := by
    by_contra hcon
    push Not at hcon
    have hle : m + 1 ≤ x := by
      have := Y_ge c0 (2 * (m + 1)); omega
    have := Nat.findGreatest_is_greatest (P := fun m => 2 * Y c0 (2 * m) ≤ x) (Nat.lt_succ_self m) hle
    exact this hcon
  have hS := S_lower c0 le_rfl m x hmx
  -- lower bound on log x
  set n' : ℕ := 2 * m + c0 with hn'
  have hY2m : 2 ^ n' ≤ Y c0 (2 * m) := by
    obtain ⟨j, hj⟩ : ∃ j, 2 * m = j + 1 := ⟨2 * m - 1, by omega⟩
    rw [hj, Y_succ]
    have := Lb_ge_two_pow (j + 1 + c0)
    rw [show j + 1 + c0 = n' by omega] at this ⊢
    omega
  have hx0 : (0 : ℝ) < x := by
    have : 1 ≤ x := le_trans (by have := Y_ge c0 (2 * m); have := Nat.one_le_two_pow (n := n'); omega) hmx
    exact_mod_cast this
  have hlow : (n' : ℝ) / 2 ≤ Real.log x := by
    have h1 : ((2 : ℕ) ^ n' : ℝ) ≤ x := by
      have : 2 ^ n' ≤ x := by omega
      exact_mod_cast this
    have h2 : Real.log ((2 : ℝ) ^ n') ≤ Real.log x := Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h3 := mul_le_mul_of_nonneg_left hl2 (show (0:ℝ) ≤ n' by positivity)
    linarith
  -- upper bound on log x
  set n : ℕ := 2 * (m + 1) + c0 with hn
  have hYup := Y_le c0 (by omega) (2 * (m + 1))
  rw [← hn] at hYup
  set ℓ := Nat.log 2 n with hℓ
  have hup : Real.log x ≤ 4003 * ((n' : ℝ) + 2) * Real.log ((n' : ℝ) + 2) := by
    have hnn : (n : ℝ) = (n' : ℝ) + 2 := by rw [hn, hn']; push_cast; ring
    rw [← hnn]
    have hxle : (x : ℝ) ≤ 2 * 2 ^ (2001 * n * (ℓ + 1)) := by
      have : x ≤ 2 * 2 ^ (2001 * n * (ℓ + 1)) := by omega
      exact_mod_cast this
    have h1 : Real.log x ≤ Real.log (2 * 2 ^ (2001 * n * (ℓ + 1))) := Real.log_le_log hx0 hxle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hl : (ℓ : ℝ) * Real.log 2 ≤ Real.log n := by
      have : ((2 : ℝ) ^ ℓ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
      have h2 := Real.log_le_log (by positivity) this
      rwa [Real.log_pow] at h2
    have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hn1 : (2001 : ℝ) ≤ n := by exact_mod_cast (show 2001 ≤ n by omega)
    have hlogn : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    push_cast at h1
    have e : ((2001 * n * (ℓ + 1) : ℕ) : ℝ) * Real.log 2 = 2001 * n * ((ℓ : ℝ) * Real.log 2 + Real.log 2) := by
      push_cast; ring
    have h3 : (2001 : ℝ) * n * ((ℓ : ℝ) * Real.log 2 + Real.log 2) ≤ 2001 * n * (Real.log n + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hnl : (n : ℝ) ≤ n * Real.log n := le_mul_of_one_le_right (by positivity) hlogn
    have h4 : Real.log 2 + 2001 * n * (Real.log n + 1) ≤ 4003 * n * Real.log n := by linarith
    have h5 : Real.log x ≤ Real.log 2 + ((2001 * n * (ℓ + 1) : ℕ) : ℝ) * Real.log 2 := by
      push_cast; push_cast at h1; linarith
    rw [e] at h5
    linarith
  have hn'1 : (2001 : ℝ) ≤ n' := by exact_mod_cast (show 2001 ≤ n' by omega)
  have hn'm : (n' : ℝ) ≤ 2001 * ((m : ℝ) + 2) := by
    have : n' ≤ 2001 * (m + 2) := by omega
    exact_mod_cast this
  have hr := ratio_le (Real.log x) n' m hn'1 hn'm hlow hup
  have hlogx : 0 < Real.log x := by linarith
  have hloglog : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hr0 : 0 ≤ Real.log x / Real.log (Real.log x) := by positivity
  have hsq : (Real.log x / Real.log (Real.log x)) ^ 2 ≤ (100000000 * ((m : ℝ) + 2)) ^ 2 :=
    pow_le_pow_left₀ hr0 hr 2
  have hSR : ((m + 2) ^ 2 : ℝ) ≤ (S (Aset c0) (Bset c0) x : ℝ) := by exact_mod_cast hS
  calc 1 / (100000000 : ℝ) ^ 2 * (Real.log x / Real.log (Real.log x)) ^ 2
      ≤ 1 / (100000000 : ℝ) ^ 2 * (100000000 * ((m : ℝ) + 2)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left hsq; positivity
    _ = ((m : ℝ) + 2) ^ 2 := by field_simp
    _ ≤ _ := hSR

end OMA.S_erdos_432

theorem OMA.solution : OMA.R_erdos_432_R1.H1 := OMA.S_erdos_432.part2
