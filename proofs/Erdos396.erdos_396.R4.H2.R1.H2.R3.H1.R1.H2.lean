import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1

-- Credit: @chaselario
/-
Every missing carry forces a small digit, apart from the units digit.
Two successive restricted digits leave at most half the choices, uniformly
in the base. With m = floor(log₂ log₂ N), the first 4m+8 restrictions
still fit inside [0,N) for every base at most log₂ N.
-/

open Finset

private lemma split_digits (s t : Finset ℕ) (b q : ℕ)
    (h : ∀ n ∈ s, n / b < q ∧ n % b ∈ t) :
    s.card ≤ q * t.card := by
  rw [← card_range q, ← card_product]
  apply card_le_card_of_injOn (fun n => (n / b, n % b))
  · intro n hn
    exact mem_product.mpr ⟨mem_range.mpr (h n hn).1, (h n hn).2⟩
  · intro x _ y _ hxy
    obtain ⟨he, hr⟩ := Prod.mk.inj hxy
    rw [← Nat.div_add_mod x b, he, hr, Nat.div_add_mod]

private noncomputable def blocks (p r : ℕ) : Finset ℕ := by
  classical
  exact (range (p ^ (r + 1))).filter (fun n =>
    ∀ j, 2 ≤ j → j ≤ r + 1 → 2 * (n % p ^ j) < p ^ j)

private lemma blocks_mem {p r n : ℕ} :
    n ∈ blocks p r ↔ n < p ^ (r+1) ∧
      ∀ j, 2 ≤ j → j ≤ r + 1 → 2 * (n % p ^ j) < p ^ j := by
  classical
  simp only [blocks, mem_filter, mem_range]

private lemma take_low {p n r : ℕ} (hp : 0 < p)
    (h : ∀ j, 2 ≤ j → j ≤ r + 1 → 2 * (n % p ^ j) < p ^ j) :
    n % p ^ (r + 1) ∈ blocks p r := by
  refine blocks_mem.mpr ⟨Nat.mod_lt _ (by positivity), ?_⟩
  intro j hj hj'
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj')]
  exact h j hj hj'

private lemma count_blocks {p : ℕ} (hp : 2 < p) (r : ℕ) :
    (blocks p r).card ≤ ((p + 1) / 2) ^ r * p := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]
    conv_rhs => rw [← card_range p]
    apply card_le_card
    intro n hn
    exact mem_range.mpr (by simpa using (blocks_mem.mp hn).1)
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans (split_digits _ (blocks p r) (p ^ (r + 1)) ((p + 1) / 2) ?_)
      (Nat.mul_le_mul_left _ ih)
    intro n hn
    obtain ⟨hlt, hd⟩ := blocks_mem.mp hn
    refine ⟨?_, take_low (by omega) (fun j hj hj' => hd j hj (by omega))⟩
    have hh := hd (r + 1 + 1) (by omega) le_rfl
    rw [Nat.mod_eq_of_lt hlt, pow_succ] at hh
    have hdiv : 2 * (n / p ^ (r + 1)) < p := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p ^ (r + 1)))
      rw [mul_assoc, mul_comm p]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)) hh
    omega

private lemma pair_saving {p : ℕ} (hp : 2 < p) (s : ℕ) :
    2 ^ s * (blocks p (2 * s)).card ≤ p ^ (2 * s + 1) := by
  refine le_trans (Nat.mul_le_mul_left _ (count_blocks hp _)) ?_
  rw [← mul_assoc, pow_succ, pow_mul, pow_mul, ← mul_pow]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  have hh : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  nlinarith [Nat.pow_le_pow_left hh 2]

private lemma base_count {N p s : ℕ} (hp : 2 < p) (fit : p ^ (2*s+1) ≤ N)
    (B : Finset ℕ) (h : ∀ n ∈ B, n < N ∧
      ∀ j ≥ 2, j ≤ Nat.log p (2*n) → 2 * (n % p ^ j) < p ^ j) :
    2 ^ s * B.card ≤ 2 * N := by
  let b := p ^ (2*s+1)
  have bound : B.card ≤ (N / b + 1) * (blocks p (2*s)).card := by
    apply split_digits _ _ b
    intro n hn
    obtain ⟨hnN, hd⟩ := h n hn
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hnN.le), take_low (by omega) ?_⟩
    intro j hj _
    by_cases hpow : p ^ j ≤ 2 * n
    · exact hd j hj (Nat.le_log_of_pow_le (by omega) hpow)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mod_le n _)) (lt_of_not_ge hpow)
  calc
    _ ≤ 2 ^ s * ((N / b + 1) * (blocks p (2*s)).card) := Nat.mul_le_mul_left _ bound
    _ = (N / b + 1) * (2 ^ s * (blocks p (2*s)).card) := by ring
    _ ≤ (N / b + 1) * b := Nat.mul_le_mul_left _ (pair_saving hp s)
    _ ≤ 2 * N := by
      rw [add_mul, one_mul, two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self N b) fit

private lemma scale_fit (m : ℕ) (hm : 12 ≤ m) :
    (m+1) * (2 * (2*m+4) + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

private lemma fit_log {N : ℕ} (hN : 0 < N)
    (hm : 12 ≤ Nat.log 2 (Nat.log 2 N)) {p : ℕ} (hp : p ≤ Nat.log 2 N) :
    p ^ (2 * (2 * Nat.log 2 (Nat.log 2 N) + 4) + 1) ≤ N := by
  let L := Nat.log 2 N
  let m := Nat.log 2 L
  have hL : L ≠ 0 := by
    change 12 ≤ Nat.log 2 L at hm
    intro h
    simp [h] at hm
  calc
    _ ≤ (2 ^ (m+1)) ^ (2 * (2*m+4) + 1) :=
      Nat.pow_le_pow_left (hp.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le) _
    _ = 2 ^ ((m+1) * (2 * (2*m+4) + 1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) ((scale_fit m hm).trans (Nat.pow_log_le_self 2 hL))
    _ ≤ N := Nat.pow_log_le_self _ hN.ne'

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1.H2 := by
  classical
  intro D
  refine ⟨2 ^ (2 ^ max 12 D), ?_⟩
  intro N hN B hB
  let L := Nat.log 2 N
  let m := Nat.log 2 L
  let s := 2*m + 4
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hm : max 12 D ≤ m :=
    Nat.le_log_of_pow_le (by decide) (Nat.le_log_of_pow_le (by decide) hN)
  let P := Ioc 2 L
  let Missing (p n : ℕ) : Prop :=
    ∀ j ≥ 2, j ≤ Nat.log p (2*n) → 2 * (n % p ^ j) < p ^ j
  let F (p : ℕ) := B.filter (Missing p)
  have sub : B ⊆ P.biUnion F := by
    intro n hn
    obtain ⟨_, p, _, hp, hpL, hd⟩ := hB n hn
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hp, hpL⟩, (mem_filter (p := Missing p)).mpr ⟨hn, hd⟩⟩
  have bound : 2 ^ s * B.card ≤ P.card * (2 * N) := by
    refine le_trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)) ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ P, 2 * N := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hp
        apply base_count hlo (fit_log hN0 ((le_max_left 12 D).trans hm) hhi)
        intro n hn
        obtain ⟨hmem, hd⟩ := (mem_filter (p := Missing p)).mp hn
        exact ⟨(hB n hmem).1, hd⟩
      _ = _ := by simp
  have scale : D * P.card * 2 ≤ 2 ^ s := by
    have hD : D ≤ 2 ^ m :=
      ((le_max_right 12 D).trans hm).trans (Nat.lt_pow_self (by decide : 1 < 2)).le
    have hP : P.card ≤ 2 ^ (m + 1) := by
      dsimp only [P]
      rw [Nat.card_Ioc]
      exact (Nat.sub_le _ _).trans (Nat.lt_pow_succ_log_self (by decide) L).le
    calc
      _ ≤ 2 ^ m * 2 ^ (m+1) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hD hP)
      _ = 2 ^ (m + (m+1) + 1) := by rw [← pow_add, ← pow_succ]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ s by positivity)
  calc
    _ = D * (2 ^ s * B.card) := by ring
    _ ≤ D * (P.card * (2 * N)) := Nat.mul_le_mul_left _ bound
    _ = N * (D * P.card * 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ scale
