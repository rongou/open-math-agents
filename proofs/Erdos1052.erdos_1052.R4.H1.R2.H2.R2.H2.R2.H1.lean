import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2

/-! A finite product bound for odd prime powers with two exponent-one factors. -/
private def base (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)^2

private lemma tail (s : Finset ℕ) : ∀ k : ℕ, 0 < k → (∀ p ∈ s, k < p) →
    (∏ p ∈ s, base p) ≤ 1 + 1 / (k : ℚ) := by
  induction s using Finset.induction_on_min with
  | empty => intro k hk _; simp
  | insert a s hmin ih =>
    intro k hk h
    have hka := h a (Finset.mem_insert_self _ _)
    have ha : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hag : (k : ℚ) + 1 ≤ a := by exact_mod_cast hka
    rw [Finset.prod_insert (fun hm => (lt_irrefl a) (hmin a hm))]
    apply (mul_le_mul_of_nonneg_left (ih a (by omega) hmin) (by unfold base; positivity)).trans
    unfold base
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hag) (sq_nonneg (a : ℚ)),
      mul_nonneg (sub_nonneg.mpr hag) ha.le]

private lemma baseline (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    (∏ p ∈ s, base p) ≤ (10/9)*(26/25)*(7/6) := by
  let t := s.filter (fun p => 6 < p)
  have ht := tail t 6 (by decide) (fun p hp => (Finset.mem_filter.mp hp).2)
  have sub : s ⊆ insert 3 (insert 5 t) := by
    intro p hp
    obtain ⟨hpr, hne⟩ := hs p hp
    by_cases h : 6 < p
    · simp [t, hp, h]
    · interval_cases p <;> norm_num at *
  apply (Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => by unfold base; positivity)
    (fun p _ _ => by unfold base; simp)).trans
  have h3 : 3 ∉ insert 5 t := by simp [t]
  have h5 : 5 ∉ t := by simp [t]
  rw [Finset.prod_insert h3, Finset.prod_insert h5]
  norm_num [base] at ht ⊢
  linarith

private def extra (p : ℕ) : ℚ := (1 + 1 / (p : ℚ)) / base p

private lemma boosts {p : ℕ} (hp : 3 ≤ p) :
    extra p ≤ 6/5 ∧ (5 ≤ p → extra p ≤ 15/13) := by
  have h : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℚ) < p := by linarith
  unfold extra base
  constructor
  · field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ (p : ℚ)-3) (by linarith : 0 ≤ (p : ℚ)-2)]
  · intro h5
    have h' : (5 : ℚ) ≤ p := by exact_mod_cast h5
    field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ (p : ℚ)-5) (by linarith : 0 ≤ 2*(p : ℚ)-3)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2.H1 := by
  classical
  intro n hc
  let s := n.primeFactors.erase 2
  let e := n.factorization
  have hs (p) (hp : p ∈ s) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1⟩
  have small (p) (hp : p ∈ s) : 3 ≤ p ∧ (p ≠ 3 → 5 ≤ p) := by
    obtain ⟨h, hn⟩ := hs p hp
    have := h.two_le
    have : p ≠ 4 := by rintro rfl; norm_num at h
    omega
  have heq : s.filter (fun p => e p = 1) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
    ext p
    simp [s,e,and_assoc,and_left_comm,and_comm]
  rw [← heq] at hc
  obtain ⟨a,b,hab,habset⟩ := Finset.card_eq_two.mp hc
  have member (p) (hp : p ∈ ({a,b} : Finset ℕ)) : p ∈ s := by
    rw [← habset] at hp
    exact (Finset.mem_filter.mp hp).1
  have ha := small a (member a (by simp))
  have hb := small b (member b (by simp))
  have positive (p : ℕ) : 0 ≤ extra p := by unfold extra base; positivity
  have pair : extra a * extra b ≤ (6/5)*(15/13) := by
    by_cases h : b = 3
    · rw [mul_comm]
      exact mul_le_mul (boosts hb.1).1 ((boosts ha.1).2 (ha.2 (by omega))) (positive _) (by norm_num)
    · exact mul_le_mul (boosts ha.1).1 ((boosts hb.1).2 (hb.2 h)) (positive _) (by norm_num)
  let q (p : ℕ) := (p : ℚ) ^ e p
  have qp (p) (hp : p ∈ s) : 0 < q p := by
    have := (hs p hp).1.pos
    dsimp [q]
    positivity
  have point (p) (hp : p ∈ s) : (1 + q p) / q p ≤
      base p * (if e p = 1 then extra p else 1) := by
    have hpos := qp p hp
    have pp : (0 : ℚ) < p := by exact_mod_cast (hs p hp).1.pos
    by_cases h : e p = 1
    · simp [q,h,extra,base]
      field_simp
      <;> ring_nf <;> exact le_rfl
    · simp only [if_neg h, mul_one]
      have hm := (Finset.mem_erase.mp hp).2
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hm
      change e p ≠ 0 at hm
      have hh : (p : ℚ)^2 ≤ q p := pow_le_pow_right₀ (by exact_mod_cast (hs p hp).1.one_le) (by omega)
      unfold base
      rw [div_le_iff₀ hpos]
      field_simp
      nlinarith
  have est := Finset.prod_le_prod (fun p (hp : p ∈ s) => by
    exact div_nonneg (by linarith [qp p hp]) (qp p hp).le) point
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, habset,
    Finset.prod_insert (by simpa using hab), Finset.prod_singleton] at est
  have bound := est.trans (mul_le_mul (baseline s hs) pair
    (mul_nonneg (positive a) (positive b)) (by norm_num))
  rw [Finset.prod_div_distrib, div_le_iff₀ (Finset.prod_pos qp)] at bound
  change 8 * (∏ p ∈ s, (1 + p ^ e p)) ≤ 15 * (∏ p ∈ s, p ^ e p)
  suffices h : (8 : ℚ) * (∏ p ∈ s, (1 + q p)) ≤ 15 * (∏ p ∈ s, q p) by
    dsimp [q] at h
    exact_mod_cast h
  linarith [le_of_lt (Finset.prod_pos qp)]
