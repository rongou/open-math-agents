import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a339624.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a339624.R1.H2.R1.H1.R1.H1.R1
-- Credit: @MatEE404
-- H1 := ∀ n k : ℕ, 40 < n → n ≤ 60 → 44 < k → k ≤ 1000 → ¬ Pal (n ^ k)
-- Certificate: for each case some digit pair (i, L - i) with i < 6 differs, where 10^L ≤ n^k < 10^(L+1).


theorem p1_digit (m i : ℕ) (h : i < (Nat.digits 10 m).length) :
    (Nat.digits 10 m)[i] = m / 10 ^ i % 10 := by
  induction i generalizing m with
  | zero =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at h
      · exact hm
    simp [Nat.digits_def' (by norm_num : 1 < 10) hm]
  | succ i ih =>
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at h
      · exact hm
    have hd := Nat.digits_def' (by norm_num : 1 < 10) hm
    have h' : i < (Nat.digits 10 (m / 10)).length := by
      rw [hd] at h; simpa using h
    have e := ih (m / 10) h'
    simp only [hd, List.getElem_cons_succ]
    rw [e, pow_succ, mul_comm, ← Nat.div_div_eq_div_mul]

theorem p1_notpal (m L i : ℕ) (h1 : 10 ^ L ≤ m) (h2 : m < 10 ^ (L + 1)) (hi : i ≤ L)
    (hne : m / 10 ^ i % 10 ≠ m / 10 ^ (L - i) % 10) :
    ¬ (Nat.digits 10 m).reverse = Nat.digits 10 m := by
  intro hp
  have hlen : (Nat.digits 10 m).length = L + 1 := by
    have a := (Nat.digits_length_le_iff (by norm_num : 1 < 10) m (k := L + 1)).2 h2
    have b : ¬ (Nat.digits 10 m).length ≤ L := by
      rw [Nat.digits_length_le_iff (by norm_num)]; omega
    omega
  have hi1 : i < (Nat.digits 10 m).length := by omega
  have hi2 : L - i < (Nat.digits 10 m).length := by omega
  apply hne
  rw [← p1_digit m i hi1, ← p1_digit m (L - i) hi2]
  have e := congrArg (fun l : List ℕ => l[i]?) hp
  rw [List.getElem?_reverse hi1, List.getElem?_eq_getElem hi1] at e
  have hx : (Nat.digits 10 m).length - 1 - i = L - i := by omega
  rw [hx, List.getElem?_eq_getElem hi2] at e
  exact (Option.some.inj e).symm

def p1_good (m L i : ℕ) : Bool :=
  decide (10 ^ L ≤ m) && decide (m < 10 ^ (L + 1)) && decide (i ≤ L) &&
    decide (m / 10 ^ i % 10 ≠ m / 10 ^ (L - i) % 10)

def p1_chk (n k c : ℕ) : Bool :=
  (List.range 6).any (fun i => p1_good (n ^ k) (k * c / 1000000) i ||
    p1_good (n ^ k) (k * c / 1000000 + 1) i)

theorem p1_good_sound (m L i : ℕ) (h : p1_good m L i = true) :
    ¬ (Nat.digits 10 m).reverse = Nat.digits 10 m := by
  simp only [p1_good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact p1_notpal m L i h.1.1.1 h.1.1.2 h.1.2 h.2

theorem p1_chk_sound (n k c : ℕ) (h : p1_chk n k c = true) :
    ¬ (Nat.digits 10 (n ^ k)).reverse = Nat.digits 10 (n ^ k) := by
  simp only [p1_chk, List.any_eq_true, Bool.or_eq_true] at h
  obtain ⟨i, _, h | h⟩ := h
  · exact p1_good_sound _ _ _ h
  · exact p1_good_sound _ _ _ h

def p1_cs : List ℕ := [1612783, 1623249, 1633468, 1643452, 1653212, 1662757, 1672097, 1681241,
  1690196, 1698970, 1707570, 1716003, 1724275, 1732393, 1740362, 1748188, 1755874, 1763427,
  1770852, 1778151]

theorem p1_cert : ∀ a < 20, ∀ b < 956, p1_chk (41 + a) (45 + b) (p1_cs.getD a 0) = true := by
  decide +kernel

theorem p1_main : ∀ n k : ℕ, 40 < n → n ≤ 60 → 44 < k → k ≤ 1000 →
    ¬ (Nat.digits 10 (n ^ k)).reverse = Nat.digits 10 (n ^ k) := by
  intro n k h1 h2 h3 h4
  have := p1_cert (n - 41) (by omega) (k - 45) (by omega)
  rw [show 41 + (n - 41) = n by omega, show 45 + (k - 45) = k by omega] at this
  exact p1_chk_sound _ _ _ this

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n k h1 h2 h3 h4
  exact p1_main n k h1 h2 h3 h4
