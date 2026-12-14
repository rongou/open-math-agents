import OMAReductions.R_oeis_a356037_R1_H1_R1

namespace A356037H1

private def N : ℕ := 2829056

private def mask : ℕ := (1 <<< N) - 1

private def tet (k : ℕ) : ℕ := k * (k - 1) * (k - 2) / 6

private theorem tet_eq_choose (k : ℕ) : tet k = k.choose 3 := by
  unfold tet
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have h3 : Nat.factorial 3 = 6 := by decide
  rw [h3]
  congr 1
  rcases k with _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show k + 1 + 1 + 1 - 1 = k + 2 by omega,
        show k + 1 + 1 + 1 - 2 = k + 1 by omega,
        show k + 1 + 1 + 1 - 0 = k + 3 by omega]
    ring

private theorem N_eq : N = Nat.choose 258 3 := by
  rw [← tet_eq_choose]
  decide

private def orShift (B : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k < 258 then (B <<< tet k) &&& mask else 0
  | d + 1, k => orShift B d k ||| orShift B d (k + 2 ^ d)

private theorem orShift_sound (B : ℕ) (d k n : ℕ)
    (h : (orShift B d k).testBit n = true) :
    ∃ j, j < 258 ∧ tet j ≤ n ∧ B.testBit (n - tet j) = true := by
  induction d generalizing k with
  | zero =>
    unfold orShift at h
    split_ifs at h with hk
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      have hs := h.1
      rw [Nat.testBit_shiftLeft] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨k, hk, hs.1, hs.2⟩
    · simp at h
  | succ d ih =>
    unfold orShift at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih k h1
    · exact ih (k + 2 ^ d) h2

private def S1 : ℕ := orShift 1 9 0
private def S2 : ℕ := orShift S1 9 0
private def S3 : ℕ := orShift S2 9 0
private def S4 : ℕ := orShift S3 9 0
private def S5 : ℕ := (S4 ||| (S4 <<< 1) ||| (S4 <<< 4)) &&& mask

private theorem all_covered : S5 == mask := by decide

private theorem testBit_mask (n : ℕ) (hn : n < N) : mask.testBit n = true := by
  unfold mask
  have h1 : 1 <<< N = 2 ^ N := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, Nat.testBit_two_pow_sub_one]
  simpa using hn

private theorem S1_sound (n : ℕ) (h : S1.testBit n = true) :
    ∃ a : ℕ, a.choose 3 = n := by
  obtain ⟨j, _, hle, hb⟩ := orShift_sound 1 9 0 n h
  have h0 : n - tet j = 0 := by
    by_contra hne
    have hge : 1 ≤ n - tet j := by omega
    have : (1 : ℕ).testBit (n - tet j) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 / 2 ^ (n - tet j) = 0 := Nat.div_eq_of_lt (by
        have : 2 ≤ 2 ^ (n - tet j) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n - tet j) := Nat.pow_le_pow_right (by omega) hge
        omega)
      simp [this]
    rw [this] at hb
    exact Bool.false_ne_true hb
  refine ⟨j, ?_⟩
  rw [← tet_eq_choose]
  omega

private theorem S2_sound (n : ℕ) (h : S2.testBit n = true) :
    ∃ a b : ℕ, a.choose 3 + b.choose 3 = n := by
  obtain ⟨j, _, hle, hb⟩ := orShift_sound S1 9 0 n h
  obtain ⟨a, ha⟩ := S1_sound (n - tet j) hb
  refine ⟨j, a, ?_⟩
  rw [← tet_eq_choose, ha]
  omega

private theorem S3_sound (n : ℕ) (h : S3.testBit n = true) :
    ∃ a b c : ℕ, a.choose 3 + b.choose 3 + c.choose 3 = n := by
  obtain ⟨j, _, hle, hb⟩ := orShift_sound S2 9 0 n h
  obtain ⟨a, b, hab⟩ := S2_sound (n - tet j) hb
  refine ⟨j, a, b, ?_⟩
  rw [← tet_eq_choose]
  omega

private theorem S4_sound (n : ℕ) (h : S4.testBit n = true) :
    ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = n := by
  obtain ⟨j, _, hle, hb⟩ := orShift_sound S3 9 0 n h
  obtain ⟨a, b, c, habc⟩ := S3_sound (n - tet j) hb
  refine ⟨fun i => match i with | ⟨0, _⟩ => j | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c, ?_⟩
  simp only [Fin.sum_univ_four]
  change j.choose 3 + a.choose 3 + b.choose 3 + c.choose 3 = n
  rw [← tet_eq_choose]
  omega

end A356037H1

theorem OMA.solution : OMA.R_oeis_a356037_R1_H1_R1.H1 := by
  intro n hn
  rw [← A356037H1.N_eq] at hn
  have hmask : A356037H1.mask.testBit n = true := A356037H1.testBit_mask n hn
  have heq : A356037H1.S5 = A356037H1.mask := beq_iff_eq.mp A356037H1.all_covered
  rw [← heq] at hmask
  unfold A356037H1.S5 at hmask
  rw [Nat.testBit_and, Bool.and_eq_true] at hmask
  have h3 := hmask.1
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h3
  rcases h3 with (h0 | h1) | h4
  · obtain ⟨v, hv⟩ := A356037H1.S4_sound n h0
    exact ⟨0, by omega, v, by simpa using hv⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨v, hv⟩ := A356037H1.S4_sound (n - 1) h1.2
    refine ⟨1, by omega, v, ?_⟩
    have hch : (1 + 2).choose 3 = 1 := by decide
    rw [hch, hv]
    omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨v, hv⟩ := A356037H1.S4_sound (n - 4) h4.2
    refine ⟨2, by omega, v, ?_⟩
    have hch : (2 + 2).choose 3 = 4 := by decide
    rw [hch, hv]
    omega
