import OMAReductions.R_oeis_a395746_R1

-- Credit: @Jakeybakeypants (original proof)

namespace O

lemma w (n : ℕ) (h : 2 ≤ n) : 2 * 2 ^ n + 1 < 5 ^ n ∧ 2 ^ n + 1 < 3 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ, pow_succ 5, pow_succ 3]; omega

lemma d {p q a c K L m : ℕ} (hL : 2 ≤ L) (hK : m ≤ K) (ha : m ≤ a)
    (h1 : p ^ K + 1 = 2 * q ^ c) (h2 : q ^ L + 1 = 2 * p ^ a) : p ^ m ≤ 2 ^ L + 1 := by
  have z1 : (p : ℤ) ^ K + 1 = 2 * q ^ c := by exact_mod_cast h1
  have z2 : (q : ℤ) ^ L + 1 = 2 * p ^ a := by exact_mod_cast h2
  have e1 : 2 * (q : ℤ) ^ c ≡ 1 [ZMOD p ^ m] := Int.modEq_iff_dvd.2 (by
    rw [show 1 - 2 * (q : ℤ) ^ c = -p ^ K by linear_combination z1]
    exact (pow_dvd_pow _ hK).neg_right)
  have e2 : (q : ℤ) ^ L ≡ -1 [ZMOD p ^ m] := Int.modEq_iff_dvd.2 (by
    rw [show -1 - (q : ℤ) ^ L = -2 * p ^ a by linear_combination -z2]
    exact (pow_dvd_pow _ ha).mul_left _)
  have e : (2 : ℤ) ^ L * (-1) ^ c ≡ 1 [ZMOD p ^ m] := calc
    _ ≡ 2 ^ L * ((q : ℤ) ^ L) ^ c [ZMOD p ^ m] := ((e2.pow c).mul_left _).symm
    _ = (2 * q ^ c) ^ L := by ring
    _ ≡ 1 ^ L [ZMOD p ^ m] := e1.pow L
    _ = 1 := one_pow _
  have h4 : (4 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.pow_le_pow_right two_pos hL
  have : (p : ℤ) ^ m ≤ 2 ^ L + 1 := by
    rcases neg_one_pow_eq_or ℤ c with hc | hc <;> rw [hc] at e
    · linarith [Int.le_of_dvd (by linarith) e.symm.dvd]
    · exact Int.le_of_dvd (by linarith) (by simpa [add_comm] using e.dvd)
  exact_mod_cast this

lemma b {p q a c K L : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (hL : 2 ≤ L)
    (h1 : p ^ K + 1 = 2 * q ^ c) (h2 : q ^ L + 1 = 2 * p ^ a) : K < L := by
  have := w L hL
  rcases le_total K a with h | h
  · have := d hL le_rfl h h1 h2
    by_contra
    have := Nat.pow_le_pow_right (by omega : 0 < 3) (by omega : L ≤ K)
    have := Nat.pow_le_pow_left (by omega : 3 ≤ p) K
    omega
  · have := d hL h le_rfl h1 h2
    have := Nat.pow_le_pow_left hq L
    omega

theorem k : OMA.R_oeis_a395746_R1.H1 := by
  intro p q a c k ℓ hp hq hp2 hpq ha hc hk hℓ hE1 hE2 _
  have := Nat.one_lt_two_pow (n := k) (by omega)
  have := Nat.one_lt_two_pow (n := ℓ) (by omega)
  have h3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [← Nat.sub_add_cancel hℓ, pow_succ, pow_mul, pow_succ 3] at hE2
    generalize q ^ 2 ^ (ℓ - 1) = x at hE2
    have := Nat.mod_lt x (by omega : 0 < 3)
    have : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := Nat.pow_mod _ _ _
    generalize x % 3 = r at *
    interval_cases r <;> omega
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  have := b (by omega) (by omega) (by omega) hE1 hE2
  have := b (by omega) (by omega) (by omega) hE2 hE1
  omega

end O

theorem OMA.solution : OMA.R_oeis_a395746_R1.H1 :=
  O.k

