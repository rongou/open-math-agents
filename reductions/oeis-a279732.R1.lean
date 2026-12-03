import OMAStatements.S_oeis_a279732

/-! In stage j the leading factorial digit is at j!, and the incoming
unused lower capacity is r(j-1) units of (j-1)!. To exhaust x lower units
write x = T_b + u with u ≤ b, where T_b = b(b+1)/2. In the first block
the lower digits are 0,1,...,b. The functions A and C count the positive
lower digits and their leading-digit-weighted cost, respectively. -/

namespace OMA.R_oeis_a279732_R1
open OMA.S_oeis_a279732

/-- The factorial-base greedy process realizes the triangular recurrence
at the last term of each stage. -/
def H1 : Prop :=
  ∀ A C r : ℕ → ℕ, A 0 = 0 → C 0 = 0 → r 0 = 0 →
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) →
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) →
    ∀ j : ℕ, 0 < j → ∃ n : ℕ, j ≤ n ∧
      partialSum n + r j * j.factorial + 1 = (j + 1).factorial

/-- The integer recurrence has unboundedly many zero remainders. -/
def H2 : Prop :=
  ∃ A C r : ℕ → ℕ, A 0 = 0 ∧ C 0 = 0 ∧ r 0 = 0 ∧
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) ∧
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) ∧
    ∀ N : ℕ, ∃ j : ℕ, N < j ∧ r j = 0


/-- A saturated low factorial block forces each of its digits to be maximal. -/
lemma full_digit {s i : ℕ} (hs : (i+1).factorial ∣ s+1) : fdigit s i = i := by
  obtain ⟨t,ht⟩ := hs
  cases t with
  | zero => simp at ht
  | succ t =>
    have hf := Nat.factorial_pos i
    let q := (i+1)*t+i
    have he : s = (i.factorial-1) + i.factorial*q := by
      have hq : (i+1).factorial * (t+1) = i.factorial*q+i.factorial := by
        simp only [Nat.factorial_succ,q]
        ring
      omega
    unfold fdigit
    rw [he, Nat.add_mul_div_left _ _ hf]
    rw [Nat.div_eq_of_lt (by omega : i.factorial-1 < i.factorial)]
    simp [q, Nat.add_mod]

/-- Carry-free addition to a saturated block requires all matching digits
of the addend to vanish. -/
theorem factorial_dvd_addend (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    have hd : k.factorial ∣ m := ih ((Nat.factorial_dvd_factorial (by omega : k ≤ k+1)).trans hs)
    have hc := hn k (by omega)
    rw [full_digit hs] at hc
    have hz : fdigit m k = 0 := by omega
    obtain ⟨t,rfl⟩ := hd
    unfold fdigit at hz
    rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hz
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨q,by rw [hq,Nat.factorial_succ]; ring⟩

theorem saturation_persists (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ s+m+1 := by
  have h := dvd_add hs (factorial_dvd_addend k s m hs hn)
  simpa only [Nat.add_right_comm s m 1] using h

lemma zero_digit {i m : ℕ} (hd : (i+1).factorial ∣ m) : fdigit m i = 0 := by
  obtain ⟨t,rfl⟩ := hd
  have he : (i+1).factorial*t = i.factorial*((i+1)*t) := by
    rw [Nat.factorial_succ]; ring
  unfold fdigit
  rw [he, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp

/-- When the positions below k are full, testing any prospective term below
(k+2)! reduces to a divisibility test and just the two displayed digits. -/
theorem two_digit_test {k s m : ℕ} (hk : 0 < k) (hs : k.factorial ∣ s+1)
    (hm : m < (k+2).factorial) :
    NoCarry s m ↔ k.factorial ∣ m ∧ fdigit s k + fdigit m k ≤ k ∧
      fdigit s (k+1) + fdigit m (k+1) ≤ k+1 := by
  constructor
  · intro h
    exact ⟨factorial_dvd_addend k s m hs h,h k hk,h (k+1) (by omega)⟩
  rintro ⟨hd,h0,h1⟩ i hi
  by_cases hl : i < k
  · have h := zero_digit ((Nat.factorial_dvd_factorial (by omega : i+1 ≤ k)).trans hd)
    rw [h,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  by_cases he : i = k
  · simpa [he] using h0
  by_cases he' : i = k+1
  · simpa [he'] using h1
  have him : m < i.factorial := hm.trans_le (Nat.factorial_le (by omega))
  have hz : fdigit m i = 0 := by simp [fdigit,Nat.div_eq_of_lt him]
  rw [hz,Nat.add_zero]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279732.main := by
  intro realize
  rintro ⟨A, C, r, hA, hC, hr, hcost, hstep, hzero⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨j, hj, hz⟩ := hzero N
  obtain ⟨n, hn, hsum⟩ := realize A C r hA hC hr hcost hstep j (by omega)
  refine ⟨n, ⟨by omega, j + 1, ?_⟩, by omega⟩
  simpa [hz] using hsum

end OMA.R_oeis_a279732_R1
