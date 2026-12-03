import FormalConjectures.OEIS.«228425»

-- Reduction of OeisA228425.conjecture_2. Credit: @perturbedmuffin

namespace OMA.R_OeisA228425_conjecture_2_R2

private lemma notPrime_of_proper_dvd {d n : ℕ} (hd : 1 < d) (hn : d < n) (h : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  exact hn.ne ((hp.dvd_iff_eq hd.ne').mp h).symm

private theorem polygonalPairNecessary (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) :
    k % 6 = 3 ∧ Nat.Prime (k + 2) ∧ Nat.Prime (7 * k - 2) := by
  have ht : (7 * k - 2).Prime := by
    obtain ⟨x, y, hx, hy, hxy, hp⟩ := h 6 (by decide)
    have hxt : x ≤ 5 := by omega
    have hyt : y ≤ 5 := by omega
    interval_cases x <;> interval_cases y <;> try omega
    all_goals simp only [Nat.polygonalNumber] at hp
    · have hc : 10 * k - 4 = (k - 2) * 1 * (1 - 1) / 2 + 1 +
          ((k + 1 - 2) * 5 * (5 - 1) / 2 + 5) := by omega
      rw [← hc] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
    · convert hp using 1; omega
    · have hc : 6 * k - 3 = (k - 2) * 3 * (3 - 1) / 2 + 3 +
          ((k + 1 - 2) * 3 * (3 - 1) / 2 + 3) := by omega
      rw [← hc] at hp
      exact (notPrime_of_proper_dvd (d := 3) (by decide) (by omega) (by omega) hp).elim
    · have hc : 7 * k - 7 = (k - 2) * 4 * (4 - 1) / 2 + 4 +
          ((k + 1 - 2) * 2 * (2 - 1) / 2 + 2) := by omega
      rw [← hc] at hp
      exact (notPrime_of_proper_dvd (d := 7) (by decide) (by omega) (by omega) hp).elim
    · have hc : 10 * k - 14 = (k - 2) * 5 * (5 - 1) / 2 + 5 +
          ((k + 1 - 2) * 1 * (1 - 1) / 2 + 1) := by omega
      rw [← hc] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
  have hodd : k % 2 = 1 := by
    by_contra hn
    exact notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) ht
  have hs : (k + 2).Prime := by
    obtain ⟨x, y, hx, hy, hxy, hp⟩ := h 3 (by decide)
    have hxt : x ≤ 2 := by omega
    have hyt : y ≤ 2 := by omega
    interval_cases x <;> interval_cases y <;> try omega
    all_goals simp only [Nat.polygonalNumber] at hp
    · convert hp using 1; omega
    · have hc : k + 1 = (k - 2) * 2 * (2 - 1) / 2 + 2 +
          ((k + 1 - 2) * 1 * (1 - 1) / 2 + 1) := by omega
      rw [← hc] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
  have hno1 : k % 3 ≠ 1 := fun hn =>
    notPrime_of_proper_dvd (d := 3) (by decide) (by omega) (by omega) hs
  have hno2 : k % 3 ≠ 2 := fun hn =>
    notPrime_of_proper_dvd (d := 3) (by decide) (by omega) (by omega) ht
  exact ⟨by omega, hs, ht⟩

/-- For odd k, the size-four test leaves exactly two possible prime values. -/
private theorem polygonalPairFour (k : ℕ) (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4 ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) ↔
      (2 * k + 1).Prime ∨ (3 * k - 2).Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hp⟩
    have hxt : x ≤ 3 := by omega
    have hyt : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> try omega
    · have he : Nat.polygonalNumber k 1 + Nat.polygonalNumber (k + 1) 3 = 3 * k + 1 := by
        unfold Nat.polygonalNumber
        omega
      rw [he] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
    · left
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
    · right
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
  · rintro (hp | hp)
    · refine ⟨2, 2, by decide, by decide, by decide, ?_⟩
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
    · refine ⟨3, 1, by decide, by decide, by decide, ?_⟩
      convert hp using 1
      unfold Nat.polygonalNumber
      omega

/-- The size-five test leaves exactly two possible prime values. -/
private theorem polygonalPairFive (k : ℕ) (hk : 3 ≤ k) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5 ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)) ↔
      (6 * k - 1).Prime ∨ (6 * k - 7).Prime := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hp⟩
    have hxt : x ≤ 4 := by omega
    have hyt : y ≤ 4 := by omega
    interval_cases x <;> interval_cases y <;> try omega
    · left
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
    · have he : Nat.polygonalNumber k 2 + Nat.polygonalNumber (k + 1) 3 = 4 * k := by
        unfold Nat.polygonalNumber
        omega
      rw [he] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
    · have he : Nat.polygonalNumber k 3 + Nat.polygonalNumber (k + 1) 2 = 4 * k - 2 := by
        unfold Nat.polygonalNumber
        omega
      rw [he] at hp
      exact (notPrime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega) hp).elim
    · right
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
  · rintro (hp | hp)
    · refine ⟨1, 4, by decide, by decide, by decide, ?_⟩
      convert hp using 1
      unfold Nat.polygonalNumber
      omega
    · refine ⟨4, 1, by decide, by decide, by decide, ?_⟩
      convert hp using 1
      unfold Nat.polygonalNumber
      omega

-- Each record stores the first excluded n in the low four bits, followed by the
-- proper divisors for x=1,...,n-1, with nine bits per divisor.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bounded_exclusion :
    ∀ k : ℕ, k ≤ 1000 → k % 6 = 3 →
      k = 3 ∨ k = 39 ∨ k = 99 ∨
      ∃ n : Fin 15, 1 < n.val ∧ ∀ x : Fin 15, 0 < x.val → x.val < n.val →
        ¬ Nat.Prime (Nat.polygonalNumber k x.val +
          Nat.polygonalNumber (k + 1) (n.val - x.val)) := by
  let table : Array ℕ := #[
    0x0, 0x20100c1a020101c0e02010140602e, 0x20101422020101c0a02a, 0x380804055, 0x280804075, 0x4053,
    0x0, 0x1c0e024, 0x680804055, 0x340a024, 0x4053, 0x580804075,
    0x4073, 0x20100c0a026, 0x1c0a024, 0x4053, 0x0, 0x380804115,
    0x20100c0a026, 0x4073, 0x4053, 0x140e024, 0x20100c2e026, 0x40b3,
    0x20100c1a026, 0x4053, 0x4073, 0x8808042b12808042b9, 0x1c0e024, 0x5c0a024,
    0x4053, 0x3808040b5, 0x2c22024, 0x4073, 0x40b3, 0x4053,
    0x40d3, 0x880804135, 0x380804055, 0x280804075, 0x4053, 0x2010341602010ec2602a,
    0x1c0e024, 0x20100c0a026, 0x440a024, 0x4053, 0x141a024, 0x4073,
    0x3416024, 0x40d3, 0x4053, 0x4051780804077, 0x4070580804357, 0x4113,
    0x4073, 0x4053, 0x40b3, 0x20100c26026, 0x20100c0a026, 0x20100c16026,
    0x4053, 0x4073, 0x40d3, 0x1c0e024, 0x4c0a024, 0x4053,
    0x1422024, 0x40b3, 0x4073, 0x280804295, 0x4053, 0x8808041f5,
    0x4133, 0x380804055, 0x340a024, 0x4053, 0x20100c1a026, 0x1c0e024,
    0x40b3, 0x20100c5e026, 0x4053, 0x1416024, 0x4073, 0x4c22024,
    0x1c0a024, 0x4053, 0x6808040b5, 0x4113, 0x40d3, 0x4073,
    0x4053, 0x4133, 0x20100c16026, 0x20100c0a026, 0x280804135, 0x4053,
    0x4073, 0xf808040b5, 0x1c0e024, 0x20100c0a02010140e020125c0602e, 0x4053, 0x40d3,
    0xe80804075, 0x4073, 0x4113, 0x4053, 0x20100c22026, 0x4490580804077,
    0x380804055, 0x2c0a024, 0x4053, 0x40b3, 0x1c0e024, 0x343a024,
    0x40d3, 0x4053, 0x1a80804075, 0x4073, 0x4173, 0x1c0a024,
    0x4053, 0x4113, 0x40b3, 0xb80804055, 0x4073, 0x4053,
    0x140e024, 0x40d3, 0xf80804055, 0x4133, 0x4053, 0x4073,
    0x580804135, 0x40b3, 0xa40a024, 0x4053, 0x1416024, 0x20100c2e026,
    0x4073, 0x340a024, 0x4053, 0x4173, 0x2c3a024, 0x380804055,
    0x40b3, 0x4053, 0x1426020104c06028, 0x1c0e024, 0x4133, 0x41d3,
    0x4053, 0x1422024, 0x4073, 0x40d3, 0x1c0a024, 0x4053,
    0x8808042b5, 0x20100c22026, 0x1480804055, 0x4073, 0x4053, 0x140e024,
    0x20101416020110c0a02a, 0x441a024, 0x4173, 0x4053, 0x4073]
  let record := fun j : Fin 167 => table[j.val]!
  have checked : ∀ j : Fin 167,
      let k := 6 * j.val + 3
      let n := record j % 16
      k = 3 ∨ k = 39 ∨ k = 99 ∨
      (1 < n ∧ n < 15 ∧ ∀ x : Fin 15, 0 < x.val → x.val < n →
        let v := Nat.polygonalNumber k x.val + Nat.polygonalNumber (k + 1) (n - x.val)
        let d := Nat.shiftRight (record j) (4 + 9 * (x.val - 1)) % 512
        1 < d ∧ d < v ∧ d ∣ v) := by
    subst record
    subst table
    decide +kernel
  intro k hk hmod
  let j : Fin 167 := ⟨k / 6, by omega⟩
  have hkj : k = 6 * j.val + 3 := by dsimp [j]; omega
  specialize checked j
  dsimp only at checked
  rw [← hkj] at checked
  rcases checked with h | h | h | ⟨hn, hnt, hfactors⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨⟨_, hnt⟩, hn, ?_⟩))
    intro x hx hxn hp
    change Nat.Prime (Nat.polygonalNumber k x.val +
      Nat.polygonalNumber (k + 1) (record j % 16 - x.val)) at hp
    obtain ⟨hd, hlt, hdvd⟩ := hfactors x hx hxn
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega

-- Low six bits store the chosen x. The remaining bits store a trial divisor bound.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite_inclusion :
    ∀ k : Fin 3, ∀ n : Fin 65, 1 < n.val →
      ∃ x : Fin 65, 0 < x.val ∧ x.val < n.val ∧
        Nat.Prime (Nat.polygonalNumber (![3, 39, 99] k) x.val +
          Nat.polygonalNumber (![3, 39, 99] k + 1) (n.val - x.val)) := by
  let table : Array ℕ := #[
    0, 0, 65, 129, 130, 196, 258, 260, 327, 325, 390, 452, 455,
    456, 522, 708, 647, 652, 775, 716, 851, 916, 906, 845, 970, 1537,
    979, 1040, 1042, 1165, 1107, 1172, 1174, 1236, 1238, 1304, 1366, 1429, 1435,
    1433, 1498, 1621, 1562, 1628, 1630, 1693, 1755, 1761, 1942, 2068, 1887, 1949,
    1954, 2076, 2019, 2513, 2087, 2149, 2210, 2216, 2286, 2277, 2346, 2464, 2467,
    0, 0, 65, 385, 514, 964, 1026, 1537, 1411, 1541, 1923, 2052, 2626,
    2376, 2762, 3469, 2951, 3588, 3403, 3529, 3911, 4040, 4423, 4425, 4491, 4685,
    5395, 5512, 5514, 5520, 5843, 5840, 6098, 6413, 7559, 6672, 6998, 7057, 7250,
    7444, 7635, 7829, 8022, 8733, 8603, 8913, 8854, 9488, 9239, 9432, 9627, 10725,
    10011, 10204, 10582, 10589, 10847, 10973, 11166, 11620, 11551, 11805, 12650, 12649, 12387,
    0, 0, 65, 641, 898, 1540, 1666, 1860, 2243, 2501, 2886, 4225, 4290,
    3848, 4490, 4424, 4743, 5773, 5386, 6341, 8211, 6477, 6862, 7113, 7307, 7564,
    7951, 8904, 8715, 8972, 9483, 9488, 10454, 10324, 10574, 10768, 12170, 11409, 14278,
    11988, 12374, 12944, 13015, 13269, 13915, 14480, 14419, 14552, 15455, 15193, 15955, 15769,
    16091, 16789, 17046, 17052, 17438, 17692, 18079, 18585, 19923, 18976, 19483, 20057, 20250]
  let record := fun (k : Fin 3) (n : Fin 65) => table[k.val * 65 + n.val]!
  have checked : ∀ (k : Fin 3) (n : Fin 65), 1 < n.val →
      let x := record k n % 64
      let s := record k n / 64
      let v := Nat.polygonalNumber (![3, 39, 99] k) x +
        Nat.polygonalNumber (![3, 39, 99] k + 1) (n.val - x)
      0 < x ∧ x < n.val ∧ 2 ≤ v ∧ v < (s + 1) * (s + 1) ∧
        ∀ d : Fin (s + 1), 2 ≤ d.val → ¬d.val ∣ v := by
    subst record
    subst table
    decide +kernel
  intro k n hn
  obtain ⟨hx, hxn, hv, hs, htrial⟩ := checked k n hn
  refine ⟨⟨record k n % 64, by omega⟩, hx, hxn, Nat.prime_def_le_sqrt.mpr ⟨hv, ?_⟩⟩
  intro d hd hdroot
  have hroot := Nat.sqrt_lt.mpr hs
  exact htrial ⟨d, hdroot.trans_lt hroot⟩ hd

/-- Exclude orders beyond the checked range which pass the exact tests at 3 to 6. -/
def H1 : Prop :=
  ∀ k : ℕ, 1000 < k → k % 6 = 3 → (k + 2).Prime → (7 * k - 2).Prime →
    ((2 * k + 1).Prime ∨ (3 * k - 2).Prime) →
    ((6 * k - 1).Prime ∨ (6 * k - 7).Prime) →
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ¬ Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

/-- The triangular-square assertion beyond the verified initial segment. -/
def H2 : Prop :=
  ∀ n : ℕ, 64 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber 3 x + Nat.polygonalNumber 4 y)

/-- The order-39 assertion beyond the verified initial segment. -/
def H3 : Prop :=
  ∀ n : ℕ, 64 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber 39 x + Nat.polygonalNumber 40 y)

/-- The order-99 assertion beyond the verified initial segment. -/
def H4 : Prop :=
  ∀ n : ℕ, 64 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
    Nat.Prime (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA228425.conjecture_2 := by
  intro hlarge h₃ h₃₉ h₉₉ k hk
  constructor
  · intro hall
    obtain ⟨hmod, hp₃, hp₆⟩ := polygonalPairNecessary k hk hall
    have hp₄ := (polygonalPairFour k hk (by omega)).mp (hall 4 (by decide))
    have hp₅ := (polygonalPairFive k hk).mp (hall 5 (by decide))
    by_cases hbound : k ≤ 1000
    · rcases bounded_exclusion k hbound hmod with h | h | h | ⟨n, hn, hnBad⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · obtain ⟨x, y, hx, hy, hsum, hp⟩ := hall n.val hn
        have hxn : x < n.val := by omega
        have hbad := hnBad ⟨x, hxn.trans n.isLt⟩ hx hxn
        change ¬ Nat.Prime (Nat.polygonalNumber k x +
          Nat.polygonalNumber (k + 1) (n.val - x)) at hbad
        rw [show n.val - x = y by omega] at hbad
        exact (hbad hp).elim
    · obtain ⟨n, hn, hno⟩ := hlarge k (by omega) hmod hp₃ hp₆ hp₄ hp₅
      obtain ⟨x, y, hx, hy, hsum, hp⟩ := hall n hn
      exact (hno x y hx hy hsum hp).elim
  · intro hclass n hn
    by_cases hbound : n ≤ 64
    · have hindex : ∃ j : Fin 3, ![3, 39, 99] j = k := by
        rcases hclass with rfl | rfl | rfl
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
      obtain ⟨j, hj⟩ := hindex
      obtain ⟨x, hx, hxn, hp⟩ := finite_inclusion j ⟨n, by omega⟩ hn
      rw [hj] at hp
      change x.val < n at hxn
      exact ⟨x.val, n - x.val, hx, by omega, by omega, hp⟩
    · rcases hclass with rfl | rfl | rfl
      · exact h₃ n (by omega)
      · exact h₃₉ n (by omega)
      · exact h₉₉ n (by omega)

end OMA.R_OeisA228425_conjecture_2_R2
