import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1

namespace Erdos11H1

private def N : ℕ := 1000001
private def allMask : ℕ := (1 <<< N) - 1

private def geomSum (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => geomSum d q + 2 ^ (q * d)

private theorem geomSum_mul (d q : ℕ) (hd : 1 ≤ d) :
    geomSum d q * (2 ^ d - 1) = 2 ^ (q * d) - 1 := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    change (geomSum d q + 2 ^ (q * d)) * (2 ^ d - 1) = 2 ^ ((q + 1) * d) - 1
    rw [add_mul, ih]
    have h1 : 1 ≤ 2 ^ (q * d) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
    have hmul : 2 ^ (q * d) * (2 ^ d - 1) = 2 ^ ((q + 1) * d) - 2 ^ (q * d) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show q * d + d = (q + 1) * d by ring]
    rw [hmul]
    have hle : 2 ^ (q * d) ≤ 2 ^ ((q + 1) * d) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega

private theorem geomSum_lt (d q : ℕ) (hd : 1 ≤ d) :
    geomSum d q < 2 ^ (q * d) := by
  induction q with
  | zero => simp [geomSum]
  | succ q ih =>
    change geomSum d q + 2 ^ (q * d) < 2 ^ ((q + 1) * d)
    have h1 : 2 ^ (q * d) + 2 ^ (q * d) ≤ 2 ^ ((q + 1) * d) := by
      have h2 : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
      have hmul : 2 ^ (q * d) * 2 ≤ 2 ^ (q * d) * 2 ^ d := Nat.mul_le_mul_left _ h2
      rw [← pow_add, show q * d + d = (q + 1) * d by ring] at hmul
      omega
    omega

private theorem geomSum_split (d q r : ℕ) (hr : r < q) :
    ∃ hi, geomSum d q = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hreq : r = q
    · subst hreq
      refine ⟨0, ?_⟩
      change geomSum d r + 2 ^ (r * d) = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * 0)
      ring
    · obtain ⟨hi, hhi⟩ := ih (by omega)
      refine ⟨hi + 2 ^ ((q - r - 1) * d), ?_⟩
      change geomSum d q + 2 ^ (q * d) = _
      rw [hhi]
      have hexp : r * d + (d + (q - r - 1) * d) = q * d := by
        have : r + 1 + (q - r - 1) = q := by omega
        calc r * d + (d + (q - r - 1) * d) = (r + 1 + (q - r - 1)) * d := by ring
          _ = q * d := by rw [this]
      calc geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) + 2 ^ (q * d)
          = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi) + 2 ^ (r * d) * (2 ^ d * 2 ^ ((q - r - 1) * d)) := by
            rw [← pow_add, ← pow_add, hexp]
        _ = geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * (hi + 2 ^ ((q - r - 1) * d))) := by ring

private theorem geomSum_testBit (d q r : ℕ) (hd : 1 ≤ d) (hr : r < q) :
    (geomSum d q).testBit (r * d) = true := by
  obtain ⟨hi, hhi⟩ := geomSum_split d q r hr
  rw [hhi, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : geomSum d r < 2 ^ (r * d) := geomSum_lt d r hd
  have hpos : 0 < 2 ^ (r * d) := pow_pos (by omega) _
  have hdiv : (geomSum d r + 2 ^ (r * d) * (1 + 2 ^ d * hi)) / 2 ^ (r * d) = 1 + 2 ^ d * hi := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  rw [hdiv]
  have heven : 2 ∣ 2 ^ d := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [pow_succ']
    exact dvd_mul_right 2 _
  rcases heven with ⟨t, ht⟩
  rw [ht]
  have hmod : (1 + 2 * t * hi) % 2 = 1 := by
    rw [show 1 + 2 * t * hi = 1 + 2 * (t * hi) by ring]
    omega
  simp [hmod]

private def mulMask (d : ℕ) : ℕ :=
  let q := (N + d - 1) / d
  (((1 <<< (q * d)) - 1) / ((1 <<< d) - 1)) &&& allMask

private theorem mulMask_testBit (d k : ℕ) (hd : 1 ≤ d) (hk : k < N) (hdvd : d ∣ k) :
    (mulMask d).testBit k = true := by
  rcases hdvd with ⟨r, rfl⟩
  unfold mulMask
  dsimp only
  set q := (N + d - 1) / d
  have hrq : r < q := by
    have h1 : r * d < N := by rw [mul_comm]; exact hk
    have h2 : (r + 1) * d ≤ N + d - 1 := by
      have h2a : r * d + d ≤ N + d - 1 := by omega
      calc (r + 1) * d = r * d + d := by ring
        _ ≤ N + d - 1 := h2a
    have h3 : r + 1 ≤ (N + d - 1) / d := (Nat.le_div_iff_mul_le (by omega)).mpr h2
    omega
  have hshift1 : 1 <<< (q * d) = 2 ^ (q * d) := by rw [Nat.shiftLeft_eq, one_mul]
  have hshift2 : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hshift1, hshift2]
  have hden_pos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hquot : (2 ^ (q * d) - 1) / (2 ^ d - 1) = geomSum d q := by
    rw [← geomSum_mul d q hd, Nat.mul_div_cancel _ hden_pos]
  rw [hquot, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [mul_comm]; exact geomSum_testBit d q r hd hrq
  · unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simpa using hk

private def isPrime1000 (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
          p == 17 || p == 19 || p == 23 || p == 29 || p == 31 then true
  else decide (p % 2 != 0) && decide (p % 3 != 0) && decide (p % 5 != 0) &&
       decide (p % 7 != 0) && decide (p % 11 != 0) && decide (p % 13 != 0) &&
       decide (p % 17 != 0) && decide (p % 19 != 0) && decide (p % 23 != 0) &&
       decide (p % 29 != 0) && decide (p % 31 != 0)

private theorem isPrime1000_of_prime (p : ℕ) (hp : p.Prime) : isPrime1000 p = true := by
  unfold isPrime1000
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte]
  split_ifs with hsmall
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsmall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, h31⟩ := hsmall
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne h0
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h
      · have := hq.two_le; omega
      · exact hne h.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) h2, hnd 3 (by norm_num) h3⟩,
      hnd 5 (by norm_num) h5⟩, hnd 7 (by norm_num) h7⟩, hnd 11 (by norm_num) h11⟩,
      hnd 13 (by norm_num) h13⟩, hnd 17 (by norm_num) h17⟩, hnd 19 (by norm_num) h19⟩,
      hnd 23 (by norm_num) h23⟩, hnd 29 (by norm_num) h29⟩, hnd 31 (by norm_num) h31⟩

private def nonSqfTree : ℕ → ℕ → ℕ
  | 0, p => if p ≤ 1000 && isPrime1000 p then mulMask (p * p) else 0
  | d + 1, p => nonSqfTree d p ||| nonSqfTree d (p + 2 ^ d)

private theorem nonSqfTree_testBit (d i p k : ℕ)
    (hi : i ≤ p) (hlt : p < i + 2 ^ d) (hp : p.Prime) (hp1000 : p ≤ 1000)
    (hk : k < N) (hdvd : p * p ∣ k) :
    (nonSqfTree d i).testBit k = true := by
  induction d generalizing i with
  | zero =>
    have hpeq : p = i := by omega
    subst hpeq
    unfold nonSqfTree
    have hc : (decide (p ≤ 1000) && isPrime1000 p) = true := by
      simp [hp1000, isPrime1000_of_prime p hp]
    simp only [hc, ↓reduceIte]
    have hpp : 1 ≤ p * p := by have := hp.two_le; nlinarith
    exact mulMask_testBit (p * p) k hpp hk hdvd
  | succ d ih =>
    unfold nonSqfTree
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hmid : p < i + 2 ^ d
    · exact Or.inl (ih i hi hmid)
    · exact Or.inr (ih (i + 2 ^ d) (by omega) (by rw [Nat.pow_succ] at hlt; omega))

private def nonSqf : ℕ := nonSqfTree 10 0 ||| 1
private def sqfMask : ℕ := allMask ^^^ nonSqf

private theorem sqfMask_sound (k : ℕ) (hk : k < N) (h : sqfMask.testBit k = true) :
    Squarefree k := by
  unfold sqfMask at h
  rw [Nat.testBit_xor] at h
  have hall : allMask.testBit k = true := by
    unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simpa using hk
  rw [hall] at h
  have hnot : nonSqf.testBit k = false := by
    cases hb : nonSqf.testBit k
    · rfl
    · simp [hb] at h
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : nonSqf.testBit 0 = true := by
      unfold nonSqf
      rw [Nat.testBit_or]
      simp
    rw [this] at hnot
    exact Bool.noConfusion hnot
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hk1000 : k < 1000001 := hk
  have hp_le : p ≤ 1000 := by
    have hle : p * p ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hpp
    nlinarith
  have ht : (nonSqfTree 10 0).testBit k = true :=
    nonSqfTree_testBit 10 0 p k (Nat.zero_le _) (by omega) hp hp_le hk hpp
  have ht2 : nonSqf.testBit k = true := by
    unfold nonSqf
    rw [Nat.testBit_or, ht]
    rfl
  rw [ht2] at hnot
  exact Bool.noConfusion hnot

private def shiftPow2 : ℕ → ℕ → ℕ
  | 0, l => if l < 20 then (sqfMask <<< (2 ^ l)) &&& allMask else 0
  | d + 1, l => shiftPow2 d l ||| shiftPow2 d (l + 2 ^ d)

private theorem shiftPow2_sound (d l n : ℕ) (h : (shiftPow2 d l).testBit n = true) :
    ∃ j, 2 ^ j ≤ n ∧ sqfMask.testBit (n - 2 ^ j) = true := by
  induction d generalizing l with
  | zero =>
    unfold shiftPow2 at h
    split_ifs at h with hl
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      have hs := h.1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨l, hs.1, hs.2⟩
    · simp at h
  | succ d ih =>
    unfold shiftPow2 at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih l h1
    · exact ih (l + 2 ^ d) h2

private def covered : ℕ := shiftPow2 5 0
private def targetMask : ℕ := ((mulMask 8) <<< 1) &&& (allMask ^^^ 2)

private theorem all_ok : (covered &&& targetMask) == targetMask := by decide

end Erdos11H1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1.H1 := by
  intro n hmod hn1 hnN
  have hn_lt : n < Erdos11H1.N := by unfold Erdos11H1.N; omega
  have htm : Erdos11H1.targetMask.testBit n = true := by
    unfold Erdos11H1.targetMask
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, Erdos11H1.mulMask_testBit 8 (n - 1) (by omega) (by omega) ⟨n / 8, by omega⟩⟩
    · rw [Nat.testBit_xor]
      have hall : Erdos11H1.allMask.testBit n = true := by
        unfold Erdos11H1.allMask
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hn_lt
      have h2 : (2 : ℕ).testBit n = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hgt : 2 < 2 ^ n := by
          have hn2 : 2 ≤ n := by omega
          calc 2 < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
        rw [Nat.div_eq_of_lt hgt]
        simp
      rw [hall, h2]
      rfl
  have heq : Erdos11H1.covered &&& Erdos11H1.targetMask = Erdos11H1.targetMask :=
    beq_iff_eq.mp Erdos11H1.all_ok
  rw [← heq, Nat.testBit_and, Bool.and_eq_true] at htm
  obtain ⟨l, hle, hsqf⟩ := Erdos11H1.shiftPow2_sound 5 0 n htm.1
  have hsub_lt : n - 2 ^ l < Erdos11H1.N := by
    have := Nat.sub_le n (2 ^ l)
    omega
  refine ⟨n - 2 ^ l, l, Erdos11H1.sqfMask_sound (n - 2 ^ l) hsub_lt hsqf, by omega⟩
