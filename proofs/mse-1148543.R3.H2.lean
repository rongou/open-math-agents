import OMAReductions.R_mse_1148543_R3

namespace MSE1148543H2

private def N : ℕ := 240001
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
    exact decide_eq_true hk

private def properMulMask (d : ℕ) : ℕ :=
  ((mulMask d) <<< (2 * d)) &&& allMask

private theorem properMulMask_testBit (d k : ℕ) (hd : 1 ≤ d) (hk : k < N)
    (hge : 2 * d ≤ k) (hdvd : d ∣ k) :
    (properMulMask d).testBit k = true := by
  unfold properMulMask
  rw [Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hge, ?_⟩
    have hdvd' : d ∣ k - 2 * d := by
      rcases hdvd with ⟨r, rfl⟩
      refine ⟨r - 2, ?_⟩
      have hr2 : 2 ≤ r := by nlinarith
      rw [Nat.mul_sub_left_distrib]
      ring_nf
    exact mulMask_testBit d (k - 2 * d) hd (by omega) hdvd'
  · unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk

private def isPrime500 (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
          p == 13 || p == 17 || p == 19 || p == 23 then true
  else decide (p % 2 != 0) && decide (p % 3 != 0) && decide (p % 5 != 0) &&
       decide (p % 7 != 0) && decide (p % 11 != 0) && decide (p % 13 != 0) &&
       decide (p % 17 != 0) && decide (p % 19 != 0) && decide (p % 23 != 0)

private theorem isPrime500_of_prime (p : ℕ) (hp : p.Prime) : isPrime500 p = true := by
  unfold isPrime500
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte]
  split_ifs with hsmall
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsmall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩ := hsmall
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne h0
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h
      · have := hq.two_le; omega
      · exact hne h.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) h2, hnd 3 (by norm_num) h3⟩,
      hnd 5 (by norm_num) h5⟩, hnd 7 (by norm_num) h7⟩, hnd 11 (by norm_num) h11⟩,
      hnd 13 (by norm_num) h13⟩, hnd 17 (by norm_num) h17⟩, hnd 19 (by norm_num) h19⟩,
      hnd 23 (by norm_num) h23⟩

private def compTree : ℕ → ℕ → ℕ
  | 0, p => if p ≤ 490 && isPrime500 p then properMulMask p else 0
  | d + 1, p => compTree d p ||| compTree d (p + 2 ^ d)

private theorem compTree_testBit (d i p k : ℕ)
    (hi : i ≤ p) (hlt : p < i + 2 ^ d) (hp : p.Prime) (hp490 : p ≤ 490)
    (hk : k < N) (hge : 2 * p ≤ k) (hdvd : p ∣ k) :
    (compTree d i).testBit k = true := by
  induction d generalizing i with
  | zero =>
    have hpeq : p = i := by omega
    subst hpeq
    unfold compTree
    have hc : (decide (p ≤ 490) && isPrime500 p) = true := by
      simp [hp490, isPrime500_of_prime p hp]
    simp only [hc, ↓reduceIte]
    exact properMulMask_testBit p k (by have := hp.two_le; omega) hk hge hdvd
  | succ d ih =>
    unfold compTree
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hmid : p < i + 2 ^ d
    · exact Or.inl (ih i hi hmid)
    · exact Or.inr (ih (i + 2 ^ d) (by omega) (by rw [Nat.pow_succ] at hlt; omega))

private def compMask : ℕ := compTree 9 0 ||| 3
private def primeMask : ℕ := allMask ^^^ compMask

private theorem primeMask_sound (k : ℕ) (hk : k < N) (h : primeMask.testBit k = true) :
    k.Prime := by
  unfold primeMask at h
  rw [Nat.testBit_xor] at h
  have hall : allMask.testBit k = true := by
    unfold allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hk
  rw [hall] at h
  have hnot : compMask.testBit k = false := by
    cases hb : compMask.testBit k
    · rfl
    · simp [hb] at h
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · have : compMask.testBit 0 = true := by unfold compMask; rw [Nat.testBit_or]; simp
      rw [this] at hnot; exact Bool.noConfusion hnot
    · have : compMask.testBit 1 = true := by unfold compMask; rw [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (by decide)
      rw [this] at hnot; exact Bool.noConfusion hnot
  by_contra hnp
  set p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ k := Nat.minFac_dvd k
  have hsq : p * p ≤ k := by have h1 := Nat.minFac_sq_le_self (by omega) hnp; nlinarith
  have hkN : k < 240001 := hk
  have hp2 : 2 ≤ p := hp.two_le
  have hp490 : p ≤ 490 := by nlinarith
  have hge : 2 * p ≤ k := by nlinarith
  have ht : (compTree 9 0).testBit k = true :=
    compTree_testBit 9 0 p k (Nat.zero_le _) (by omega) hp hp490 hk hge hdvd
  have ht2 : compMask.testBit k = true := by
    unfold compMask
    rw [Nat.testBit_or, ht]
    rfl
  rw [ht2] at hnot
  exact Bool.noConfusion hnot

private def unionTree : ℕ → ℕ → ℕ
  | 0, q => if 3 ≤ q && q ≤ 383 && primeMask.testBit q then (primeMask <<< q) &&& allMask else 0
  | d + 1, q => unionTree d q ||| unionTree d (q + 2 ^ d)

private theorem unionTree_sound (d i n : ℕ) (h : (unionTree d i).testBit n = true) :
    ∃ q, 3 ≤ q ∧ q ≤ 383 ∧ primeMask.testBit q = true ∧ q ≤ n ∧ primeMask.testBit (n - q) = true := by
  induction d generalizing i with
  | zero =>
    unfold unionTree at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      have hs := h.1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨i, hc.1.1, hc.1.2, hc.2, hs.1, hs.2⟩
    · simp at h
  | succ d ih =>
    unfold unionTree at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih i h1
    · exact ih (i + 2 ^ d) h2

private def covered : ℕ := unionTree 9 0
private def targetMask : ℕ := (mulMask 2) &&& (allMask ^^^ ((1 <<< 20002) - 1))

private theorem all_covered : (covered &&& targetMask) == targetMask := by decide

end MSE1148543H2

theorem OMA.solution : OMA.R_mse_1148543_R3.H2 := by
  intro p _ _ _ hp_lo hp_hi
  set n := 2 * p + 2
  have hn_lt : n < MSE1148543H2.N := by unfold MSE1148543H2.N; omega
  have htm : MSE1148543H2.targetMask.testBit n = true := by
    unfold MSE1148543H2.targetMask
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨MSE1148543H2.mulMask_testBit 2 n (by omega) hn_lt ⟨p + 1, by omega⟩, ?_⟩
    rw [Nat.testBit_xor]
    have hall : MSE1148543H2.allMask.testBit n = true := by
      unfold MSE1148543H2.allMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hn_lt
    have hlo : ((1 <<< 20002) - 1).testBit n = false := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false (by omega)
    rw [hall, hlo]
    rfl
  have heq : MSE1148543H2.covered &&& MSE1148543H2.targetMask = MSE1148543H2.targetMask :=
    beq_iff_eq.mp MSE1148543H2.all_covered
  rw [← heq, Nat.testBit_and, Bool.and_eq_true] at htm
  obtain ⟨q, hq3, hq383, hqbit, hqle, hrbit⟩ := MSE1148543H2.unionTree_sound 9 0 n htm.1
  have hq_lt : q < MSE1148543H2.N := by unfold MSE1148543H2.N; omega
  have hr_lt : n - q < MSE1148543H2.N := by unfold MSE1148543H2.N; omega
  have hqpr : q.Prime := MSE1148543H2.primeMask_sound q hq_lt hqbit
  have hrpr : (n - q).Prime := MSE1148543H2.primeMask_sound (n - q) hr_lt hrbit
  refine ⟨q, n - q, hqpr, hrpr, by omega, by omega, by omega⟩
