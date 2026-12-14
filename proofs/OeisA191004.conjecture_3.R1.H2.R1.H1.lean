import OMAReductions.R_OeisA191004_conjecture_3_R1_H2_R1

namespace A191004H1

private def N : ℕ := 2000002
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

private def isPrime1420 (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
          p == 17 || p == 19 || p == 23 || p == 29 || p == 31 || p == 37 then true
  else decide (p % 2 != 0) && decide (p % 3 != 0) && decide (p % 5 != 0) &&
       decide (p % 7 != 0) && decide (p % 11 != 0) && decide (p % 13 != 0) &&
       decide (p % 17 != 0) && decide (p % 19 != 0) && decide (p % 23 != 0) &&
       decide (p % 29 != 0) && decide (p % 31 != 0) && decide (p % 37 != 0)

private theorem isPrime1420_of_prime (p : ℕ) (hp : p.Prime) : isPrime1420 p = true := by
  unfold isPrime1420
  have hp2 : ¬ p < 2 := by have := hp.two_le; omega
  simp only [hp2, ↓reduceIte]
  split_ifs with hsmall
  · rfl
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hsmall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩, h31⟩, h37⟩ := hsmall
    have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := by
      intro q hq hne h0
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h
      · have := hq.two_le; omega
      · exact hne h.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnd 2 (by norm_num) h2, hnd 3 (by norm_num) h3⟩,
      hnd 5 (by norm_num) h5⟩, hnd 7 (by norm_num) h7⟩, hnd 11 (by norm_num) h11⟩,
      hnd 13 (by norm_num) h13⟩, hnd 17 (by norm_num) h17⟩, hnd 19 (by norm_num) h19⟩,
      hnd 23 (by norm_num) h23⟩, hnd 29 (by norm_num) h29⟩, hnd 31 (by norm_num) h31⟩,
      hnd 37 (by norm_num) h37⟩

private def compTree : ℕ → ℕ → ℕ
  | 0, p => if p ≤ 1415 && isPrime1420 p then properMulMask p else 0
  | d + 1, p => compTree d p ||| compTree d (p + 2 ^ d)

private theorem compTree_testBit (d i p k : ℕ)
    (hi : i ≤ p) (hlt : p < i + 2 ^ d) (hp : p.Prime) (hp1415 : p ≤ 1415)
    (hk : k < N) (hge : 2 * p ≤ k) (hdvd : p ∣ k) :
    (compTree d i).testBit k = true := by
  induction d generalizing i with
  | zero =>
    have hpeq : p = i := by omega
    subst hpeq
    unfold compTree
    have hc : (decide (p ≤ 1415) && isPrime1420 p) = true := by
      simp [hp1415, isPrime1420_of_prime p hp]
    simp only [hc, ↓reduceIte]
    exact properMulMask_testBit p k (by have := hp.two_le; omega) hk hge hdvd
  | succ d ih =>
    unfold compTree
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hmid : p < i + 2 ^ d
    · exact Or.inl (ih i hi hmid)
    · exact Or.inr (ih (i + 2 ^ d) (by omega) (by rw [Nat.pow_succ] at hlt; omega))

private def compMask : ℕ := compTree 11 0 ||| 3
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
  have hkN : k < 2000002 := hk
  have hp2 : 2 ≤ p := hp.two_le
  have hp1415 : p ≤ 1415 := by nlinarith
  have hge : 2 * p ≤ k := by nlinarith
  have ht : (compTree 11 0).testBit k = true :=
    compTree_testBit 11 0 p k (Nat.zero_le _) (by omega) hp hp1415 hk hge hdvd
  have ht2 : compMask.testBit k = true := by
    unfold compMask
    rw [Nat.testBit_or, ht]
    rfl
  rw [ht2] at hnot
  exact Bool.noConfusion hnot

private def qShiftTree : ℕ → ℕ → ℕ
  | 0, s =>
    if 2 ≤ s && s ≤ 707 then
      let q := 2 * s * s - 1
      if primeMask.testBit q then
        ((primeMask <<< q) &&& allMask) &&& (allMask ^^^ ((1 <<< (2 * q)) - 1))
      else 0
    else 0
  | d + 1, s => qShiftTree d s ||| qShiftTree d (s + 2 ^ d)

private theorem qShiftTree_sound (d i m : ℕ) (hmN : m < N) (h : (qShiftTree d i).testBit m = true) :
    ∃ q s : ℕ, q.Prime ∧ q ≤ m / 2 ∧ q + 1 = 2 * s ^ 2 ∧ (m - q).Prime := by
  induction d generalizing i with
  | zero =>
    unfold qShiftTree at h
    dsimp only at h
    split_ifs at h with hs hqbit
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      set q := 2 * i * i - 1
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h1
      have hsh := h1.1
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsh
      rw [Nat.testBit_xor] at h2
      have hall : allMask.testBit m = true := by
        unfold allMask
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hmN
      rw [hall] at h2
      have hnotlt : ((1 <<< (2 * q)) - 1).testBit m = false := by
        cases hb : ((1 <<< (2 * q)) - 1).testBit m
        · rfl
        · rw [hb] at h2; simp at h2
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at hnotlt
      have hqN : q < N := by
        have hle : q ≤ 2 * i * i := Nat.sub_le _ _
        have h2i : 2 * i * i ≤ 2 * 707 * 707 := by nlinarith
        unfold N; omega
      have hqpr : q.Prime := primeMask_sound q hqN hqbit
      have hmqpr : (m - q).Prime := primeMask_sound (m - q) (by omega) hsh.2
      have hqeq : q + 1 = 2 * i ^ 2 := by
        have : 2 ≤ 2 * i * i := by nlinarith
        have hsq : i ^ 2 = i * i := sq i
        have hassoc : 2 * i * i = 2 * (i * i) := by ring
        rw [hsq]; omega
      exact ⟨q, i, hqpr, by omega, hqeq, hmqpr⟩
    · simp at h
    · simp at h
  | succ d ih =>
    unfold qShiftTree at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih i h1
    · exact ih (i + 2 ^ d) h2

private inductive DTree
  | empty
  | leaf (m : ℕ)
  | node (l r : DTree)

private def dTreeValid : DTree → Bool
  | .empty => true
  | .leaf m => decide (m < N) && primeMask.testBit (m / 2)
  | .node l r => dTreeValid l && dTreeValid r

private def dTreeMask : DTree → ℕ
  | .empty => 0
  | .leaf m => 1 <<< m
  | .node l r => dTreeMask l ||| dTreeMask r

private theorem dTreeMask_sound (t : DTree) (hv : dTreeValid t = true) (m : ℕ)
    (h : (dTreeMask t).testBit m = true) : (m / 2).Prime := by
  induction t with
  | empty => simp [dTreeMask] at h
  | leaf m0 =>
    unfold dTreeMask at h
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst m0
    unfold dTreeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact primeMask_sound (m / 2) (by omega) hv.2
  | node l r ihl ihr =>
    unfold dTreeValid at hv; rw [Bool.and_eq_true] at hv
    unfold dTreeMask at h; rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact ihl hv.1 hl
    · exact ihr hv.2 hr

private inductive WTree
  | empty
  | leaf (m z inv p : ℕ)
  | node (l r : WTree)

private def wTreeValid : WTree → Bool
  | .empty => true
  | .leaf m z inv p =>
    decide (m ≤ 2000000) && decide (p < m + 1) && decide (m ≤ 2 * p) &&
    decide ((z * inv) % (m + 1) == 1) &&
    decide ((2 * z * z + p) % (m + 1) == 0) &&
    primeMask.testBit p && primeMask.testBit (m - p)
  | .node l r => wTreeValid l && wTreeValid r

private def wTreeMask : WTree → ℕ
  | .empty => 0
  | .leaf m _ _ _ => 1 <<< m
  | .node l r => wTreeMask l ||| wTreeMask r

private theorem wTreeMask_sound (t : WTree) (hv : wTreeValid t = true) (m : ℕ) (hm0 : 0 < m)
    (h : (wTreeMask t).testBit m = true) :
    ∃ z : (ZMod (m + 1))ˣ,
      let p := (-(2 * (z : ZMod (m + 1)) ^ 2)).val
      p.Prime ∧ (m - p).Prime ∧ m ≤ 2 * p := by
  induction t with
  | empty => simp [wTreeMask] at h
  | leaf m0 z0 inv0 p0 =>
    unfold wTreeMask at h
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at h
    subst m0
    unfold wTreeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨⟨hm2M, hp_lt⟩, hm2p⟩, hinv⟩, hcong⟩, hpb⟩, hmpb⟩ := hv
    have hm1_gt : 1 < m + 1 := by omega
    have hzinv : (z0 : ZMod (m + 1)) * (inv0 : ZMod (m + 1)) = 1 := by
      have h1 : ((z0 * inv0 : ℕ) : ZMod (m + 1)) = ((1 : ℕ) : ZMod (m + 1)) := by
        rw [ZMod.natCast_eq_natCast_iff', hinv, Nat.mod_eq_of_lt hm1_gt]
      simpa [Nat.cast_mul] using h1
    let u : (ZMod (m + 1))ˣ := ⟨(z0 : ZMod (m + 1)), (inv0 : ZMod (m + 1)), hzinv, by rw [mul_comm]; exact hzinv⟩
    have hsum0 : ((2 * z0 * z0 + p0 : ℕ) : ZMod (m + 1)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hcong
    have hpeq : -(2 * (u : ZMod (m + 1)) ^ 2) = (p0 : ZMod (m + 1)) := by
      change -(2 * (z0 : ZMod (m + 1)) ^ 2) = (p0 : ZMod (m + 1))
      have hsum0' : (2 : ZMod (m + 1)) * (z0 : ZMod (m + 1)) ^ 2 + (p0 : ZMod (m + 1)) = 0 := by
        push_cast at hsum0
        linear_combination hsum0
      linear_combination -hsum0'
    have hval : (-(2 * (u : ZMod (m + 1)) ^ 2)).val = p0 := by
      rw [hpeq]
      exact ZMod.val_natCast_of_lt hp_lt
    have hpN : p0 < N := by unfold N; omega
    have hmpN : m - p0 < N := by unfold N; omega
    refine ⟨u, ?_⟩
    dsimp only
    rw [hval]
    exact ⟨primeMask_sound p0 hpN hpb, primeMask_sound (m - p0) hmpN hmpb, hm2p⟩
  | node l r ihl ihr =>
    unfold wTreeValid at hv; rw [Bool.and_eq_true] at hv
    unfold wTreeMask at h; rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hl | hr
    · exact ihl hv.1 hl
    · exact ihr hv.2 hr

private def dTree : DTree :=
  (DTree.node (DTree.node (DTree.node (DTree.node (DTree.node (DTree.leaf 100834) (DTree.leaf 102122)) (DTree.node (DTree.leaf 105346) (DTree.leaf 111646))) (DTree.node (DTree.node (DTree.leaf 113746) (DTree.leaf 115426)) (DTree.node (DTree.leaf 120886) (DTree.node (DTree.leaf 122986) (DTree.leaf 125842))))) (DTree.node (DTree.node (DTree.node (DTree.leaf 126886) (DTree.leaf 134494)) (DTree.node (DTree.leaf 139822) (DTree.node (DTree.leaf 144574) (DTree.leaf 148594)))) (DTree.node (DTree.node (DTree.leaf 178426) (DTree.leaf 192706)) (DTree.node (DTree.leaf 194302) (DTree.node (DTree.leaf 198166) (DTree.leaf 207406)))))) (DTree.node (DTree.node (DTree.node (DTree.node (DTree.leaf 247306) (DTree.leaf 261682)) (DTree.node (DTree.leaf 266878) (DTree.node (DTree.leaf 274438) (DTree.leaf 293842)))) (DTree.node (DTree.node (DTree.leaf 295102) (DTree.leaf 316606)) (DTree.node (DTree.leaf 322906) (DTree.node (DTree.leaf 326962) (DTree.leaf 349702))))) (DTree.node (DTree.node (DTree.node (DTree.leaf 355246) (DTree.leaf 369106)) (DTree.node (DTree.leaf 414886) (DTree.node (DTree.leaf 464026) (DTree.leaf 465046)))) (DTree.node (DTree.node (DTree.leaf 504346) (DTree.leaf 629086)) (DTree.node (DTree.leaf 767446) (DTree.node (DTree.leaf 828166) (DTree.leaf 871186)))))))

private def wTree : WTree :=
  (WTree.node (WTree.node (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 101146 452 61091 97127) (WTree.node (WTree.leaf 102226 722 19964 81929) (WTree.leaf 103822 464 43185 88523))) (WTree.node (WTree.node (WTree.leaf 103846 457 12498 101537) (WTree.leaf 105892 464 33548 98873)) (WTree.node (WTree.leaf 110104 478 64727 93557) (WTree.leaf 110302 484 92299 83003)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 111076 487 21668 81047) (WTree.leaf 111436 488 68278 80897)) (WTree.node (WTree.leaf 113872 494 9451 81293) (WTree.leaf 116266 491 103480 99173))) (WTree.node (WTree.node (WTree.leaf 116770 484 34018 115343) (WTree.leaf 120256 494 46983 113213)) (WTree.node (WTree.leaf 121672 509 82948 90203) (WTree.leaf 123556 503 58708 111767))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 124396 521 86672 79103) (WTree.leaf 127396 511 37895 114743)) (WTree.node (WTree.leaf 127846 506 36636 127163) (WTree.leaf 130696 512 18124 129197))) (WTree.node (WTree.node (WTree.leaf 131566 523 89053 110777) (WTree.leaf 132292 521 77446 118583)) (WTree.node (WTree.leaf 132352 541 7584 76403) (WTree.leaf 134746 532 58002 107687)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 136832 373 120325 132241) (WTree.leaf 138232 660 46706 96431)) (WTree.node (WTree.leaf 138694 548 127812 92867) (WTree.leaf 138904 532 70758 128477))) (WTree.node (WTree.node (WTree.leaf 148396 566 57943 101273) (WTree.leaf 150118 563 34930 116657)) (WTree.node (WTree.leaf 154120 557 17432 150107) (WTree.leaf 157312 581 21661 111443)))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 159322 895 73520 150503) (WTree.node (WTree.leaf 161512 599 71454 89963) (WTree.leaf 162172 599 25991 93263))) (WTree.node (WTree.node (WTree.leaf 162886 601 91607 92033) (WTree.leaf 165952 914 36132 154691)) (WTree.node (WTree.leaf 166132 586 124458 143873) (WTree.leaf 166876 596 55719 123953)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 167926 581 102606 164513) (WTree.leaf 172006 599 78681 142433)) (WTree.node (WTree.leaf 177712 629 25993 97283) (WTree.leaf 185356 616 106821 167873))) (WTree.node (WTree.node (WTree.leaf 187246 614 81425 182243) (WTree.leaf 191146 628 143969 166967)) (WTree.node (WTree.leaf 191614 628 171172 169307) (WTree.leaf 191806 643 188824 132137))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 194512 629 37109 181283) (WTree.leaf 195436 626 1561 193433)) (WTree.node (WTree.leaf 196762 783 40207 151163) (WTree.leaf 199216 634 196389 192173))) (WTree.node (WTree.node (WTree.leaf 200056 644 118978 170813) (WTree.leaf 202336 649 139360 169283)) (WTree.node (WTree.leaf 202786 641 167671 192173) (WTree.leaf 202996 658 126796 149057)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 207082 804 126980 156749) (WTree.leaf 207322 676 143838 122663)) (WTree.node (WTree.leaf 208132 646 106644 206033) (WTree.leaf 208306 668 133778 149087))) (WTree.node (WTree.node (WTree.leaf 218956 673 114196 188927) (WTree.leaf 221686 682 41932 178187)) (WTree.node (WTree.leaf 222202 686 14576 169823) (WTree.leaf 225046 673 171544 219377))))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 231082 719 64279 121493) (WTree.node (WTree.leaf 239116 692 96407 237857) (WTree.leaf 239452 701 200512 214463))) (WTree.node (WTree.node (WTree.leaf 243946 709 47826 214373) (WTree.leaf 244966 742 139651 123707)) (WTree.node (WTree.leaf 246004 713 209087 213287) (WTree.leaf 247096 703 16520 247067)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 248968 722 187244 202277) (WTree.leaf 263056 733 242601 240707)) (WTree.node (WTree.leaf 265282 746 127663 213383) (WTree.leaf 268156 737 60399 254447))) (WTree.node (WTree.node (WTree.leaf 270964 737 220228 268487) (WTree.leaf 273136 743 85654 261587)) (WTree.node (WTree.leaf 274876 746 63008 261353) (WTree.leaf 276736 782 97318 160637))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 280780 758 104089 254777) (WTree.leaf 285862 766 90685 255803)) (WTree.node (WTree.leaf 286912 761 161365 276323) (WTree.leaf 288352 796 35863 174533))) (WTree.node (WTree.node (WTree.leaf 295984 776 213216 275573) (WTree.leaf 298000 796 25083 222773)) (WTree.node (WTree.leaf 306862 809 283725 225353) (WTree.leaf 312922 809 138862 255653)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 319012 809 199531 286103) (WTree.leaf 327412 996 93030 307859)) (WTree.node (WTree.leaf 329752 829 76770 274283) (WTree.leaf 332692 1413 84998 331871))) (WTree.node (WTree.node (WTree.leaf 347266 842 254470 318407) (WTree.leaf 352786 841 42368 349373)) (WTree.node (WTree.leaf 356506 854 276773 323903) (WTree.leaf 358816 853 246082 338867)))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 368476 883 234106 283007) (WTree.leaf 405604 901 41866 404423)) (WTree.node (WTree.leaf 433912 1143 166656 424493) (WTree.leaf 437116 949 379541 384383))) (WTree.node (WTree.node (WTree.leaf 449872 989 276565 293123) (WTree.leaf 456772 976 91261 378713)) (WTree.node (WTree.leaf 480196 992 55668 432857) (WTree.leaf 500356 1037 55488 351047)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 503632 1004 41635 502133) (WTree.leaf 509932 1272 315501 333563)) (WTree.node (WTree.leaf 532696 1033 146453 529307) (WTree.leaf 538672 1039 38884 534323))) (WTree.node (WTree.node (WTree.leaf 546472 1046 171883 544133) (WTree.leaf 576082 1084 553231 530303)) (WTree.node (WTree.leaf 598132 1121 150467 477383) (WTree.leaf 610396 1129 571470 502703))))) (WTree.node (WTree.node (WTree.node (WTree.node (WTree.leaf 616906 1136 41815 503543) (WTree.leaf 641476 1136 245636 626393)) (WTree.node (WTree.leaf 678016 1178 551968 614717) (WTree.leaf 700486 1204 2909 603203))) (WTree.node (WTree.node (WTree.leaf 706102 1488 307971 514433) (WTree.leaf 708676 1193 242958 696887)) (WTree.node (WTree.leaf 781012 1256 121256 749993) (WTree.leaf 801496 1276 94848 751133)))) (WTree.node (WTree.node (WTree.node (WTree.leaf 917596 1361 424751 883343) (WTree.leaf 1077070 1481 1057435 998633)) (WTree.node (WTree.leaf 1089082 1481 701543 1058693) (WTree.leaf 1097776 1517 14473 886307))) (WTree.node (WTree.node (WTree.leaf 1147156 1516 577362 1139273) (WTree.leaf 1261816 1613 237813 1105547)) (WTree.node (WTree.leaf 1432672 1711 1212455 1308323) (WTree.leaf 1651336 1834 582560 1529573))))))))

private theorem dTree_ok : dTreeValid dTree = true := by decide
private theorem wTree_ok : wTreeValid wTree = true := by decide

private def evenHiMask : ℕ := (mulMask 2) &&& (allMask ^^^ ((1 <<< 100002) - 1))
private def qCovMask : ℕ := qShiftTree 10 0
private def mPlus1Mask : ℕ := primeMask >>> 1
private def dMask : ℕ := dTreeMask dTree
private def wMask : ℕ := wTreeMask wTree

private theorem all_even_covered :
    ((((evenHiMask &&& (allMask ^^^ qCovMask)) &&& (allMask ^^^ mPlus1Mask)) &&&
      (allMask ^^^ dMask)) &&& (allMask ^^^ wMask)) == 0 := by
  decide

end A191004H1

theorem OMA.solution : OMA.R_OeisA191004_conjecture_3_R1_H2_R1.H1 := by
  intro m hlo hhi heven hpow hdiag hsmall _hnorm
  have hmN : m < A191004H1.N := by unfold A191004H1.N; omega
  have hall : A191004H1.allMask.testBit m = true := by
    unfold A191004H1.allMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hmN
  have hevm : A191004H1.evenHiMask.testBit m = true := by
    unfold A191004H1.evenHiMask
    rw [Nat.testBit_and, Bool.and_eq_true]
    obtain ⟨k, rfl⟩ := heven
    refine ⟨A191004H1.mulMask_testBit 2 (k + k) (by omega) hmN ⟨k, by omega⟩, ?_⟩
    rw [Nat.testBit_xor, hall]
    have hnotlo : ((1 <<< 100002) - 1).testBit (k + k) = false := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false (by omega)
    rw [hnotlo]; rfl
  have hqcov_f : A191004H1.qCovMask.testBit m = false := by
    cases hq : A191004H1.qCovMask.testBit m
    · rfl
    · exfalso
      obtain ⟨q, s, hqpr, hqle, hqeq, hmqpr⟩ := A191004H1.qShiftTree_sound 10 0 m hmN hq
      exact hsmall q s hqpr hqle hqeq hmqpr
  have hm1_f : A191004H1.mPlus1Mask.testBit m = false := by
    cases hp1 : A191004H1.mPlus1Mask.testBit m
    · rfl
    · exfalso
      unfold A191004H1.mPlus1Mask at hp1
      rw [Nat.testBit_shiftRight] at hp1
      have hpr : (m + 1).Prime := A191004H1.primeMask_sound (m + 1) (by unfold A191004H1.N; omega) (by simpa [add_comm] using hp1)
      exact hpow ⟨m + 1, 0, hpr, by simp⟩
  have hd_f : A191004H1.dMask.testBit m = false := by
    cases hd : A191004H1.dMask.testBit m
    · rfl
    · exfalso
      exact hdiag (A191004H1.dTreeMask_sound A191004H1.dTree A191004H1.dTree_ok m hd)
  have hzero := beq_iff_eq.mp A191004H1.all_even_covered
  have hbit0 : (((((A191004H1.evenHiMask &&& (A191004H1.allMask ^^^ A191004H1.qCovMask)) &&&
      (A191004H1.allMask ^^^ A191004H1.mPlus1Mask)) &&&
      (A191004H1.allMask ^^^ A191004H1.dMask)) &&&
      (A191004H1.allMask ^^^ A191004H1.wMask))).testBit m = false := by
    rw [hzero]; simp
  simp only [Nat.testBit_and, Nat.testBit_xor, hevm, hall, hqcov_f, hm1_f, hd_f,
    Bool.and_true, Bool.true_and, Bool.xor_false] at hbit0
  have hw : A191004H1.wMask.testBit m = true := by
    cases hwb : A191004H1.wMask.testBit m
    · rw [hwb] at hbit0; simp at hbit0
    · rfl
  exact A191004H1.wTreeMask_sound A191004H1.wTree A191004H1.wTree_ok m (by omega) hw
