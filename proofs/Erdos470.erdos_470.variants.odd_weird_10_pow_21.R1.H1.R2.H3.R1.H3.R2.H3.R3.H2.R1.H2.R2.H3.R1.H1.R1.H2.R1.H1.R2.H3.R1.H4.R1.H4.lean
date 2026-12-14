import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1
import Mathlib

/-!
Every abundant `n = 3·5·7·11·1181^e1·q^e2·p3^e3·p4^e4 < 10^21` (primes `1261 ≤ q < p3 < p4`) is
pseudoperfect: the excess `R = σ(n) - 2n` is a sum of distinct divisors of `n`.
Abundancy forces `q ≤ 1711`; for every such `q` a kernel-checked bitmask certificate shows that the
divisors of `1155·1181·q` reach every value in `[4800, 3100000]`, then the prime powers of `p3`, `p4`
(and a second `1181` or `q`) stretch that range past `R`.
-/

namespace ProofErdos470H4

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R2.H3.R1.H4.R1.H3.lean
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x

private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

private def D1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

private lemma D1155_nodup : D1155.Nodup := by decide

private lemma D1155_subset_divisors : D1155.toFinset ⊆ (1155 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  simp only [D1155, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def mask1155 : ℕ := subsetMask D1155
private def isSum1155 (x : ℕ) : Bool := mask1155.testBit x

private lemma isSum1155_sound (x : ℕ) (h : isSum1155 x = true) :
    isSubsetSum (1155 : ℕ).divisors x :=
  isSubsetSum_mono D1155_subset_divisors (subsetMask_sound D1155 D1155_nodup x h)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

private def inI (n : ℕ) : Bool :=
  n == 0 || n == 1 || (3 ≤ n && n ≤ 1146) || (1158 ≤ n && n ≤ 2301)

private lemma inI_ok : allPow2 (fun x => !inI x || isSum1155 x) 12 0 = true := by decide

private lemma inI_subsetSum (x : ℕ) (h : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1158 ≤ x ∧ x ≤ 2301)) :
    isSubsetSum (1155 : ℕ).divisors x := by
  have hall := allPow2_sound _ 12 0 inI_ok x (by omega) (by omega)
  have hin : inI x = true := by
    unfold inI
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp only [hin, Bool.not_true, Bool.false_or] at hall
  exact isSum1155_sound x hall

-- Source: https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R2.H3.R1.H4.R1.H3.lean
private lemma prop_prime_pow (A p e U : ℕ) (hA : 0 < A) (hp : p.Prime) (hndvd : ¬ p ∣ A)
    (hU : 4800 ≤ U) (hstep : 6 * p ≤ U - 4800 + 1)
    (hcov : ∀ x, 4800 ≤ x → x ≤ U → isSubsetSum A.divisors x)
    (hgap : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum A.divisors b') :
    ∀ x, 4800 ≤ x → x ≤ U * p ^ e → isSubsetSum (A * p ^ e).divisors x := by
  induction e with
  | zero => simpa using hcov
  | succ k ih =>
    intro x hx1 hx2
    have hdisj : Disjoint A.divisors ((A * p ^ k).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : A.divisors ∪ (A * p ^ k).divisors.image (p * ·) ⊆ (A * p ^ (k + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        rcases hy.1 with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        calc A * p ^ (k + 1) = (A * p ^ k) * p := by ring
          _ = (y * c) * p := by rw [hc]
          _ = p * y * c := by ring
    by_cases hxU : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hx1 hxU)
    · have hp_pos : 0 < p := hp.pos
      set Uk : ℕ := U * p ^ k
      have hUk_ge : 4800 ≤ Uk := le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hp_pos k))
      have hgap_k : ∀ b, b ≤ Uk → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (A * p ^ k).divisors b' := by
        intro b hb
        by_cases hb4 : b < 4800
        · rcases hgap b hb4 with ⟨b', hb1, hb2, hb3⟩
          refine ⟨b', hb1, hb2, isSubsetSum_mono ?_ hb3⟩
          intro z hz
          rw [Nat.mem_divisors] at hz ⊢
          exact ⟨dvd_trans hz.1 (dvd_mul_right A _), Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        · exact ⟨b, le_rfl, by omega, ih b (by omega) hb⟩
      have hx_le : x ≤ Uk * p := by
        have : U * p ^ (k + 1) = Uk * p := by dsimp [Uk]; rw [pow_succ, mul_assoc]
        omega
      set b0 : ℕ := (x - 4800) / p
      have hb0_le : b0 ≤ Uk := by
        have hlt : x - 4800 < p * (Uk + 1) := by
          have : p * (Uk + 1) = Uk * p + p := by ring
          omega
        have := Nat.div_lt_of_lt_mul hlt
        omega
      rcases hgap_k b0 hb0_le with ⟨b, hble, hbgap, hb_sum⟩
      set a : ℕ := x - p * b
      have hrem : (x - 4800) = p * b0 + (x - 4800) % p := (Nat.div_add_mod (x - 4800) p).symm
      have hmod : (x - 4800) % p < p := Nat.mod_lt _ hp_pos
      have hpb : p * b ≤ p * b0 := Nat.mul_le_mul_left p hble
      have ha1 : 4800 ≤ a := by omega
      have ha2 : a ≤ U := by
        have hdiff : p * b0 - p * b = p * (b0 - b) := (Nat.mul_sub_left_distrib p b0 b).symm
        have hdiff_le : p * (b0 - b) ≤ 5 * p := by
          have := Nat.mul_le_mul_left p hbgap; linarith
        omega
      have hxeq : a + p * b = x := by omega
      rw [← hxeq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov a ha1 ha2) (isSubsetSum_image_mul hp_pos hb_sum))

private lemma sigma_prime_pow_bound (p e : ℕ) (hp : p.Prime) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ e) < p * p ^ e := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 2) - p ^ (k + 1) := by
        rw [Nat.sub_mul, one_mul, show p * p ^ (k + 1) = p ^ (k + 2) by ring]
      have hle : p ^ (k + 1) ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      rw [hmul]
      change (p - 1) * ∑ i ∈ Finset.range (k + 1), p ^ i + (p ^ (k + 2) - p ^ (k + 1)) + 1 = p ^ (k + 2)
      omega
  have : p ^ (e + 1) = p * p ^ e := by ring
  omega

private lemma sigma_1155 : ArithmeticFunction.sigma 1 1155 = 2304 := by
  have h1 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by norm_num
  rw [h1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide),
    show ArithmeticFunction.sigma 1 3 = 4 by decide,
    show ArithmeticFunction.sigma 1 5 = 6 by decide,
    show ArithmeticFunction.sigma 1 7 = 8 by decide,
    show ArithmeticFunction.sigma 1 11 = 12 by decide]
  rfl

private lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]

private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega

-- Kernel-checked covering certificate for every `q ∈ [1261, 1711]`

/-- Subset-sum bitmask of a list, truncated by `M` (bits above `log₂ M` dropped). -/
private def tmask (M : ℕ) : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := tmask M ds; (m ||| (m <<< d)) &&& M

private lemma tmask_sound (M : ℕ) (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (tmask M l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [tmask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [tmask, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

private def Lq (q : ℕ) : List ℕ :=
  D1155 ++ D1155.map (1181 * ·) ++ D1155.map (q * ·) ++ [1181 * q]

private def gapM (ml : ℕ) : ℕ :=
  ml ||| (ml <<< 1) ||| (ml <<< 2) ||| (ml <<< 3) ||| (ml <<< 4) ||| (ml <<< 5)

private def p3mask : ℕ → ℕ
  | 0 => 0
  | k + 1 => p3mask k ||| (if k % 3 = 0 ∧ k % 9 ≠ 0 then 2 ^ k else 0)

private def bigM (q : ℕ) : ℕ := tmask (2 ^ 3100001 - 1) (Lq q)

private def lowM (q : ℕ) : ℕ := bigM q &&& (2 ^ 4800 - 1)

private def goodQ (q : ℕ) : Bool :=
  decide (Lq q).Nodup &&
  (bigM q >>> 4800 == 2 ^ 3095201 - 1) &&
  (gapM (lowM q) &&& (2 ^ 4800 - 1) == 2 ^ 4800 - 1) &&
  (p3mask 4800 &&& lowM q == p3mask 4800)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | q, k + 1 =>
    (if q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q % 7 ≠ 0 ∧ q % 11 ≠ 0 then goodQ q else true) &&
      checkRange (q + 2) k

private lemma checkRange_sound : ∀ k q, checkRange q k = true → ∀ p, q ≤ p → p < q + 2 * k →
    p % 2 = q % 2 → p % 3 ≠ 0 → p % 5 ≠ 0 → p % 7 ≠ 0 → p % 11 ≠ 0 → goodQ p = true := by
  intro k
  induction k with
  | zero => intro q _ p h1 h2; omega
  | succ k ih =>
    intro q hc p h1 h2 h3 h4 h5 h6 h7
    simp only [checkRange, Bool.and_eq_true] at hc
    by_cases hpq : p = q
    · subst hpq
      have := hc.1
      rwa [if_pos ⟨h4, h5, h6, h7⟩] at this
    · exact ih (q + 2) hc.2 p (by omega) (by omega) (by omega) h4 h5 h6 h7

private lemma chunk1 : checkRange 1261 38 = true := by decide +kernel
private lemma chunk2 : checkRange 1337 38 = true := by decide +kernel
private lemma chunk3 : checkRange 1413 38 = true := by decide +kernel
private lemma chunk4 : checkRange 1489 38 = true := by decide +kernel
private lemma chunk5 : checkRange 1565 38 = true := by decide +kernel
private lemma chunk6 : checkRange 1641 38 = true := by decide +kernel

private lemma goodQ_of (q : ℕ) (hq : q.Prime) (h1 : 1261 ≤ q) (h2 : q ≤ 1711) : goodQ q = true := by
  have hnd : ∀ d, d ∣ q → d = 1 ∨ d = q := fun d hd => (Nat.dvd_prime hq).mp hd
  have h2' : q % 2 = 1 := by
    rcases Nat.even_or_odd q with he | ho
    · rcases hnd 2 (even_iff_two_dvd.mp he) with h | h <;> omega
    · exact Nat.odd_iff.mp ho
  have hm : ∀ d, 1 < d → d < 1261 → q % d ≠ 0 := by
    intro d hd1 hd2 h0
    rcases hnd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h3 := hm 3 (by norm_num) (by norm_num)
  have h5 := hm 5 (by norm_num) (by norm_num)
  have h7 := hm 7 (by norm_num) (by norm_num)
  have h11 := hm 11 (by norm_num) (by norm_num)
  by_cases c1 : q < 1337
  · exact checkRange_sound 38 1261 chunk1 q h1 (by omega) (by omega) h3 h5 h7 h11
  by_cases c2 : q < 1413
  · exact checkRange_sound 38 1337 chunk2 q (by omega) (by omega) (by omega) h3 h5 h7 h11
  by_cases c3 : q < 1489
  · exact checkRange_sound 38 1413 chunk3 q (by omega) (by omega) (by omega) h3 h5 h7 h11
  by_cases c4 : q < 1565
  · exact checkRange_sound 38 1489 chunk4 q (by omega) (by omega) (by omega) h3 h5 h7 h11
  by_cases c5 : q < 1641
  · exact checkRange_sound 38 1565 chunk5 q (by omega) (by omega) (by omega) h3 h5 h7 h11
  · exact checkRange_sound 38 1641 chunk6 q (by omega) (by omega) (by omega) h3 h5 h7 h11

private lemma Lq_sub (q : ℕ) (hq : 0 < q) : (Lq q).toFinset ⊆ (1155 * 1181 * q).divisors := by
  intro d hd
  rw [List.mem_toFinset] at hd
  rw [Nat.mem_divisors]
  refine ⟨?_, by positivity⟩
  have hD : ∀ a ∈ D1155, a ∣ 1155 := by decide
  simp only [Lq, List.mem_append, List.mem_map, List.mem_singleton] at hd
  rcases hd with ((ha | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | rfl
  · exact dvd_trans (hD d ha) ⟨1181 * q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left 1181 (hD a ha)) ⟨q, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left q (hD a ha)) ⟨1181, by ring⟩
  · exact ⟨1155, by ring⟩

private lemma base_facts (q : ℕ) (hq : q.Prime) (h1 : 1261 ≤ q) (h2 : q ≤ 1711) :
    (∀ x, 4800 ≤ x → x ≤ 3100000 → isSubsetSum (1155 * 1181 * q).divisors x) ∧
    (∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (1155 * 1181 * q).divisors b') ∧
    (∀ x, x < 4800 → x % 3 = 0 → x % 9 ≠ 0 → isSubsetSum (1155 * 1181 * q).divisors x) := by
  have hg := goodQ_of q hq h1 h2
  simp only [goodQ, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hnd, hbig⟩, hgap⟩, hp3⟩ := hg
  have hsub := Lq_sub q (by omega)
  have hsound : ∀ x, (bigM q).testBit x = true → isSubsetSum (1155 * 1181 * q).divisors x :=
    fun x hx => isSubsetSum_mono hsub (tmask_sound _ (Lq q) hnd x hx)
  have hlow : ∀ x, (lowM q).testBit x = true → (bigM q).testBit x = true := by
    intro x hx
    simp only [lowM, Nat.testBit_and, Bool.and_eq_true] at hx
    exact hx.1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx1 hx2
    apply hsound
    have := congrArg (fun y => y.testBit (x - 4800)) hbig
    simp only [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at this
    rw [show 4800 + (x - 4800) = x by omega] at this
    rw [this]
    simp only [decide_eq_true_eq]
    omega
  · intro b hb
    have := congrArg (fun y => y.testBit b) hgap
    simp only [gapM, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one] at this
    have hbd : decide (b < 4800) = true := by simp [hb]
    rw [hbd, Bool.and_true] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at this
    rcases this with ((((h0 | ⟨h1, h1'⟩) | ⟨h2, h2'⟩) | ⟨h3, h3'⟩) | ⟨h4, h4'⟩) | ⟨h5, h5'⟩
    · exact ⟨b, le_rfl, by omega, hsound b (hlow b h0)⟩
    · exact ⟨b - 1, by omega, by omega, hsound _ (hlow _ h1')⟩
    · exact ⟨b - 2, by omega, by omega, hsound _ (hlow _ h2')⟩
    · exact ⟨b - 3, by omega, by omega, hsound _ (hlow _ h3')⟩
    · exact ⟨b - 4, by omega, by omega, hsound _ (hlow _ h4')⟩
    · exact ⟨b - 5, by omega, by omega, hsound _ (hlow _ h5')⟩
  · intro x hx h3 h9
    apply hsound
    apply hlow
    have hbit : (p3mask 4800).testBit x = true := by
      have key : ∀ N, x < N → (p3mask N).testBit x = true := by
        intro N
        induction N with
        | zero => intro h; omega
        | succ k ih =>
          intro hxk
          simp only [p3mask, Nat.testBit_or, Bool.or_eq_true]
          by_cases hlt : x < k
          · exact Or.inl (ih hlt)
          · have hxe : x = k := by omega
            subst hxe
            right
            rw [if_pos ⟨h3, h9⟩, Nat.testBit_two_pow_self]
      exact key 4800 hx
    have := congrArg (fun y => y.testBit x) hp3
    simp only [Nat.testBit_and, hbit, Bool.true_and] at this
    exact this

-- Number theory

private lemma pow_bound (X Y a b r k : ℕ) (h : X * (r - 1) ^ k < Y * r ^ k) (hr : b ≤ r)
    (hab : a + 1 = b) (hnum : Y * b ^ k ≤ X * a ^ k) : False := by
  have h1 : a * r ≤ (r - 1) * b := by
    have e1 : (r - 1) * b = (r - 1) * a + (r - 1) := by rw [← hab]; ring
    have e2 : a * r = a * (r - 1) + a := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    rw [e1, e2, mul_comm a (r - 1)]
    omega
  have h2 : (a * r) ^ k ≤ ((r - 1) * b) ^ k := Nat.pow_le_pow_left h1 k
  rw [mul_pow, mul_pow] at h2
  have hbk : 0 < b ^ k := pow_pos (by omega) k
  have h3 : Y * b ^ k * r ^ k ≤ X * a ^ k * r ^ k := Nat.mul_le_mul_right _ hnum
  have h4 : X * a ^ k * r ^ k ≤ X * (r - 1) ^ k * b ^ k := by
    calc X * a ^ k * r ^ k = X * (a ^ k * r ^ k) := by ring
      _ ≤ X * ((r - 1) ^ k * b ^ k) := Nat.mul_le_mul_left _ h2
      _ = X * (r - 1) ^ k * b ^ k := by ring
  have h5 : X * (r - 1) ^ k * b ^ k < Y * r ^ k * b ^ k := Nat.mul_lt_mul_of_pos_right h hbk
  have h6 : Y * r ^ k * b ^ k = Y * b ^ k * r ^ k := by ring
  have h7 := lt_of_le_of_lt (h3.trans h4) h5
  rw [h6] at h7
  exact lt_irrefl _ h7

private lemma ss_two (p : ℕ) (hp : 1155 < p) (a c : ℕ) (ha : isSubsetSum (1155 : ℕ).divisors a)
    (hc : isSubsetSum (1155 : ℕ).divisors c) : isSubsetSum (1155 * p).divisors (a + p * c) := by
  have hdisj : Disjoint (1155 : ℕ).divisors ((1155 : ℕ).divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    have hle : p * y ≤ 1155 := Nat.le_of_dvd (by decide) (Nat.mem_divisors.mp hx1).1
    have hy1 : 1 ≤ y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1 (by decide)
    nlinarith
  have hsub : (1155 : ℕ).divisors ∪ (1155 : ℕ).divisors.image (p * ·) ⊆ (1155 * p).divisors := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_image] at hz
    rw [Nat.mem_divisors]
    refine ⟨?_, by positivity⟩
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact dvd_trans (Nat.mem_divisors.mp hz).1 (dvd_mul_right 1155 p)
    · rw [mul_comm 1155 p]; exact mul_dvd_mul_left p (Nat.mem_divisors.mp hy).1
  exact isSubsetSum_mono hsub (isSubsetSum_add_disj hdisj ha (isSubsetSum_image_mul (by omega) hc))

/-- `x = s + p * t` with `s` a divisor sum of `C` and `t` a divisor sum of `M`, `p ∤ C`. -/
private lemma ss_split (C M p n s t : ℕ) (hp : p.Prime) (hpC : ¬ p ∣ C) (hn : n ≠ 0)
    (hCn : C ∣ n) (hMn : p * M ∣ n)
    (hs : isSubsetSum C.divisors s) (ht : isSubsetSum M.divisors t) :
    isSubsetSum n.divisors (s + p * t) := by
  have hdisj : Disjoint C.divisors (M.divisors.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨y, _, rfl⟩
    exact hpC (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hx1).1)
  have hsub : C.divisors ∪ M.divisors.image (p * ·) ⊆ n.divisors := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_image] at hz
    rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact dvd_trans (Nat.mem_divisors.mp hz).1 hCn
    · exact dvd_trans (mul_dvd_mul_left p (Nat.mem_divisors.mp hy).1) hMn
  exact isSubsetSum_mono hsub (isSubsetSum_add_disj hdisj hs (isSubsetSum_image_mul hp.pos ht))

private lemma aux_t (R q r t P : ℕ) (hq2 : q ≤ 1711) (hRst : R = (1158 + r) + q * t)
    (hmd : r < q) (hRbig : 3100000 * (1263 * 1265) < R) (hR_lt : R + 2 * q < q * (3100000 * P)) :
    4801 < t ∧ t + 1 ≤ 3100000 * P := by
  have h1 : q * 4801 ≤ 1711 * 4801 := Nat.mul_le_mul_right _ hq2
  have hqt : q * 4801 < q * t := by linarith
  refine ⟨Nat.lt_of_mul_lt_mul_left hqt, ?_⟩
  by_contra hc
  rw [not_le] at hc
  have h2 : q * (3100000 * P) ≤ q * t := Nat.mul_le_mul_left _ (by omega)
  linarith

set_option maxHeartbeats 2000000 in
private lemma main_core (q e1 e2 p3 e3 p4 e4 : ℕ) (hqp : q.Prime) (hq1 : 1261 ≤ q)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hqp3 : q + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbound : 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hweird : (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4).Weird) : False := by
  set n : ℕ := 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 with hn_def
  have h1181 : Nat.Prime 1181 := by norm_num
  have hp3_ge : 1263 ≤ p3 := by omega
  have hp4_ge : 1265 ≤ p4 := by omega
  have hn_pos : 0 < n := by positivity
  have hcop1 : Nat.Coprime 1155 (1181 ^ e1) :=
    (h1181.coprime_iff_not_dvd.mpr (by decide)).symm.pow_right e1
  have hcop2 : Nat.Coprime (1155 * 1181 ^ e1) (q ^ e2) := by
    refine Nat.Coprime.pow_right e2 (Nat.Coprime.mul_left ?_ ?_)
    · exact (hqp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hqp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
  have hcop3 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2) (p3 ^ e3) := by
    refine Nat.Coprime.pow_right e3 (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_)
    · exact (hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
  have hcop4 : Nat.Coprime (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := by
    refine Nat.Coprime.pow_right e4 (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_)
    · exact (hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)).symm).pow_left e1
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e2
    · exact ((hp4.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)).symm).pow_left e3
  have hsig_eq : ∑ i ∈ n.divisors, i =
      2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
      ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4) := by
    have h1 : ∑ i ∈ n.divisors, i = ArithmeticFunction.sigma 1 n := by
      simp [ArithmeticFunction.sigma_apply]
    rw [h1, hn_def,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop4,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
        sigma_1155]
  have hb1 := sigma_prime_pow_bound 1181 e1 h1181
  have hb2 := sigma_prime_pow_bound q e2 hqp
  have hb3 := sigma_prime_pow_bound p3 e3 hp3
  have hb4 := sigma_prime_pow_bound p4 e4 hp4
  have hsig_ub : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (∑ i ∈ n.divisors, i) <
      2304 * 1181 * q * p3 * p4 * n := by
    rw [hsig_eq]
    have hmul : (1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
        ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
        ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
        ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4)) <
        (1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) := by
      exact Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt hb1 hb2) hb3) hb4
    have hmul2 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 1155 * 2304)
    have hL : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) *
        (2304 * ArithmeticFunction.sigma 1 (1181 ^ e1) * ArithmeticFunction.sigma 1 (q ^ e2) *
          ArithmeticFunction.sigma 1 (p3 ^ e3) * ArithmeticFunction.sigma 1 (p4 ^ e4)) =
        1155 * 2304 * ((1180 * ArithmeticFunction.sigma 1 (1181 ^ e1)) *
          ((q - 1) * ArithmeticFunction.sigma 1 (q ^ e2)) *
          ((p3 - 1) * ArithmeticFunction.sigma 1 (p3 ^ e3)) *
          ((p4 - 1) * ArithmeticFunction.sigma 1 (p4 ^ e4))) := by ring
    have hR : 2304 * 1181 * q * p3 * p4 * n =
        1155 * 2304 * ((1181 * 1181 ^ e1) * (q * q ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4)) := by
      rw [hn_def]; ring
    rw [hL, hR]; exact hmul2
  have h2n_lt : 2 * n < ∑ i ∈ n.divisors, i := by
    have hab : n < ∑ i ∈ n.properDivisors, i := hweird.1
    have hdiv := properDivisors_sum_add n hn_pos
    omega
  have hden_pos : 0 < 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  have hmain : 2725800 * ((q - 1) * (p3 - 1) * (p4 - 1)) < 2721024 * (q * p3 * p4) := by
    have h1 : 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) <
        2304 * 1181 * q * p3 * p4 * n :=
      lt_trans (Nat.mul_lt_mul_of_pos_left h2n_lt hden_pos) hsig_ub
    have h1' : (2725800 * ((q - 1) * (p3 - 1) * (p4 - 1))) * n < (2721024 * (q * p3 * p4)) * n := by
      calc (2725800 * ((q - 1) * (p3 - 1) * (p4 - 1))) * n
          = 1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * (2 * n) := by ring
        _ < 2304 * 1181 * q * p3 * p4 * n := h1
        _ = (2721024 * (q * p3 * p4)) * n := by ring
    exact Nat.lt_of_mul_lt_mul_right h1'
  -- q ≤ 1711
  have hxq3 : (q - 1) * p3 ≤ (p3 - 1) * q := by
    have e1 : (q - 1) * p3 = q * p3 - p3 := by rw [Nat.sub_mul, one_mul]
    have e2 : (p3 - 1) * q = q * p3 - q := by rw [Nat.sub_mul, one_mul, mul_comm]
    rw [e1, e2]; exact Nat.sub_le_sub_left (by omega) _
  have hxq4 : (q - 1) * p4 ≤ (p4 - 1) * q := by
    have e1 : (q - 1) * p4 = q * p4 - p4 := by rw [Nat.sub_mul, one_mul]
    have e2 : (p4 - 1) * q = q * p4 - q := by rw [Nat.sub_mul, one_mul, mul_comm]
    rw [e1, e2]; exact Nat.sub_le_sub_left (by omega) _
  have hx34 : (p3 - 1) * p4 ≤ (p4 - 1) * p3 := by
    have e1 : (p3 - 1) * p4 = p3 * p4 - p4 := by rw [Nat.sub_mul, one_mul]
    have e2 : (p4 - 1) * p3 = p3 * p4 - p3 := by rw [Nat.sub_mul, one_mul, mul_comm]
    rw [e1, e2]; exact Nat.sub_le_sub_left (by omega) _
  have hq_cube : 2725800 * (q - 1) ^ 3 < 2721024 * q ^ 3 := by
    have h1 : 2725800 * (q - 1) ^ 3 * (p3 * p4) ≤
        2725800 * ((q - 1) * (p3 - 1) * (p4 - 1)) * q ^ 2 := by
      calc 2725800 * (q - 1) ^ 3 * (p3 * p4)
          = 2725800 * (q - 1) * ((q - 1) * p3) * ((q - 1) * p4) := by ring
        _ ≤ 2725800 * (q - 1) * ((p3 - 1) * q) * ((p4 - 1) * q) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hxq3) hxq4
        _ = 2725800 * ((q - 1) * (p3 - 1) * (p4 - 1)) * q ^ 2 := by ring
    have h2 : 2725800 * ((q - 1) * (p3 - 1) * (p4 - 1)) * q ^ 2 <
        2721024 * (q * p3 * p4) * q ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hmain (by positivity)
    have h3 : 2721024 * (q * p3 * p4) * q ^ 2 = 2721024 * q ^ 3 * (p3 * p4) := by ring
    rw [h3] at h2
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  have hq_le : q ≤ 1711 := by
    by_contra hc
    exact pow_bound 2725800 2721024 1711 1712 q 3 hq_cube (by omega) rfl (by norm_num)
  -- p3 ≤ 2099
  have hp3_sq : 2725800 * 1260 * (p3 - 1) ^ 2 < 2721024 * 1261 * p3 ^ 2 := by
    have hq' : 1260 * q ≤ 1261 * (q - 1) := by omega
    have h1 : 2725800 * 1260 * (p3 - 1) ^ 2 * (q * p4) ≤
        1261 * p3 * (2725800 * ((q - 1) * (p3 - 1) * (p4 - 1))) := by
      calc 2725800 * 1260 * (p3 - 1) ^ 2 * (q * p4)
          = 2725800 * (1260 * q) * (p3 - 1) * ((p3 - 1) * p4) := by ring
        _ ≤ 2725800 * (1261 * (q - 1)) * (p3 - 1) * ((p4 - 1) * p3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq')) hx34
        _ = 1261 * p3 * (2725800 * ((q - 1) * (p3 - 1) * (p4 - 1))) := by ring
    have h2 : 1261 * p3 * (2725800 * ((q - 1) * (p3 - 1) * (p4 - 1))) <
        1261 * p3 * (2721024 * (q * p3 * p4)) :=
      Nat.mul_lt_mul_of_pos_left hmain (by positivity)
    have h3 : 1261 * p3 * (2721024 * (q * p3 * p4)) = 2721024 * 1261 * p3 ^ 2 * (q * p4) := by ring
    rw [h3] at h2
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
  have hp3_le : p3 ≤ 2099 := by
    by_contra hc
    exact pow_bound (2725800 * 1260) (2721024 * 1261) 2099 2100 p3 2 hp3_sq (by omega) rfl (by norm_num)
  -- size facts
  have hpow1 : 1181 ≤ 1181 ^ e1 := Nat.le_self_pow (by omega) 1181
  have hpow2 : q ≤ q ^ e2 := Nat.le_self_pow (by omega) q
  have hpow3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow (by omega) p3
  have hpow4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow (by omega) p4
  have hbound' : n < 1000000000000000000000 := by rw [hn_def]; norm_num at hbound ⊢; exact hbound
  have hp4_le : p4 ≤ 460309227 := by
    have h1 : 1155 * 1181 * 1261 * 1263 * p4 ≤ n := by
      rw [hn_def]
      calc 1155 * 1181 * 1261 * 1263 * p4 ≤ 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow1)
              (le_trans hq1 hpow2)) (le_trans hp3_ge hpow3)) hpow4
        _ = _ := rfl
    omega
  have he12 : e1 + e2 ≤ 3 := by
    by_contra hge
    have h4 : 4 ≤ e1 + e2 := by omega
    have hpow : 1181 ^ 4 ≤ 1181 ^ e1 * q ^ e2 := by
      calc 1181 ^ 4 ≤ 1181 ^ (e1 + e2) := Nat.pow_le_pow_right (by decide) h4
        _ = 1181 ^ e1 * 1181 ^ e2 := pow_add 1181 e1 e2
        _ ≤ 1181 ^ e1 * q ^ e2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e2)
    have hp3p4 : 1263 * 1265 ≤ p3 ^ e3 * p4 ^ e4 :=
      Nat.mul_le_mul (le_trans hp3_ge hpow3) (le_trans hp4_ge hpow4)
    have hbig : 1155 * 1181 ^ 4 * (1263 * 1265) ≤ n := by
      rw [hn_def]
      calc 1155 * 1181 ^ 4 * (1263 * 1265)
          ≤ 1155 * (1181 ^ e1 * q ^ e2) * (p3 ^ e3 * p4 ^ e4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hpow) hp3p4
        _ = 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h10 : 1000000000000000000000 < 1155 * 1181 ^ 4 * (1263 * 1265) := by norm_num
    omega
  set R : ℕ := (∑ i ∈ n.divisors, i) - 2 * n with hR_def
  have hR_tight : 10000 * R < 13 * n := by
    have hq' : 1260 * q ≤ 1261 * (q - 1) := by omega
    have hp3' : 1262 * p3 ≤ 1263 * (p3 - 1) := by omega
    have hp4' : 1264 * p4 ≤ 1265 * (p4 - 1) := by omega
    have hprod : (1260 * q) * (1262 * p3) * (1264 * p4) ≤
        (1261 * (q - 1)) * (1263 * (p3 - 1)) * (1265 * (p4 - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul hq' hp3') hp4'
    have hnum : 10000 * 2304 * 1181 * (1261 * 1263 * 1265) ≤
        20013 * 1155 * 1180 * (1260 * 1262 * 1264) := by norm_num
    have hcoeff : 10000 * (2304 * 1181 * q * p3 * p4) ≤
        20013 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) := by
      have h1 : 10000 * (2304 * 1181 * q * p3 * p4) * (1260 * 1262 * 1264) ≤
          20013 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (1260 * 1262 * 1264) := by
        calc 10000 * (2304 * 1181 * q * p3 * p4) * (1260 * 1262 * 1264)
            = (10000 * 2304 * 1181) * ((1260 * q) * (1262 * p3) * (1264 * p4)) := by ring
          _ ≤ (10000 * 2304 * 1181) * ((1261 * (q - 1)) * (1263 * (p3 - 1)) * (1265 * (p4 - 1))) :=
              Nat.mul_le_mul_left _ hprod
          _ = (10000 * 2304 * 1181 * (1261 * 1263 * 1265)) * ((q - 1) * (p3 - 1) * (p4 - 1)) := by ring
          _ ≤ (20013 * 1155 * 1180 * (1260 * 1262 * 1264)) * ((q - 1) * (p3 - 1) * (p4 - 1)) :=
              Nat.mul_le_mul_right _ hnum
          _ = 20013 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (1260 * 1262 * 1264) := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by norm_num)
    have hlt : (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i) <
        (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20013 * n) := by
      have h10000 := Nat.mul_lt_mul_of_pos_left hsig_ub (by decide : 0 < 10000)
      calc (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (10000 * ∑ i ∈ n.divisors, i)
          = 10000 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1) * ∑ i ∈ n.divisors, i) := by ring
        _ < 10000 * (2304 * 1181 * q * p3 * p4 * n) := h10000
        _ = (10000 * (2304 * 1181 * q * p3 * p4)) * n := by ring
        _ ≤ (20013 * (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1))) * n := Nat.mul_le_mul_right n hcoeff
        _ = (1155 * 1180 * (q - 1) * (p3 - 1) * (p4 - 1)) * (20013 * n) := by ring
    have hlt' := Nat.lt_of_mul_lt_mul_left hlt
    omega
  have hsig_3n : ∑ i ∈ n.divisors, i < 3 * n := by omega
  have hR_mod3 : R % 3 = 0 := by
    have hsig3 : 3 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨768 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have hn3 : 3 ∣ n := by rw [hn_def]; exact ⟨385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4, by ring⟩
    omega
  have hR_mod9 : R % 9 ≠ 0 := by
    have hsig9 : 9 ∣ ∑ i ∈ n.divisors, i := by
      rw [hsig_eq]; exact ⟨256 * ArithmeticFunction.sigma 1 (1181 ^ e1) *
        ArithmeticFunction.sigma 1 (q ^ e2) * ArithmeticFunction.sigma 1 (p3 ^ e3) *
        ArithmeticFunction.sigma 1 (p4 ^ e4), by ring⟩
    have h3not : ¬ 3 ∣ 385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hq_3 : ¬ 3 ∣ q := fun h => by
        rcases (Nat.dvd_prime hqp).mp h with h1 | h1 <;> omega
      have hp3_3 : ¬ 3 ∣ p3 := fun h => by
        rcases (Nat.dvd_prime hp3).mp h with h1 | h1 <;> omega
      have hp4_3 : ¬ 3 ∣ p4 := fun h => by
        rcases (Nat.dvd_prime hp4).mp h with h1 | h1 <;> omega
      have h3p : Nat.Prime 3 := by decide
      intro h
      rcases h3p.dvd_mul.mp h with h | h
      · rcases h3p.dvd_mul.mp h with h | h
        · rcases h3p.dvd_mul.mp h with h | h
          · rcases h3p.dvd_mul.mp h with h | h
            · revert h; decide
            · exact absurd (h3p.dvd_of_dvd_pow h) (by decide)
          · exact hq_3 (h3p.dvd_of_dvd_pow h)
        · exact hp3_3 (h3p.dvd_of_dvd_pow h)
      · exact hp4_3 (h3p.dvd_of_dvd_pow h)
    have hn9 : ¬ 9 ∣ 2 * n := by
      intro h9
      have h1 : 3 * 3 ∣ 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
        have heq : 2 * n = 3 * (2 * (385 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 * p4 ^ e4)) := by
          rw [hn_def]; ring
        rwa [← heq]
      have h2 := (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp h1
      have h3p : Nat.Prime 3 := by decide
      rcases h3p.dvd_mul.mp h2 with h | h
      · revert h; decide
      · exact h3not h
    intro hR9
    have h9dvdR : 9 ∣ R := Nat.dvd_of_mod_eq_zero hR9
    have h9dvd2n : 9 ∣ 2 * n := by
      have heq : 2 * n = (∑ i ∈ n.divisors, i) - R := by omega
      rw [heq]
      exact Nat.dvd_sub hsig9 h9dvdR
    exact hn9 h9dvd2n
  apply not_weird_of_subsetSum_excess n hn_pos hweird hsig_3n
  rw [← hR_def]
  obtain ⟨hcov, hgap, hsmall⟩ := base_facts q hqp hq1 hq_le
  set B : ℕ := 1155 * 1181 * q with hB_def
  have hB_pos : 0 < B := by positivity
  have hn0 : n ≠ 0 := by omega
  have hBn : B ∣ n := by
    rw [hB_def, hn_def]
    have h1 : 1181 ∣ 1181 ^ e1 := dvd_pow_self 1181 (by omega)
    have h2 : q ∣ q ^ e2 := dvd_pow_self q (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul_left 1155 h1) h2) _) _
  by_cases hR_small : R < 4800
  · exact isSubsetSum_mono (Nat.divisors_subset_of_dvd hn0 hBn) (hsmall R hR_small hR_mod3 hR_mod9)
  have hA_ndvd3 : ¬ p3 ∣ 1155 * 1181 ^ e1 * q ^ e2 := by
    intro hd
    have h1 : p3 ∣ Nat.gcd (1155 * 1181 ^ e1 * q ^ e2) (p3 ^ e3) := Nat.dvd_gcd hd (dvd_pow_self p3 (by omega))
    rw [hcop3.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by decide) h1; omega
  have hA_ndvd4 : ¬ p4 ∣ 1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3 := by
    intro hd
    have h1 : p4 ∣ Nat.gcd (1155 * 1181 ^ e1 * q ^ e2 * p3 ^ e3) (p4 ^ e4) := Nat.dvd_gcd hd (dvd_pow_self p4 (by omega))
    rw [hcop4.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by decide) h1; omega
  have hBA : B ∣ 1155 * 1181 ^ e1 * q ^ e2 := by
    rw [hB_def]
    exact mul_dvd_mul (mul_dvd_mul_left 1155 (dvd_pow_self 1181 (by omega))) (dvd_pow_self q (by omega))
  have hB3 : ¬ p3 ∣ B := fun h => hA_ndvd3 (dvd_trans h hBA)
  have hB4 : ¬ p4 ∣ B * p3 ^ e3 := fun h =>
    hA_ndvd4 (dvd_trans h (mul_dvd_mul_right hBA _))
  have hp3_pow1 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
  have hc1 := prop_prime_pow B p3 e3 3100000 hB_pos hp3 hB3 (by norm_num) (by omega) hcov hgap
  have hgap1 : ∀ b, b < 4800 → ∃ b', b' ≤ b ∧ b - b' ≤ 5 ∧ isSubsetSum (B * p3 ^ e3).divisors b' := by
    intro b hb
    rcases hgap b hb with ⟨b', h1, h2, h3⟩
    exact ⟨b', h1, h2, isSubsetSum_mono (Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_right _ _)) h3⟩
  have hU1 : 4800 ≤ 3100000 * p3 ^ e3 := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ hp3_pow1)
  have hS1 : 6 * p4 ≤ 3100000 * p3 ^ e3 - 4800 + 1 := by
    have : 3100000 * 1263 ≤ 3100000 * p3 ^ e3 := Nat.mul_le_mul_left _ (le_trans hp3_ge hpow3)
    omega
  have hcovM := prop_prime_pow (B * p3 ^ e3) p4 e4 (3100000 * p3 ^ e3) (by positivity) hp4 hB4 hU1 hS1 hc1 hgap1
  set P : ℕ := p3 ^ e3 * p4 ^ e4 with hP_def
  have hP_ge : 1263 * 1265 ≤ P := Nat.mul_le_mul (le_trans hp3_ge hpow3) (le_trans hp4_ge hpow4)
  have hcovM' : ∀ x, 4800 ≤ x → x ≤ 3100000 * P → isSubsetSum (B * P).divisors x := by
    intro x h1 h2
    have := hcovM x h1 (by rw [hP_def] at h2; linarith)
    rwa [show B * p3 ^ e3 * p4 ^ e4 = B * P by rw [hP_def]; ring] at this
  have hB13 : 13 * B ≤ 10000 * 3100000 := by rw [hB_def]; omega
  have hcases : (e1 = 1 ∧ e2 = 1) ∨ (e1 = 2 ∧ e2 = 1) ∨ (e1 = 1 ∧ e2 = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- n = B * P
    have hnBP : n = B * P := by rw [hn_def, hB_def, hP_def]; ring
    have hR_le : R ≤ 3100000 * P := by
      have h1 : 10000 * R < 10000 * (3100000 * P) := by
        calc 10000 * R < 13 * n := hR_tight
          _ = (13 * B) * P := by rw [hnBP]; ring
          _ ≤ (10000 * 3100000) * P := Nat.mul_le_mul_right _ hB13
          _ = 10000 * (3100000 * P) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left h1)
    rw [hnBP]
    exact hcovM' R (by omega) hR_le
  · -- n = 1181 * (B * P)
    have hnBP : n = 1181 * (B * P) := by rw [hn_def, hB_def, hP_def]; ring
    by_cases hRM : R ≤ 3100000 * P
    · exact isSubsetSum_mono (Nat.divisors_subset_of_dvd hn0 ⟨1181, by rw [hnBP]; ring⟩)
        (hcovM' R (by omega) hRM)
    have hRbig : 3100000 * (1263 * 1265) < R := by
      have := Nat.mul_le_mul_left 3100000 hP_ge; omega
    have hR_lt : R < 1181 * (3100000 * P) := by
      have h1 : 10000 * R < 10000 * (1181 * (3100000 * P)) := by
        calc 10000 * R < 13 * n := hR_tight
          _ = 1181 * ((13 * B) * P) := by rw [hnBP]; ring
          _ ≤ 1181 * ((10000 * 3100000) * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB13)
          _ = 10000 * (1181 * (3100000 * P)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hdm := Nat.div_add_mod (R - 1158) 1181
    have hmd := Nat.mod_lt (R - 1158) (by norm_num : 0 < 1181)
    set t := (R - 1158) / 1181
    set r := (R - 1158) % 1181
    have hRst : R = (1158 + r) + 1181 * t := by omega
    have ht1 : 4800 ≤ t := by omega
    have ht2 : t ≤ 3100000 * P := by omega
    have hs : isSubsetSum (1155 * q).divisors (1158 + r) := by
      by_cases hr : 1158 + r ≤ 2301
      · have := ss_two q (by omega) (1158 + r) 0 (inI_subsetSum _ (by omega))
          (isSubsetSum_zero _)
        simpa using this
      · have := ss_two q (by omega) (1158 + r - q) 1 (inI_subsetSum _ (by omega))
          (inI_subsetSum 1 (by omega))
        rwa [show 1158 + r - q + q * 1 = 1158 + r by omega] at this
    have h1181q : ¬ 1181 ∣ 1155 * q := by
      intro hd
      rcases (Nat.Prime.dvd_mul h1181).mp hd with h | h
      · revert h; decide
      · rcases (Nat.dvd_prime hqp).mp h with h' | h' <;> omega
    rw [hRst]
    exact ss_split (1155 * q) (B * P) 1181 n (1158 + r) t h1181 h1181q hn0
      ⟨1181 * 1181 * P, by rw [hnBP, hB_def]; ring⟩ ⟨1, by rw [hnBP]; ring⟩ hs (hcovM' t ht1 ht2)
  · -- n = q * (B * P)
    have hnBP : n = q * (B * P) := by rw [hn_def, hB_def, hP_def]; ring
    by_cases hRM : R ≤ 3100000 * P
    · exact isSubsetSum_mono (Nat.divisors_subset_of_dvd hn0 ⟨q, by rw [hnBP]; ring⟩)
        (hcovM' R (by omega) hRM)
    have hRbig : 3100000 * (1263 * 1265) < R := by
      have := Nat.mul_le_mul_left 3100000 hP_ge; omega
    have hR_lt : R + 2 * q < q * (3100000 * P) := by
      have hB13' : 13 * B ≤ 30340675365 := by rw [hB_def]; omega
      have hlt : 13 * B * P + 20000 ≤ 31000000000 * P := by
        have h1 : 13 * B * P + 659324635 * P ≤ 31000000000 * P := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have h2 : 20000 ≤ 659324635 * P := by omega
        omega
      have h2 : 10000 * R < q * (13 * B * P) := by
        calc 10000 * R < 13 * n := hR_tight
          _ = q * (13 * B * P) := by rw [hnBP]; ring
      have h3 : q * (13 * B * P) + q * 20000 ≤ q * (31000000000 * P) := by
        rw [← mul_add]; exact Nat.mul_le_mul_left _ hlt
      have h4 : q * (31000000000 * P) = 10000 * (q * (3100000 * P)) := by ring
      omega
    have hdm := Nat.div_add_mod (R - 1158) q
    have hmd := Nat.mod_lt (R - 1158) (by omega : 0 < q)
    set t := (R - 1158) / q
    set r := (R - 1158) % q
    have hRst : R = (1158 + r) + q * t := by omega
    obtain ⟨ht1, ht2⟩ := aux_t R q r t P hq_le hRst hmd hRbig hR_lt
    have hqC : ¬ q ∣ 1155 * 1181 := by
      intro hd
      rcases (Nat.Prime.dvd_mul hqp).mp hd with h | h
      · have := Nat.le_of_dvd (by norm_num) h; omega
      · have := Nat.le_of_dvd (by norm_num) h; omega
    have hCn : 1155 * 1181 ∣ n := dvd_trans ⟨q, rfl⟩ hBn
    have hMn : q * (B * P) ∣ n := ⟨1, by rw [hnBP]; ring⟩
    by_cases hbad : 2328 ≤ 1158 + r ∧ 1158 + r ≤ 2338
    · have hs : isSubsetSum (1155 * 1181).divisors (1158 + r - q) := by
        have := ss_two 1181 (by norm_num) (1158 + r - q) 0 (inI_subsetSum _ (by omega))
          (isSubsetSum_zero _)
        simpa using this
      have hRst' : R = (1158 + r - q) + q * (t + 1) := by rw [hRst, mul_add]; omega
      rw [hRst']
      exact ss_split (1155 * 1181) (B * P) q n _ _ hqp hqC hn0 hCn hMn hs
        (hcovM' (t + 1) (by omega) ht2)
    · have hs : isSubsetSum (1155 * 1181).divisors (1158 + r) := by
        by_cases hr : 1158 + r ≤ 2301
        · have := ss_two 1181 (by norm_num) (1158 + r) 0 (inI_subsetSum _ (by omega))
            (isSubsetSum_zero _)
          simpa using this
        · have := ss_two 1181 (by norm_num) (1158 + r - 1181) 1 (inI_subsetSum _ (by omega))
            (inI_subsetSum 1 (by omega))
          rwa [show 1158 + r - 1181 + 1181 * 1 = 1158 + r by omega] at this
      rw [hRst]
      exact ss_split (1155 * 1181) (B * P) q n _ _ hqp hqC hn0 hCn hMn hs
        (hcovM' t (by omega) (by omega))

lemma solve :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1261) ∧ ys.length = 3 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, hx5e, _⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, _, hy1e, hy2c, _, hy2p, _, hy2e, hy3c, _, hy3p, _, hy3e, _⟩
  have h1e : x1.2 = 1 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5] ++ [y1, y2, y3]).map fun (p, e) => p ^ e).prod =
      1155 * 1181 ^ x5.2 * y1.1 ^ y1.2 * y2.1 ^ y2.2 * y3.1 ^ y3.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, h1e, h2e, h3e, h4e]
    ring
  rw [hn_eq] at hbound hweird
  exact main_core y1.1 x5.2 y1.2 y2.1 y2.2 y3.1 y3.2 hy1p hy1c
    hx5e hy1e hy2e hy3e hy2p hy3p hy2c hy3c hbound hweird

end ProofErdos470H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1.H4 :=
  ProofErdos470H4.solve
