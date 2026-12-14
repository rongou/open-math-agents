import OMAReductions.R_oeis_a166051_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a166051.R1.lean (author @simondev-yt-bot)
-- The lemmas below are copied verbatim from that merged reduction (namespace renamed); they prove
-- oeis-a166051.R1.H1 there as `H1_verified`, and oeis-a166051.R2.H1 is the same statement.
-- (proverF2v for @YevhenDiachenko0)

/-!
A nonsquare odd modulus has a nontrivial Jacobi character. Its total sum is
zero, and reflection determines the last term of the first half when the
modulus is 1 modulo 8. If a prime is repeated, a full character period fits
inside the first half because the character factors through the radical.
The second hypothesis is the remaining squarefree class, 5 modulo 8.
-/

namespace F2vJacobiHalfInterval

theorem reflect_symbol {k i : ℕ} (h : k % 4 = 1) (hi : i ≤ k) :
    jacobiSym (↑(k - i)) k = jacobiSym (i : ℤ) k := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  have hmod : (↑(k - i) : ℤ) % (k : ℤ) = (-(i : ℤ)) % (k : ℤ) := by
    rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
  rw [jacobiSym.mod_left' hmod, jacobiSym.neg _ ho, ZMod.χ₄_nat_one_mod_four h, one_mul]

theorem half_sum_eq_zero {k : ℕ} (h : k % 4 = 1)
    (total : ∑ i ∈ Finset.Icc 1 (k - 1), jacobiSym (i : ℤ) k = 0) :
    ∑ i ∈ Finset.Icc 1 ((k - 1) / 2), jacobiSym (i : ℤ) k = 0 := by
  let half := (k - 1) / 2
  have hk : k = 2 * half + 1 := by dsimp [half]; omega
  have hunion : Finset.Icc 1 (k - 1) = Finset.Icc 1 half ∪ Finset.Icc (half + 1) (k - 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc 1 half) (Finset.Icc (half + 1) (k - 1)) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    simp only [Finset.mem_Icc] at h₁ h₂
    omega
  have hr : ∑ i ∈ Finset.Icc 1 half, jacobiSym (i : ℤ) k =
      ∑ i ∈ Finset.Icc (half + 1) (k - 1), jacobiSym (i : ℤ) k := by
    refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi j hj he
      simp only [Finset.mem_Icc] at hi hj
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨k - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      exact (reflect_symbol h (by have := (Finset.mem_Icc.mp hi).2; omega)).symm
  rw [hunion, Finset.sum_union hd, ← hr] at total
  change ∑ i ∈ Finset.Icc 1 half, jacobiSym (i : ℤ) k = 0
  omega

theorem last_before_half_negative {k : ℕ} (hk : 8 < k) (h : k % 8 = 1)
    (total : ∑ i ∈ Finset.Icc 1 (k - 1), jacobiSym (i : ℤ) k = 0) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧
      ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0 := by
  let half := (k - 1) / 2
  have h4 : k % 4 = 1 := by omega
  have oddK : Odd k := Nat.odd_iff.mpr (by omega)
  have hK : k = 2 * half + 1 := by dsimp [half]; omega
  have hhalf : jacobiSym (half : ℤ) k = 1 := by
    have hprod := jacobiSym.mul_left (2 : ℤ) (half : ℤ) k
    have h2 : jacobiSym 2 k = 1 := by
      rw [jacobiSym.at_two oddK, ZMod.χ₈_nat_eq_if_mod_eight, h, Nat.odd_iff.mp oddK]
      norm_num
    have href : jacobiSym (↑(k - 1) : ℤ) k = 1 := by
      rw [reflect_symbol (i := 1) h4 (by omega)]
      exact jacobiSym.one_left k
    rw [show (2 : ℤ) * half = (↑(k - 1) : ℤ) by omega, href, h2, one_mul] at hprod
    exact hprod.symm
  have hset : Finset.Icc 1 half = insert half (Finset.Icc 1 (half - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hzero := half_sum_eq_zero h4 total
  change ∑ i ∈ Finset.Icc 1 half, jacobiSym (i : ℤ) k = 0 at hzero
  rw [hset, Finset.sum_insert (fun hi => by have := (Finset.mem_Icc.mp hi).2; omega), hhalf] at hzero
  exact ⟨half - 1, by omega, by omega, by omega⟩

end F2vJacobiHalfInterval


open scoped Nat.Prime

namespace F2vJacobiHalfInterval

theorem odd_prime_exponent {n : ℕ} (hn : n ≠ 0) (h : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
  classical
  by_contra! hall
  apply h
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  nth_rewrite 1 [← Nat.prod_factorization_pow_eq_self hn]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]
  have he : ¬ Odd (n.factorization p) := hall p (Nat.prime_of_mem_primeFactors hp)
  rw [Nat.odd_iff] at he
  congr 1
  omega

theorem symbol_nat_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) :
    jacobiSym (a : ℤ) n = jacobiSym (b : ℤ) n := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

theorem symbol_exists_negative {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hsq : ¬ IsSquare n) :
    ∃ a : ℕ, jacobiSym (a : ℤ) n = -1 := by
  obtain ⟨p, hp, hexp⟩ := odd_prime_exponent hn hsq
  have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by rw [Nat.odd_iff] at hexp; omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at ho
    omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by simpa [ZMod.ringChar_zmod_n] using hp2)
  have hb' : jacobiSym (b.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simpa [legendreSym] using hb
  let m := n / (p ^ n.factorization p)
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  let a := Nat.chineseRemainder hcop b.val 1
  refine ⟨a.val, ?_⟩
  have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  nth_rewrite 1 [← hsplit]
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hm, jacobiSym.pow_right,
    symbol_nat_modEq a.prop.1, symbol_nat_modEq a.prop.2, hb']
  simpa using (hexp.neg_one_pow : (-1 : ℤ) ^ n.factorization p = -1)

theorem symbolAsCharacter (n : ℕ) [NeZero n] :
    ∃ χ : MulChar (ZMod n) ℤ, ∀ x, χ x = jacobiSym (x.val : ℤ) n := by
  let χ : MulChar (ZMod n) ℤ := {
    toFun := fun x => jacobiSym (x.val : ℤ) n
    map_one' := ?_
    map_mul' := ?_
    map_nonunit' := ?_ }
  · exact ⟨χ, fun _ => rfl⟩
  ·
    rw [ZMod.val_one_eq_one_mod]
    simpa using (symbol_nat_modEq (n := n) (a := 1 % n) (b := 1) (by simp [Nat.ModEq]))
  · intro x y
    rw [ZMod.val_mul, symbol_nat_modEq (n := n) (a := x.val * y.val % n)
      (b := x.val * y.val) (by simp [Nat.ModEq]), Nat.cast_mul, jacobiSym.mul_left]
  · intro x hx
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    intro hg
    apply hx
    rw [← ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime x.val n).mpr (by
      simpa only [Nat.Coprime, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using hg)

theorem symbol_sum_zero {n : ℕ} (hn : 1 < n) (ho : Odd n) (hsq : ¬ IsSquare n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), jacobiSym (i : ℤ) n = 0 := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨a, ha⟩ := symbol_exists_negative (by omega) ho hsq
  obtain ⟨χ, hχ⟩ := symbolAsCharacter n
  have ha' : χ (a : ZMod n) = -1 := by
    rw [hχ, ZMod.val_natCast, symbol_nat_modEq (n := n) (a := a % n) (b := a) (by simp [Nat.ModEq])]
    exact ha
  have hne : χ ≠ 1 := by
    intro he
    rw [he] at ha'
    by_cases hu : IsUnit (a : ZMod n)
    · rw [MulChar.one_apply hu] at ha'
      omega
    · rw [MulChar.map_nonunit _ hu] at ha'
      omega
  have hsum := MulChar.sum_eq_zero_of_ne_one hne
  have hbij : ∑ i ∈ Finset.range n, jacobiSym (i : ℤ) n = ∑ x : ZMod n, χ x := by
    refine Finset.sum_bij (fun i _ => (i : ZMod n)) ?_ ?_ ?_ ?_
    · simp
    · intro i hi j hj he
      simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi), ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
        using congrArg ZMod.val he
    · intro b _
      exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
    · intro i hi
      rw [hχ, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hz : jacobiSym 0 n = 0 := by
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    simpa using (show n ≠ 1 by omega)
  rw [hset, Finset.sum_insert (by simp)] at hbij
  simp only [Nat.cast_zero, hz, zero_add] at hbij
  exact hbij.trans hsum

theorem negative_prefix_mod_eight_one {n : ℕ} (hn : 8 < n) (ho : n % 8 = 1) (hsq : ¬ IsSquare n) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (n - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) n < 0 :=
  last_before_half_negative hn ho (symbol_sum_zero (by omega) (Nat.odd_iff.mpr (by omega)) hsq)

end F2vJacobiHalfInterval


namespace F2vJacobiHalfInterval

open UniqueFactorizationMonoid

theorem symbol_period {n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (radical n : ℕ)]) :
    jacobiSym a n = jacobiSym b n := by
  simp only [jacobiSym, List.pmap_eq_map_attach]
  congr 1
  apply List.map_congr_left
  intro p _
  have hp : (p : ℕ) ∈ n.primeFactors := by
    simpa using p.prop
  have hd : (p : ℕ) ∣ radical n := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem id hp
  have hc : (a : ZMod p) = (b : ZMod p) := by
    apply (ZMod.intCast_eq_intCast_iff a b p).2
    exact Int.modEq_of_dvd ((Int.natCast_dvd_natCast.2 hd).trans h.dvd)
  unfold legendreSym
  rw [hc]

theorem radical_sum_zero {n : ℕ} (hn : 1 < n) (ho : Odd n) (hsq : ¬ IsSquare n) :
    ∑ i ∈ Finset.range (radical n), jacobiSym (i : ℤ) n = 0 := by
  let r := radical n
  have blocks (t : ℕ) : ∑ i ∈ Finset.range (t * r), jacobiSym (i : ℤ) n =
      (t : ℤ) * ∑ i ∈ Finset.range r, jacobiSym (i : ℤ) n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply symbol_period
      apply Int.modEq_of_dvd
      refine ⟨-(t : ℤ), ?_⟩
      change (i : ℤ) - ↑(t * r + i) = (r : ℤ) * -(t : ℤ)
      push_cast
      ring
  have full : ∑ i ∈ Finset.range n, jacobiSym (i : ℤ) n = 0 := by
    have eq : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    let : NeZero n := ⟨by omega⟩
    have hz : jacobiSym 0 n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      simpa using (show n ≠ 1 by omega))
    rw [eq, Finset.sum_insert (by simp), symbol_sum_zero hn ho hsq]
    simpa using hz
  obtain ⟨t, ht⟩ := (radical_dvd_self : r ∣ n)
  have ht0 : t ≠ 0 := fun hz => by simp [hz] at ht; omega
  have hsum := blocks t
  rw [Nat.mul_comm t r, ← ht, full] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left (by exact_mod_cast ht0)

theorem negative_prefix_not_squarefree {n : ℕ} (hn : 8 < n) (h4 : n % 4 = 1)
    (hnsq : ¬ IsSquare n) (hnfree : ¬ Squarefree n) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (n - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) n < 0 := by
  let r := radical n
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hr2 : 1 < r := Nat.one_lt_radical_iff.mpr (by omega)
  obtain ⟨t, ht⟩ := (radical_dvd_self : r ∣ n)
  have hro : Odd r := (Nat.odd_mul.mp (ht ▸ hodd)).1
  have hto : Odd t := (Nat.odd_mul.mp (ht ▸ hodd)).2
  have ht1 : t ≠ 1 := by
    intro ht1
    have hr : n = r := by simpa [ht1] using ht
    exact hnfree (hr ▸ (squarefree_radical : Squarefree (radical n)))
  have hrt : 3 ≤ r := by rw [Nat.odd_iff] at hro; omega
  have ht3 : 3 ≤ t := by rw [Nat.odd_iff] at hto; omega
  have hrn : 3 * r ≤ n := by rw [ht, Nat.mul_comm 3 r]; exact Nat.mul_le_mul_left r ht3
  have hset : Finset.range r = insert 0 (insert (r - 1) (Finset.Icc 1 (r - 2))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  let : NeZero n := ⟨by omega⟩
  have hz : jacobiSym 0 n = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
    simpa using (show n ≠ 1 by omega))
  have last : jacobiSym (↑(r - 1)) n = 1 := by
    have hmod : (↑(r - 1) : ℤ) ≡ -1 [ZMOD (radical n : ℕ)] := by
      apply Int.modEq_of_dvd
      refine ⟨-1, ?_⟩
      change -1 - (↑(r - 1) : ℤ) = (r : ℤ) * -1
      omega
    rw [symbol_period hmod, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_one_mod_four h4]
  have hsum := radical_sum_zero (by omega) hodd hnsq
  change ∑ i ∈ Finset.range r, jacobiSym (i : ℤ) n = 0 at hsum
  rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), last] at hsum
  simp only [Nat.cast_zero, hz, zero_add] at hsum
  exact ⟨r - 2, by omega, by omega, by omega⟩

end F2vJacobiHalfInterval

theorem OMA.solution : OMA.R_oeis_a166051_R2.H1 := by
  rintro k hk hfour hnsq (height | hfree)
  · exact F2vJacobiHalfInterval.negative_prefix_mod_eight_one (by omega) height hnsq
  · exact F2vJacobiHalfInterval.negative_prefix_not_squarefree (by omega) hfour hnsq hfree
