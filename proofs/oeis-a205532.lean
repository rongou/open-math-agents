import OMAStatements.S_oeis_a205532

/-!
# The two record-prime sequences in OEIS A205532

Above score six, the Underwood score is the least absolute quadratic
nonresidue minus two. The maxima through 241 are six and seven and the
two lists of earlier records have respectively four and five entries.
This yields the exact one-position shift for all remaining records.

The Frobenius and nonresidue estimates below are adapted from DavidZag's proof of
the companion OEIS A205534 conjecture, PR 132600 in lefttosolve2/open-math-agents.
Source commit acda4854378610347132d654dd282d37a0ee4f9c, Apache License 2.0.
https://github.com/lefttosolve2/open-math-agents/pull/132600
-/

open Polynomial OMA.S_oeis_a205532

namespace A205532.PrimeBridge

theorem frob_key (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p)
    (hD : (y ^ 2 - 4) ^ (p / 2) = -1) :
    ((X + 2 : (ZMod p)[X]) ^ (p + 1)) %ₘ (X ^ 2 - C y * X + 1) = C (5 + 2 * y) := by
  have hdeg1 : (C y * X - 1 : (ZMod p)[X]).degree < ((2 : ℕ) : WithBot ℕ) := by
    compute_degree!
  have hfeq : (X ^ 2 - C y * X + 1 : (ZMod p)[X]) = X ^ 2 - (C y * X - 1) := by ring
  have hmo : (X ^ 2 - C y * X + 1 : (ZMod p)[X]).Monic := by
    rw [hfeq]; exact monic_X_pow_sub hdeg1
  set f : (ZMod p)[X] := X ^ 2 - C y * X + 1 with hf
  have hfdeg : f.natDegree = 2 := by
    rw [hf]; compute_degree!
  have : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f (by
    rw [Polynomial.degree_eq_natDegree hmo.ne_zero, hfdeg]; decide)
  have : CharP (AdjoinRoot f) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot f)).injective p
  set α : AdjoinRoot f := AdjoinRoot.root f with hα
  set yy : AdjoinRoot f := AdjoinRoot.of f y with hyy
  have h0 : α ^ 2 - yy * α + 1 = 0 := by
    have := AdjoinRoot.mk_self (f := f)
    rw [hf] at this
    simpa [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] using this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h'
    exact hp2 this
  have hpow2 : (2 : AdjoinRoot f) ^ p = 2 := by
    have : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
    have h := congrArg (AdjoinRoot.of f) this
    rw [map_pow, map_ofNat] at h
    exact h
  have hpowy : yy ^ p = yy := by
    rw [hyy, ← map_pow, ZMod.pow_card]
  have hδsq : (2 * α - yy) ^ 2 = AdjoinRoot.of f (y ^ 2 - 4) := by
    rw [map_sub, map_pow, ← hyy, map_ofNat (AdjoinRoot.of f) 4]
    linear_combination 4 * h0
  have hodd : p = 2 * (p / 2) + 1 := by
    have : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp.out with h | h
      · exact absurd h hp2
      · exact h
    omega
  have hδp : (2 * α - yy) ^ p = -(2 * α - yy) := by
    have e1 := congrArg (fun k => (2 * α - yy) ^ k) hodd
    rw [e1, pow_succ, pow_mul, hδsq, ← map_pow, hD]
    simp
  have hfrob : (2 * α - yy) ^ p = 2 * α ^ p - yy := by
    rw [sub_pow_char, mul_pow, hpow2, hpowy]
  have E : 2 * α ^ p - yy + (2 * α - yy) = 0 := by
    rw [← hfrob, hδp]; ring
  set t : AdjoinRoot f := AdjoinRoot.of f (2 : ZMod p)⁻¹ with ht
  have H2 : (2 : AdjoinRoot f) * t = 1 := by
    have : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h := congrArg (AdjoinRoot.of f) this
    rw [map_mul, map_one, map_ofNat] at h
    exact h
  have hαp : α ^ p = yy - α := by
    linear_combination t * E - (α ^ p - yy + α) * H2
  have hmain : (α + 2) ^ (p + 1) = 5 + 2 * yy := by
    rw [pow_succ, add_pow_char, hpow2, hαp]
    linear_combination (-1 : AdjoinRoot f) * h0
  have hmk : AdjoinRoot.mk f ((X + 2 : (ZMod p)[X]) ^ (p + 1)) = AdjoinRoot.mk f (C (5 + 2 * y)) := by
    rw [map_pow, map_add, AdjoinRoot.mk_X, map_ofNat, AdjoinRoot.mk_C, ← hα, hmain]
    rw [hyy, map_add, map_mul, map_ofNat, map_ofNat]
  have := congrArg (AdjoinRoot.modByMonicHom hmo) hmk
  rw [AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk] at this
  rw [this]
  rw [(modByMonic_eq_self_iff hmo).2]
  rw [Polynomial.degree_eq_natDegree hmo.ne_zero, hfdeg]
  exact lt_of_le_of_lt degree_C_le (by decide)

theorem key_test (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (y : ℕ)
    (hJ : jacobiSym ((y : ℤ) ^ 2 - 4) p = -1) : test p y := by
  have hD : ((y : ZMod p) ^ 2 - 4) ^ (p / 2) = -1 := by
    have h1 := legendreSym.eq_pow p ((y : ℤ) ^ 2 - 4)
    rw [jacobiSym.legendreSym.to_jacobiSym, hJ] at h1
    push_cast at h1
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold kron; rw [if_neg hp2]; exact hJ
  · exact frob_key p hp2 (y : ZMod p) hD
  · have h := frob_key p hp2 (-(y : ZMod p)) (by rw [neg_sq]; exact hD)
    rw [show (X ^ 2 + C (y : ZMod p) * X + 1 : (ZMod p)[X]) =
      X ^ 2 - C (-(y : ZMod p)) * X + 1 by rw [map_neg]; ring]
    rw [h]; congr 1; ring

theorem test_jac {p y : ℕ} (hp2 : p ≠ 2) (h : test p y) :
    jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  have := h.1
  unfold kron at this
  rwa [if_neg hp2] at this

/-- a member of the nonresidue set below `y + 2` -/
theorem nonres_mem (q : ℕ) (hq1 : 1 < q) (y : ℕ)
    (hJ : jacobiSym ((y : ℤ) ^ 2 - 4) q = -1) :
    ∃ k, k ∈ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) q = -1 ∨ jacobiSym (-(k : ℤ)) q = -1)} ∧
      k ≤ y + 2 := by
  have hfac : ((y : ℤ) ^ 2 - 4) = ((y : ℤ) - 2) * ((y : ℤ) + 2) := by ring
  rw [hfac, jacobiSym.mul_left] at hJ
  rcases jacobiSym.trichotomy ((y : ℤ) - 2) q with h | h | h
  · rw [h] at hJ; simp at hJ
  · rw [h, one_mul] at hJ
    refine ⟨y + 2, ⟨by omega, Or.inl ?_⟩, le_refl _⟩
    push_cast; exact hJ
  · rcases le_or_gt 2 y with hy | hy
    · rcases eq_or_lt_of_le hy with rfl | hy3
      · simp at h; rw [jacobiSym.zero_left hq1] at h; norm_num at h
      · refine ⟨y - 2, ⟨by omega, Or.inl ?_⟩, by omega⟩
        rw [Nat.cast_sub (by omega)]; push_cast; exact h
    · refine ⟨2 - y, ⟨by omega, Or.inr ?_⟩, by omega⟩
      rw [Nat.cast_sub (by omega)]; push_cast
      rw [show -(2 - (y : ℤ)) = (y : ℤ) - 2 by ring]; exact h

theorem coprime_small {p j : ℕ} (hp : p.Prime) (h1 : 1 ≤ j) (h2 : j < p) :
    Int.gcd (j : ℤ) (p : ℤ) = 1 := by
  rw [Int.gcd_natCast_natCast]
  exact (Nat.coprime_of_lt_prime (by omega) h2 hp).symm

theorem lemmaE (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ)
    (hN : N ∈ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)})
    (hmin : ∀ j, j < N →
      j ∉ {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)})
    (hNp : N ≤ p + 1) :
    ∃ y : ℕ, (y = 0 ∨ y = 1 ∨ y = 6 ∨ y + 2 = N) ∧ jacobiSym ((y : ℤ) ^ 2 - 4) p = -1 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le; omega
  have hg2 : Int.gcd (2 : ℤ) (p : ℤ) = 1 := by
    have := coprime_small hp.out (j := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have hJ4 : jacobiSym (4 : ℤ) p = 1 := by
    have := jacobiSym.sq_one' hg2
    norm_num at this; exact this
  have hgm1 : Int.gcd (-1 : ℤ) (p : ℤ) = 1 := by simp
  obtain ⟨hN1, hNJ⟩ := hN
  rcases jacobiSym.eq_one_or_neg_one hgm1 with hm1 | hm1
  swap
  · refine ⟨0, Or.inl rfl, ?_⟩
    rw [show ((0 : ℕ) : ℤ) ^ 2 - 4 = -1 * 4 by norm_num, jacobiSym.mul_left, hm1, hJ4]; norm_num
  have hneg : ∀ a : ℤ, jacobiSym (-a) p = jacobiSym a p := by
    intro a
    rw [show -a = -1 * a by ring, jacobiSym.mul_left, hm1, one_mul]
  have hNJ' : jacobiSym (N : ℤ) p = -1 := by
    rcases hNJ with h | h
    · exact h
    · rwa [hneg] at h
  -- values below N are residues
  have hres : ∀ j : ℕ, 1 ≤ j → j < N → j < p → jacobiSym (j : ℤ) p = 1 := by
    intro j hj1 hjN hjp
    have hm := hmin j hjN
    rcases jacobiSym.eq_one_or_neg_one (coprime_small hp.out hj1 hjp) with h | h
    · exact h
    · exact absurd ⟨hj1, Or.inl h⟩ hm
  rcases (show N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ 5 ≤ N by omega) with h | h | h | h | h
  · subst h; simp at hNJ'
  · subst h
    refine ⟨6, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rw [show ((6 : ℕ) : ℤ) ^ 2 - 4 = 2 ^ 5 by norm_num, jacobiSym.pow_left]
    have : jacobiSym (2 : ℤ) p = -1 := by exact_mod_cast hNJ'
    rw [this]; norm_num
  · subst h
    refine ⟨1, Or.inr (Or.inl rfl), ?_⟩
    rw [show ((1 : ℕ) : ℤ) ^ 2 - 4 = -3 by norm_num, hneg]
    exact_mod_cast hNJ'
  · subst h
    have : jacobiSym (4 : ℤ) p = -1 := by exact_mod_cast hNJ'
    rw [hJ4] at this; norm_num at this
  · refine ⟨N - 2, Or.inr (Or.inr (Or.inr (by omega))), ?_⟩
    have hN4 := hres (N - 4) (by omega) (by omega) (by omega)
    rw [show (((N - 2 : ℕ) : ℤ) ^ 2 - 4) = ((N - 4 : ℕ) : ℤ) * (N : ℤ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
    rw [jacobiSym.mul_left, hN4, hNJ']; norm_num

theorem exists_test (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) : ∃ y, y ≤ q ∧ test q y := by
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hval : ((a.val : ℤ) : ZMod q) = a := by push_cast; exact ZMod.natCast_zmod_val a
  have hleg : legendreSym q (a.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff, hval]; exact ha
  rw [jacobiSym.legendreSym.to_jacobiSym] at hleg
  have hv1 : 1 ≤ a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · exact absurd ((ZMod.val_eq_zero a).1 h) ha0
    · exact h
  have hvq : a.val < q := ZMod.val_lt a
  have hmemA : a.val ∈
      {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) q = -1 ∨ jacobiSym (-(k : ℤ)) q = -1)} :=
    ⟨hv1, Or.inl hleg⟩
  have hNmem := Nat.sInf_mem ⟨_, hmemA⟩
  have hNle := Nat.sInf_le hmemA
  obtain ⟨y, -, hJy⟩ := lemmaE q hq2 _ hNmem (fun j hj => Nat.notMem_of_lt_sInf hj) (by omega)
  refine ⟨y % q, (Nat.mod_lt _ hq.out.pos).le, key_test q hq2 _ ?_⟩
  rw [← hJy]
  apply jacobiSym.mod_left'
  have h1 : (((y % q : ℕ) : ℤ)) ≡ (y : ℤ) [ZMOD q] := by
    push_cast; exact Int.mod_modEq _ _
  exact ((h1.pow 2).sub_right 4)

theorem find_gen {P : ℕ → Prop} (inst : DecidablePred P) (h : ∃ y, P y) :
    ∃ y : ℕ, ((@Nat.find P inst h : ℕ) : ℤ) = y ∧ P y ∧ ∀ z, z < y → ¬ P z :=
  ⟨_, rfl, @Nat.find_spec P inst h, fun z hz => @Nat.find_min P inst h z hz⟩

theorem a_spec (n : ℕ) (h : ∃ y : ℕ, y ≤ n ∧ test n y) :
    ∃ y : ℕ, a205535 n = y ∧ (y ≤ n ∧ test n y) ∧ ∀ z, z < y → ¬ (z ≤ n ∧ test n z) := by
  unfold a205535
  rw [dif_pos h]
  exact find_gen _ h

theorem a_le (n : ℕ) : a205535 n ≤ n := by
  by_cases h : ∃ y : ℕ, y ≤ n ∧ test n y
  · obtain ⟨y, hy, ⟨hyn, -⟩, -⟩ := a_spec n h
    rw [hy]; exact_mod_cast hyn
  · unfold a205535; rw [dif_neg h]; omega

end A205532.PrimeBridge


namespace A205532

/-- Two increasing enumerations with the same tail and one extra earlier term.
The argument also covers the zero values returned by `Nat.nth` after a finite set. -/
theorem nth_align {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (b s : ℕ)
    (hp : Nat.count P b = s) (hq : Nat.count Q b = s + 1)
    (tail : ∀ x, b ≤ x → (P x ↔ Q x)) (k : ℕ) (hk : s ≤ k) :
    Nat.nth P k = Nat.nth Q (k + 1) := by
  have counts (x : ℕ) (hx : b ≤ x) : Nat.count Q x = Nat.count P x + 1 := by
    induction x, hx using Nat.le_induction with
    | base => omega
    | succ x hx ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases h : P x
      · simp [h, (tail x hx).mp h, ih, Nat.add_assoc]
      · simp [h, mt (tail x hx).mpr h, ih]
  by_cases h₁ : Nat.nth P k = 0
  · by_cases h₂ : Nat.nth Q (k + 1) = 0
    · exact h₁.trans h₂.symm
    · have hy := Nat.nth_mem_of_ne_zero h₂
      have cy := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero h₂)
      have lb : b ≤ Nat.nth Q (k + 1) := by
        by_contra! h
        have := Nat.count_strict_mono hy h
        omega
      have c := counts _ lb
      have eq := Nat.nth_count ((tail _ lb).mpr hy)
      rwa [show Nat.count P (Nat.nth Q (k + 1)) = k by omega] at eq
  · have hx := Nat.nth_mem_of_ne_zero h₁
    have cx := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero h₁)
    have lb : b ≤ Nat.nth P k := by
      by_contra! h
      have := Nat.count_strict_mono hx h
      omega
    have eq := Nat.nth_count ((tail _ lb).mp hx)
    rw [counts _ lb, cx] at eq
    exact eq.symm

end A205532


open OMA.S_oeis_a205532

namespace A205532
open PrimeBridge

/-- The two scores differ by exactly two whenever the Underwood score exceeds six. -/
theorem scores {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (leastNonres p : ℤ) ≤ a205535 p + 2 ∧
    (6 < a205535 p → (leastNonres p : ℤ) = a205535 p + 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,hy,⟨hyp,ht⟩,hmin⟩ := a_spec p (exists_test p hp2)
  have hj := test_jac hp2 ht
  obtain ⟨m,hm,hbound⟩ := nonres_mem p hp.one_lt y hj
  have hle : leastNonres p ≤ y + 2 := (Nat.sInf_le hm).trans hbound
  rw [hy]
  refine ⟨by omega, fun large => ?_⟩
  by_contra ne
  have small : leastNonres p < y + 2 := by omega
  obtain ⟨z, hz, hjz⟩ := lemmaE p hp2 (leastNonres p) (Nat.sInf_mem ⟨_,hm⟩)
    (fun _ h => Nat.notMem_of_lt_sInf h) (by omega)
  have hzy : z < y := by rcases hz with h | h | h | h <;> omega
  exact hmin z hzy ⟨by omega, key_test p hp2 z hjz⟩

/-- Eight cannot be the first absolute nonresidue, since both signed eights are cubes. -/
theorem least_ne_eight {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : leastNonres p ≠ 8 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,_,ht⟩ := exists_test p hp2
  obtain ⟨m,hm,_⟩ := nonres_mem p hp.one_lt y (test_jac hp2 ht)
  intro he
  have hmem : 1 ≤ leastNonres p ∧
        (jacobiSym (leastNonres p : ℤ) p = -1 ∨ jacobiSym (-(leastNonres p : ℤ)) p = -1) :=
    Nat.sInf_mem ⟨m,hm⟩
  have h₂ : ¬ (1 ≤ (2:ℕ) ∧
      (jacobiSym (2:ℤ) p = -1 ∨ jacobiSym (-(2:ℤ)) p = -1)) :=
    @Nat.notMem_of_lt_sInf {k : ℕ | 1 ≤ k ∧
      (jacobiSym (k:ℤ) p = -1 ∨ jacobiSym (-(k:ℤ)) p = -1)} 2
      (show 2 < leastNonres p by omega)
  rw [he] at hmem
  have cube (x : ℤ) (hc : jacobiSym (x^3) p = -1) : jacobiSym x p = -1 := by
    rw [jacobiSym.pow_left] at hc
    rcases jacobiSym.trichotomy x p with h | h | h <;> simp_all
  rcases hmem.2 with h | h
  · exact h₂ ⟨by decide, Or.inl (cube 2 (by norm_num at h ⊢; exact h))⟩
  · exact h₂ ⟨by decide, Or.inr (cube (-2) (by norm_num at h ⊢; exact h))⟩

/-- Once both finite initial records have occurred, the two record conditions coincide. -/
theorem records_tail (h109 : a205535 109 = 6) (h241 : leastNonres 241 = 7)
    (p : ℕ) (hpast : 242 ≤ p) : IsRecord p ↔ IsA102295 p := by
  constructor
  · rintro ⟨hp,hprev⟩
    have hp2 : p ≠ 2 := by omega
    have high : 6 < a205535 p := by
      have := hprev 109 (by norm_num) (by omega)
      omega
    have hpScore := (scores hp hp2).2 high
    refine ⟨hp,hp2,?_⟩
    intro q hq hq2 hqp
    have := (scores hq hq2).1
    have := hprev q hq hqp
    omega
  · rintro ⟨hp,hp2,hprev⟩
    have hpScore := scores hp hp2
    have hmin : 7 < leastNonres p := by
      have := hprev 241 (by norm_num) (by decide) (by omega)
      omega
    have hne := least_ne_eight hp hp2
    have high : 6 < a205535 p := by omega
    have eq := hpScore.2 high
    refine ⟨hp,?_⟩
    intro q hq hqp
    by_cases q2 : q = 2
    · subst q
      have := a_le 2
      omega
    by_cases hqsmall : a205535 q ≤ 6
    · omega
    · have eq' := (scores hq q2).2 (by omega)
      have := hprev q hq q2 hqp
      omega

end A205532


open Polynomial OMA.S_oeis_a205532

namespace A205532
open PrimeBridge

private def nr (p : ℕ) (x : ℤ) : Bool :=
  decide ((x : ZMod p) ^ (p / 2) = -1)

private theorem nr_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (x : ℤ) :
    nr p x = true ↔ jacobiSym x p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := legendreSym.eq_pow p x
  rw [jacobiSym.legendreSym.to_jacobiSym] at h
  simp only [nr, decide_eq_true_eq, ← h]
  constructor
  · intro hc
    rcases jacobiSym.trichotomy x p with H | H | H
    · simp [H] at hc
    · rw [H] at hc
      push_cast at hc
      have two : ((2 : ℕ) : ZMod p) = 0 := by linear_combination hc
      exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp two))).elim
    · exact H
  · intro H
    simp [H]

private def under (p : ℕ) : ℕ :=
  if p = 2 then 1 else ((List.range 7).find? fun (y : ℕ) => nr p ((y:ℤ)^2-4)).getD 7

private def absol (p : ℕ) : ℕ :=
  ((List.range 8).find? (fun (k : ℕ) => decide (0 < k) && (nr p k || nr p (-(k:ℤ))))).getD 8

private theorem finite_checks : ∀ i : Fin 242, i.val.Prime → i.val ≠ 2 →
    let p := i.val
    let u := under p
    let r := absol p
    u ≤ p ∧ u < 7 ∧ nr p ((u:ℤ)^2-4) = true ∧
    (∀ y : Fin 7, y.val < u → nr p ((y.val:ℤ)^2-4) ≠ true) ∧
    1 ≤ r ∧ r < 8 ∧ (nr p r = true ∨ nr p (-(r:ℤ)) = true) ∧
    ∀ j : Fin 8, 1 ≤ j.val → j.val < r → nr p j.val ≠ true ∧ nr p (-(j.val:ℤ)) ≠ true :=
  by decide +kernel

private theorem at_two : a205535 2 = 1 := by
  have rem : (X ^ 3 : (ZMod 2)[X]) %ₘ (X^2+X+1) = 1 := by
    have mon : (X^2+X+1 : (ZMod 2)[X]).Monic := by monicity; decide
    have deg : (X^2+X+1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have hdiv : (X^2+X+1 : (ZMod 2)[X]) ∣ X^3 - 1 := ⟨X-1, by ring⟩
    rw [modByMonic_eq_of_dvd_sub mon hdiv]
    apply (modByMonic_eq_self_iff mon).mpr
    rw [degree_one, degree_eq_natDegree mon.ne_zero, deg]
    decide
  have htwo : (2 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := ZMod 2)) (show (2:ZMod 2) = 0 by decide)
  have ht : test 2 1 := by
    refine ⟨by decide +kernel, ?_, ?_⟩
    · change (X+2 : (ZMod 2)[X])^3 %ₘ (X^2-C 1*X+1) = C (5+2*1)
      simp only [htwo, add_zero, map_one, one_mul, CharTwo.sub_eq_add,
        show (5+2*1 : ZMod 2) = 1 by decide]
      exact rem
    · change (X+2 : (ZMod 2)[X])^3 %ₘ (X^2+C 1*X+1) = C (5-2*1)
      simp only [htwo, add_zero, map_one, one_mul, show (5-2*1 : ZMod 2) = 1 by decide]
      exact rem
  obtain ⟨y,hy,hytest,hmin⟩ := a_spec 2 ⟨1, by decide, ht⟩
  have low : y ≠ 0 := by
    rintro rfl
    exact (by decide +kernel : ¬ kron ((0:ℤ)^2-4) 2 = -1) hytest.2.1
  have high : y ≤ 1 := by
    by_contra! larger
    exact hmin 1 larger ⟨by decide,ht⟩
  omega

private theorem finite_scores {p : ℕ} (hp : p.Prime) (hbound : p < 242) (hp2 : p ≠ 2) :
    a205535 p = under p ∧ leastNonres p = absol p := by
  have : Fact p.Prime := ⟨hp⟩
  have cert := finite_checks ⟨p,hbound⟩ hp hp2
  dsimp only at cert
  obtain ⟨hup, hu7, hut, humin, hpos, hr8, hr, hrmin⟩ := cert
  have pass := key_test p hp2 (under p) ((nr_iff hp hp2 _).mp hut)
  obtain ⟨y,hy,hytest,hmin⟩ := a_spec p ⟨_,hup,pass⟩
  have le : y ≤ under p := by
    by_contra! larger
    exact hmin _ larger ⟨hup,pass⟩
  have ge : under p ≤ y := by
    by_contra! smaller
    exact humin ⟨y,by omega⟩ smaller ((nr_iff hp hp2 _).mpr (test_jac hp2 hytest.2))
  refine ⟨by omega, ?_⟩
  have mem : absol p ∈ {k : ℕ | 1 ≤ k ∧
      (jacobiSym (k:ℤ) p = -1 ∨ jacobiSym (-(k:ℤ)) p = -1)} :=
    ⟨hpos, hr.imp (nr_iff hp hp2 _).mp (nr_iff hp hp2 _).mp⟩
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_,mem⟩
  rintro j ⟨hj,jpos | jneg⟩
  · by_contra! smaller
    exact (hrmin ⟨j,by omega⟩ hj smaller).1 ((nr_iff hp hp2 _).mpr jpos)
  · by_contra! smaller
    exact (hrmin ⟨j,by omega⟩ hj smaller).2 ((nr_iff hp hp2 _).mpr jneg)

private theorem finite_under {p : ℕ} (hp : p.Prime) (hb : p < 242) : a205535 p = under p := by
  rcases eq_or_ne p 2 with rfl | h
  · exact at_two
  · exact (finite_scores hp hb h).1

private def recU (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : Fin p, q.val.Prime → under q.val < under p

private def recR (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∀ q : Fin p, q.val.Prime → q.val ≠ 2 → absol q.val < absol p

private instance (p : ℕ) : Decidable (recU p) := by unfold recU; infer_instance
private instance (p : ℕ) : Decidable (recR p) := by unfold recR; infer_instance

private theorem under_records {p : ℕ} (hb : p < 242) : IsRecord p ↔ recU p := by
  constructor
  · rintro ⟨hp,prev⟩
    refine ⟨hp, fun q hq => ?_⟩
    have h := prev q.val hq q.isLt
    rw [finite_under hq (q.isLt.trans hb), finite_under hp hb] at h
    exact_mod_cast h
  · rintro ⟨hp,prev⟩
    refine ⟨hp, fun q hq hqp => ?_⟩
    rw [finite_under hq (hqp.trans hb), finite_under hp hb]
    exact_mod_cast prev ⟨q,hqp⟩ hq

private theorem absolute_records {p : ℕ} (hb : p < 242) : IsA102295 p ↔ recR p := by
  constructor
  · rintro ⟨hp,hp2,prev⟩
    refine ⟨hp,hp2,fun q hq hq2 => ?_⟩
    have h := prev q.val hq hq2 q.isLt
    rwa [(finite_scores hq (q.isLt.trans hb) hq2).2, (finite_scores hp hb hp2).2] at h
  · rintro ⟨hp,hp2,prev⟩
    refine ⟨hp,hp2,fun q hq hq2 hqp => ?_⟩
    rw [(finite_scores hq (hqp.trans hb) hq2).2, (finite_scores hp hb hp2).2]
    exact prev ⟨q,hqp⟩ hq hq2

private theorem count_agrees {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (b : ℕ) (pair : ∀ i < b, P i ↔ Q i) : Nat.count P b = Nat.count Q b := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact pair i (Finset.mem_range.mp hi)

private theorem under_count : Nat.count recU 242 = 4 := by decide +kernel
private theorem absolute_count : Nat.count recR 242 = 5 := by decide +kernel

theorem initial_data [DecidablePred IsRecord] [DecidablePred IsA102295] :
    a205535 109 = 6 ∧ leastNonres 241 = 7 ∧ Nat.count IsRecord 242 = 4 ∧
      Nat.count IsA102295 242 = 5 := by
  refine ⟨?_, ?_, (count_agrees 242 (fun _ hi => under_records hi)).trans under_count,
    (count_agrees 242 (fun _ hi => absolute_records hi)).trans absolute_count⟩
  · rw [finite_under (by norm_num : Nat.Prime 109) (by decide)]
    decide +kernel
  · rw [(finite_scores (by norm_num : Nat.Prime 241) (by decide) (by decide)).2]
    decide +kernel

end A205532


open OMA.S_oeis_a205532 in
theorem OMA.solution : type_of% @OMA.S_oeis_a205532.main := by
  classical
  intro k hk
  obtain ⟨h109,h241,hcount₁,hcount₂⟩ := A205532.initial_data
  exact A205532.nth_align 242 4 hcount₁ hcount₂ (A205532.records_tail h109 h241) k hk
