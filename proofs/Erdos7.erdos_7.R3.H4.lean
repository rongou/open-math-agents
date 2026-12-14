import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-!
# An odd covering from the residue fibers

We formalize the power-branch construction in the proof of Theorem 3.2 of
Harrington, Sun and Wong, *Covering systems with odd moduli* (arXiv:2104.00602).
The first nonzero base-`p` digit selects a fiber. A fresh odd prime provides
distinct moduli for the integers whose initial digits all vanish.

The lemmas `first_digit` and `exponent_of_class` are adapted from the merged
`proofs/Erdos7.erdos_7.R1.H2.lean`.
-/

namespace PowerBranch

/-- An integer either has a zero prefix of length n in base p, or has a first
nonzero digit somewhere in that prefix. The statement works for negative integers. -/
private theorem first_digit (p : ℕ) (hp : 0 < p) (z : ℤ) (n : ℕ) :
    (p : ℤ)^n ∣ z ∨ ∃ j < n, ∃ r : Fin p, 0 < r.val ∧
      (p : ℤ)^j * (r.val : ℤ) ≡ z [ZMOD (p : ℤ)^(j+1)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨q, hq⟩ | ⟨j, hj, r, hr, hz⟩
    · by_cases hd : (p : ℤ) ∣ q
      · obtain ⟨k, hk⟩ := hd
        exact Or.inl ⟨k, by rw [hq, hk, pow_succ, mul_assoc]⟩
      · have hpos : (0 : ℤ) < p := by exact_mod_cast hp
        have h0 := Int.emod_nonneg q (ne_of_gt hpos)
        have hlt := Int.emod_lt_of_pos q hpos
        have hn := mt Int.dvd_iff_emod_eq_zero.mpr hd
        let r : Fin p := ⟨(q % p).toNat, by omega⟩
        have hr : (r.val : ℤ) = q % p := Int.toNat_of_nonneg h0
        refine Or.inr ⟨n, Nat.lt_succ_self _, r, ?_, ?_⟩
        · change 0 < (q % p).toNat
          omega
        · rw [hr, hq, pow_succ]
          exact (Int.mod_modEq q p).mul_left'
    · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, r, hr, hz⟩

/-- The exponent is recovered uniquely because the auxiliary multiplier is
coprime to p. -/
private theorem exponent_of_class (p d j : ℕ) (prime : p.Prime) (hd : 0 < d)
    (cop : p.Coprime d) : (p^j * d).factorization p = j := by
  have hn : ¬p ∣ d := prime.coprime_iff_not_dvd.mp cop
  rw [Nat.factorization_mul (pow_ne_zero _ prime.ne_zero) hd.ne',
    Finsupp.add_apply, prime.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hn]
  simp

/-- Glue two congruences using the Bézout coefficients of their moduli. -/
private def combine (m n : ℕ) (u v : ℤ) : ℤ :=
  u * n * Nat.gcdB m n + v * m * Nat.gcdA m n

private theorem combine_hits {m n : ℕ} (h : m.Coprime n) {u v z : ℤ}
    (hu : u ≡ z [ZMOD (m : ℤ)]) (hv : v ≡ z [ZMOD (n : ℤ)]) :
    (((m * n : ℕ) : ℤ) ∣ z - combine m n u v) := by
  have bez := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at bez
  have left : u ≡ combine m n u v [ZMOD (m : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(v-u) * Nat.gcdA m n, ?_⟩
    unfold combine
    linear_combination -u * bez
  have right : v ≡ combine m n u v [ZMOD (n : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨(u-v) * Nat.gcdB m n, ?_⟩
    unfold combine
    linear_combination -v * bez
  rw [Nat.cast_mul, ← Int.modEq_iff_dvd]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)).mp
    ⟨left.symm.trans hu, right.symm.trans hv⟩

end PowerBranch

open PowerBranch

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  classical
  rintro p ⟨B, L, hp, hp3, hB, hL, cover, uniqueB, uniqueL⟩
  let T := B ∪ Finset.univ.biUnion L
  let bound := T.sup Prod.fst
  obtain ⟨q, hq, primeq⟩ := Nat.exists_infinite_primes (p + bound + 1)
  have p_lt_q : p < q := by omega
  have qodd : Odd q := primeq.odd_of_ne_two (by omega)
  have podd : Odd p := hp.odd_of_ne_two (by omega)
  have pcq : p.Coprime q := (Nat.coprime_primes hp primeq).mpr p_lt_q.ne
  have base_lt (c) (hc : c ∈ B) : c.1 < q := by
    have := Finset.le_sup (f := Prod.fst) (show c ∈ T from Finset.mem_union_left _ hc)
    change c.1 ≤ bound at this
    omega
  have fiber_lt (r : Fin p) (c) (hc : c ∈ L r) : c.1 < q := by
    have := Finset.le_sup (f := Prod.fst) (show c ∈ T from
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hc⟩))
    change c.1 ≤ bound at this
    omega

  -- A base modulus prescribes one residue. A lifted core prescribes both
  -- a digit and a residue, even when it also occurs among the base moduli.
  let base (m : ℕ) : ℤ :=
    if h : ∃ t : ℤ, (m,t) ∈ B then h.choose else 0
  have base_eq (c) (hc : c ∈ B) : base c.1 = c.2 := by
    have h : ∃ t : ℤ, (c.1,t) ∈ B := ⟨c.2, hc⟩
    simpa only [base, dif_pos h] using
      congrArg Prod.snd (uniqueB _ h.choose_spec c hc rfl)
  let fiber (m : ℕ) : Fin p × ℤ :=
    if h : ∃ w : Fin p × ℤ, (m,w.2) ∈ L w.1 then h.choose else (⟨0,hp.pos⟩,0)
  have fiber_eq (r : Fin p) (c) (hc : c ∈ L r) : fiber c.1 = (r,c.2) := by
    have h : ∃ w : Fin p × ℤ, (c.1,w.2) ∈ L w.1 := ⟨(r,c.2),hc⟩
    obtain ⟨hr,ht⟩ := uniqueL _ r _ h.choose_spec c hc rfl
    have hs : h.choose.2 = c.2 := congrArg (fun v : ℕ × ℤ => v.2) ht
    exact (dif_pos h).trans (Prod.ext hr hs)

  -- In modulus p^i * m the exponent and the p-free core can be read back
  -- uniquely. The fresh core q closes the branch of zero digits.
  let residue (i m : ℕ) : ℤ :=
    if m = q then combine (p^i) q 0 i
    else if i = 0 then base m
    else if m = 1 then (p : ℤ)^(i-1)
    else combine (p^i) m ((p : ℤ)^(i-1) * ((fiber m).1.val : ℤ)) (fiber m).2
  let a (n : ℕ) : ℤ :=
    let i := n.factorization p
    residue i (n / p^i)
  have read_back (i m : ℕ) (hm : 0 < m) (cop : p.Coprime m) :
      a (p^i*m) = residue i m := by
    have he := exponent_of_class p m i hp hm cop
    simp [a, he, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
  -- Every modulus used below lies in this finite interval.
  let S := (Finset.Icc 2 (p^q*q)).filter Odd
  have member (i m : ℕ) (hi : i ≤ q) (hm : m ≤ q) (odd : Odd m)
      (large : 1 < p^i*m) : p^i*m ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨large, Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hi) hm⟩, (podd.pow).mul odd⟩
  refine ⟨S, a, ?_, ?_⟩
  · intro d hd
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
  intro z
  rcases first_digit p hp.pos z q with zeros | ⟨j,hj,r,hr,digit⟩
  · -- Pick the tail modulus p^i*q according to z modulo q.
    let i := (z % (q : ℤ)).toNat
    have posq : (0 : ℤ) < q := by exact_mod_cast primeq.pos
    have nonneg := Int.emod_nonneg z posq.ne'
    have ltq := Int.emod_lt_of_pos z posq
    have ilt : i < q := by dsimp [i]; omega
    have ires : (i : ℤ) ≡ z [ZMOD (q : ℤ)] := by
      simpa only [i, Int.toNat_of_nonneg nonneg] using Int.mod_modEq z q
    have izero : (p : ℤ)^i ∣ z := (pow_dvd_pow (p : ℤ) ilt.le).trans zeros
    have mpos : 1 < p^i*q := by
      have := Nat.le_mul_of_pos_left q (pow_pos hp.pos i)
      omega
    refine ⟨p^i*q, member i q ilt.le le_rfl qodd mpos, ?_⟩
    rw [read_back i q primeq.pos pcq]
    simp only [residue, if_true]
    apply combine_hits (pcq.pow_left i) _ ires
    simpa using izero.zero_modEq_int
  · have jp : j+1 ≤ q := hj
    have pp : 1 < p^(j+1) := one_lt_pow₀ hp.one_lt (by omega)
    by_cases one : r.val = 1
    · refine ⟨p^(j+1)*1, member (j+1) 1 jp (by omega) (by decide) (by simpa using pp), ?_⟩
      rw [read_back (j+1) 1 (by decide) (Nat.coprime_one_right _)]
      have qne : 1 ≠ q := by omega
      simpa [residue, qne, one] using digit.dvd
    · rcases cover r (by omega) z with ⟨c,hc,hz⟩ | ⟨c,hc,hz⟩
      · obtain ⟨gt, ho, nd⟩ := hB c hc
        have small := base_lt c hc
        refine ⟨p^0*c.1, member 0 c.1 (by omega) small.le ho (by simpa using gt), ?_⟩
        rw [read_back 0 c.1 (by omega) (hp.coprime_iff_not_dvd.mpr nd)]
        simpa [residue, small.ne, base_eq c hc] using hz
      · obtain ⟨gt, ho, nd⟩ := hL r c hc
        have small := fiber_lt r c hc
        have cop := hp.coprime_iff_not_dvd.mpr nd
        have mpos : 1 < p^(j+1)*c.1 := by
          have := Nat.le_mul_of_pos_left c.1 (pow_pos hp.pos (j+1))
          omega
        refine ⟨p^(j+1)*c.1, member (j+1) c.1 jp small.le ho mpos, ?_⟩
        rw [read_back (j+1) c.1 (by omega) cop]
        simp only [residue, if_neg small.ne, Nat.succ_ne_zero, if_false, if_neg gt.ne',
          Nat.add_sub_cancel, fiber_eq r c hc]
        exact combine_hits (cop.pow_left _) (by simpa using digit) (Int.modEq_iff_dvd.mpr hz)
