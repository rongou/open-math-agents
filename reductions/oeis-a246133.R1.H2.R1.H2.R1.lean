import OMAReductions.R_oeis_a246133_R1_H2_R1
import Mathlib.Data.Nat.Digits.Defs

/-!
# Reduction of step oeis-a246133.R1.H2.R1.H2 via Kummer-Lucas and Zhao mod p^5

Isolates two provable ingredients from the arithmetic core of the odd non-prime-power case:
* `H1`: Kummer-Lucas base-p formula for `Nat.centralBinom m` modulo `p` (odd prime `p`).
* `H2`: Zhao supercongruence `Nat.centralBinom (p * m)` modulo `p ^ 5` for primes `p ≥ 7`.
* `H3`: The remaining arithmetic core with those congruences as hypotheses.
-/

namespace OMA.R_oeis_a246133_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p →
    Nat.centralBinom m ≡
      ((Nat.digits p m).map (fun d => if 2 * d < p then Nat.centralBinom d else 0)).prod [MOD p]

def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 7 ≤ p →
    (Nat.centralBinom (p * m) : ZMod (p ^ 5)) =
      (Nat.centralBinom m : ZMod (p ^ 5)) *
        (1 + 2 * (m : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹)

def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ IsPrimePow n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p])) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3]) →
    (3 ∣ n →
      Nat.centralBinom (n / 3 ^ n.factorization 3) *
        (1 + 9 * (n / 3 ^ n.factorization 3) ^ 3) ≡ 2 [MOD 27]) →
    (∀ p : ℕ, p.Prime → 7 ≤ p → 2 ≤ n.factorization p →
      (Nat.centralBinom (n / p ^ n.factorization p) : ZMod (p ^ 5)) *
        (1 + 2 * ((n / p ^ n.factorization p : ℕ) : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹) = 2) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧
      ¬ Nat.centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)]) ∨
    (3 ∣ n ∧ ¬ Nat.centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2
      [MOD 3 ^ (3 * n.factorization 3)])

/-- Lifting `Nat.centralBinom (p ^ j * c)` down to `Nat.centralBinom c` modulo `p ^ 3` for `p ≥ 5`. -/
lemma cb_pow_modEq_p3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c : ℕ) :
    Nat.centralBinom (p ^ j * c) ≡ Nat.centralBinom c [MOD p ^ 3] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hJ := OMA.R_oeis_a246133_R1_H2_R1.jacobsthal p hp hp5 j c
    have hdvd : p ^ 3 ∣ (p ^ (j + 1)) ^ 3 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    exact (hJ.of_dvd hdvd).trans ih

/-- Lifting `Nat.centralBinom (p ^ (j + 1) * c)` down to `Nat.centralBinom (p * c)` modulo `p ^ 5`
for `p ≥ 5`. -/
lemma cb_pow_succ_modEq_p5 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (j c : ℕ) :
    Nat.centralBinom (p ^ (j + 1) * c) ≡ Nat.centralBinom (p * c) [MOD p ^ 5] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    have hJ := OMA.R_oeis_a246133_R1_H2_R1.jacobsthal p hp hp5 (j + 1) c
    have hdvd : p ^ 5 ∣ (p ^ (j + 1 + 1)) ^ 3 := by
      rw [← pow_mul]
      exact pow_dvd_pow p (by omega)
    exact (hJ.of_dvd hdvd).trans ih

lemma not_three_dvd_prod_three (m : ℕ) :
    ¬ 3 ∣ ∏ i ∈ Finset.range m, ((3 * i + 1) * (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h1 | h2
    · exact ih h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h2 with h3 | h4 <;> omega

/-- Periodicity of the 3-coprime block product modulo `27` with period `18`. -/
lemma prod_three_mod27_add (q r : ℕ) :
    ((∏ i ∈ Finset.range (18 * q + r), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) =
      ((∏ i ∈ Finset.range r, ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) := by
  rw [Finset.prod_range_add, Nat.cast_mul]
  have h1 : ((∏ i ∈ Finset.range (18 * q), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) = 1 := by
    rw [show 18 * q = 3 * (6 * q) by ring, OMA.R_oeis_a246133_R1.prod_three_block (6 * q)]
    rw [show 6 * q = 2 * (3 * q) by ring, pow_mul]
    norm_num
  have h2 : ((∏ i ∈ Finset.range r, ((3 * (18 * q + i) + 1) * (3 * (18 * q + i) + 2)) : ℕ) : ZMod 27) =
      ((∏ i ∈ Finset.range r, ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) := by
    rw [Nat.cast_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h54 : (54 : ZMod 27) = 0 := by decide
    push_cast
    have e1 : 3 * (18 * (q : ZMod 27) + (i : ZMod 27)) + 1 = 3 * (i : ZMod 27) + 1 := by
      linear_combination (q : ZMod 27) * h54
    have e2 : 3 * (18 * (q : ZMod 27) + (i : ZMod 27)) + 2 = 3 * (i : ZMod 27) + 2 := by
      linear_combination (q : ZMod 27) * h54
    rw [e1, e2]
  rw [h1, one_mul, h2]

lemma prod_three_fin18_eq (r : Fin 18) :
    (∏ i ∈ Finset.range (2 * r.val), ((3 * (i : ZMod 27) + 1) * (3 * (i : ZMod 27) + 2))) =
      (∏ i ∈ Finset.range r.val, ((3 * (i : ZMod 27) + 1) * (3 * (i : ZMod 27) + 2))) ^ 2 *
        (1 + 9 * (r.val : ZMod 27) ^ 3) := by
  revert r
  decide

/-- Base case `k = 1` of the 3-adic congruence modulo `27`:
`C(6m, 3m) ≡ C(2m, m) * (1 + 9 * m^3) [MOD 27]` for all `m`. -/
lemma cb_three_mul_mod27 (m : ℕ) :
    Nat.centralBinom (3 * m) ≡ Nat.centralBinom m * (1 + 9 * m ^ 3) [MOD 27] := by
  have hm : m = 18 * (m / 18) + m % 18 := (Nat.div_add_mod m 18).symm
  have hP : ((∏ i ∈ Finset.range m, ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) =
      ((∏ i ∈ Finset.range (m % 18), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) := by
    conv_lhs => rw [hm]
    exact prod_three_mod27_add (m / 18) (m % 18)
  have hQ : ((∏ i ∈ Finset.range (2 * m), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) =
      ((∏ i ∈ Finset.range (2 * (m % 18)), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) := by
    conv_lhs => rw [hm, show 2 * (18 * (m / 18) + m % 18) = 18 * (2 * (m / 18)) + 2 * (m % 18) by ring]
    exact prod_three_mod27_add (2 * (m / 18)) (2 * (m % 18))
  have h19 : (1 + 9 * (m : ZMod 27) ^ 3) = 1 + 9 * ((m % 18 : ℕ) : ZMod 27) ^ 3 := by
    have h27 : (27 : ZMod 27) = 0 := ZMod.natCast_self 27
    set q : ZMod 27 := ((m / 18 : ℕ) : ZMod 27)
    set r : ZMod 27 := ((m % 18 : ℕ) : ZMod 27)
    have hmz : (m : ZMod 27) = 18 * q + r := by
      have hm' := congrArg (Nat.cast : ℕ → ZMod 27) hm
      push_cast at hm'
      exact hm'
    rw [hmz]
    linear_combination (6 * q * ((18 * q + r) ^ 2 + (18 * q + r) * r + r ^ 2)) * h27
  have hr := prod_three_fin18_eq ⟨m % 18, Nat.mod_lt m (by norm_num)⟩
  dsimp only at hr
  have hPQ : ((∏ i ∈ Finset.range (2 * m), ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) =
      ((∏ i ∈ Finset.range m, ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) ^ 2 *
        (1 + 9 * (m : ZMod 27) ^ 3) := by
    rw [hQ, hP, h19]
    push_cast
    exact hr
  have htrip := congrArg (Nat.cast : ℕ → ZMod 27) (OMA.R_oeis_a246133_R1.cb_triple m)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hPQ] at htrip
  have hunit : IsUnit (((∏ i ∈ Finset.range m, ((3 * i + 1) * (3 * i + 2)) : ℕ) : ZMod 27) ^ 2) := by
    refine IsUnit.pow 2 ?_
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (not_three_dvd_prod_three m)).symm
  have hres : (Nat.centralBinom (3 * m) : ZMod 27) =
      (Nat.centralBinom m : ZMod 27) * (1 + 9 * (m : ZMod 27) ^ 3) := by
    refine hunit.mul_right_cancel ?_
    rw [htrip]
    ring
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact hres

lemma cb_three_pow_succ_mod27 (j c : ℕ) :
    Nat.centralBinom (3 ^ (j + 1) * c) ≡ Nat.centralBinom (3 * c) [MOD 27] := by
  induction j with
  | zero => simp; rfl
  | succ j ih =>
    rw [← ZMod.natCast_eq_natCast_iff] at ih ⊢
    rw [show 3 ^ (j + 1 + 1) * c = 3 * (3 * (3 ^ j * c)) by ring,
      OMA.R_oeis_a246133_R1.cb_nine_mod (3 ^ j * c),
      show 3 * (3 ^ j * c) = 3 ^ (j + 1) * c by ring]
    exact ih

/-- 3-adic lifting modulo `27` for any exponent `j`. -/
lemma cb_three_pow_mul_mod27 (j c : ℕ) :
    Nat.centralBinom (3 ^ j * c) * (1 + 9 * (3 ^ j * c) ^ 3) ≡
      Nat.centralBinom c * (1 + 9 * c ^ 3) [MOD 27] := by
  cases j with
  | zero => simp; rfl
  | succ j =>
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hcb : (Nat.centralBinom (3 ^ (j + 1) * c) : ZMod 27) =
        (Nat.centralBinom c : ZMod 27) * (1 + 9 * (c : ZMod 27) ^ 3) := by
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ 27).2 (cb_three_pow_succ_mod27 j c)
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ 27).2 (cb_three_mul_mod27 c)
      push_cast at h2
      exact h1.trans h2
    have hpow : (1 + 9 * ((3 : ZMod 27) ^ (j + 1) * (c : ZMod 27)) ^ 3) = 1 := by
      have h27 : (27 : ZMod 27) = 0 := ZMod.natCast_self 27
      have e : ((3 : ZMod 27) ^ (j + 1) * (c : ZMod 27)) ^ 3 =
          27 * ((3 : ZMod 27) ^ j * (c : ZMod 27)) ^ 3 := by ring
      rw [e, h27, zero_mul, mul_zero, add_zero]
    rw [hcb, hpow, mul_one]

lemma exists_split_compl (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    ∃ j c : ℕ, n / p ^ n.factorization p = c ∧ n / p = p ^ j * c ∧ n.factorization p = j + 1 := by
  obtain ⟨j, c, hn_eq, hdiv, hfac⟩ := OMA.R_oeis_a246133_R1_H2_R1.exists_split n p hn hp hpn
  have hc_eq : n / p ^ n.factorization p = c := by
    rw [hfac, hn_eq]
    exact Nat.mul_div_cancel_left c (pow_pos hp.pos (j + 1))
  exact ⟨j, c, hc_eq, hdiv, hfac⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hodd hn1 hnpp
  by_contra hneg
  have hp_ge5 : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p) ≡ 2 [MOD p ^ (3 * n.factorization p)] := by
    intro p hp hp5 hpn
    by_contra hbad
    exact hneg (Or.inl ⟨p, hp, hp5, hpn, hbad⟩)
  have h3_div : 3 ∣ n →
      Nat.centralBinom (n / 3) * (1 + 9 * (n / 3) ^ 3) ≡ 2 [MOD 3 ^ (3 * n.factorization 3)] := by
    intro h3n
    by_contra hbad
    exact hneg (Or.inr ⟨h3n, hbad⟩)
  have hn0 : n ≠ 0 := by omega
  have hcore2 : ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
      Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p ^ 3] := by
    intro p hp hp5 hpn
    obtain ⟨j, c, hc_eq, hdiv, hfac⟩ := exists_split_compl n p hn0 hp hpn
    rw [hc_eq]
    have hmod := hp_ge5 p hp hp5 hpn
    rw [hdiv, hfac] at hmod
    have hdvd : p ^ 3 ∣ p ^ (3 * (j + 1)) := pow_dvd_pow p (by omega)
    exact (cb_pow_modEq_p3 p hp hp5 j c).symm.trans (hmod.of_dvd hdvd)
  have hcore3 : 3 ∣ n →
      Nat.centralBinom (n / 3 ^ n.factorization 3) *
        (1 + 9 * (n / 3 ^ n.factorization 3) ^ 3) ≡ 2 [MOD 27] := by
    intro h3n
    obtain ⟨j, c, hc_eq, hdiv, hfac⟩ := exists_split_compl n 3 hn0 Nat.prime_three h3n
    rw [hc_eq]
    have hmod := h3_div h3n
    rw [hdiv, hfac] at hmod
    have hdvd : 27 ∣ 3 ^ (3 * (j + 1)) := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact pow_dvd_pow 3 (by omega)
    exact (cb_three_pow_mul_mod27 j c).symm.trans (hmod.of_dvd hdvd)
  have hcore4 : ∀ p : ℕ, p.Prime → 7 ≤ p → 2 ≤ n.factorization p →
      (Nat.centralBinom (n / p ^ n.factorization p) : ZMod (p ^ 5)) *
        (1 + 2 * ((n / p ^ n.factorization p : ℕ) : ZMod (p ^ 5)) ^ 3 * (p : ZMod (p ^ 5)) *
          ∑ k ∈ Finset.Ico 1 p, ((k : ZMod (p ^ 5)))⁻¹) = 2 := by
    intro p hp hp7 h2le
    have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn0).2 (by omega)
    obtain ⟨j, c, hc_eq, hdiv, hfac⟩ := exists_split_compl n p hn0 hp hpn
    rw [hc_eq, ← h2 p c hp hp7]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hmod := hp_ge5 p hp (by omega) hpn
    rw [hdiv, hfac] at hmod
    have hdvd : p ^ 5 ∣ p ^ (3 * (i + 1 + 1)) := pow_dvd_pow p (by omega)
    have hpc : Nat.centralBinom (p * c) ≡ 2 [MOD p ^ 5] :=
      (cb_pow_succ_modEq_p5 p hp (by omega) i c).symm.trans (hmod.of_dvd hdvd)
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ (p ^ 5)).2 hpc
    push_cast at hcast
    exact hcast
  have hcore1 : ∀ p : ℕ, p.Prime → p ∣ n →
      (∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p) ∧
      (((Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom).prod ≡ 2 [MOD p]) := by
    intro p hp hpn
    have hodd_p : Odd p := by
      rcases Nat.even_or_odd p with he | ho
      · have hp2 : p = 2 := (Nat.Prime.even_iff hp).1 he
        rw [hp2] at hpn
        exact absurd (even_iff_two_dvd.2 hpn) (Nat.not_even_iff_odd.2 hodd)
      · exact ho
    have hp2lt : 2 < p := by
      have := hp.two_le
      rcases Nat.eq_or_lt_of_le this with h2e | hlt
      · subst h2e
        exact absurd hodd_p (by decide)
      · exact hlt
    have hcb_mod : Nat.centralBinom (n / p ^ n.factorization p) ≡ 2 [MOD p] := by
      by_cases hp5 : 5 ≤ p
      · exact (hcore2 p hp hp5 hpn).of_dvd (dvd_pow_self p (by norm_num))
      · have hp34 : p = 3 ∨ p = 4 := by omega
        rcases hp34 with rfl | rfl
        · have h3mod := (hcore3 hpn).of_dvd (show 3 ∣ 27 by norm_num)
          have h19 : 1 + 9 * (n / 3 ^ n.factorization 3) ^ 3 ≡ 1 [MOD 3] := by
            rw [Nat.ModEq, show 1 + 9 * (n / 3 ^ n.factorization 3) ^ 3 =
              1 + 3 * (3 * (n / 3 ^ n.factorization 3) ^ 3) by ring, Nat.add_mul_mod_self_left]
          have hmul : Nat.centralBinom (n / 3 ^ n.factorization 3) *
              (1 + 9 * (n / 3 ^ n.factorization 3) ^ 3) ≡
              Nat.centralBinom (n / 3 ^ n.factorization 3) * 1 [MOD 3] :=
            Nat.ModEq.mul_left _ h19
          rw [mul_one] at hmul
          exact hmul.symm.trans h3mod
        · exact absurd hp (by norm_num)
    have hluc := h1 p (n / p ^ n.factorization p) hp hodd_p
    have hprod_mod : ((Nat.digits p (n / p ^ n.factorization p)).map
        (fun d => if 2 * d < p then Nat.centralBinom d else 0)).prod ≡ 2 [MOD p] :=
      hluc.symm.trans hcb_mod
    have hdigits : ∀ d ∈ Nat.digits p (n / p ^ n.factorization p), 2 * d < p := by
      intro d hd
      by_contra hnot
      have h0mem : 0 ∈ (Nat.digits p (n / p ^ n.factorization p)).map
          (fun d => if 2 * d < p then Nat.centralBinom d else 0) :=
        List.mem_map.2 ⟨d, hd, if_neg hnot⟩
      rw [List.prod_eq_zero h0mem] at hprod_mod
      have hp_dvd_2 : p ∣ 2 := Nat.modEq_zero_iff_dvd.1 hprod_mod.symm
      have := Nat.le_of_dvd (by norm_num) hp_dvd_2
      omega
    refine ⟨hdigits, ?_⟩
    have hmap : (Nat.digits p (n / p ^ n.factorization p)).map
        (fun d => if 2 * d < p then Nat.centralBinom d else 0) =
        (Nat.digits p (n / p ^ n.factorization p)).map Nat.centralBinom :=
      List.map_congr_left (fun d hd => if_pos (hdigits d hd))
    rwa [hmap] at hprod_mod
  exact hneg (h3 n hodd hn1 hnpp hcore1 hcore2 hcore3 hcore4)

end OMA.R_oeis_a246133_R1_H2_R1_H2_R1
