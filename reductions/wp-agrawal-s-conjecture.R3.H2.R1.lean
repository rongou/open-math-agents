import OMAReductions.R_wp_agrawal_s_conjecture_R3

/-!
# Two arithmetic obstructions to the Agrawal congruence

Credit: @Ethant35. The change of coefficient modulus and the repeated-prime
argument follow @perturbedmuffin and the R2.H2.R1 reduction. The proof of the
small periods is from R3. The cofactor and harmonic bounds below use two
different applications of polynomial differentiation.

* For squarefree n, at every p dividing n, the cofactor m = n / p must
  exceed twice the prime-power period r. Its signed binomial coefficients,
  grouped by index modulo r, must sum to zero in each group modulo p.
* A repeated prime must annihilate all the reciprocal sums at some period
  r equal to 9, 16, or a prime at least 5. Necessarily (r+1)^2 ≤ 2(p-1).

The two remaining questions involve only finite sums in prime fields and
ordinary arithmetic.
-/

open Polynomial Finset
namespace OMA.R_wp_agrawal_s_conjecture_R3_H2_R1

/-- Simultaneous binomial congruences for large squarefree cofactors. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    IsPrimePow r → ¬ r ∣ 24 → n.Coprime r →
    (∀ p : ℕ, p.Prime → p ∣ n →
      let m := n / p
      2*r < m ∧ ∀ j < r,
        ∑ i ∈ (Ico 1 m).filter (fun i => i % r = j),
          (-1 : ZMod p)^(m-i) * (m.choose i : ZMod p) = 0) →
    n^2 ≡ 1 [MOD r]

/-- Non-vanishing of at least one reciprocal sum at a minimal period. -/
def H2 : Prop :=
  ∀ p r : ℕ, p.Prime → Odd p → ((r.Prime ∧ 5 ≤ r) ∨ r = 9 ∨ r = 16) →
    (r+1)^2 ≤ 2*(p-1) →
    ∃ j < r, ∑ i ∈ (Ico 1 p).filter (fun i => i % r = j), (i : ZMod p)⁻¹ ≠ 0

section
variable {p m r a : ℕ} [Fact p.Prime]

private lemma power_degree (k : ℕ) :
    ((X : (ZMod p)[X]) ^ k - 1).natDegree = k := by
  simpa only [map_one] using (natDegree_X_pow_sub_C (n := k) (r := (1 : ZMod p)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-agrawal-s-conjecture.R1.lean#L93-L107 (via LTS Wiki)
private lemma residual_degree {c : ℕ} (hm : 1 < m) :
    ((X - 1 : (ZMod c)[X]) ^ m - (X ^ m - 1)).natDegree ≤ m - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have h0 : k ≠ 0 := by omega
  rw [show (X - 1 : (ZMod c)[X]) = X + C (-1) by simp [sub_eq_add_neg],
    coeff_sub, coeff_X_add_C_pow, coeff_sub]
  rcases (show m ≤ k by omega).eq_or_lt with e|e
  · subst k
    simp [coeff_one, show m ≠ 0 by omega]
  · simp [coeff_X_pow, coeff_one, e.ne', h0, Nat.choose_eq_zero_of_lt e]

private lemma residual_nonzero (hm : 1 < m) (hc : (m : ZMod p) ≠ 0) :
    (X - 1 : (ZMod p)[X]) ^ m - (X ^ m - 1) ≠ 0 := by
  intro h
  have e := congrArg (fun f : (ZMod p)[X] => (derivative f).eval 1) h
  simp [derivative_pow, show m - 1 ≠ 0 by omega] at e
  exact hc e

private lemma differential (hm : 1 < m) :
    let F := (X - 1 : (ZMod p)[X]) ^ m - (X ^ m - 1)
    X * (X-1) * derivative F - C (m : ZMod p) * X * F =
      C (m : ZMod p) * (X ^ m - X) := by
  dsimp only
  rw [derivative_sub, derivative_sub, derivative_pow, derivative_X_pow,
    derivative_sub, derivative_X, derivative_one]
  have h (t : (ZMod p)[X]) : t ^ m = t ^ (m - 1) * t :=
    (pow_succ t (m-1) |>.symm.trans (by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)])).symm
  rw [h (X-1), h X]
  ring

private lemma quotient_dvd (hm : 1 < m) (hr : 1 < r) (ha : m = r + a)
    (Q : (ZMod p)[X]) (he : (X-1)^m - (X^m - 1) = (X^r-1) * Q) :
    X^r - 1 ∣ C (r : ZMod p) * (X-1) * Q - C (m : ZMod p) * (X^a-X) := by
  have hd := differential (p := p) hm
  dsimp only at hd
  rw [he, derivative_mul, derivative_sub, derivative_X_pow, derivative_one,
    show (X : (ZMod p)[X]) ^ m = X ^ r * X ^ a by rw [← pow_add, ha]] at hd
  have hxr : (X : (ZMod p)[X]) ^ r = X ^ (r - 1) * X := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  refine ⟨C (m : ZMod p) * X^a - C (r : ZMod p) * (X-1) * Q -
    X * (X-1) * derivative Q + C (m : ZMod p) * X * Q, ?_⟩
  rw [hxr] at hd ⊢
  linear_combination hd

/-- When the cofactor is below twice the period the quotient in the
differentiated congruence has too small degree for even a single wrap. -/
private lemma quotient_exact (hm : 1 < m) (hr : 1 < r) (hlt : m < 2*r)
    (hc : (m : ZMod p) ≠ 0) (ha : m = r + a)
    (Q : (ZMod p)[X]) (he : (X-1)^m - (X^m - 1) = (X^r-1) * Q) :
    C (r : ZMod p) * (X-1) * Q = C (m : ZMod p) * (X^a-X) := by
  have hd := residual_degree (c := p) hm
  have hn := residual_nonzero hm hc
  rw [he] at hd hn
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), power_degree] at hd
  by_contra h
  have hb := natDegree_le_of_dvd (quotient_dvd hm hr ha Q he) (sub_ne_zero.mpr h)
  rw [power_degree] at hb
  apply (not_lt_of_ge hb)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · apply lt_of_le_of_lt (natDegree_mul_le)
    apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _)
    rw [natDegree_C]
    have hx : (X - 1 : (ZMod p)[X]).natDegree = 1 := by simpa using power_degree (p := p) 1
    rw [hx]
    omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_C, zero_add]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_X_pow, natDegree_X]
    omega

/-- Differentiating both identities at one forces p to divide the excess
and determines the scalar in the quotient exactly. -/
private lemma small_exponent (hm : 1 < m) (hr : 1 < r) (hlt : m < 2*r)
    (hc : (m : ZMod p) ≠ 0)
    (h : (X : (ZMod p)[X]) ^ r - 1 ∣ (X-1)^m - (X^m - 1)) :
    ∃ a : ℕ, 0 < a ∧ a < r ∧ m = r + a ∧ p ∣ a ∧
      (X - 1 : (ZMod p)[X])^(m+1) = (X^(r+1)-1)*(X^a-1) := by
  have hb := natDegree_le_of_dvd h (residual_nonzero hm hc)
  rw [power_degree] at hb
  have hb' := residual_degree (c := p) hm
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show r ≤ m by omega)
  obtain ⟨Q, he⟩ := h
  have hq := quotient_exact hm hr hlt hc ha Q he
  have he' := congrArg (fun f : (ZMod p)[X] => (derivative f).eval 1) he
  have hq' := congrArg (fun f : (ZMod p)[X] => (derivative f).eval 1) hq
  simp [derivative_pow, show m - 1 ≠ 0 by omega] at he'
  simp [derivative_pow] at hq'
  have ha0 : (a : ZMod p) = 0 := by
    apply (mul_eq_zero.mp (show (m : ZMod p) * a = 0 by
      linear_combination -he' - hq')).resolve_left hc
  have hrm : (r : ZMod p) = m := by rw [ha, Nat.cast_add, ha0, add_zero]
  rw [hrm, mul_assoc] at hq
  have H := mul_left_cancel₀ (show C (m : ZMod p) ≠ 0 from C_ne_zero.mpr hc) hq
  refine ⟨a, by omega, by omega, ha, (ZMod.natCast_eq_zero_iff _ _).mp ha0, ?_⟩
  rw [pow_succ, pow_succ]
  rw [show (X : (ZMod p)[X]) ^ m = X ^ r * X ^ a by rw [← pow_add, ha]] at he
  linear_combination (X-1) * he + (X^r-1) * H

/-- If all roots of an exponent polynomial must be one, its p-free part
is one. Work with the geometric sum to avoid using a splitting field. -/
private lemma only_p_power {b M : ℕ} (hb : 0 < b)
    (h : (X : (ZMod p)[X])^b - 1 ∣ (X-1)^M) : p ^ b.factorization p = b := by
  let t := b / p ^ b.factorization p
  have ht : p ^ b.factorization p * t = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hp : p.Prime := Fact.out
  have hcop : p.Coprime t := Nat.coprime_ordCompl hp hb.ne'
  have ht0 : (t : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (hp.coprime_iff_not_dvd.mp hcop)
  let S := ∑ i ∈ Finset.range t, (X : (ZMod p)[X])^i
  have e : S * (X-1) = X^t-1 := geom_sum_mul _ _
  have hs : S ∣ (X-1)^M := by
    apply dvd_trans _ h
    apply dvd_trans _ (dvd_pow_sub_one_of_dvd (show t ∣ b from ⟨_, by rw [← ht, mul_comm]⟩))
    exact ⟨_, e.symm⟩
  have hcp : IsCoprime (X - C (1 : ZMod p)) S := by
    apply (EuclideanDomain.dvd_or_coprime _ _ (irreducible_of_degree_eq_one (degree_X_sub_C _))).resolve_left
    rw [dvd_iff_isRoot, IsRoot.def]
    simpa [S, eval_finsetSum] using ht0
  rw [map_one] at hcp
  have hsd := natDegree_eq_zero_of_isUnit (hcp.symm.pow_right.isUnit_of_dvd hs)
  have h1 := natDegree_mul_le (p := S) (q := X-1)
  rw [e, power_degree, hsd, zero_add] at h1
  have hx : (X - 1 : (ZMod p)[X]).natDegree = 1 := by simpa using power_degree (p := p) 1
  have ht1 : t = 1 := by
    rw [hx] at h1
    have h0 : t ≠ 0 := by intro h0; simp [h0] at ht0
    exact Nat.le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr h0)
  simpa only [ht1, mul_one] using ht
end
section
variable {p : ℕ}

private lemma four_dvd_factor {b k : ℕ} (hb : 2 < b) (h : b ∣ 2^k) : 4 ∣ b := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hj : 2 ≤ j := by
    by_contra! h'
    interval_cases j <;> norm_num at hb
  exact pow_dvd_pow 2 hj

/-- If an even prime power plus one is a proper odd power, then the
only perfect-power possibility is nine. -/
private lemma succ_pow_two {k e : ℕ} (hp : 1 < p) (ho : Odd p) (he : 1 < e)
    (h : p ^ e = 2 ^ k + 1) : 2 ^ k = 8 := by
  rcases Nat.even_or_odd e with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · let b := p ^ j
    have hb : 1 < b := one_lt_pow₀ hp (by omega : j ≠ 0)
    rw [pow_add] at h
    change b * b = 2 ^ k + 1 at h
    have hf : (b-1)*(b+1) = 2^k := by
      rw [Nat.sub_mul, Nat.mul_add, mul_one, one_mul, h]
      rw [Nat.add_assoc, Nat.add_comm 1 b, Nat.add_sub_cancel]
    have h1 := four_dvd_factor (b := b+1) (by omega) (show b+1 ∣ 2^k from ⟨b-1, by rw [mul_comm, hf]⟩)
    have h2 : b ≤ 3 := by
      by_contra! hgt
      have := four_dvd_factor (b := b-1) (by omega) (show b-1 ∣ 2^k from ⟨b+1, hf.symm⟩)
      omega
    have hb3 : b = 3 := by omega
    rw [hb3] at h
    omega
  · have hd : p-1 ∣ 2^k := by
      simpa only [pow_one, h, Nat.add_sub_cancel] using
        (Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd (2*j+1)))
    obtain ⟨i, hik, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hlt : p ^ 1 < p ^ (2*j+1) := Nat.pow_lt_pow_right hp he
    rw [pow_one, h] at hlt
    have hik' : i < k := by
      apply lt_of_le_of_ne hik
      intro hi'
      rw [hi'] at hi
      omega
    have hd2 : 2 * (p-1) ∣ 2^k := by
      rw [hi, mul_comm, ← pow_succ]
      exact pow_dvd_pow _ hik'
    have hsq : 1 ≡ p^2 [MOD 2*(p-1)] := by
      apply (Nat.modEq_iff_dvd' (by nlinarith)).mpr
      obtain ⟨u, hu⟩ := ho
      refine ⟨u+1, ?_⟩
      rw [hu, Nat.add_sub_cancel]
      have hx : (2*u+1)^2 = 2*(2*u)*(u+1)+1 := by ring
      omega
    have hcong := (hsq.pow j).mul_right p
    rw [one_pow, one_mul, ← pow_mul, ← pow_succ, h] at hcong
    have hbot : 1 ≡ 2^k+1 [MOD 2*(p-1)] := by
      apply (Nat.modEq_iff_dvd' (by omega)).mpr
      simpa using hd2
    have hz := (Nat.modEq_iff_dvd' hp.le).mp (hbot.trans hcong.symm)
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hz
    omega

private lemma no_power_succ {r : ℕ} (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24)
    (ho : Odd p) (hp : p.Prime) (hpr : p < r)
    {e : ℕ} (h : p^e = r+1) : False := by
  have he : 1 < e := by
    by_contra! he'
    interval_cases e <;> simp at h <;> omega
  obtain ⟨q,k,hq,_,rfl⟩ := (isPrimePow_nat_iff _).mp hr
  have heven : 2 ∣ q ^ k := by
    have := Nat.odd_iff.mp (ho.pow (n := e))
    rw [h] at this
    omega
  have hq2 := Nat.prime_two.dvd_of_dvd_pow heven
  have eq : q = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hq2 |>.symm
  subst q
  apply hr24
  rw [succ_pow_two hp.one_lt ho he h]
  decide
end
section
variable {p m r : ℕ} [Fact p.Prime]

/-- The short range is empty at every prime-power period not dividing 24. -/
theorem cofactor_bound (hp : p.Prime) (ho : Odd p)
    (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24) (hm : 1 < m) (hm0 : Odd m) (hc : p.Coprime m)
    (hd : (X : (ZMod p)[X]) ^ r - 1 ∣ (X-1)^m - (X^m - 1)) :
    2*r < m := by
  by_contra! hbad
  have hlt : m < 2*r := by have := Nat.odd_iff.mp hm0; omega
  have hmc : (m : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (hp.coprime_iff_not_dvd.mp hc)
  have hr1 : 1 < r := by
    obtain ⟨q,j,hq,hj,he⟩ := (isPrimePow_nat_iff r).mp hr
    rw [← he]
    exact one_lt_pow₀ hq.one_lt hj.ne'
  obtain ⟨a, ha, har, _, hpa, hf⟩ := small_exponent hm hr1 hlt hmc hd
  have hfac : (X : (ZMod p)[X])^(r+1) - 1 ∣ (X-1)^(m+1) := ⟨_, hf⟩
  exact no_power_succ hr hr24 ho hp ((Nat.le_of_dvd ha hpa).trans_lt har)
    (only_p_power (Nat.succ_pos r) hfac)
end

section
open Finset
variable {c r m : ℕ}

/-- The congruence read in each of the r coefficient positions. -/
private lemma fold_zero [Nontrivial (ZMod c)] (hr : 0 < r) (f : (ZMod c)[X])
    (hf : f.natDegree < m) (h : X^r - 1 ∣ f) (j : ℕ) :
    ∑ i ∈ (range m).filter (fun i => i % r = j), f.coeff i = 0 := by
  let g := ∑ i ∈ range m, C (f.coeff i) * (X : (ZMod c)[X]) ^ (i % r)
  have hdiv : X^r - 1 ∣ g := by
    let π := Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))
    have hx : π X ^ r = 1 := by
      apply sub_eq_zero.mp
      rw [← map_pow, ← map_one π, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hy : π f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π g = 0
    rw [← hy]
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow' hf]
    dsimp only [g]
    rw [map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul, map_mul, map_pow, map_pow, pow_eq_pow_of_modEq (Nat.mod_modEq i r) hx]
  have hdeg : g.natDegree ≤ r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans natDegree_mul_le
    rw [natDegree_C, zero_add, natDegree_X_pow]
    exact Nat.le_pred_of_lt (Nat.mod_lt i hr)
  have hz : g = 0 := by
    obtain ⟨q,hq⟩ := hdiv
    by_cases h0 : q = 0
    · simp [hq,h0]
    have hmon : ((X : (ZMod c)[X])^r - 1).Monic := by
      simpa only [map_one] using monic_X_pow_sub_C (1 : ZMod c) hr.ne'
    have hd : ((X : (ZMod c)[X])^r - 1).natDegree = r := by
      simpa only [map_one] using (natDegree_X_pow_sub_C (n := r) (r := (1 : ZMod c)))
    rw [hq, hmon.natDegree_mul' h0, hd] at hdeg
    omega
  have hh := congrArg (fun u : (ZMod c)[X] => u.coeff j) hz
  simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hh
  rw [sum_filter]
  simpa only [eq_comm] using hh

private lemma folded_choose [Nontrivial (ZMod c)] (hr : 0 < r) (hm : 1 < m) (ho : Odd m)
    (h : (X : (ZMod c)[X])^r - 1 ∣ (X-1)^m - (X^m-1)) (j : ℕ) :
    ∑ i ∈ (Ico 1 m).filter (fun i => i % r = j),
      (-1 : ZMod c)^(m-i) * (m.choose i : ZMod c) = 0 := by
  have hz := fold_zero hr _ ((residual_degree (c := c) hm).trans_lt (show m-1 < m by omega)) h j
  rw [show range m = insert 0 (Ico 1 m) by ext i; simp; omega, filter_insert] at hz
  have h0 : ((X - 1 : (ZMod c)[X]) ^ m - (X ^ m - 1)).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [ho.neg_one_pow, show m ≠ 0 by omega]
  split at hz <;> try rw [sum_insert (by simp), h0, zero_add] at hz
  all_goals
    rw [← hz]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi1,hlt⟩ := mem_Ico.mp (mem_filter.mp hi).1
    rw [show (X - 1 : (ZMod c)[X]) = X + C (-1) by simp [sub_eq_add_neg],
      coeff_sub, coeff_X_add_C_pow, coeff_sub]
    simp [coeff_X_pow, coeff_one, hlt.ne, show i ≠ 0 by omega]
end

section
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- The signed binomial coefficient in row p-1 is one modulo p. -/
private lemma previous_row {i : ℕ} (hi : 1 ≤ i) (hlt : i < p) :
    (-1 : ZMod p)^(p-i) * ((p-1).choose (i-1) : ZMod p) = 1 := by
  have hx : (X - 1 : (ZMod p)[X]) ≠ 0 := by
    simpa only [map_one] using X_sub_C_ne_zero (1 : ZMod p)
  have h : (X - 1 : (ZMod p)[X])^(p-1) = ∑ k ∈ range p, X^k := by
    apply mul_right_cancel₀ hx
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), geom_sum_mul,
      sub_pow_char, one_pow]
  have h' := congrArg (fun f : (ZMod p)[X] => f.coeff (i-1)) h
  rw [show (X - 1 : (ZMod p)[X]) = X + C (-1) by simp [sub_eq_add_neg],
    coeff_X_add_C_pow, show p-1-(i-1) = p-i by omega, finsetSum_coeff] at h'
  simpa [coeff_X_pow, show i-1 < p by omega] using h'

private lemma lift_cancel (hp : p.Prime) (x y : ZMod (p^2)) :
    (p : ZMod (p^2)) * x = (p : ZMod (p^2)) * y ↔
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, x = a := ⟨x.val, (ZMod.natCast_zmod_val _).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, y = b := ⟨y.val, (ZMod.natCast_zmod_val _).symm⟩
  rw [map_natCast, map_natCast, ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, sq]
  exact ⟨Nat.ModEq.mul_left_cancel' hp.ne_zero, Nat.ModEq.mul_left' p⟩

/-- Modulo the square, the coefficient is p times the inverse of its index. -/
private lemma signed_binomial (hp : p.Prime) {i : ℕ} (hi : 1 ≤ i) (hlt : i < p) :
    (-1 : ZMod (p^2))^(p-i) * (p.choose i : ZMod (p^2)) =
      p * (((i : ZMod p)⁻¹).val : ZMod (p^2)) := by
  have hc : ¬p ∣ i := fun h => Nat.not_le_of_lt hlt (Nat.le_of_dvd hi h)
  have hu := (ZMod.isUnit_iff_coprime i (p^2)).mpr (hp.coprime_pow_of_not_dvd hc)
  apply hu.mul_right_cancel
  have hchoose := Nat.choose_mul (n := p) hi
  rw [Nat.choose_one_right, Nat.choose_one_right] at hchoose
  have hcast := congrArg (fun t : ℕ => (t : ZMod (p^2))) hchoose
  simp only [Nat.cast_mul] at hcast
  rw [mul_assoc, hcast, mul_left_comm, mul_assoc]
  apply (lift_cancel hp _ _).mpr
  rw [map_mul, map_pow, map_neg, map_one, map_natCast, map_mul, map_natCast, map_natCast,
    ZMod.natCast_zmod_val, previous_row hi hlt, inv_mul_cancel₀]
  exact mt (ZMod.natCast_eq_zero_iff _ _).mp hc

private lemma harmonic (hp : p.Prime) (ho : Odd p) {r : ℕ} (hr : 0 < r)
    (h : (X : (ZMod (p^2))[X])^r - 1 ∣ (X-1)^p - (X^p-1)) (j : ℕ) :
    ∑ i ∈ (Ico 1 p).filter (fun i => i % r = j), (i : ZMod p)⁻¹ = 0 := by
  let _ : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.one_lt (by decide)⟩
  let S := (Ico 1 p).filter (fun i => i % r = j)
  have hz : (p : ZMod (p^2)) * (∑ i ∈ S, (((i : ZMod p)⁻¹).val : ZMod (p^2))) =
      (p : ZMod (p^2)) * 0 := by
    rw [mul_zero, mul_sum, ← folded_choose hr hp.one_lt ho h j]
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hi).1
    exact (signed_binomial hp h1 h2).symm
  have hf := (lift_cancel hp _ _).mp hz
  simpa only [S, map_sum, map_natCast, ZMod.natCast_zmod_val, map_zero] using hf
end

section
open Finset
variable {p r a b : ℕ} [Fact p.Prime]

private lemma field_ne (ha : 0 < a) (h : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun he => (Nat.not_le.mpr h) (Nat.le_of_dvd ha he)

private lemma short_derivative (hr : 1 < r) (hrp : r < p) (hb : 0 < b) (hbp : b ≤ p) :
    let D := derivative (∏ i ∈ range b, ((X : (ZMod p)[X]) + C ((r : ZMod p) * i)))
    D ≠ 0 ∧ D.natDegree ≤ b-1 := by
  dsimp only
  constructor
  · intro h
    have e := congrArg (fun f : (ZMod p)[X] => f.eval 0) h
    simp only [derivative_prod_finset, derivative_X_add_C, mul_one, eval_finsetSum,
      eval_prod, eval_add, eval_X, eval_C, zero_add, eval_zero] at e
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hb)] at e
    · apply (prod_ne_zero_iff.mpr ?_) e
      intro i hi
      obtain ⟨h0, hi'⟩ := mem_erase.mp hi
      exact mul_ne_zero (field_ne (by omega) hrp)
        (field_ne (Nat.pos_of_ne_zero h0) ((mem_range.mp hi').trans_le hbp))
    · intro i _ hi
      exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi, mem_range.mpr hb⟩) (by simp)
  · refine (natDegree_derivative_le _).trans (Nat.sub_le_sub_right ?_ 1)
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]

private lemma progression_root (hr : 1 < r) (ha : 0 < a) (har : a ≤ r)
    (hlen : ∀ i : ℕ, i < b ↔ a + r*i < p)
    (hs : ∑ i ∈ (Ico 1 p).filter (fun i => i % r = a % r), (i : ZMod p)⁻¹ = 0) :
    (derivative (∏ i ∈ range b, ((X : (ZMod p)[X]) + C ((r : ZMod p) * i)))).eval
      (a : ZMod p) = 0 := by
  let z := fun i : ℕ => (a : ZMod p) + (r : ZMod p) * i
  have hz (i : ℕ) (hi : i ∈ range b) : z i ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, z] using
      field_ne (show 0 < a + r*i by omega) ((hlen i).mp (mem_range.mp hi))
  have hh : ∑ i ∈ range b, (z i)⁻¹ = 0 := by
    rw [← hs]
    refine sum_bij (fun i _ => a+r*i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, (hlen i).mp (mem_range.mp hi)⟩,
        Nat.add_mul_mod_self_left _ _ _⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel he)
    · intro j hj
      obtain ⟨hj', hmod⟩ := mem_filter.mp hj
      obtain ⟨h1,h2⟩ := mem_Ico.mp hj'
      have haj : a ≤ j := by
        by_contra! h0
        have hd := (Nat.modEq_iff_dvd' h0.le).mp (show j ≡ a [MOD r] from hmod)
        have := Nat.le_of_dvd (show 0 < a-j by omega) hd
        omega
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' haj).mp (show a ≡ j [MOD r] from hmod.symm)
      exact ⟨i, mem_range.mpr ((hlen i).mpr (by omega)), by omega⟩
    · intro i _
      simp only [z, Nat.cast_add, Nat.cast_mul]
  simp only [derivative_prod_finset, derivative_X_add_C, mul_one, eval_finsetSum,
    eval_prod, eval_add, eval_C, eval_X]
  change (∑ i ∈ range b, ∏ j ∈ (range b).erase i, z j) = 0
  rw [← mul_zero (∏ j ∈ range b, z j), ← hh, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← prod_erase_mul _ z hi, mul_assoc, mul_inv_cancel₀ (hz i hi), mul_one]

private lemma progression_bound (hr : 1 < r) (hrp : r < p)
    (hs : ∀ j : ℕ, ∑ i ∈ (Ico 1 p).filter (fun i => i % r = j), (i : ZMod p)⁻¹ = 0)
    (s : Finset ℕ) (hb : 0 < b) (hbp : b ≤ p)
    (hlen : ∀ a ∈ s, 0 < a ∧ a ≤ r ∧ (∀ i : ℕ, i < b ↔ a + r*i < p)) :
    s.card ≤ b-1 := by
  let D := derivative (∏ i ∈ range b, ((X : (ZMod p)[X]) + C ((r : ZMod p) * i)))
  obtain ⟨hne, hdeg⟩ := short_derivative hr hrp hb hbp
  change D ≠ 0 at hne
  change D.natDegree ≤ b-1 at hdeg
  by_contra! h
  apply hne
  apply D.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := fun i : s => (i.val : ZMod p))
  · intro i j he
    apply Subtype.ext
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      ((hlen i i.property).2.1.trans_lt hrp) ((hlen j j.property).2.1.trans_lt hrp)
  · intro i
    obtain ⟨hi, hi', hi''⟩ := hlen i i.property
    exact progression_root hr hi hi' hi'' (hs _)
  · rw [Fintype.card_coe]
    exact hdeg.trans_lt h

/-- If every harmonic sum along a progression vanishes, the length of
the period is bounded quadratically in terms of the characteristic. -/
theorem harmonic_bound (hr : 1 < r)
    (hs : ∀ j : ℕ, ∑ i ∈ (Ico 1 p).filter (fun i => i % r = j), (i : ZMod p)⁻¹ = 0) :
    (r+1)^2 ≤ 2*(p-1) := by
  have hp : p.Prime := Fact.out
  have hp1 := hp.one_lt
  have hrp : r < p := by
    by_contra! hb
    have he : (Ico 1 p).filter (fun i => i % r = 1) = {1} := by
      ext i
      rw [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨_, hi⟩, he⟩
        rwa [Nat.mod_eq_of_lt (hi.trans_le hb)] at he
      · rintro rfl
        exact ⟨⟨le_rfl,hp1⟩, Nat.mod_eq_of_lt hr⟩
    have := hs 1
    simp [he] at this
  let t := (p-1)/r
  let u := (p-1)%r
  have he : u + r*t = p-1 := Nat.mod_add_div (p-1) r
  have hu : u < r := Nat.mod_lt _ (by omega : 0 < r)
  have ht : 0 < t := Nat.div_pos (by omega) (by omega)
  have htp : t+1 ≤ p := by
    have : t ≤ p-1 := Nat.div_le_self _ _
    omega
  have h1 : u ≤ t := by
    have hb := progression_bound hr hrp hs (Icc 1 u) (Nat.succ_pos t) htp
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.succ_sub_one] at hb
    apply hb
    intro a ha
    obtain ⟨ha1,hau⟩ := mem_Icc.mp ha
    refine ⟨ha1, by omega, fun i => ?_⟩
    constructor
    · intro hi
      have := Nat.mul_le_mul_left r (show i ≤ t by omega)
      omega
    · intro h0
      by_contra! hi
      have hf := Nat.mul_le_mul_left r hi
      rw [Nat.mul_succ] at hf
      omega
  have h2 : r-u ≤ t-1 := by
    have hb := progression_bound hr hrp hs (Ioc u r) ht (by omega)
    rw [Nat.card_Ioc] at hb
    apply hb
    intro a ha
    obtain ⟨ha1,har⟩ := mem_Ioc.mp ha
    refine ⟨by omega, har, fun i => ?_⟩
    constructor
    · intro hi
      have hf := Nat.mul_le_mul_left r (show i+1 ≤ t by omega)
      rw [Nat.mul_add, mul_one] at hf
      omega
    · intro h0
      by_contra! hi
      have := Nat.mul_le_mul_left r hi
      omega
  have hb : r+1 ≤ 2*t := by omega
  have hu' : r+1 ≤ t+u := by omega
  have hmul := Nat.mul_le_mul_left (r-1) hb
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at hmul
  have hmul' : r * (r+1) ≤ r*(2*t) - 2*t + (r+1) := by omega
  have hw : 2*t ≤ r*(2*t) := Nat.le_mul_of_pos_left _ (by omega)
  have hz : r * (r+1) + 2*t ≤ r*(2*t)+(r+1) := by omega
  nlinarith
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-agrawal-s-conjecture.R2.H2.R1.lean#L187-L195 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-agrawal-s-conjecture.R2.H2.R1.lean#L90-L106 (via LTS Wiki)

section
variable {c n p r : ℕ}

/-- A cyclic test can be checked on every r-th root in every algebra,
including the universal root in the quotient ring. -/
private lemma passes_iff :
    ((X : (ZMod c)[X]) ^ r - 1 ∣ (X-1)^n - (X^n - 1)) ↔
      ∀ (S : Type) [CommRing S], (ZMod c →+* S) →
        ∀ x : S, x^r = 1 → (x-1)^n = x^n-1 := by
  constructor
  · intro he S _ f x hx
    obtain ⟨V,hV⟩ := he
    have h := congrArg (eval₂RingHom f x) hV
    simp only [map_sub, map_pow, map_mul, map_one, show (eval₂RingHom f x) X = x by simp, hx, sub_self, zero_mul, sub_eq_zero] at h
    exact h
  · intro h
    let π := Ideal.Quotient.mk (Ideal.span ({(X : (ZMod c)[X]) ^ r - 1} : Set _))
    have hx : π X ^ r = 1 := by
      apply sub_eq_zero.mp
      rw [← map_pow, ← map_one π, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    rw [map_sub, map_pow, map_sub, map_one, map_sub, map_pow, sub_eq_zero]
    exact h _ (π.comp C) (π X) hx

private lemma root_preimage {S : Type} [CommRing S] (hc : n.Coprime r)
    (x : S) (hx : x^r = 1) : ∃ y : S, y^r = 1 ∧ y^n = x := by
  let b := (n⁻¹ : ZMod r).val
  have hb : b * n ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [b] using ZMod.val_inv_mul hc)
  refine ⟨x^b, by rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow], ?_⟩
  rw [← pow_mul, pow_eq_pow_of_modEq hb hx, pow_one]

private lemma prime_approx {S : Type} [CommRing S] (hp : p.Prime) (y : S) :
    (p : S) ∣ (y-1)^p - (y^p-1) := by
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp (y - 1) (1 : S)
  rw [sub_add_cancel, one_pow] at hz
  refine ⟨-((y-1)*z), ?_⟩
  linear_combination -hz

private lemma strip_power {k : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hk : p^k ∣ n)
    (hc : n.Coprime r) (hd : (X : (ZMod n)[X])^r - 1 ∣ (X-1)^n - (X^n-1)) :
    (X : (ZMod p)[X])^r - 1 ∣ (X-1)^(n/p^k) - (X^(n/p^k)-1) := by
  apply passes_iff.mpr
  intro S _ f x hx
  obtain ⟨y,hy,hyx⟩ := root_preimage (Nat.Coprime.of_dvd_left hk hc) x hx
  have h : (y-1)^n = y^n-1 := passes_iff.mp hd S (f.comp (ZMod.castHom hpn (ZMod p))) y hy
  have hp0 : (p : S) = 0 := by simpa only [map_natCast, map_zero] using congrArg f (ZMod.natCast_self p)
  have hp' (z : S) : (z-1)^p = z^p - 1 := by
    have h' := prime_approx hp z
    rwa [hp0, zero_dvd_iff, sub_eq_zero] at h'
  have hpow (j : ℕ) : (y-1)^(p^j) = y^(p^j)-1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, pow_mul, ih, hp']
  rw [← hyx, ← hpow, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' hk, h]

private lemma repeated_prime (hp : p.Prime) (hp2 : p^2 ∣ n) (hc : n.Coprime r)
    (hd : (X : (ZMod n)[X])^r - 1 ∣ (X-1)^n - (X^n-1)) :
    (X : (ZMod (p^2))[X])^r - 1 ∣ (X-1)^p - (X^p-1) := by
  apply passes_iff.mpr
  intro S _ f x hx
  obtain ⟨y,hy,hyx⟩ := root_preimage hc x hx
  have h := passes_iff.mp hd S (f.comp (ZMod.castHom hp2 (ZMod (p^2))))
  have hp0 : (p : S)^2 = 0 := by simpa only [map_natCast, map_zero, Nat.cast_pow, map_pow] using congrArg f (ZMod.natCast_self (p^2))
  have hagree := dvd_sub_pow_of_dvd_sub (prime_approx hp y) 1
  rw [pow_one, hp0, zero_dvd_iff, sub_eq_zero] at hagree
  have he : ((y-1)^p)^n = (y^p-1)^n := by
    obtain ⟨k,hk⟩ := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
    rw [hk, pow_mul, pow_mul, hagree]
  have hy' : (y^p)^r = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hy, one_pow]
  rw [← hyx, ← h y hy, ← pow_mul, mul_comm n p, pow_mul, he, h _ hy', ← pow_mul,
    Nat.mul_comm p n, pow_mul]
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/wp-agrawal-s-conjecture.R3.lean#L149-L174 (via LTS Wiki)
private lemma modEq_one_of_dvd_twentyfour {n r : ℕ} (hn : 0 < n) (hr1 : 1 < r)
    (hr : r ∣ 24) (hc : n.Coprime r) : n ^ 2 ≡ 1 [MOD r] := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (by norm_num)
  have hle : r ≤ 24 := Nat.le_of_dvd (by norm_num) hr
  have hres : Nat.Coprime (n % r) r := by
    show Nat.gcd (n % r) r = 1
    rw [← Nat.gcd_rec r n, Nat.gcd_comm r n]
    exact hc
  have hcheck : ((List.range 25).all (fun b => (List.range b).all (fun a =>
      decide (1 < b → b ∣ 24 → Nat.Coprime a b → a * a % b = 1)))) = true := by
    decide
  have hmod : n ^ 2 % r = 1 := by
    have h1 : n % r < r := Nat.mod_lt n hr0
    have hb : r ∈ List.range 25 := List.mem_range.mpr (by omega)
    have hball := List.all_eq_true.mp hcheck r hb
    have hone := List.all_eq_true.mp hball (n % r) (List.mem_range.mpr h1)
    have h2 : (n % r) * (n % r) % r = 1 := of_decide_eq_true hone hr1 hr hres
    have h2' : (n % r) ^ 2 % r = 1 := by
      rw [pow_two]
      exact h2
    rwa [Nat.pow_mod n 2 r]
  have hdiv : r ∣ n ^ 2 - 1 := by
    refine ⟨n ^ 2 / r, ?_⟩
    have := Nat.div_add_mod (n ^ 2) r
    omega
  exact ((Nat.modEq_iff_dvd' (by have := pow_pos hn 2; omega)).mpr hdiv).symm

private lemma core_period {r : ℕ} (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24) :
    ∃ d : ℕ, d ∣ r ∧ ((d.Prime ∧ 5 ≤ d) ∨ d = 9 ∨ d = 16) := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff r).mp hr
  by_cases h2 : q = 2
  · subst q
    have hk4 : 4 ≤ k := by
      by_contra! h
      exact hr24 ((pow_dvd_pow 2 (show k ≤ 3 by omega)).trans (by decide))
    exact ⟨16, pow_dvd_pow 2 hk4, Or.inr (Or.inr rfl)⟩
  by_cases h3 : q = 3
  · subst q
    have hk2 : 2 ≤ k := by
      by_contra! h
      exact hr24 ((pow_dvd_pow 3 (show k ≤ 1 by omega)).trans (by decide))
    exact ⟨9, pow_dvd_pow 3 hk2, Or.inr (Or.inl rfl)⟩
  have h5 : 5 ≤ q := by
    have := hq.two_le
    have h4 : q ≠ 4 := by intro h; subst q; norm_num at hq
    omega
  exact ⟨q, dvd_pow_self q hk.ne', Or.inl ⟨hq,h5⟩⟩

/-- Remove the full p-part of n. The cofactor bound does not require
squarefreeness or any of the two remaining hypotheses. -/
theorem strip_and_bound {n p r k : ℕ} (hp : p.Prime) (hk : p^k ∣ n) (hk0 : 0 < k)
    (ho : Odd n) (hm : 1 < n / p^k) (hm0 : p.Coprime (n / p^k))
    (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24) (hc : n.Coprime r)
    (hd : (X : (ZMod n)[X])^r - 1 ∣ (X-1)^n - (X^n-1)) :
    let m := n / p^k
    2*r < m ∧ ∀ j < r,
      ∑ i ∈ (Ico 1 m).filter (fun i => i % r = j),
        (-1 : ZMod p)^(m-i) * (m.choose i : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpn := (dvd_pow_self p hk0.ne').trans hk
  have hpass := strip_power hp hpn hk hc hd
  have hmo : Odd (n / p^k) := ho.of_dvd_nat ⟨p^k, (Nat.div_mul_cancel hk).symm⟩
  refine ⟨cofactor_bound hp (ho.of_dvd_nat hpn) hr hr24 hm hmo hm0 hpass, ?_⟩
  intro j hj
  exact folded_choose (by omega) hm hmo hpass j

private lemma squarefree_case (h1 : H1) {n r : ℕ} (hn : 1 < n) (ho : Odd n)
    (hs : Squarefree n) (hnp : ¬n.Prime) (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24)
    (hc : n.Coprime r) (hd : (X : (ZMod n)[X])^r - 1 ∣ (X-1)^n - (X^n-1)) :
    n^2 ≡ 1 [MOD r] := by
  apply h1 n r hn ho hs hnp hr hr24 hc
  intro p hp hpn
  have he := Nat.mul_div_cancel' hpn
  have hm : 1 < n / p := by
    by_contra! h
    have h0 : n / p = 1 :=
      Nat.le_antisymm h (Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos)
    rw [h0, mul_one] at he
    exact hnp (he ▸ hp)
  have hc' : p.Coprime (n / p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp)
      (he ▸ Nat.mul_dvd_mul_left p hdiv)
  simpa only [pow_one] using strip_and_bound (k := 1) hp (by simpa) (by decide) ho
    (by simpa) (by simpa) hr hr24 hc hd

private lemma repeated_case (h2 : H2) {n r : ℕ} (ho : Odd n) (hs : ¬ Squarefree n)
    (hr : IsPrimePow r) (hr24 : ¬ r ∣ 24) (hc : n.Coprime r)
    (hd : (X : (ZMod n)[X])^r - 1 ∣ (X-1)^n - (X^n-1)) : False := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hpp⟩ := hs
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := ho.of_dvd_nat ((dvd_mul_right p p).trans hpp)
  obtain ⟨d,hdvd,hform⟩ := core_period hr hr24
  have hd1 : 1 < d := by rcases hform with h|h|h <;> omega
  have hpass := repeated_prime hp (by rwa [sq]) (Nat.Coprime.of_dvd_right hdvd hc)
    ((dvd_pow_sub_one_of_dvd hdvd).trans hd)
  have hh := harmonic hp hpo (by omega) hpass
  obtain ⟨j,_,hj⟩ := h2 p d hp hpo hform (harmonic_bound hd1 hh)
  exact hj (hh j)

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R3.H2 := by
  intro h1 h2 n r hn _ hc hd ho hnp _ _
  by_cases hn1 : n = 1
  · simp [hn1, Nat.ModEq]
  symm
  apply (Nat.modEq_iff_dvd' (by have := pow_pos hn 2; omega : 1 ≤ n^2)).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hr : IsPrimePow (q ^ k) :=
    (isPrimePow_nat_iff _).mpr ⟨q,k,hq,Nat.pos_of_ne_zero hk0,rfl⟩
  have hc' := Nat.Coprime.of_dvd_right hk hc
  have hm : n^2 ≡ 1 [MOD q^k] := by
    by_cases h24 : q^k ∣ 24
    · exact modEq_one_of_dvd_twentyfour hn (one_lt_pow₀ hq.one_lt hk0) h24 hc'
    have hd' := (dvd_pow_sub_one_of_dvd hk).trans hd
    by_cases hs : Squarefree n
    · exact squarefree_case h1 (by omega) ho hs hnp hr h24 hc' hd'
    · exact (repeated_case h2 ho hs hr h24 hc' hd').elim
  exact (Nat.modEq_iff_dvd' (by have := pow_pos hn 2; omega : 1 ≤ n^2)).mp hm.symm

end OMA.R_wp_agrawal_s_conjecture_R3_H2_R1
