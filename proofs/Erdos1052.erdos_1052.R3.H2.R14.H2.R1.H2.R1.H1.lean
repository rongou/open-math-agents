import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0
-- Bang-Zsigmondy for x ^ (2 k) - 1 with base x >= 2. The lemmas from maxPF to conclude (largest prime
-- factor, the cyclotomic P_lemma, the bound by the largest prime factor, the complex norm bounds and the
-- inequalities) are copied from the merged base-2 proof below, which took them from the merged proof of
-- Erdos977.erdos_977.variants.schinzel; P_lemma is changed so that only its second part needs q != 2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383878.lean (author @JamesSlash)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos977.erdos_977.variants.schinzel.lean (author @sebastianbachmaier)
-- New here: the base-x argument (the case n = 2 ^ L, where Phi_n(x) = y ^ 2 + 1 is not a power of two,
-- and the lower bound for x >= 3), and the passage from the order to x ^ k + 1 and 2 k | r - 1, adapted
-- from the base-2 proofs/Erdos1052.erdos_1052.R5.H1.lean.

open Polynomial

namespace W10Zsig

/-- The largest prime factor of `n` (`0` when there is none). -/
def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [maxPF, hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ (q ≠ 2 → ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ))) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, fun hq2 => ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega

lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le


lemma cyc_complex (x n : ℕ) :
    ‖eval (x : ℂ) (cyclotomic n ℂ)‖ = ((eval (x : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (x : ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_natCast] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma cyc_two_pow (x j : ℕ) :
    eval (x : ℤ) (cyclotomic (2 ^ (j + 1)) ℤ) = ((x ^ 2 ^ j + 1 : ℕ) : ℤ) := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, eval_finsetSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_pow, eval_X, pow_zero, pow_one,
    zero_add]
  push_cast
  ring

lemma key_ineq (x r s m : ℕ) (hx : 2 ≤ x) (hr3 : 3 ≤ r) (hs : 1 ≤ s) (hm : 0 < m)
    (hm3 : x = 2 → r = 3 → s = 1 → 3 ≤ m) :
    (r : ℝ) * ((x : ℝ) ^ (r ^ (s - 1)) + 1) ^ Nat.totient m <
      (((x : ℝ) ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m := by
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  rcases (by omega : x = 2 ∨ 3 ≤ x) with hx2 | hx3
  · subst hx2
    push_cast
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3' : 3 ≤ m := hm3 rfl hr3' rfl
        have hφ2 := totient_ge_two m hm3'
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3 : ℕ) : ℝ) ≤ (23 / 10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  · have hx3R : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hu : (14 / 5 : ℝ) ≤ (x : ℝ) ^ (r ^ (s - 1)) := by
      have hpos : r ^ (s - 1) ≠ 0 := pow_ne_zero _ (by omega)
      calc (14 / 5 : ℝ) ≤ x := by linarith
        _ ≤ _ := le_self_pow₀ (by linarith) hpos
    apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
    · exact grow _ hu r hr3
    · exact le_self_pow₀ (by linarith) hφ

/-- Bang-Zsigmondy for `x ^ n - 1`, `n ≥ 4`, except `(x, n) = (2, 6)`. -/
theorem zsig (x n : ℕ) (hx : 2 ≤ x) (hn : 4 ≤ n) (h6 : x = 2 → n ≠ 6) :
    ∃ q, q.Prime ∧ orderOf (x : ZMod q) = n := by
  have hN1 : 1 < (eval (x : ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := x) (by omega) (by omega)
    omega
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (x : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (x : ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_natCast] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs →
      q = maxPF n ∧ q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (q ≠ 2 → ¬ ((q : ℤ) ^ 2 ∣ eval (x : ℤ) (cyclotomic n ℤ))) := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q : ℤ) ∣ eval (x : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    obtain ⟨h1, h2⟩ := P_lemma (x : ℤ) (by rw [Nat.abs_cast]; exact_mod_cast hx) n q (by omega)
      hq hqn hqΦ
    have hmp := prime_maxPF n (by omega)
    exact ⟨le_antisymm (le_maxPF (by omega) hq hqn) (h1 _ hmp (maxPF_dvd (by omega))), hqn, h1,
      h2⟩
  have hrp : (maxPF n).Prime := prime_maxPF n (by omega)
  rcases (by have := hrp.two_le; omega : maxPF n = 2 ∨ 3 ≤ maxPF n) with hr2 | hr3
  · -- `n` is a power of two, and `Φ_n(x) = y ^ 2 + 1` cannot be a power of two above `2`
    have hn2 : n = 2 ^ n.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdn
      have := le_maxPF (by omega) hd hdn
      have := hd.two_le
      omega
    obtain ⟨L, hL⟩ : ∃ L, n = 2 ^ L := ⟨_, hn2⟩
    have hL2 : 2 ≤ L := by
      by_contra h
      have h4 : 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← hL] at h4
      omega
    obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 + 1 := ⟨L - 2, by omega⟩
    have hΦ := cyc_two_pow x (j + 1)
    rw [← hL] at hΦ
    have hN : (eval (x : ℤ) (cyclotomic n ℤ)).natAbs = x ^ 2 ^ j * x ^ 2 ^ j + 1 := by
      rw [hΦ, Int.natAbs_natCast, pow_succ, pow_mul, sq]
    have hall2 : ∀ {d : ℕ}, d.Prime → d ∣ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs → d = 2 :=
      fun hd hdN => (hP _ hd hdN).1.trans hr2
    have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) hall2
    obtain ⟨e, he⟩ : ∃ e, (eval (x : ℤ) (cyclotomic n ℤ)).natAbs = 2 ^ e := ⟨_, hNe⟩
    rw [hN] at he
    have hy2 : 2 ≤ x ^ 2 ^ j := le_trans hx (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) x)
    generalize x ^ 2 ^ j = y at he hy2
    rcases (by omega : e ≤ 1 ∨ 2 ≤ e) with h | h
    · have : 2 ^ e ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h
      nlinarith
    · have h4 : 4 ∣ y * y + 1 := by
        rw [he]; exact (Nat.pow_dvd_pow 2 h : 2 ^ 2 ∣ 2 ^ e)
      rcases Nat.even_or_odd' y with ⟨c, rfl | rfl⟩
      · have e1 : 2 * c * (2 * c) + 1 = 4 * (c * c) + 1 := by ring
        rw [e1] at h4
        generalize c * c = d at h4
        omega
      · have e1 : (2 * c + 1) * (2 * c + 1) + 1 = 4 * (c * c + c) + 2 := by ring
        rw [e1] at h4
        generalize c * c = d at h4
        omega
  · have hP1 : ∀ q, q.Prime → q ∣ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs →
        q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
          (eval (x : ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
      intro q hq hqN
      obtain ⟨hqr, hqn, h1, h2⟩ := hP q hq hqN
      refine ⟨hqn, h1, ?_⟩
      by_contra hf
      push Not at hf
      apply h2 (by omega)
      have : q ^ 2 ∣ (eval (x : ℤ) (cyclotomic n ℤ)).natAbs :=
        (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
      exact Int.natCast_dvd.2 (by exact_mod_cast this)
    have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP1
    rw [pow_one] at hle
    have hrn : maxPF n ∣ n := maxPF_dvd (by omega)
    generalize hr : maxPF n = r at hrp hr3 hrn hle
    obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hnm; omega
      · exact h
    have hs : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exfalso
        rw [h, pow_zero, one_mul] at hnm
        rw [hnm] at hrn
        exact hrm hrn
      · exact h
    have LB := lower_bound r s m hrp hs hm hrm (x : ℂ)
      (by rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 ≤ x))
    rw [← hnm, cyc_complex, Complex.norm_natCast] at LB
    have hm3 : x = 2 → r = 3 → s = 1 → 3 ≤ m := by
      intro hx2 hr3' hs1
      rw [hr3', hs1, pow_one] at hnm
      have := h6 hx2
      omega
    have key := key_ineq x r s m hx hr3 hs hm hm3
    have hlt := conclude _ _ _ _ _ (by positivity) LB key
    have : ((eval (x : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
    linarith

theorem prim_two_k (x k : ℕ) (hx : 2 ≤ x) (hk : 2 ≤ k) (hex : x ≠ 2 ∨ k ≠ 3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ^ k + 1 ∧ orderOf (x : ZMod r) = 2 * k ∧ 2 * k ∣ r - 1 := by
  obtain ⟨q, hq, hord⟩ := zsig x (2 * k) hx (by omega) (by intro h; rcases hex with h' | h' <;> omega)
  haveI := Fact.mk hq
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro h0
    have := pow_orderOf_eq_one (x : ZMod q)
    rw [hord, h0, zero_pow (by omega)] at this
    exact zero_ne_one this
  have h1 : (x : ZMod q) ^ k * (x : ZMod q) ^ k = 1 := by
    rw [← pow_add, ← two_mul, ← hord]
    exact pow_orderOf_eq_one _
  have h2 : (x : ZMod q) ^ k ≠ 1 := by
    intro h
    have h3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have h3 : (x : ZMod q) ^ k = -1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h h2
    · exact h
  have h5 : ((x ^ k + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [h3]
    exact neg_add_cancel 1
  refine ⟨q, hq, (ZMod.natCast_eq_zero_iff _ _).1 h5, hord, ?_⟩
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

end W10Zsig

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H2_R1.H1 :=
  fun x k hx hk hex => W10Zsig.prim_two_k x k hx hk hex
