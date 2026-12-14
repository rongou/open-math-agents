import OMAReductions.R_oeis_a350520_R1_H2_R4
import Mathlib

/-!
Step oeis-a350520.R1.H2.R4.H2 (proverK1q).

The parent statement `OMA.R_oeis_a350520_R1.H2` (a collision `f ∘ f = g ∘ g` of monic degree-`2^k`
polynomials over `ZMod 2` with `f' ≠ 0` forces `f - g` to be constant) is proved in the merged root
proof `proofs/oeis-a350520.lean` on main, as `h2_solution`, by @AAdityaisme (PR #184270), assembled
there with reduction oeis-a350520.R1 by @darylmartis. Its section `StepH2` is copied below verbatim
(credit to its authors).

For `F = X^q + r` with `q = 2^k`, Frobenius gives `F ∘ F = X^(q^2) + r ∘ X^q + r ∘ F`, so equality
would give `F ∘ F = G ∘ G` for `G = X^q + s`, hence `r - s` constant; but `r` is monic of degree
`m > 0` and `deg s < m`.
-/

section StepH2
/-!
# Step H2 of OEIS A350520 (Pfoertner's conjecture): degrees `2 ^ k`

If `f`, `g` are monic of degree `2 ^ k` over the two-element field, `f` has non-zero derivative
and `f ∘ f = g ∘ g`, then `f - g` is constant.

The proof goes through twisted collisions `P ∘ s ∘ P = Q ∘ s ∘ Q` of total degree
`deg P * deg s = 2 ^ K` (theorem `twisted`), by induction on an upper bound for the top slope
of the Newton polygon at infinity of `P(t + W) - P(t)`, measured with the fixed denominator
`(2 ^ K)!`.

1. Hasse derivatives over the two-element field: orders that are not powers of two never carry
   the top slope (`hasse_low_bit`), and for degree `2 ^ e` the slope is below one
   (`hasse_natDegree_lt`).
2. Lemma B (`lemmaB`, `lemmaB_diff`): in a twisted collision `P` and `Q` attain a common upper
   slope `p / q` at the same orders. Substitute `t = X ^ q`, `W = c * X ^ p` over the ring of
   polynomials in `c`; the top coefficient in `X` of `G(X ^ q + c X ^ p) - G(X ^ q)`,
   `G = P ∘ s ∘ P`, is a composition of three additive polynomials in `c` (`symbol`,
   `three_layers`). Additive polynomials with coefficients in the prime field commute, which
   gives the cancellation (`sig_cancel_A`, `sig_cancel_B`).
3. The least common composite `a ∘ P = b ∘ Q` generates all of them (`common_generator`), so
   `P ∘ s = c ∘ a`, `Q ∘ s = c ∘ b` and `(a, b, c)` is again a twisted collision
   (`dual_collision`).
4. Proposition 4.2 (`prop42`): if `deg a ≥ 2` the slope of `a` is strictly smaller. This is
   proved in an algebraically closed field with a valuation `v` and an element `t`, `v t > 1`
   (`exists_valued`, by Chevalley's extension theorem). The set of `z` with
   `a(P(z)) = a(P(t))` and `P(z)` close to `P(t)` is closed under moving along fibres of `P`
   and of `Q` (`step41`), so the product over it is a polynomial in `P` and in `Q`
   (`saturated_prod`); minimality of `a`, extended to the big field by linear functionals
   (`base_change`), makes it everything, and Vieta's formulas (`vieta`) bound the Hasse
   derivatives of `a`.
5. Induction: the dual collision has a smaller bound, so `b = a` or `b = a + 1`; then `P = Q`,
   or `P - Q` divides one.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace A350520H2

/-! ## 1. Hasse derivatives over the two-element field -/

lemma choose_two_pow_mod (i n : ℕ) : n.choose (2 ^ i) % 2 = n / 2 ^ i % 2 := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have h : n.choose (2 ^ (i + 1)) % 2 =
        ((n % 2).choose (2 ^ (i + 1) % 2) * (n / 2).choose (2 ^ (i + 1) / 2)) % 2 :=
      @Choose.choose_modEq_choose_mod_mul_choose_div_nat n (2 ^ (i + 1)) 2 ⟨Nat.prime_two⟩
    have h1 : 2 ^ (i + 1) % 2 = 0 := by rw [pow_succ]; simp
    have h2 : 2 ^ (i + 1) / 2 = 2 ^ i := by rw [pow_succ]; simp
    rw [h1, h2, Nat.choose_zero_right, one_mul] at h
    rw [h, ih, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

lemma natCast_odd_poly (n : ℕ) (h : n % 2 = 1) : ((n : ℕ) : (ZMod 2)[X]) = 1 := by
  rw [CharP.natCast_eq_natCast_mod (ZMod 2)[X] 2 n, h, Nat.cast_one]

/-- (S2) If the lowest binary digit of `k` is `2 ^ i`, the `k`-th Hasse derivative is a
Hasse derivative of the `2 ^ i`-th one. -/
lemma hasse_low_bit (u : (ZMod 2)[X]) (k i : ℕ) (hik : 2 ^ i ∣ k) (hodd : k / 2 ^ i % 2 = 1)
    (hne : hasseDeriv k u ≠ 0) :
    hasseDeriv (2 ^ i) u ≠ 0 ∧
      (hasseDeriv k u).natDegree + (k - 2 ^ i) ≤ (hasseDeriv (2 ^ i) u).natDegree := by
  have hle : 2 ^ i ≤ k := by
    apply Nat.le_of_dvd _ hik
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hodd; simp at hodd
    · exact h
  have hc : hasseDeriv (k - 2 ^ i) (hasseDeriv (2 ^ i) u) = hasseDeriv k u := by
    have h := LinearMap.congr_fun (hasseDeriv_comp (R := ZMod 2) (k - 2 ^ i) (2 ^ i)) u
    rw [LinearMap.comp_apply, Nat.sub_add_cancel hle, Nat.choose_symm hle] at h
    rw [h, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul (ZMod 2)[X], smul_eq_mul,
      natCast_odd_poly _ ((choose_two_pow_mod i k).trans hodd), one_mul]
  have hnz : hasseDeriv (2 ^ i) u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hne hc.symm
  refine ⟨hnz, ?_⟩
  have h1 := natDegree_hasseDeriv_le (hasseDeriv (2 ^ i) u) (k - 2 ^ i)
  rw [hc] at h1
  have h2 : k - 2 ^ i ≤ (hasseDeriv (2 ^ i) u).natDegree := by
    by_contra hlt
    exact hne (hc ▸ hasseDeriv_eq_zero_of_lt_natDegree _ _ (not_le.mp hlt))
  omega

/-- For a polynomial of degree `2 ^ e`, the Hasse derivatives of order `0 < k < 2 ^ e` lose the
top term. -/
lemma hasse_natDegree_lt (u : (ZMod 2)[X]) (e k : ℕ) (hu : u.natDegree = 2 ^ e) (hk : 1 ≤ k)
    (hkN : k < 2 ^ e) : (hasseDeriv k u).natDegree + k < 2 ^ e := by
  by_cases h0 : hasseDeriv k u = 0
  · rw [h0, natDegree_zero, zero_add]; exact hkN
  · have hc : (hasseDeriv k u).coeff (hasseDeriv k u).natDegree ≠ 0 := by
      rwa [coeff_natDegree, leadingCoeff_ne_zero]
    rw [hasseDeriv_coeff] at hc
    by_contra hge
    rw [not_lt] at hge
    rcases hge.eq_or_lt with heq | hgt
    · apply hc
      have hdvd : 2 ∣ (2 ^ e).choose k :=
        Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)
      rw [← heq, (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd, zero_mul]
    · apply hc
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

lemma hasseDeriv_map' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (p : R[X]) :
    hasseDeriv k (p.map f) = (hasseDeriv k p).map f := by
  ext n
  simp [hasseDeriv_coeff, coeff_map]

/-- Taylor expansion with Hasse derivatives, for evaluation. -/
lemma taylor_eval_sum {A : Type*} [CommRing A] (p : A[X]) (y w : A) :
    p.eval (y + w) = ∑ i ∈ Finset.range (p.natDegree + 1), (hasseDeriv i p).eval y * w ^ i := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  exact Finset.sum_congr rfl fun i _ => by rw [taylor_coeff]

lemma comp_eq_eval_map {A : Type*} [CommRing A] (p y : A[X]) : p.comp y = (p.map C).eval y := by
  rw [comp, eval₂_eq_eval_map]

/-- Taylor expansion with Hasse derivatives, for composition. -/
lemma taylor_comp_sum {A : Type*} [CommRing A] (p : A[X]) (y w : A[X]) :
    p.comp (y + w) =
      ∑ i ∈ Finset.range (p.natDegree + 1), (hasseDeriv i p).comp y * w ^ i := by
  rw [comp_eq_eval_map, taylor_eval_sum, natDegree_map_eq_of_injective C_injective]
  exact Finset.sum_congr rfl fun i _ => by rw [hasseDeriv_map', ← comp_eq_eval_map]

/-! ## 2. Additive polynomials with coefficients in the two-element field -/

/-- The sum of the monomials with exponents in `I`. -/
noncomputable def sig (I : Finset ℕ) : (ZMod 2)[X] := ∑ i ∈ I, X ^ i

/-- All members are powers of two. -/
def P2 (I : Finset ℕ) : Prop := ∀ i ∈ I, ∃ m : ℕ, i = 2 ^ m

lemma sig_comp (I : Finset ℕ) (a : (ZMod 2)[X]) : (sig I).comp a = ∑ i ∈ I, a ^ i := by
  simp [sig]

lemma sig_coeff (I : Finset ℕ) (j : ℕ) : (sig I).coeff j = if j ∈ I then 1 else 0 := by
  simp [sig, coeff_X_pow]

lemma sig_injective {I J : Finset ℕ} (h : sig I = sig J) : I = J := by
  ext j
  have hj := congrArg (fun p => p.coeff j) h
  simp only [sig_coeff] at hj
  by_cases h1 : j ∈ I <;> by_cases h2 : j ∈ J <;> simp_all

lemma sig_add (I : Finset ℕ) (hI : P2 I) (a b : (ZMod 2)[X]) :
    (sig I).comp (a + b) = (sig I).comp a + (sig I).comp b := by
  rw [sig_comp, sig_comp, sig_comp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ := hI i hi
  exact add_pow_char_pow a b 2 m

lemma sig_comm (I J : Finset ℕ) (hI : P2 I) (hJ : P2 J) :
    (sig I).comp (sig J) = (sig J).comp (sig I) := by
  have key : ∀ I J : Finset ℕ, P2 I → (sig I).comp (sig J) = ∑ i ∈ I, ∑ j ∈ J, X ^ (j * i) := by
    intro I J hI
    rw [sig_comp]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, rfl⟩ := hI i hi
    rw [sig, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]
  rw [key I J hI, key J I hJ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

lemma sig_natDegree_pos (I : Finset ℕ) (hne : I.Nonempty) (hpos : ∀ i ∈ I, 1 ≤ i) :
    0 < (sig I).natDegree := by
  obtain ⟨i, hi⟩ := hne
  have hc : (sig I).coeff i ≠ 0 := by rw [sig_coeff, if_pos hi]; exact one_ne_zero
  exact lt_of_lt_of_le (hpos i hi) (le_natDegree_of_ne_zero hc)

lemma comp_self_eq_zero (D : (ZMod 2)[X]) (h : D.comp D = 0) : D = 0 := by
  have hd := natDegree_comp (p := D) (q := D)
  rw [h, natDegree_zero] at hd
  have h0 : D.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp hd.symm with h1 | h1 <;> exact h1
  rw [eq_C_of_natDegree_eq_zero h0] at h ⊢
  simpa using h

lemma sig_cancel_A (I J K : Finset ℕ) (hI : P2 I) (hJ : P2 J) (hK : P2 K)
    (hKpos : 0 < (sig K).natDegree)
    (h : (sig I).comp ((sig K).comp (sig I)) = (sig J).comp ((sig K).comp (sig J))) : I = J := by
  rw [sig_comm K I hK hI, sig_comm K J hK hJ, ← comp_assoc, ← comp_assoc] at h
  have h2 : (sig I).comp (sig I) = (sig J).comp (sig J) := comp_inj hKpos h
  have h3 : (sig I + sig J).comp (sig I + sig J) = 0 := by
    rw [add_comp, sig_add I hI, sig_add J hJ, h2, sig_comm I J hI hJ]
    linear_combination CharTwo.add_self_eq_zero ((sig J).comp (sig J)) +
      CharTwo.add_self_eq_zero ((sig J).comp (sig I))
  exact sig_injective (CharTwo.add_eq_zero.mp (comp_self_eq_zero _ h3))

lemma pow_two_pow_inj (e : ℕ) (a b : (ZMod 2)[X]) (h : a ^ 2 ^ e = b ^ 2 ^ e) : a = b := by
  have h1 : (a - b) ^ 2 ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp h1)

lemma sig_cancel_B (I J K : Finset ℕ) (e : ℕ) (hI : P2 I) (hJ : P2 J) (hK : P2 K)
    (hKpos : 0 < (sig K).natDegree)
    (h : ((sig K).comp (sig I)) ^ 2 ^ e = ((sig K).comp (sig J)) ^ 2 ^ e) : I = J := by
  have h1 := pow_two_pow_inj e _ _ h
  rw [sig_comm K I hK hI, sig_comm K J hK hJ] at h1
  exact sig_injective (comp_inj hKpos h1)

/-! ## 3. The symbol lemma -/

/-- The index set where a weighted degree is attained exists as a finite set. -/
lemma exists_argset (u : (ZMod 2)[X]) (A B L : ℕ) :
    ∃ I : Finset ℕ, ∀ i, i ∈ I ↔
      (1 ≤ i ∧ hasseDeriv i u ≠ 0 ∧ A * (hasseDeriv i u).natDegree + i * B = L) := by
  classical
  refine ⟨(Finset.Icc 1 u.natDegree).filter
    (fun i => hasseDeriv i u ≠ 0 ∧ A * (hasseDeriv i u).natDegree + i * B = L), fun i => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h2, h3⟩
    by_contra hlt
    exact h2 (hasseDeriv_eq_zero_of_lt_natDegree _ _ (not_le.mp hlt))

/-- With slope below one, the weighted degree is attained only at powers of two. -/
lemma argset_P2 (u : (ZMod 2)[X]) (A B L : ℕ) (I : Finset ℕ) (hBA : B < A)
    (hL : ∀ i, 1 ≤ i → hasseDeriv i u ≠ 0 → A * (hasseDeriv i u).natDegree + i * B ≤ L)
    (hI : ∀ i, i ∈ I ↔
      (1 ≤ i ∧ hasseDeriv i u ≠ 0 ∧ A * (hasseDeriv i u).natDegree + i * B = L)) : P2 I := by
  intro i hi
  obtain ⟨h1, hne, heq⟩ := (hI i).mp hi
  obtain ⟨m, r, hr, hir⟩ := Nat.exists_eq_two_pow_mul_odd (show i ≠ 0 by omega)
  by_cases hr1 : r = 1
  · exact ⟨m, by rw [hir, hr1, mul_one]⟩
  exfalso
  have hpos : 0 < 2 ^ m := by positivity
  have hdiv : i / 2 ^ m = r := by rw [hir, Nat.mul_div_cancel_left _ hpos]
  have hrodd : r % 2 = 1 := Nat.odd_iff.mp hr
  obtain ⟨hne2, hdeg⟩ := hasse_low_bit u i m ⟨r, hir⟩ (by rw [hdiv]; exact hrodd) hne
  have h2 := hL (2 ^ m) hpos hne2
  have hr3 : 3 ≤ r := by omega
  have hgt : 2 ^ m < i := by rw [hir]; nlinarith
  obtain ⟨d, hd⟩ : ∃ d, i = 2 ^ m + d := ⟨i - 2 ^ m, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hdeg' : (hasseDeriv i u).natDegree + d ≤ (hasseDeriv (2 ^ m) u).natDegree := by
    have : i - 2 ^ m = d := by omega
    rwa [this] at hdeg
  have h3 := Nat.mul_le_mul_left A hdeg'
  rw [mul_add] at h3
  have h4 : d * B < A * d := by nlinarith
  have h5 : i * B = 2 ^ m * B + d * B := by rw [hd, add_mul]
  linarith

/-- Top coefficient of `u(y + w) - u(y)` in `R[X]`, for a monic base `y` of degree `A` and an
increment `w` of degree at most `B`. -/
lemma symbol {R : Type*} [CommRing R] [Nontrivial R] (f : ZMod 2 →+* R) (u : (ZMod 2)[X])
    (y w : R[X]) (A B L : ℕ) (I : Finset ℕ)
    (hy : y.Monic) (hyA : y.natDegree = A) (hA : 0 < A) (hw : w.natDegree ≤ B)
    (hL : ∀ i, 1 ≤ i → hasseDeriv i u ≠ 0 → A * (hasseDeriv i u).natDegree + i * B ≤ L)
    (hI : ∀ i, i ∈ I ↔
      (1 ≤ i ∧ hasseDeriv i u ≠ 0 ∧ A * (hasseDeriv i u).natDegree + i * B = L)) :
    ((u.map f).comp (y + w) - (u.map f).comp y).natDegree ≤ L ∧
      ((u.map f).comp (y + w) - (u.map f).comp y).coeff L = ∑ i ∈ I, w.coeff B ^ i := by
  classical
  have hterm : ∀ i, 1 ≤ i →
      ((hasseDeriv i (u.map f)).comp y * w ^ i).natDegree ≤ L ∧
      ((hasseDeriv i (u.map f)).comp y * w ^ i).coeff L =
        if i ∈ I then w.coeff B ^ i else 0 := by
    intro i hi
    by_cases h0 : hasseDeriv i u = 0
    · have hnot : i ∉ I := fun h => ((hI i).mp h).2.1 h0
      rw [hasseDeriv_map', h0, Polynomial.map_zero, zero_comp, zero_mul, if_neg hnot]
      simp
    · have hm : (hasseDeriv i u).Monic := P_monic _ h0
      have hm' : ((hasseDeriv i u).map f).Monic := hm.map f
      have hc : (((hasseDeriv i u).map f).comp y).Monic := hm'.comp hy (by omega)
      have hcd : (((hasseDeriv i u).map f).comp y).natDegree ≤
          A * (hasseDeriv i u).natDegree := by
        refine natDegree_comp_le.trans ?_
        rw [hm.natDegree_map, hyA, mul_comm]
      have hwd : (w ^ i).natDegree ≤ i * B := natDegree_pow_le_of_le i hw
      have hle := hL i hi h0
      rw [hasseDeriv_map']
      refine ⟨(natDegree_mul_le_of_le hcd hwd).trans hle, ?_⟩
      by_cases hmem : i ∈ I
      · rw [if_pos hmem, ← ((hI i).mp hmem).2.2, coeff_mul_add_eq_of_natDegree_le hcd hwd,
          coeff_pow_of_natDegree_le hw]
        have hnd : (((hasseDeriv i u).map f).comp y).natDegree =
            A * (hasseDeriv i u).natDegree := by
          rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero, hm.natDegree_map, hyA, mul_comm]
          rw [hm'.leadingCoeff, hy.leadingCoeff]; simp
        rw [← hnd, hc.coeff_natDegree, one_mul]
      · rw [if_neg hmem]
        apply coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt (natDegree_mul_le_of_le hcd hwd) (lt_of_le_of_ne hle ?_)
        exact fun h => hmem ((hI i).mpr ⟨hi, h0, h⟩)
  have hdeg : (u.map f).natDegree = u.natDegree :=
    natDegree_map_eq_of_injective f.injective u
  have hexp : (u.map f).comp (y + w) - (u.map f).comp y =
      ∑ i ∈ Finset.Ico 1 (u.natDegree + 1), (hasseDeriv i (u.map f)).comp y * w ^ i := by
    rw [taylor_comp_sum, hdeg, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    simp
  rw [hexp]
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (hterm i (Finset.mem_Ico.mp hi).1).1
  · rw [finsetSum_coeff, Finset.sum_congr rfl fun i hi =>
      (hterm i (Finset.mem_Ico.mp hi).1).2, Finset.sum_ite_mem]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_Ico, and_iff_right_iff_imp]
    intro hi
    obtain ⟨h1, h2, _⟩ := (hI i).mp hi
    refine ⟨h1, ?_⟩
    by_contra hlt
    exact h2 (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))

/-! ## 4. Lemma B: the symbol of a twisted collision -/

lemma slope_L1 (P : (ZMod 2)[X]) (N p q : ℕ) (hPN : P.natDegree = N)
    (hsl : ∀ l, 1 ≤ l → l < N → hasseDeriv l P ≠ 0 →
      (hasseDeriv l P).natDegree * q ≤ (N - l) * p) :
    ∀ l, 1 ≤ l → hasseDeriv l P ≠ 0 → q * (hasseDeriv l P).natDegree + l * p ≤ N * p := by
  intro l h1 hne
  have hlN : l ≤ N := by
    by_contra hlt
    exact hne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
  rcases hlN.eq_or_lt with rfl | hlt
  · rw [← hPN, hasseDeriv_natDegree_eq_C, natDegree_C, mul_zero, zero_add]
  · have h := hsl l h1 hlt hne
    have h2 : (N - l) * p + l * p = N * p := by rw [← add_mul, Nat.sub_add_cancel hlN]
    rw [mul_comm q]
    omega

lemma hasse_top (P : (ZMod 2)[X]) (N : ℕ) (hP : P.Monic) (hPN : P.natDegree = N) :
    hasseDeriv N P ≠ 0 ∧ (hasseDeriv N P).natDegree = 0 := by
  rw [← hPN, hasseDeriv_natDegree_eq_C, hP.leadingCoeff, natDegree_C]
  exact ⟨by simp, rfl⟩

set_option maxHeartbeats 1000000 in
/-- The top coefficient of `G(X^q + c X^p) - G(X^q)` for `G = P ∘ s ∘ P`. -/
lemma three_layers (P s : (ZMod 2)[X]) (N k p q L' : ℕ) (I1 I2 : Finset ℕ)
    (hP : P.Monic) (hPN : P.natDegree = N) (hN : 1 ≤ N)
    (hs : s.Monic) (hsk : s.natDegree = k) (hk : 1 ≤ k) (hq : 0 < q)
    (hsl : ∀ l, 1 ≤ l → l < N → hasseDeriv l P ≠ 0 →
      (hasseDeriv l P).natDegree * q ≤ (N - l) * p)
    (hL2 : ∀ i, 1 ≤ i → hasseDeriv i s ≠ 0 →
      N * q * (hasseDeriv i s).natDegree + i * (N * p) ≤ N * L')
    (hI2 : ∀ i, i ∈ I2 ↔ (1 ≤ i ∧ hasseDeriv i s ≠ 0 ∧
      N * q * (hasseDeriv i s).natDegree + i * (N * p) = N * L'))
    (hI1 : ∀ l, l ∈ I1 ↔ (1 ≤ l ∧ hasseDeriv l P ≠ 0 ∧
      q * (hasseDeriv l P).natDegree + l * p = N * p))
    (hkp : k * p ≤ L') (W : (ZMod 2)[X][X])
    (hW : W = ((P.comp (s.comp P)).map C).comp (X ^ q + C X * X ^ p) -
      ((P.comp (s.comp P)).map C).comp (X ^ q)) :
    (L' = k * p → W.coeff (N * (N * L')) = (sig I1).comp ((sig I2).comp (sig I1))) ∧
    (k * p < L' → W.coeff (N * (N * L')) = ((sig I2).comp (sig I1)) ^ N) := by
  have hL1 := slope_L1 P N p q hPN hsl
  have htop := hasse_top P N hP hPN
  -- layer 1
  have s1 := symbol C P (X ^ q) (C X * X ^ p) q p (N * p) I1 (monic_X_pow q) (natDegree_X_pow q) hq
    (natDegree_C_mul_X_pow_le _ _) hL1 hI1
  have hw1 : (C (X : (ZMod 2)[X]) * X ^ p : (ZMod 2)[X][X]).coeff p = X := by simp
  rw [hw1] at s1
  -- layer 2
  have hy2 : ((P.map C).comp (X ^ q : (ZMod 2)[X][X])).Monic :=
    (hP.map C).comp (monic_X_pow q) (by rw [natDegree_X_pow]; omega)
  have hy2d : ((P.map C).comp (X ^ q : (ZMod 2)[X][X])).natDegree = N * q := by
    rw [natDegree_comp, hP.natDegree_map, natDegree_X_pow, hPN]
  have s2 := symbol C s _ _ (N * q) (N * p) (N * L') I2 hy2 hy2d (Nat.mul_pos hN hq) s1.1 hL2 hI2
  rw [add_sub_cancel, s1.2] at s2
  -- layer 3
  have hy3 : ((s.map C).comp ((P.map C).comp (X ^ q : (ZMod 2)[X][X]))).Monic :=
    (hs.map C).comp hy2 (by rw [hy2d]; exact (Nat.mul_pos hN hq).ne')
  have hy3d : ((s.map C).comp ((P.map C).comp (X ^ q : (ZMod 2)[X][X]))).natDegree =
      k * (N * q) := by
    rw [natDegree_comp, hs.natDegree_map, hy2d, hsk]
  have hWeq : W = (P.map C).comp ((s.map C).comp ((P.map C).comp (X ^ q)) +
      ((s.map C).comp ((P.map C).comp (X ^ q + C X * X ^ p)) -
        (s.map C).comp ((P.map C).comp (X ^ q)))) -
      (P.map C).comp ((s.map C).comp ((P.map C).comp (X ^ q))) := by
    rw [hW, add_sub_cancel, Polynomial.map_comp, Polynomial.map_comp, comp_assoc, comp_assoc,
      comp_assoc, comp_assoc]
  have hstep : ∀ i, 1 ≤ i → i < N → hasseDeriv i P ≠ 0 → ∃ d, 1 ≤ d ∧ N = i + d ∧
      k * (N * q) * (hasseDeriv i P).natDegree ≤ N * d * (k * p) := by
    intro i h1 hlt hne
    refine ⟨N - i, by omega, by omega, ?_⟩
    have e1 := hsl i h1 hlt hne
    calc k * (N * q) * (hasseDeriv i P).natDegree
        = k * N * ((hasseDeriv i P).natDegree * q) := by ring
      _ ≤ k * N * ((N - i) * p) := Nat.mul_le_mul_left _ e1
      _ = N * (N - i) * (k * p) := by ring
  have hL3 : ∀ i, 1 ≤ i → hasseDeriv i P ≠ 0 →
      k * (N * q) * (hasseDeriv i P).natDegree + i * (N * L') ≤ N * (N * L') := by
    intro i h1 hne
    have hlN : i ≤ N := by
      by_contra hlt
      exact hne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
    rcases hlN.eq_or_lt with rfl | hlt
    · rw [htop.2, mul_zero, zero_add]
    · obtain ⟨d, _, hNd, hle⟩ := hstep i h1 hlt hne
      have e5 : N * d * (k * p) ≤ N * d * L' := Nat.mul_le_mul_left _ hkp
      have e6 : N * (N * L') = N * d * L' + i * (N * L') := by rw [hNd]; ring
      omega
  have key : ∀ I3 : Finset ℕ, (∀ i, i ∈ I3 ↔ (1 ≤ i ∧ hasseDeriv i P ≠ 0 ∧
      k * (N * q) * (hasseDeriv i P).natDegree + i * (N * L') = N * (N * L'))) →
      W.coeff (N * (N * L')) = ∑ j ∈ I3, ((sig I2).comp (sig I1)) ^ j := by
    intro I3 hI3
    have s3 := symbol C P _ _ (k * (N * q)) (N * L') (N * (N * L')) I3 hy3 hy3d
      (Nat.mul_pos hk (Nat.mul_pos hN hq)) s2.1 hL3 hI3
    rw [← hWeq, s2.2] at s3
    rw [s3.2, sig_comp]
    rfl
  constructor
  · intro hLk
    have hI3 : ∀ i, i ∈ I1 ↔ (1 ≤ i ∧ hasseDeriv i P ≠ 0 ∧
        k * (N * q) * (hasseDeriv i P).natDegree + i * (N * L') = N * (N * L')) := by
      intro i
      rw [hI1]
      have hid : k * (N * q) * (hasseDeriv i P).natDegree + i * (N * L') =
          k * N * (q * (hasseDeriv i P).natDegree + i * p) := by rw [hLk]; ring
      have hid2 : N * (N * L') = k * N * (N * p) := by rw [hLk]; ring
      rw [hid, hid2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by rw [h3]⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk hN) h3⟩
    rw [key I1 hI3, sig_comp I1]
  · intro hLk
    have hI3 : ∀ i, i ∈ ({N} : Finset ℕ) ↔ (1 ≤ i ∧ hasseDeriv i P ≠ 0 ∧
        k * (N * q) * (hasseDeriv i P).natDegree + i * (N * L') = N * (N * L')) := by
      intro i
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨hN, htop.1, by rw [htop.2, mul_zero, zero_add]⟩
      · rintro ⟨h1, hne, heq⟩
        have hlN : i ≤ N := by
          by_contra hlt
          exact hne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
        rcases hlN.eq_or_lt with h | hlt
        · exact h
        · exfalso
          obtain ⟨d, hd1, hNd, hle⟩ := hstep i h1 hlt hne
          have e5 : N * d * (k * p) < N * d * L' :=
            Nat.mul_lt_mul_of_pos_left hLk (Nat.mul_pos hN hd1)
          have e6 : N * (N * L') = N * d * L' + i * (N * L') := by rw [hNd]; ring
          omega
    rw [key {N} hI3, Finset.sum_singleton]

set_option maxHeartbeats 1000000 in
/-- Lemma B: with a common upper slope below one, the two polynomials of a twisted collision
attain it at the same orders. -/
lemma lemmaB (P Q s : (ZMod 2)[X]) (e k p q : ℕ)
    (hP : P.Monic) (hPN : P.natDegree = 2 ^ e) (hQ : Q.Monic) (hQN : Q.natDegree = 2 ^ e)
    (hsk : s.natDegree = k) (hk : 1 ≤ k) (hq : 0 < q) (hpq : p < q)
    (hslP : ∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l P ≠ 0 →
      (hasseDeriv l P).natDegree * q ≤ (2 ^ e - l) * p)
    (hslQ : ∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * q ≤ (2 ^ e - l) * p)
    (hcol : P.comp (s.comp P) = Q.comp (s.comp Q)) :
    ∀ l, 1 ≤ l → l < 2 ^ e →
      ((hasseDeriv l P ≠ 0 ∧ (hasseDeriv l P).natDegree * q = (2 ^ e - l) * p) ↔
        (hasseDeriv l Q ≠ 0 ∧ (hasseDeriv l Q).natDegree * q = (2 ^ e - l) * p)) := by
  classical
  have hN : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsk; omega
  have hs : s.Monic := P_monic s hs0
  -- data of the middle layer
  have hkT : k ∈ (Finset.Icc 1 k).filter (fun i => hasseDeriv i s ≠ 0) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk, le_rfl⟩, (hasse_top s k hs hsk).1⟩
  obtain ⟨x, hxT, hmax⟩ := Finset.exists_max_image _
    (fun i => q * (hasseDeriv i s).natDegree + i * p) ⟨k, hkT⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hxT
  have hkp : k * p ≤ q * (hasseDeriv x s).natDegree + x * p :=
    le_trans (Nat.le_add_left _ _) (hmax k hkT)
  have hL2 : ∀ i, 1 ≤ i → hasseDeriv i s ≠ 0 →
      2 ^ e * q * (hasseDeriv i s).natDegree + i * (2 ^ e * p) ≤
        2 ^ e * (q * (hasseDeriv x s).natDegree + x * p) := by
    intro i h1 hne
    have hik : i ≤ k := by
      by_contra hlt
      exact hne (hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega))
    have hm := hmax i (by rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h1, hik⟩, hne⟩)
    calc 2 ^ e * q * (hasseDeriv i s).natDegree + i * (2 ^ e * p)
        = 2 ^ e * (q * (hasseDeriv i s).natDegree + i * p) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  obtain ⟨I2, hI2⟩ := exists_argset s (2 ^ e * q) (2 ^ e * p)
    (2 ^ e * (q * (hasseDeriv x s).natDegree + x * p))
  have hI2P : P2 I2 := argset_P2 s _ _ _ I2 (Nat.mul_lt_mul_of_pos_left hpq hN) hL2 hI2
  have hxI2 : x ∈ I2 := (hI2 x).mpr ⟨hxT.1.1, hxT.2, by ring⟩
  have hK : 0 < (sig I2).natDegree :=
    sig_natDegree_pos I2 ⟨x, hxI2⟩ fun i hi => ((hI2 i).mp hi).1
  obtain ⟨I1P, hI1P⟩ := exists_argset P q p (2 ^ e * p)
  obtain ⟨I1Q, hI1Q⟩ := exists_argset Q q p (2 ^ e * p)
  have hPP : P2 I1P := argset_P2 P q p _ I1P hpq (slope_L1 P _ p q hPN hslP) hI1P
  have hQP : P2 I1Q := argset_P2 Q q p _ I1Q hpq (slope_L1 Q _ p q hQN hslQ) hI1Q
  have tP := three_layers P s (2 ^ e) k p q _ I1P I2 hP hPN hN hs hsk hk hq hslP hL2 hI2 hI1P hkp
    _ rfl
  have tQ := three_layers Q s (2 ^ e) k p q _ I1Q I2 hQ hQN hN hs hsk hk hq hslQ hL2 hI2 hI1Q hkp
    _ rfl
  rw [← hcol] at tQ
  have hII : I1P = I1Q := by
    rcases hkp.eq_or_lt with heq | hlt
    · exact sig_cancel_A I1P I1Q I2 hPP hQP hI2P hK ((tP.1 heq.symm).symm.trans (tQ.1 heq.symm))
    · exact sig_cancel_B I1P I1Q I2 e hPP hQP hI2P hK ((tP.2 hlt).symm.trans (tQ.2 hlt))
  intro l h1 hlt
  have conv : ∀ a : ℕ, (q * a + l * p = 2 ^ e * p ↔ a * q = (2 ^ e - l) * p) := by
    intro a
    have h2 : (2 ^ e - l) * p + l * p = 2 ^ e * p := by
      rw [← add_mul, Nat.sub_add_cancel hlt.le]
    rw [mul_comm q a]
    omega
  have hmP := hI1P l
  have hmQ := hI1Q l
  rw [conv] at hmP hmQ
  rw [hII] at hmP
  constructor
  · rintro ⟨h2, h3⟩
    have := hmQ.mp (hmP.mpr ⟨h1, h2, h3⟩)
    exact ⟨this.2.1, this.2.2⟩
  · rintro ⟨h2, h3⟩
    have := hmP.mp (hmQ.mpr ⟨h1, h2, h3⟩)
    exact ⟨this.2.1, this.2.2⟩

/-- Consequence of Lemma B: the Hasse derivatives of `P - Q` lie strictly below the slope. -/
lemma lemmaB_diff (P Q s : (ZMod 2)[X]) (e k p q : ℕ)
    (hP : P.Monic) (hPN : P.natDegree = 2 ^ e) (hQ : Q.Monic) (hQN : Q.natDegree = 2 ^ e)
    (hsk : s.natDegree = k) (hk : 1 ≤ k) (hq : 0 < q) (hpq : p < q)
    (hslP : ∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l P ≠ 0 →
      (hasseDeriv l P).natDegree * q ≤ (2 ^ e - l) * p)
    (hslQ : ∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * q ≤ (2 ^ e - l) * p)
    (hcol : P.comp (s.comp P) = Q.comp (s.comp Q)) :
    ∀ l, 1 ≤ l → l < 2 ^ e → ∀ j, (hasseDeriv l (P - Q)).coeff j ≠ 0 →
      j * q < (2 ^ e - l) * p := by
  intro l h1 hlt j hj
  have hB := lemmaB P Q s e k p q hP hPN hQ hQN hsk hk hq hpq hslP hslQ hcol l h1 hlt
  rw [map_sub, coeff_sub] at hj
  by_cases hPl : hasseDeriv l P ≠ 0 ∧ (hasseDeriv l P).natDegree * q = (2 ^ e - l) * p
  · have hQl := hB.mp hPl
    have hdeg : (hasseDeriv l P).natDegree = (hasseDeriv l Q).natDegree :=
      Nat.eq_of_mul_eq_mul_right hq (hPl.2.trans hQl.2.symm)
    have hjlt : j < (hasseDeriv l P).natDegree := by
      by_contra hge
      rw [not_lt] at hge
      apply hj
      rcases hge.eq_or_lt with heq | hgt
      · have c1 := (P_monic _ hPl.1).coeff_natDegree
        have c2 := (P_monic _ hQl.1).coeff_natDegree
        rw [← hdeg, heq] at c2
        rw [heq] at c1
        rw [c1, c2, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
          sub_self]
    calc j * q < (hasseDeriv l P).natDegree * q := Nat.mul_lt_mul_of_pos_right hjlt hq
      _ = _ := hPl.2
  · have hQl : ¬ (hasseDeriv l Q ≠ 0 ∧ (hasseDeriv l Q).natDegree * q = (2 ^ e - l) * p) :=
      fun h => hPl (hB.mpr h)
    have aux : ∀ U : (ZMod 2)[X], (∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l U ≠ 0 →
        (hasseDeriv l U).natDegree * q ≤ (2 ^ e - l) * p) →
        ¬ (hasseDeriv l U ≠ 0 ∧ (hasseDeriv l U).natDegree * q = (2 ^ e - l) * p) →
        (hasseDeriv l U).coeff j ≠ 0 → j * q < (2 ^ e - l) * p := by
      intro U hslU hUl hc
      have hne : hasseDeriv l U ≠ 0 := by rintro h; rw [h, coeff_zero] at hc; exact hc rfl
      have hle := hslU l h1 hlt hne
      have hjle := Nat.mul_le_mul_right q (le_natDegree_of_ne_zero hc)
      have hne2 : (hasseDeriv l U).natDegree * q ≠ (2 ^ e - l) * p := fun h => hUl ⟨hne, h⟩
      omega
    by_cases hc : (hasseDeriv l P).coeff j = 0
    · rw [hc, zero_sub, neg_ne_zero] at hj
      exact aux Q hslQ hQl hj
    · exact aux P hslP hPl hc

/-! ## 5. Common composites -/

lemma cc_natDegree (P Q u v : (ZMod 2)[X]) (N : ℕ) (hPN : P.natDegree = N)
    (hQN : Q.natDegree = N) (hN : 1 ≤ N) (h : u.comp P = v.comp Q) :
    u.natDegree = v.natDegree := by
  have h1 := congrArg natDegree h
  rw [natDegree_comp, natDegree_comp, hPN, hQN] at h1
  exact Nat.eq_of_mul_eq_mul_right hN h1

/-- A common composite of least positive degree. -/
lemma exists_min_cc (P Q u0 v0 : (ZMod 2)[X]) (h0 : u0.comp P = v0.comp Q)
    (hu0 : 1 ≤ u0.natDegree) :
    ∃ a b : (ZMod 2)[X], 1 ≤ a.natDegree ∧ a.comp P = b.comp Q ∧
      ∀ u v : (ZMod 2)[X], u.comp P = v.comp Q → u.natDegree < a.natDegree →
        u.natDegree = 0 := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ ∃ u v : (ZMod 2)[X], u.natDegree = j ∧ u.comp P = v.comp Q :=
    ⟨u0.natDegree, hu0, u0, v0, rfl, h0⟩
  obtain ⟨hj1, a, b, hja, hab⟩ := Nat.find_spec hex
  refine ⟨a, b, by rw [hja]; exact hj1, hab, fun u v huv hlt => ?_⟩
  by_contra hne
  rw [hja] at hlt
  exact Nat.find_min hex hlt ⟨Nat.pos_of_ne_zero hne, u, v, rfl, huv⟩

/-- Lemma 2.1: every common composite factors through the least one. -/
lemma common_generator (P Q a b : (ZMod 2)[X]) (N : ℕ) (hPN : P.natDegree = N)
    (hQN : Q.natDegree = N) (hN : 1 ≤ N) (ha : 1 ≤ a.natDegree) (hab : a.comp P = b.comp Q)
    (hmin : ∀ u v : (ZMod 2)[X], u.comp P = v.comp Q → u.natDegree < a.natDegree →
      u.natDegree = 0) :
    ∀ u v : (ZMod 2)[X], u.comp P = v.comp Q → ∃ c : (ZMod 2)[X], u = c.comp a ∧ v = c.comp b := by
  have hbd : b.natDegree = a.natDegree := (cc_natDegree P Q a b N hPN hQN hN hab).symm
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; rw [natDegree_zero] at hbd; omega
  have hma : a.Monic := P_monic a ha0
  have hmb : b.Monic := P_monic b hb0
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  have hb1 : b ≠ 1 := by rintro rfl; rw [natDegree_one] at hbd; omega
  have hP0 : P ≠ 0 := by rintro rfl; simp at hPN; omega
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQN; omega
  have hr0 : (a.comp P).Monic := hma.comp (P_monic P hP0) (by omega)
  intro u
  induction' hn : u.natDegree using Nat.strong_induction_on with n ih generalizing u
  intro v huv
  have hvd : v.natDegree = u.natDegree := (cc_natDegree P Q u v N hPN hQN hN huv).symm
  have hconst : ∀ r r' : (ZMod 2)[X], r.comp P = r'.comp Q → r.natDegree < a.natDegree →
      ∃ c : ZMod 2, r = C c ∧ r' = C c := by
    intro r r' hrr hlt
    have h0 := hmin r r' hrr hlt
    have h0' : r'.natDegree = 0 := by rw [← cc_natDegree P Q r r' N hPN hQN hN hrr]; exact h0
    rw [eq_C_of_natDegree_eq_zero h0, eq_C_of_natDegree_eq_zero h0', C_comp, C_comp] at hrr
    exact ⟨r.coeff 0, eq_C_of_natDegree_eq_zero h0,
      (eq_C_of_natDegree_eq_zero h0').trans hrr.symm⟩
  by_cases hlt : u.natDegree < a.natDegree
  · obtain ⟨c, hu, hv⟩ := hconst u v huv hlt
    exact ⟨C c, by rw [hu, C_comp], by rw [hv, C_comp]⟩
  · have e1 : (u %ₘ a).comp P + a.comp P * (u /ₘ a).comp P = u.comp P := by
      rw [← mul_comp, ← add_comp, modByMonic_add_div u a]
    have e2 : (v %ₘ b).comp Q + a.comp P * (v /ₘ b).comp Q = u.comp P := by
      rw [hab, ← mul_comp, ← add_comp, modByMonic_add_div v b, huv]
    have d1 : ((u %ₘ a).comp P).degree < (a.comp P).degree := by
      apply degree_lt_degree
      rw [natDegree_comp, natDegree_comp, hPN]
      exact Nat.mul_lt_mul_of_pos_right (natDegree_modByMonic_lt u hma ha1) hN
    have d2 : ((v %ₘ b).comp Q).degree < (a.comp P).degree := by
      apply degree_lt_degree
      rw [natDegree_comp, natDegree_comp, hPN, hQN, ← hbd]
      exact Nat.mul_lt_mul_of_pos_right (natDegree_modByMonic_lt v hmb hb1) hN
    have u1 := div_modByMonic_unique _ _ hr0 ⟨e1, d1⟩
    have u2 := div_modByMonic_unique _ _ hr0 ⟨e2, d2⟩
    have hq : (u /ₘ a).comp P = (v /ₘ b).comp Q := u1.1.symm.trans u2.1
    have hr : (u %ₘ a).comp P = (v %ₘ b).comp Q := u1.2.symm.trans u2.2
    obtain ⟨c, hcu, hcv⟩ := hconst _ _ hr (natDegree_modByMonic_lt u hma ha1)
    have hdq : (u /ₘ a).natDegree < n := by
      rw [natDegree_divByMonic u hma]
      omega
    obtain ⟨c1, hc1u, hc1v⟩ := ih _ hdq (u /ₘ a) rfl (v /ₘ b) hq
    refine ⟨C c + X * c1, ?_, ?_⟩
    · rw [add_comp, mul_comp, C_comp, X_comp, ← hc1u, ← hcu, modByMonic_add_div u a]
    · rw [add_comp, mul_comp, C_comp, X_comp, ← hc1v, ← hcv, modByMonic_add_div v b]

/-- The dual twisted collision. -/
lemma dual_collision (P Q s a b : (ZMod 2)[X]) (N : ℕ) (hPN : P.natDegree = N)
    (hQN : Q.natDegree = N) (hN : 1 ≤ N) (ha : 1 ≤ a.natDegree) (hab : a.comp P = b.comp Q)
    (hmin : ∀ u v : (ZMod 2)[X], u.comp P = v.comp Q → u.natDegree < a.natDegree →
      u.natDegree = 0)
    (hcol : P.comp (s.comp P) = Q.comp (s.comp Q)) :
    ∃ c : (ZMod 2)[X], P.comp s = c.comp a ∧ Q.comp s = c.comp b ∧
      a.comp (c.comp a) = b.comp (c.comp b) := by
  obtain ⟨c, h1, h2⟩ := common_generator P Q a b N hPN hQN hN ha hab hmin (P.comp s) (Q.comp s)
    (by rw [comp_assoc, comp_assoc, hcol])
  refine ⟨c, h1, h2, ?_⟩
  rw [← h1, ← h2, ← comp_assoc, ← comp_assoc, hab]

/-! ## 6. A valued field: degrees of roots -/

lemma val_sum_pow_lt {K : Type*} [Field K] {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) {ι : Type*} (s : Finset ι) (f : ι → K) (q : ℕ) (B : G) (hB : 0 < B)
    (hq : 0 < q) (h : ∀ i ∈ s, v (f i) ^ q < B) : v (∑ i ∈ s, f i) ^ q < B := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa [zero_pow hq.ne'] using hB
  · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hne
    exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le (v.map_sum_le fun i hi => hmax i hi) q) (h j hj)

section Valued

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] {G : Type*}
  [LinearOrderedCommGroupWithZero G] (v : Valuation K G)

lemma val_const (c : ZMod 2) : v (algebraMap (ZMod 2) K c) ≤ 1 := by
  rcases binary c with rfl | rfl <;> simp

lemma val_aeval_le_one (u : (ZMod 2)[X]) (z : K) (hz : v z ≤ 1) : v (aeval z u) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine v.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (val_const v _) (pow_le_one' hz i)

lemma val_aeval (u : (ZMod 2)[X]) (hu : u ≠ 0) (z : K) (hz : 1 < v z) :
    v (aeval z u) = v z ^ u.natDegree := by
  have hm := P_monic u hu
  have hz0 : v z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz)
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul]
  have hlt : v (∑ i ∈ Finset.range u.natDegree, u.coeff i • z ^ i) < v (z ^ u.natDegree) := by
    apply v.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ hz0)
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow, map_pow]
    calc v (algebraMap _ _ (u.coeff i)) * v z ^ i ≤ 1 * v z ^ i :=
          mul_le_mul_left (val_const v _) _
      _ = v z ^ i := one_mul _
      _ < v z ^ u.natDegree := pow_lt_pow_right₀ hz (Finset.mem_range.mp hi)
  rw [v.map_add_eq_of_lt_right hlt, map_pow]

lemma val_aeval_pow_lt (h : (ZMod 2)[X]) (z : K) (hz : 1 < v z) (q M : ℕ) (hq : 0 < q)
    (hb : ∀ j, h.coeff j ≠ 0 → j * q < M) : v (aeval z h) ^ q < v z ^ M := by
  by_cases h0 : h = 0
  · rw [h0, map_zero, map_zero, zero_pow hq.ne']
    exact pow_pos (lt_trans zero_lt_one hz) _
  · rw [val_aeval v h h0 z hz, ← pow_mul]
    exact pow_lt_pow_right₀ hz (hb _ (by rwa [coeff_natDegree, leadingCoeff_ne_zero]))

lemma val_eq_of_aeval_eq (g : (ZMod 2)[X]) (hg : 1 ≤ g.natDegree) (z z' : K) (hz : 1 < v z)
    (h : aeval z' g = aeval z g) : v z' = v z := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have h1 := val_aeval v g hg0 z hz
  by_cases hz' : 1 < v z'
  · have h2 := val_aeval v g hg0 z' hz'
    rw [h, h1] at h2
    rcases lt_trichotomy (v z') (v z) with hlt | heq | hgt
    · exact absurd h2 (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by omega)))
    · exact heq
    · exact absurd h2 (ne_of_lt (pow_lt_pow_left₀ hgt zero_le (by omega)))
  · exfalso
    have h3 := val_aeval_le_one v g z' (not_lt.mp hz')
    rw [h, h1] at h3
    exact absurd h3 (not_le.mpr (one_lt_pow₀ hz (by omega)))

/-- Taylor expansion for `aeval`. -/
lemma taylor_aeval_sum (u : (ZMod 2)[X]) (y w : K) :
    aeval (y + w) u =
      ∑ i ∈ Finset.range (u.natDegree + 1), aeval y (hasseDeriv i u) * w ^ i := by
  rw [← eval_map_algebraMap, taylor_eval_sum,
    natDegree_map_eq_of_injective (algebraMap (ZMod 2) K).injective]
  exact Finset.sum_congr rfl fun i _ => by rw [hasseDeriv_map', eval_map_algebraMap]

/-- (R) Root bound: differences of roots do not exceed the slope. -/
lemma root_bound (u : (ZMod 2)[X]) (M p q : ℕ) (hu : u.Monic) (huM : u.natDegree = M)
    (hM : 1 ≤ M) (hq : 0 < q)
    (hsl : ∀ l, 1 ≤ l → l < M → hasseDeriv l u ≠ 0 →
      (hasseDeriv l u).natDegree * q ≤ (M - l) * p)
    (z W : K) (hz : 1 < v z) (h : aeval (z + W) u = aeval z u) : v W ^ q ≤ v z ^ p := by
  by_contra hlt
  rw [not_le] at hlt
  have hz0 : 0 < v z := lt_trans zero_lt_one hz
  have hW0 : 0 < v W := by
    rcases (zero_le (a := v W)).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow hq.ne'] at hlt
      exact absurd hlt (not_lt.mpr zero_le)
    · exact h0
  have ht := taylor_aeval_sum u z W
  rw [h, huM, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    hasseDeriv_zero', pow_zero, mul_one, Finset.sum_Ico_succ_top hM] at ht
  have htop : aeval z (hasseDeriv M u) = 1 := by
    rw [← huM, hasseDeriv_natDegree_eq_C, hu.leadingCoeff]; simp
  rw [htop, one_mul] at ht
  have hsum : v (∑ i ∈ Finset.Ico 1 M, aeval z (hasseDeriv i u) * W ^ i) < v (W ^ M) := by
    apply v.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ hW0.ne')
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [map_mul, map_pow, map_pow]
    by_cases h0 : hasseDeriv i u = 0
    · rw [h0, map_zero, map_zero, zero_mul]
      exact pow_pos hW0 _
    · rw [val_aeval v _ h0 z hz]
      have e1 : v z ^ (hasseDeriv i u).natDegree < v W ^ (M - i) := by
        apply lt_of_pow_lt_pow_left₀ q zero_le
        calc (v z ^ (hasseDeriv i u).natDegree) ^ q
            = v z ^ ((hasseDeriv i u).natDegree * q) := (pow_mul _ _ _).symm
          _ ≤ v z ^ ((M - i) * p) := pow_le_pow_right₀ hz.le (hsl i hi.1 hi.2 h0)
          _ = (v z ^ p) ^ (M - i) := by rw [mul_comm, pow_mul]
          _ < (v W ^ q) ^ (M - i) := pow_lt_pow_left₀ hlt zero_le (Nat.sub_ne_zero_of_lt hi.2)
          _ = (v W ^ (M - i)) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      calc v z ^ (hasseDeriv i u).natDegree * v W ^ i < v W ^ (M - i) * v W ^ i :=
            mul_lt_mul_of_pos_right e1 (pow_pos hW0 _)
        _ = v W ^ M := by rw [← pow_add, Nat.sub_add_cancel hi.2.le]
  have hne : v (∑ i ∈ Finset.Ico 1 M, aeval z (hasseDeriv i u) * W ^ i + W ^ M) = v (W ^ M) :=
    v.map_add_eq_of_lt_right hsum
  have hzero : ∑ i ∈ Finset.Ico 1 M, aeval z (hasseDeriv i u) * W ^ i + W ^ M = 0 := by
    have := ht
    linear_combination -this
  rw [hzero, map_zero, map_pow] at hne
  exact absurd hne.symm (pow_ne_zero _ hW0.ne')

/-- Lemma 4.1: along a fibre of `Q`, the value of `P` moves by less than the slope. -/
lemma step41 (P Q : (ZMod 2)[X]) (N p q : ℕ) (hP : P.Monic) (hPN : P.natDegree = N)
    (hQ : Q.Monic) (hQN : Q.natDegree = N) (hN : 1 ≤ N) (hq : 0 < q)
    (hslQ : ∀ l, 1 ≤ l → l < N → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * q ≤ (N - l) * p)
    (hH : ∀ l, 1 ≤ l → l < N → ∀ j, (hasseDeriv l (P - Q)).coeff j ≠ 0 →
      j * q < (N - l) * p)
    (z z' : K) (hz' : 1 < v z') (hQz : aeval z Q = aeval z' Q) :
    v (aeval z P - aeval z' P) ^ q < v z' ^ (N * p) := by
  have hz0 : 0 < v z' := lt_trans zero_lt_one hz'
  obtain ⟨W, hW⟩ : ∃ W, z = z' + W := ⟨z - z', by ring⟩
  subst hW
  have hWb := root_bound v Q N p q hQ hQN hN hq hslQ z' W hz' hQz
  have hdeg : (P - Q).natDegree < N :=
    (show IsMonicOfDegree P N from ⟨hPN, hP⟩).natDegree_sub_lt (by omega) ⟨hQN, hQ⟩
  have hdiff : aeval (z' + W) P - aeval z' P =
      aeval (z' + W) (P - Q) - aeval z' (P - Q) := by
    rw [map_sub, map_sub, hQz]; ring
  have ht := taylor_aeval_sum (P - Q) z' W
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
    hasseDeriv_zero', pow_zero, mul_one] at ht
  rw [hdiff, ht, add_sub_cancel_left]
  apply val_sum_pow_lt v _ _ q _ (pow_pos hz0 _) hq
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hiN : i < N := by omega
  rw [map_mul, map_pow, mul_pow]
  have e1 := val_aeval_pow_lt v (hasseDeriv i (P - Q)) z' hz' q ((N - i) * p) hq
    (hH i hi.1 hiN)
  have e2 : (v W ^ i) ^ q ≤ (v z' ^ p) ^ i := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ zero_le hWb i
  calc v (aeval z' (hasseDeriv i (P - Q))) ^ q * (v W ^ i) ^ q
      < v z' ^ ((N - i) * p) * (v z' ^ p) ^ i :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos e1 e2 zero_le (pow_pos (pow_pos hz0 _) _)
    _ = v z' ^ (N * p) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have : N = (N - i) + i := by omega
        nlinarith

end Valued

section Valued2

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] {G : Type*}
  [LinearOrderedCommGroupWithZero G] (v : Valuation K G)

lemma fibre_monic (u : (ZMod 2)[X]) (hu : u.Monic) (hd : 1 ≤ u.natDegree) (Y : K) :
    (u.map (algebraMap (ZMod 2) K) - C Y).Monic := by
  apply (hu.map _).sub_of_left
  rw [degree_eq_natDegree (hu.map _).ne_zero, hu.natDegree_map]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hd)

lemma fibre_mem (u : (ZMod 2)[X]) (hu : u.Monic) (hd : 1 ≤ u.natDegree) (Y z : K) :
    z ∈ (u.map (algebraMap (ZMod 2) K) - C Y).roots ↔ aeval z u = Y := by
  rw [mem_roots (fibre_monic u hu hd Y).ne_zero, IsRoot.def, eval_sub, eval_map_algebraMap,
    eval_C, sub_eq_zero]

/-- A fibre over a point of positive degree consists of simple roots. -/
lemma fibre_prod [IsAlgClosed K] (u : (ZMod 2)[X]) (hu : u.Monic) (hd : 1 ≤ u.natDegree)
    (hu' : derivative u ≠ 0) (Y : K) (hY : 1 < v Y) :
    ∃ F : Finset K, (∀ z, z ∈ F ↔ aeval z u = Y) ∧
      u.map (algebraMap (ZMod 2) K) - C Y = ∏ z ∈ F, (X - C z) := by
  classical
  have hm := fibre_monic u hu hd Y
  have hnd : (u.map (algebraMap (ZMod 2) K) - C Y).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).mp hgt
    rw [IsRoot.def, eval_sub, eval_map_algebraMap, eval_C, sub_eq_zero] at h1
    rw [IsRoot.def, derivative_sub, derivative_C, sub_zero, derivative_map,
      eval_map_algebraMap] at h2
    by_cases hx : 1 < v x
    · have h3 := val_aeval v _ hu' x hx
      rw [h2, map_zero] at h3
      exact absurd h3.symm (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hx)))
    · have h3 := val_aeval_le_one v u x (not_lt.mp hx)
      rw [h1] at h3
      exact absurd hY (not_lt.mpr h3)
  refine ⟨(u.map (algebraMap (ZMod 2) K) - C Y).roots.toFinset, fun z => ?_, ?_⟩
  · rw [Multiset.mem_toFinset]
    exact fibre_mem u hu hd Y z
  · conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hm]
    rw [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

/-- The product over a set saturated for `u` is a polynomial in `u`. -/
lemma saturated_prod [IsAlgClosed K] (u : (ZMod 2)[X]) (hu : u.Monic) (hd : 1 ≤ u.natDegree)
    (hu' : derivative u ≠ 0) (S : Finset K) (hS1 : ∀ z ∈ S, 1 < v (aeval z u))
    (hsat : ∀ z ∈ S, ∀ z', aeval z' u = aeval z u → z' ∈ S) :
    ∃ T : Finset K, (∀ Y, Y ∈ T ↔ ∃ z ∈ S, aeval z u = Y) ∧
      ∏ z ∈ S, (X - C z) = (∏ Y ∈ T, (X - C Y)).comp (u.map (algebraMap (ZMod 2) K)) := by
  classical
  refine ⟨S.image (fun z => aeval z u), fun Y => by simp [Finset.mem_image], ?_⟩
  rw [prod_comp]
  symm
  apply Finset.prod_image'
  intro z hz
  obtain ⟨F, hF, hprod⟩ := fibre_prod v u hu hd hu' (aeval z u) (hS1 z hz)
  rw [sub_comp, X_comp, C_comp, hprod]
  congr 1
  ext z'
  rw [hF, Finset.mem_filter]
  exact ⟨fun h => ⟨hsat z hz z' h, h⟩, fun h => h.2⟩

/-- Coefficientwise image of a polynomial under a linear functional. -/
noncomputable def push (f : K →ₗ[ZMod 2] ZMod 2) (A : K[X]) : (ZMod 2)[X] :=
  ∑ i ∈ A.support, monomial i (f (A.coeff i))

lemma push_coeff (f : K →ₗ[ZMod 2] ZMod 2) (A : K[X]) (j : ℕ) :
    (push f A).coeff j = f (A.coeff j) := by
  rw [push, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

lemma push_natDegree_le (f : K →ₗ[ZMod 2] ZMod 2) (A : K[X]) :
    (push f A).natDegree ≤ A.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N h => by
    rw [push_coeff, coeff_eq_zero_of_natDegree_lt h, map_zero]

lemma push_comp (f : K →ₗ[ZMod 2] ZMod 2) (A : K[X]) (P : (ZMod 2)[X]) :
    push f (A.comp (P.map (algebraMap (ZMod 2) K))) = (push f A).comp P := by
  ext j
  rw [push_coeff]
  have h1 : A.comp (P.map (algebraMap (ZMod 2) K)) =
      ∑ i ∈ Finset.range (A.natDegree + 1),
        C (A.coeff i) * (P.map (algebraMap (ZMod 2) K)) ^ i := by
    rw [comp, eval₂_eq_sum_range]
  have h2 : (push f A).comp P =
      ∑ i ∈ Finset.range (A.natDegree + 1), C ((push f A).coeff i) * P ^ i := by
    rw [comp, eval₂_eq_sum_range' C (Nat.lt_succ_of_le (push_natDegree_le f A))]
  rw [h1, h2, finsetSum_coeff, finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, coeff_C_mul, push_coeff, ← Polynomial.map_pow, coeff_map, mul_comm,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Minimality of the common composite survives the extension of scalars. -/
lemma base_change (P Q : (ZMod 2)[X]) (j0 : ℕ)
    (hmin : ∀ u w : (ZMod 2)[X], u.comp P = w.comp Q → u.natDegree < j0 → u.natDegree = 0)
    (A B : K[X])
    (hAB : A.comp (P.map (algebraMap (ZMod 2) K)) = B.comp (Q.map (algebraMap (ZMod 2) K)))
    (hA : A.natDegree < j0) : A.natDegree = 0 := by
  by_contra hne
  have hc : A.coeff A.natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    rintro rfl
    simp at hne
  obtain ⟨f, hf⟩ : ∃ f : K →ₗ[ZMod 2] ZMod 2, f (A.coeff A.natDegree) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hc ((Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp hall)
  have h := congrArg (push f) hAB
  rw [push_comp, push_comp] at h
  have h0 := hmin _ _ h (lt_of_le_of_lt (push_natDegree_le f A) hA)
  have h1 : A.natDegree ≤ (push f A).natDegree :=
    le_natDegree_of_ne_zero (by rw [push_coeff]; exact hf)
  omega

end Valued2

/-- (V) Vieta: small roots give small coefficients. -/
lemma vieta {K : Type*} [Field K] {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) {ι : Type*} (T : Finset ι) (f : ι → K) (q : ℕ) (hq : 0 < q) (B : G)
    (h : ∀ i ∈ T, v (f i) ^ q < B) :
    ∀ k, k < T.card → v ((∏ i ∈ T, (X - C (f i))).coeff k) ^ q < B ^ (T.card - k) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro k hk; simp at hk
  | insert a T ha ih =>
    intro k hk
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [Finset.prod_insert ha]
    have hW := h a (Finset.mem_insert_self a T)
    have hB : 0 < B := lt_of_le_of_lt zero_le hW
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hgm : (∏ i ∈ T, (X - C (f i))).Monic := monic_prod_X_sub_C f T
    have hgd : (∏ i ∈ T, (X - C (f i))).natDegree = T.card :=
      natDegree_finsetProd_X_sub_C_eq_card T f
    rw [sub_mul, coeff_sub, coeff_C_mul]
    have hb : v (f a * (∏ i ∈ T, (X - C (f i))).coeff k) ^ q < B ^ (T.card + 1 - k) := by
      rw [map_mul, mul_pow]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · have h2 := ih' k hlt
        have e : T.card + 1 - k = (T.card - k) + 1 := by omega
        rw [e, pow_succ']
        exact mul_lt_mul'' hW h2 zero_le zero_le
      · have e : T.card + 1 - k = 1 := by omega
        rw [e, pow_one, heq, ← hgd, hgm.coeff_natDegree, map_one, one_pow, mul_one]
        exact hW
    have ha' : v ((X * ∏ i ∈ T, (X - C (f i))).coeff k) ^ q < B ^ (T.card + 1 - k) := by
      cases k with
      | zero =>
        rw [coeff_X_mul_zero, map_zero, zero_pow hq.ne']
        exact pow_pos hB _
      | succ k' =>
        rw [coeff_X_mul]
        have h2 := ih' k' (by omega)
        have e : T.card + 1 - (k' + 1) = T.card - k' := by omega
        rw [e]
        exact h2
    rcases le_total (v ((X * ∏ i ∈ T, (X - C (f i))).coeff k))
      (v (f a * (∏ i ∈ T, (X - C (f i))).coeff k)) with hle | hle
    · exact lt_of_le_of_lt
        (pow_le_pow_left₀ zero_le ((v.map_sub _ _).trans (max_le hle le_rfl)) q) hb
    · exact lt_of_le_of_lt
        (pow_le_pow_left₀ zero_le ((v.map_sub _ _).trans (max_le le_rfl hle)) q) ha'

set_option maxHeartbeats 1600000 in
/-- Proposition 4.2 inside a valued algebraically closed field: the least common composite
has slope strictly below the common upper slope of `P` and `Q`. -/
theorem prop42_valued {K : Type*} [Field K] [Algebra (ZMod 2) K] [IsAlgClosed K] {G : Type*}
    [LinearOrderedCommGroupWithZero G] (v : Valuation K G) (t : K) (ht : 1 < v t)
    (P Q a b : (ZMod 2)[X]) (N p q : ℕ)
    (hP : P.Monic) (hPN : P.natDegree = N) (hQ : Q.Monic) (hQN : Q.natDegree = N) (hN : 1 ≤ N)
    (hP' : derivative P ≠ 0) (hQ' : derivative Q ≠ 0) (hq : 0 < q)
    (hslQ : ∀ l, 1 ≤ l → l < N → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * q ≤ (N - l) * p)
    (hH : ∀ l, 1 ≤ l → l < N → ∀ j, (hasseDeriv l (P - Q)).coeff j ≠ 0 →
      j * q < (N - l) * p)
    (ha : 1 ≤ a.natDegree) (hab : a.comp P = b.comp Q)
    (hmin : ∀ u w : (ZMod 2)[X], u.comp P = w.comp Q → u.natDegree < a.natDegree →
      u.natDegree = 0) :
    ∀ k, 1 ≤ k → k < a.natDegree → hasseDeriv k a ≠ 0 →
      (hasseDeriv k a).natDegree * q < (a.natDegree - k) * p := by
  classical
  have ht0 : 0 < v t := lt_trans zero_lt_one ht
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hma : a.Monic := P_monic a ha0
  have hr0m : (a.comp P).Monic := hma.comp hP (by omega)
  have hr0d : 1 ≤ (a.comp P).natDegree := by
    rw [natDegree_comp, hPN]; exact Nat.mul_pos ha hN
  obtain ⟨S, hSmem⟩ : ∃ S : Finset K, ∀ z, z ∈ S ↔
      (aeval z (a.comp P) = aeval t (a.comp P) ∧
        v (aeval z P - aeval t P) ^ q < v t ^ (N * p)) := by
    refine ⟨((a.comp P).map (algebraMap (ZMod 2) K) - C (aeval t (a.comp P))).roots.toFinset.filter
      (fun z => v (aeval z P - aeval t P) ^ q < v t ^ (N * p)), fun z => ?_⟩
    rw [Finset.mem_filter, Multiset.mem_toFinset, fibre_mem (a.comp P) hr0m hr0d]
  have hvz : ∀ z ∈ S, v z = v t := fun z hz =>
    val_eq_of_aeval_eq v (a.comp P) hr0d t z ht ((hSmem z).mp hz).1
  have htS : t ∈ S := (hSmem t).mpr
    ⟨rfl, by rw [sub_self, map_zero, zero_pow hq.ne']; exact pow_pos ht0 _⟩
  have hsatP : ∀ z ∈ S, ∀ z', aeval z' P = aeval z P → z' ∈ S := by
    intro z hz z' h
    obtain ⟨h1, h2⟩ := (hSmem z).mp hz
    refine (hSmem z').mpr ⟨?_, by rw [h]; exact h2⟩
    rw [aeval_comp, h, ← aeval_comp, h1]
  have hsatQ : ∀ z ∈ S, ∀ z', aeval z' Q = aeval z Q → z' ∈ S := by
    intro z hz z' h
    obtain ⟨h1, h2⟩ := (hSmem z).mp hz
    have hr : aeval z' (a.comp P) = aeval t (a.comp P) := by
      rw [hab, aeval_comp, h, ← aeval_comp, ← hab, h1]
    have hvz1 : 1 < v z := by rw [hvz z hz]; exact ht
    have h3 := step41 v P Q N p q hP hPN hQ hQN hN hq hslQ hH z' z hvz1 h
    rw [hvz z hz] at h3
    refine (hSmem z').mpr ⟨hr, ?_⟩
    have hsplit : aeval z' P - aeval t P =
        (aeval z' P - aeval z P) + (aeval z P - aeval t P) := by ring
    rw [hsplit]
    rcases le_total (v (aeval z' P - aeval z P)) (v (aeval z P - aeval t P)) with hle | hle
    · exact lt_of_le_of_lt
        (pow_le_pow_left₀ zero_le ((v.map_add _ _).trans (max_le hle le_rfl)) q) h2
    · exact lt_of_le_of_lt
        (pow_le_pow_left₀ zero_le ((v.map_add _ _).trans (max_le le_rfl hle)) q) h3
  have hS1 : ∀ u : (ZMod 2)[X], u.Monic → u.natDegree = N → ∀ z ∈ S, 1 < v (aeval z u) := by
    intro u hu hud z hz
    have hz1 : 1 < v z := by rw [hvz z hz]; exact ht
    rw [val_aeval v u hu.ne_zero z hz1, hud]
    exact one_lt_pow₀ hz1 (by omega)
  obtain ⟨TP, hTP, hprodP⟩ := saturated_prod v P hP (by omega) hP' S (hS1 P hP hPN) hsatP
  obtain ⟨TQ, hTQ, hprodQ⟩ := saturated_prod v Q hQ (by omega) hQ' S (hS1 Q hQ hQN) hsatQ
  have hAB : (∏ Y ∈ TP, (X - C Y)).comp (P.map (algebraMap (ZMod 2) K)) =
      (∏ Y ∈ TQ, (X - C Y)).comp (Q.map (algebraMap (ZMod 2) K)) := hprodP.symm.trans hprodQ
  have hAd : (∏ Y ∈ TP, (X - C Y)).natDegree = TP.card :=
    natDegree_finsetProd_X_sub_C_eq_card TP (fun Y => Y)
  have hAm : (∏ Y ∈ TP, (X - C Y)).Monic := monic_prod_X_sub_C (fun Y => Y) TP
  have hy0T : aeval t P ∈ TP := (hTP _).mpr ⟨t, htS, rfl⟩
  have hcard1 : 1 ≤ TP.card := Finset.card_pos.mpr ⟨_, hy0T⟩
  have hcard_ge : a.natDegree ≤ TP.card := by
    by_contra hlt
    have h0 := base_change P Q a.natDegree hmin _ _ hAB (by rw [hAd]; omega)
    rw [hAd] at h0
    omega
  have hatm : (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)).Monic :=
    fibre_monic a hma ha _
  have hatd : (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)).natDegree =
      a.natDegree := by
    rw [natDegree_sub_C, hma.natDegree_map]
  have hroot : ∀ Y ∈ TP, Y ∈ (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)).roots := by
    intro Y hY
    obtain ⟨z, hz, rfl⟩ := (hTP Y).mp hY
    rw [fibre_mem a hma ha, ← aeval_comp, ← aeval_comp]
    exact ((hSmem z).mp hz).1
  have hcard_le : TP.card ≤ a.natDegree := by
    have h1 : TP ⊆ (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)).roots.toFinset :=
      fun Y hY => Multiset.mem_toFinset.mpr (hroot Y hY)
    calc TP.card ≤ _ := Finset.card_le_card h1
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = a.natDegree := hatd
  have hcard : TP.card = a.natDegree := le_antisymm hcard_le hcard_ge
  have hcomp : ((a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) -
        ∏ Y ∈ TP, (X - C Y)).comp (P.map (algebraMap (ZMod 2) K)) =
      ((b.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) -
        ∏ Y ∈ TQ, (X - C Y)).comp (Q.map (algebraMap (ZMod 2) K)) := by
    rw [sub_comp, sub_comp, hAB, sub_comp, sub_comp, C_comp, C_comp, ← Polynomial.map_comp,
      ← Polynomial.map_comp, hab]
  have hdlt : ((a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) -
      ∏ Y ∈ TP, (X - C Y)).natDegree < a.natDegree :=
    (show IsMonicOfDegree (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) a.natDegree
      from ⟨hatd, hatm⟩).natDegree_sub_lt (by omega) ⟨by rw [hAd, hcard], hAm⟩
  have hd0 := base_change P Q a.natDegree hmin _ _ hcomp hdlt
  have hEq : a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a) =
      ∏ Y ∈ TP, (X - C Y) := by
    have hC := eq_C_of_natDegree_eq_zero hd0
    have hev : ((a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) -
        ∏ Y ∈ TP, (X - C Y)).eval (aeval t P) = 0 := by
      rw [eval_sub, eval_prod, Finset.prod_eq_zero hy0T (by simp), sub_zero, eval_sub,
        eval_map_algebraMap, eval_C, sub_self]
    rw [hC, eval_C] at hev
    rw [hev, C_0] at hC
    exact sub_eq_zero.mp hC
  intro k hk1 hkj hne
  have hy0 : 1 < v (aeval t P) := hS1 P hP hPN t htS
  have hvy0 : v (aeval t P) = v t ^ N := by rw [val_aeval v P hP.ne_zero t ht, hPN]
  have htay : taylor (aeval t P) (a.map (algebraMap (ZMod 2) K) - C (aeval (aeval t P) a)) =
      ∏ Y ∈ TP, (X - C (Y - aeval t P)) := by
    rw [hEq, taylor_apply, prod_comp]
    refine Finset.prod_congr rfl fun Y _ => ?_
    rw [sub_comp, X_comp, C_comp, map_sub]
    ring
  have hbound : ∀ Y ∈ TP, v (Y - aeval t P) ^ q < v t ^ (N * p) := by
    intro Y hY
    obtain ⟨z, hz, rfl⟩ := (hTP Y).mp hY
    exact ((hSmem z).mp hz).2
  have hv := vieta v TP (fun Y => Y - aeval t P) q hq _ hbound k (by rw [hcard]; exact hkj)
  have hC0 : hasseDeriv k (C (aeval (aeval t P) a) : K[X]) = 0 := hasseDeriv_C k _ (by omega)
  rw [← htay, taylor_coeff, map_sub, hC0, sub_zero, hasseDeriv_map',
    eval_map_algebraMap, val_aeval v _ hne _ hy0, hvy0, hcard, ← pow_mul, ← pow_mul,
    ← pow_mul] at hv
  have h5 := (pow_lt_pow_iff_right₀ ht).mp hv
  have e2 : N * p * (a.natDegree - k) = N * ((a.natDegree - k) * p) := by ring
  rw [e2] at h5
  exact Nat.lt_of_mul_lt_mul_left h5

/-! ## 7. A valued algebraically closed field of characteristic two -/

theorem exists_valued :
    ∃ (B : ValuationSubring (AlgebraicClosure (RatFunc (ZMod 2))))
      (t : AlgebraicClosure (RatFunc (ZMod 2))), 1 < B.valuation t := by
  classical
  let f : (ZMod 2)[X] →+* AlgebraicClosure (RatFunc (ZMod 2)) :=
    (algebraMap (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2)))).comp
      (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)))
  have hf : Function.Injective f :=
    (algebraMap (RatFunc (ZMod 2)) (AlgebraicClosure (RatFunc (ZMod 2)))).injective.comp
      (IsFractionRing.injective _ _)
  have hx0 : f X ≠ 0 := fun h => X_ne_zero (hf (h.trans (map_zero f).symm))
  have hxA : ¬ IsUnit (⟨f X, X, rfl⟩ : f.range) := by
    intro hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨g, hg⟩ := y.2
    have h1 : f (X * g) = f 1 := by
      rw [map_mul, hg, map_one]
      exact congrArg Subtype.val hy
    exact not_isUnit_X (IsUnit.of_mul_eq_one g (hf h1))
  have hne : Ideal.span {(⟨f X, X, rfl⟩ : f.range)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hxA
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hne
  have hMp := hM.isPrime
  obtain ⟨B, hle, hloc⟩ := (LocalSubring.ofPrime f.range M).exists_le_valuationSubring
  have hxM : (⟨f X, X, rfl⟩ : f.range) ∈ M := hIM (Ideal.mem_span_singleton_self _)
  have hx1 : algebraMap f.range (LocalSubring.ofPrime f.range M).toSubring ⟨f X, X, rfl⟩ ∈
      IsLocalRing.maximalIdeal (LocalSubring.ofPrime f.range M).toSubring :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ M _ inferInstance).mpr hxM
  have hx2 : ¬ IsUnit
      (algebraMap f.range (LocalSubring.ofPrime f.range M).toSubring ⟨f X, X, rfl⟩) := hx1
  have hx3 : ¬ IsUnit (Subring.inclusion hle
      (algebraMap f.range (LocalSubring.ofPrime f.range M).toSubring ⟨f X, X, rfl⟩)) :=
    fun h => hx2 (hloc.map_nonunit _ h)
  refine ⟨B, (f X)⁻¹, ?_⟩
  by_contra hnot
  rw [not_lt, ValuationSubring.valuation_le_one_iff] at hnot
  apply hx3
  exact isUnit_iff_exists_inv.mpr ⟨⟨(f X)⁻¹, hnot⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- Proposition 4.2, with no field in the statement. -/
theorem prop42 (P Q a b : (ZMod 2)[X]) (N p q : ℕ)
    (hP : P.Monic) (hPN : P.natDegree = N) (hQ : Q.Monic) (hQN : Q.natDegree = N) (hN : 1 ≤ N)
    (hP' : derivative P ≠ 0) (hQ' : derivative Q ≠ 0) (hq : 0 < q)
    (hslQ : ∀ l, 1 ≤ l → l < N → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * q ≤ (N - l) * p)
    (hH : ∀ l, 1 ≤ l → l < N → ∀ j, (hasseDeriv l (P - Q)).coeff j ≠ 0 →
      j * q < (N - l) * p)
    (ha : 1 ≤ a.natDegree) (hab : a.comp P = b.comp Q)
    (hmin : ∀ u w : (ZMod 2)[X], u.comp P = w.comp Q → u.natDegree < a.natDegree →
      u.natDegree = 0) :
    ∀ k, 1 ≤ k → k < a.natDegree → hasseDeriv k a ≠ 0 →
      (hasseDeriv k a).natDegree * q < (a.natDegree - k) * p := by
  obtain ⟨B, t, ht⟩ := exists_valued
  exact prop42_valued B.valuation t ht P Q a b N p q hP hPN hQ hQN hN hP' hQ' hq hslQ hH ha hab
    hmin

/-! ## 8. The induction -/

lemma deriv_comp_ne (u w : (ZMod 2)[X]) (hu : derivative u ≠ 0) (hw : derivative w ≠ 0) :
    derivative (u.comp w) ≠ 0 := by
  rw [derivative_comp]
  have hwd : 0 < w.natDegree := by
    by_contra h0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), derivative_C] at hw
    exact hw rfl
  refine mul_ne_zero hw fun h => hu ?_
  exact comp_inj hwd (h.trans (zero_comp).symm)

lemma deriv_of_comp_ne (c a : (ZMod 2)[X]) (h : derivative (c.comp a) ≠ 0) :
    derivative c ≠ 0 ∧ derivative a ≠ 0 := by
  rw [derivative_comp] at h
  constructor
  · intro h0
    rw [h0, zero_comp, mul_zero] at h
    exact h rfl
  · intro h0
    rw [h0, zero_mul] at h
    exact h rfl

/-- A strict slope bound becomes a bound with the numerator lowered by one, because the
denominators divide `q`. -/
lemma lower_slope (a : (ZMod 2)[X]) (j0 p q : ℕ) (hdiv : ∀ d, 1 ≤ d → d ≤ j0 → d ∣ q)
    (h : ∀ k, 1 ≤ k → k < j0 → hasseDeriv k a ≠ 0 →
      (hasseDeriv k a).natDegree * q < (j0 - k) * p) :
    ∀ k, 1 ≤ k → k < j0 → hasseDeriv k a ≠ 0 →
      (hasseDeriv k a).natDegree * q ≤ (j0 - k) * (p - 1) := by
  intro k hk1 hkj hne
  obtain ⟨m, hm⟩ := hdiv (j0 - k) (by omega) (by omega)
  have h1 := h k hk1 hkj hne
  rw [hm, ← mul_assoc, mul_comm _ (j0 - k), mul_assoc] at h1
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  rw [hm, ← mul_assoc, mul_comm _ (j0 - k), mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 2000000 in
/-- Theorem 1 for total degree a power of two, by induction on an upper bound of the slope. -/
theorem twisted (K : ℕ) : ∀ bnd : ℕ, ∀ P Q s : (ZMod 2)[X], P.Monic → Q.Monic →
    P.natDegree = Q.natDegree → P.natDegree * s.natDegree = 2 ^ K →
    derivative P ≠ 0 → derivative Q ≠ 0 → derivative s ≠ 0 →
    P.comp (s.comp P) = Q.comp (s.comp Q) →
    (∀ l, 1 ≤ l → l < P.natDegree → hasseDeriv l P ≠ 0 →
      (hasseDeriv l P).natDegree * (2 ^ K).factorial ≤ (P.natDegree - l) * bnd) →
    (∀ l, 1 ≤ l → l < P.natDegree → hasseDeriv l Q ≠ 0 →
      (hasseDeriv l Q).natDegree * (2 ^ K).factorial ≤ (P.natDegree - l) * bnd) →
    (P - Q).natDegree = 0 := by
  intro bnd
  induction bnd using Nat.strong_induction_on with
  | _ bnd ih =>
  intro P Q s hP hQ hdeg hn hP' hQ' hs' hcol hslP hslQ
  have hpos : 0 < P.natDegree * s.natDegree := by rw [hn]; positivity
  have hN : 1 ≤ P.natDegree := Nat.pos_of_mul_pos_right hpos
  have hk : 1 ≤ s.natDegree := Nat.pos_of_mul_pos_left hpos
  have hQN : Q.natDegree = P.natDegree := hdeg.symm
  by_cases hN1 : P.natDegree = 1
  · have h := (show IsMonicOfDegree P P.natDegree from ⟨rfl, hP⟩).natDegree_sub_lt (by omega)
      ⟨hQN, hQ⟩
    omega
  obtain ⟨e, _, hNe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨s.natDegree, hn.symm⟩
  have hq : 0 < (2 ^ K).factorial := Nat.factorial_pos _
  have hNq : P.natDegree ≤ (2 ^ K).factorial :=
    (Nat.le_of_dvd (by positivity) ⟨s.natDegree, hn.symm⟩).trans (Nat.self_le_factorial _)
  -- an upper slope below one
  have hpq : min bnd ((2 ^ K).factorial - 1) < (2 ^ K).factorial :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hsl : ∀ U : (ZMod 2)[X], U.natDegree = P.natDegree →
      (∀ l, 1 ≤ l → l < P.natDegree → hasseDeriv l U ≠ 0 →
        (hasseDeriv l U).natDegree * (2 ^ K).factorial ≤ (P.natDegree - l) * bnd) →
      ∀ l, 1 ≤ l → l < 2 ^ e → hasseDeriv l U ≠ 0 →
        (hasseDeriv l U).natDegree * (2 ^ K).factorial ≤
          (2 ^ e - l) * min bnd ((2 ^ K).factorial - 1) := by
    intro U hU hslU l h1 hl hne
    rw [← hNe]
    rcases le_total bnd ((2 ^ K).factorial - 1) with hb | hb
    · rw [min_eq_left hb]
      exact hslU l h1 (by rw [hNe]; exact hl) hne
    · rw [min_eq_right hb]
      have h2 := hasse_natDegree_lt U e l (hU.trans hNe) h1 hl
      rw [← hNe] at h2
      obtain ⟨d, hd⟩ : ∃ d, P.natDegree - l = d + 1 := ⟨P.natDegree - l - 1, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, (2 ^ K).factorial = r + 1 := ⟨(2 ^ K).factorial - 1, by omega⟩
      have h3 : (hasseDeriv l U).natDegree ≤ d := by omega
      have h4 : d ≤ r := by omega
      rw [hd, hr, Nat.add_sub_cancel]
      nlinarith [Nat.mul_le_mul_right (r + 1) h3]
  have hslP2 := hsl P rfl hslP
  have hslQ2 := hsl Q hQN hslQ
  -- the least common composite and the dual collision
  obtain ⟨a, b, ha, hab, hmin⟩ := exists_min_cc P Q (P.comp s) (Q.comp s)
    (by rw [comp_assoc, comp_assoc, hcol]) (by rw [natDegree_comp]; exact hpos)
  have hbd : b.natDegree = a.natDegree :=
    (cc_natDegree P Q a b P.natDegree rfl hQN hN hab).symm
  obtain ⟨c, hPc, hQc, hdual⟩ := dual_collision P Q s a b P.natDegree rfl hQN hN ha hab hmin hcol
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; rw [natDegree_zero] at hbd; omega
  by_cases hj1 : a.natDegree = 1
  · have hca := (P_monic a ha0).coeff_natDegree
    have hcb := (P_monic b hb0).coeff_natDegree
    rw [hbd] at hcb
    rw [hj1] at hca hcb
    have hae := eq_X_add_C_of_natDegree_le_one (p := a) (by omega)
    have hbe := eq_X_add_C_of_natDegree_le_one (p := b) (by omega)
    rw [hca, C_1, one_mul] at hae
    rw [hcb, C_1, one_mul] at hbe
    rw [hae, hbe, add_comp, add_comp, X_comp, X_comp, C_comp, C_comp] at hab
    have hPQ : P - Q = C (b.coeff 0 - a.coeff 0) := by
      rw [C_sub]; linear_combination hab
    rw [hPQ, natDegree_C]
  -- the dual has smaller slope
  have hH := lemmaB_diff P Q s e s.natDegree _ _ hP hNe hQ (hQN.trans hNe) rfl hk hq hpq
    hslP2 hslQ2 hcol
  have hH' := lemmaB_diff Q P s e s.natDegree _ _ hQ (hQN.trans hNe) hP hNe rfl hk hq hpq
    hslQ2 hslP2 hcol.symm
  rw [← hNe] at hH hH' hslP2 hslQ2
  have sa := prop42 P Q a b P.natDegree _ _ hP rfl hQ hQN hN hP' hQ' hq hslQ2 hH ha hab hmin
  have hmin' : ∀ u w : (ZMod 2)[X], u.comp Q = w.comp P → u.natDegree < b.natDegree →
      u.natDegree = 0 := by
    intro u w huw hlt
    have h1 := cc_natDegree P Q w u P.natDegree rfl hQN hN huw.symm
    rw [← h1]
    exact hmin w u huw.symm (by rw [h1, ← hbd]; exact hlt)
  have sb := prop42 Q P b a P.natDegree _ _ hQ hQN hP rfl hN hQ' hP' hq hslP2 hH'
    (by rw [hbd]; exact ha) hab.symm hmin'
  rw [hbd] at sb
  have hdPs : derivative (P.comp s) ≠ 0 := deriv_comp_ne P s hP' hs'
  have hdQs : derivative (Q.comp s) ≠ 0 := deriv_comp_ne Q s hQ' hs'
  rw [hPc] at hdPs
  rw [hQc] at hdQs
  obtain ⟨hc', ha'⟩ := deriv_of_comp_ne c a hdPs
  obtain ⟨_, hb'⟩ := deriv_of_comp_ne c b hdQs
  have htot : a.natDegree * c.natDegree = 2 ^ K := by
    have h1 := congrArg natDegree hPc
    rw [natDegree_comp, natDegree_comp] at h1
    rw [mul_comm, ← h1, hn]
  have hp1 : 1 ≤ min bnd ((2 ^ K).factorial - 1) := by
    have h1 := sa 1 le_rfl (by omega) (by rw [hasseDeriv_one']; exact ha')
    by_contra h0
    have h00 : min bnd ((2 ^ K).factorial - 1) = 0 := by omega
    rw [h00, mul_zero] at h1
    omega
  have hdiv : ∀ d, 1 ≤ d → d ≤ a.natDegree → d ∣ (2 ^ K).factorial := by
    intro d hd1 hd2
    apply Nat.dvd_factorial hd1
    exact hd2.trans (Nat.le_of_dvd (by positivity) ⟨c.natDegree, htot.symm⟩)
  have hfin := ih (min bnd ((2 ^ K).factorial - 1) - 1)
    (by have h9 := min_le_left bnd ((2 ^ K).factorial - 1); omega) a b c (P_monic a ha0) (P_monic b hb0) hbd.symm
    htot ha' hb' hc' hdual (lower_slope a _ _ _ hdiv sa) (lower_slope b _ _ _ hdiv sb)
  -- conclusion
  have hC := eq_C_of_natDegree_eq_zero hfin
  rcases binary ((a - b).coeff 0) with h0 | h1
  · rw [h0, C_0] at hC
    have hab' : a = b := sub_eq_zero.mp hC
    have hPQ : P.comp s = Q.comp s := by rw [hPc, hQc, hab']
    have : P = Q := comp_inj hk hPQ
    rw [this, sub_self, natDegree_zero]
  · rw [h1, C_1] at hC
    have h2 : b.comp Q - b.comp P = 1 := by
      rw [← hab, ← sub_comp, hC, one_comp]
    have h3 : Q - P ∣ b.comp Q - b.comp P := by
      rw [comp_eq_eval_map, comp_eq_eval_map]
      exact sub_dvd_eval_sub Q P (b.map C)
    rw [h2] at h3
    have h4 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h3)
    rw [← natDegree_neg, neg_sub]
    exact h4

end A350520H2

private theorem h2_solution : OMA.R_oeis_a350520_R1.H2 := by
  intro k hk f g hf hfn hg hgn hd he
  have hfpos : 0 < f.natDegree := by rw [hfn]; positivity
  have hg' : Polynomial.derivative g ≠ 0 := fun h =>
    hd (OMA.R_oeis_a350520_R1.collision_derivative_zero hfpos he.symm h)
  refine A350520H2.twisted k (2 ^ k).factorial f g Polynomial.X hf hg (hfn.trans hgn.symm)
    (by rw [Polynomial.natDegree_X, mul_one, hfn]) hd hg'
    (by rw [Polynomial.derivative_X]; exact one_ne_zero)
    (by rw [Polynomial.X_comp, Polynomial.X_comp]; exact he) ?_ ?_
  · intro l _ hl _
    exact Nat.mul_le_mul_right _ (Polynomial.natDegree_hasseDeriv_le f l)
  · intro l _ hl _
    refine Nat.mul_le_mul_right _ ((Polynomial.natDegree_hasseDeriv_le g l).trans ?_)
    rw [hgn, hfn]
end StepH2

namespace K1qStep

open Polynomial

theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  first
  | exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
  | (have h : ((2 : ℕ) : (ZMod 2)[X]) = C ((2 : ℕ) : ZMod 2) := (map_natCast C 2).symm
     rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, C_0] at h
     exact_mod_cast h)

theorem comp_split (p q : (ZMod 2)[X]) :
    (p^2 + X*q^2).comp (p^2 + X*q^2) =
      (p.comp (p^2 + X*q^2) + p * q.comp (p^2 + X*q^2))^2 + X * (q * q.comp (p^2 + X*q^2))^2 := by
  simp only [add_comp, pow_two, mul_comp, X_comp]
  linear_combination (-(p.comp (p * p + X * (q * q))) * p * q.comp (p * p + X * (q * q))) * two_eq_zero

theorem natDegree_split_zero {p q : (ZMod 2)[X]} (h : (p^2 + X*q^2).natDegree = 0) :
    q = 0 ∧ p.natDegree = 0 := by
  have dp : (p^2).natDegree = 2 * p.natDegree := natDegree_pow p 2
  by_cases hq : q = 0
  · subst hq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
    exact ⟨rfl, by omega⟩
  · exfalso
    have dq : (X*q^2).natDegree = 2*q.natDegree+1 := by
      rw [natDegree_X_mul (pow_ne_zero _ hq), natDegree_pow]
    rcases lt_or_gt_of_ne (show (p^2).natDegree ≠ (X*q^2).natDegree by omega) with lt | gt
    · rw [natDegree_add_eq_right_of_natDegree_lt lt] at h
      omega
    · rw [natDegree_add_eq_left_of_natDegree_lt gt] at h
      omega

theorem split_props {a b : (ZMod 2)[X]} {k : ℕ} (ha : a.natDegree = 2^k) (hb0 : 0 < b.natDegree)
    (hblt : b.natDegree < 2^k) :
    (a^2 + X*b^2).Monic ∧ (a^2 + X*b^2).natDegree = 2^(k+1) ∧ (a^2 + X*b^2).derivative ≠ 0 := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hb0
  have da : (a^2).natDegree = 2^(k+1) := by rw [natDegree_pow, ha, pow_succ]; ring
  have db : (X*b^2).natDegree = 2*b.natDegree+1 := by
    rw [natDegree_X_mul (pow_ne_zero _ hb), natDegree_pow]
  have lt : (X*b^2).natDegree < (a^2).natDegree := by
    rw [da, db, pow_succ]; omega
  have deg : (a^2 + X*b^2).natDegree = 2^(k+1) := by
    rw [natDegree_add_eq_left_of_natDegree_lt lt, da]
  have ne : a^2 + X*b^2 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at deg
    exact absurd deg.symm (by positivity)
  refine ⟨OMA.R_oeis_a350520_R1.P_monic _ ne, deg, ?_⟩
  have der : (a^2 + X*b^2).derivative = b^2 := by
    have c2 : (C (2 : ZMod 2)) = 0 := by rw [show (2 : ZMod 2) = 0 by decide, C_0]
    rw [derivative_add, derivative_mul, derivative_X, derivative_sq, derivative_sq, c2]
    ring
  rw [der]
  exact pow_ne_zero _ hb

end K1qStep

namespace K1qX

open Polynomial

theorem frob_comp (D : (ZMod 2)[X]) (k : ℕ) : D ^ (2^k) = D.comp (X ^ (2^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : D ^ (2^(k+1)) = (D ^ (2^k))^2 := by rw [← pow_mul, pow_succ]
    have e2 : D.comp (X ^ (2^(k+1))) = expand (ZMod 2) 2 (expand (ZMod 2) (2^k) D) := by
      rw [← expand_mul, ← pow_succ', expand_eq_comp_X_pow]
    rw [e1, e2, OMA.R_oeis_a350520_R1.expand_as_square, ih, expand_eq_comp_X_pow]

theorem monic_X_pow_add {p : (ZMod 2)[X]} {k : ℕ} (hp : p.natDegree < 2^k) :
    IsMonicOfDegree (X^(2^k) + p) (2^k) := by
  have hd : (X^(2^k) + p).natDegree = 2^k := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  refine ⟨hd, OMA.R_oeis_a350520_R1.P_monic _ ?_⟩
  intro h0
  rw [h0, natDegree_zero] at hd
  exact absurd hd.symm (by positivity)

theorem comp_X_pow_add (p : (ZMod 2)[X]) (k : ℕ) :
    (X^(2^k) + p).comp (X^(2^k) + p) =
      (X^(2^k))^(2^k) + p.comp (X^(2^k)) + p.comp (X^(2^k) + p) := by
  rw [add_comp, X_pow_comp, add_pow_char_pow, frob_comp p k]

theorem collide_X_pow_add {r s : (ZMod 2)[X]} {k : ℕ}
    (h : r.comp (X^(2^k) + r) - r.comp (X^(2^k)) = s.comp (X^(2^k) + s) - s.comp (X^(2^k))) :
    (X^(2^k) + r).comp (X^(2^k) + r) = (X^(2^k) + s).comp (X^(2^k) + s) := by
  rw [comp_X_pow_add r k, comp_X_pow_add s k]
  linear_combination h + (r.comp (X^(2^k)) - s.comp (X^(2^k))) * K1qStep.two_eq_zero

theorem comp_X_add_sq (p : (ZMod 2)[X]) :
    (X + p^2).comp (X + p^2) = X + (p.comp (X + p^2) + p)^2 := by
  simp only [add_comp, X_comp, pow_two, mul_comp]
  linear_combination (-(p.comp (X + p * p)) * p) * K1qStep.two_eq_zero

theorem X_add_sq_props {a : (ZMod 2)[X]} {k : ℕ} (ha : a.natDegree = 2^k) :
    (X + a^2).Monic ∧ (X + a^2).natDegree = 2^(k+1) ∧ (X + a^2).derivative ≠ 0 := by
  have da : (a^2).natDegree = 2^(k+1) := by rw [natDegree_pow, ha, pow_succ]; ring
  have h2 : 2^1 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have lt : (X : (ZMod 2)[X]).natDegree < (a^2).natDegree := by
    rw [da, natDegree_X]; rw [pow_one] at h2; omega
  have deg : (X + a^2).natDegree = 2^(k+1) := by
    rw [natDegree_add_eq_right_of_natDegree_lt lt, da]
  have ne : X + a^2 ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at deg
    exact absurd deg.symm (by positivity)
  refine ⟨OMA.R_oeis_a350520_R1.P_monic _ ne, deg, ?_⟩
  have c2 : (C (2 : ZMod 2)) = 0 := by rw [show (2 : ZMod 2) = 0 by decide, C_0]
  rw [derivative_add, derivative_X, derivative_sq, c2]
  simp

end K1qX

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a350520_R1_H2_R4.H2 := by
  intro k t v hk ht hv r s
  dsimp only
  intro hr hs hmq _ _ hder heq
  have hF := K1qX.monic_X_pow_add (k := k) (p := r) (by rw [hr.natDegree_eq]; exact hmq)
  have hG := K1qX.monic_X_pow_add (k := k) (p := s) (lt_trans hs hmq)
  have h0 := h2_solution k hk _ _ hF.monic hF.natDegree_eq hG.monic hG.natDegree_eq hder
    (K1qX.collide_X_pow_add heq)
  have e : X^(2^k) + r - (X^(2^k) + s) = r - s := by ring
  rw [e, natDegree_sub_eq_left_of_natDegree_lt (by rw [hr.natDegree_eq]; exact hs),
    hr.natDegree_eq] at h0
  have hm : 0 < 2^t*v := Nat.mul_pos (by positivity) hv.pos
  exact hm.ne' h0
