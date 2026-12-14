/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Evyrrun (upstream commit 6afb46ff8ba1ed04576b69e8ca7c2212519931f5).
Proof from @vincentkoc (PR #242947, commit 703057be5ad3128809ba3ff99b34655201facc09).
Source: https://github.com/lefttosolve2/open-math-agents/blob/703057be5ad3128809ba3ff99b34655201facc09/proofs/arxiv-2210.03789.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2210_03789
import Mathlib

/-!
# The VC dimension of translates of quadratic residues

We prove the asymptotic conjectured by Brian McDonald, Anurag Sahay and Emmett L. Wyman
(arXiv:2210.03789). The factorial-moment argument is due to Chea Luke Berg,
*On the VC Dimension of Quadratic Residues in Finite Fields* (Hexagon 2611.01518, 2026).
The row count omits zero differences so witnesses lie outside the shattered set.

The Stepanov multiplicity bound is adapted under Apache-2.0 from Google DeepMind's
formal-papers, PaperLib/NumberTheory/LegendreSymbol/Stepanov.lean at
73c76b4ba5589d4214cc55baeacc7d3984d29c86. The Taylor divisibility lemma is from
TauCetiProject/TauCeti, TauCeti/Algebra/Polynomial/Taylor.lean at
d91980bdc255e6e50506be147ad9bcb88eb9fcc0. The elementary counting upper bound
follows @dynamicwebpaige's OMA reduction in pull request 193340.
-/

namespace Polynomial
variable {R : Type*} [CommRing R]

/-- `(X - r) ^ n` divides `p` if and only if every Hasse derivative of `p` of order less than `n`
vanishes at `r`. -/
theorem X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero {p : R[X]} {r : R} {n : ℕ} :
    (X - C r) ^ n ∣ p ↔ ∀ i < n, (hasseDeriv i p).eval r = 0 := by
  simp [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff, taylor_coeff]

end Polynomial

namespace Polynomial

/-! ### Hasse-derivative Frobenius vanishing and radical clearing -/

section HasseDeriv

/-- Over an integral domain `R`, if `W ∈ R[X]` is nonzero and `(X - x)^M` divides `W` for every
`x` in a finite set `S ⊆ R`, then `M * |S| ≤ deg W`. -/
theorem card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd {R : Type*} [CommRing R] [IsDomain R]
    {W : R[X]} (hW : W ≠ 0) {M : ℕ} {S : Finset R}
    (hdvd : ∀ x ∈ S, (X - C x) ^ M ∣ W) : M * S.card ≤ W.natDegree := by
  classical
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hsub : S ⊆ W.roots.toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hW, ← dvd_iff_isRoot]
      exact (dvd_pow_self _ hM).trans (hdvd x hx)
    calc M * S.card = ∑ _ ∈ S, M := by simp [mul_comm]
      _ ≤ ∑ x ∈ S, W.roots.count x := Finset.sum_le_sum fun x hx ↦ by
          rw [count_roots, le_rootMultiplicity_iff hW]; exact hdvd x hx
      _ ≤ ∑ x ∈ W.roots.toFinset, W.roots.count x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
      _ = W.roots.card := Multiset.toFinset_sum_count_eq _
      _ ≤ W.natDegree := card_roots' W

private lemma dvd_choose_mul_pow_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ (s i k : ℕ), 1 ≤ k → k < p ^ s → p ∣ (i * p ^ s).choose k
  | 0, _, k, hk1, hk2 => by simp only [pow_zero] at hk2; omega
  | s + 1, i, k, hk1, hk2 => by
    have : Fact p.Prime := ⟨hp⟩
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := i * p ^ (s + 1)) (k := k) (p := p)
    have hmul : i * p ^ (s + 1) = i * p ^ s * p := by rw [pow_succ, ← mul_assoc]
    have hrem : i * p ^ (s + 1) % p = 0 := by rw [hmul, Nat.mul_mod_left]
    have hdiv : i * p ^ (s + 1) / p = i * p ^ s := by rw [hmul, Nat.mul_div_cancel _ hp.pos]
    rw [hrem, hdiv] at hmod
    rw [← Nat.modEq_zero_iff_dvd]
    refine hmod.trans ?_
    rw [Nat.modEq_zero_iff_dvd]
    by_cases hkp : k % p = 0
    · rw [hkp, Nat.choose_zero_right, one_mul]
      have hk_div_pos : 1 ≤ k / p := by
        obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hkp
        rw [Nat.mul_div_cancel_left _ hp.pos]
        rcases eq_or_ne m 0 with rfl | hm <;> [omega; omega]
      exact dvd_choose_mul_pow_of_lt hp s i (k / p) hk_div_pos
        (by rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]; exact hk2)
    · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hkp), zero_mul]; exact dvd_zero p

/-- Over a finite field $F$ of cardinality $q = |F|$, for any $g \in F[X]$ and $1 \le k < q$, the
$k$-th Hasse derivative of $g(X^q)$ vanishes identically. -/
theorem hasseDeriv_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (g : F[X]) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F)) = 0 := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ => rw [add_comp, map_add, ih₁, ih₂, add_zero]
  | monomial i a =>
    rw [monomial_comp, ← pow_mul, mul_comm (Fintype.card F) i, ← smul_eq_C_mul, map_smul]
    set p := ringChar F
    have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
    obtain ⟨s, _, hs⟩ := FiniteField.card F p
    rw [hs] at hk2 ⊢
    rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
    have hdvd : p ∣ (i * p ^ (s : ℕ)).choose k :=
      dvd_choose_mul_pow_of_lt Fact.out (s : ℕ) i k hk1 hk2
    have hcast : (((i * p ^ (s : ℕ)).choose k : ℕ) : F) = 0 :=
      (CharP.cast_eq_zero_iff F p _).mpr hdvd
    rw [hcast, zero_mul, monomial_zero_right, smul_zero]

/-- Over a finite field $F$ of cardinality $q = |F|$, for any $g, h \in F[X]$ and $k < q$,
$\partial^{(k)}(g(X^q) h) = g(X^q) \partial^{(k)} h$. -/
theorem hasseDeriv_comp_X_pow_card_mul {F : Type*} [Field F] [Fintype F] (g h : F[X]) {k : ℕ}
    (hk2 : k < Fintype.card F) :
    hasseDeriv k (g.comp (X ^ Fintype.card F) * h) =
      g.comp (X ^ Fintype.card F) * hasseDeriv k h := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, k)]
  · simp
  · intro ij hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hij1 : 1 ≤ ij.1 := by
      rcases eq_or_ne ij.1 0 with h0 | h0 <;> [exact (hne (Prod.ext h0 (by omega))).elim; omega]
    rw [hasseDeriv_comp_X_pow_card g hij1 (by omega), zero_mul]
  · exact fun hnot ↦ (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim

private lemma exists_hasseDeriv_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) :
    ∀ (E k : ℕ), k ≤ E →
      ∃ A : S[X], A.natDegree ≤ k * f.natDegree ∧ hasseDeriv k (f ^ E) = f ^ (E - k) * A
  | 0, k, hk => by
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨1, by simp, by simp⟩
  | E + 1, k, hk => by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨hasseDeriv (E + 1) (f ^ (E + 1)),
        (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans natDegree_pow_le), by simp⟩
    · have hterm : ∀ ij : ℕ × ℕ, ∃ C_ij : S[X], ij ∈ Finset.HasAntidiagonal.antidiagonal k →
          C_ij.natDegree ≤ k * f.natDegree ∧
            hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 f = f ^ (E + 1 - k) * C_ij := fun ij ↦ by
        by_cases hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k
        · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
          obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
          rcases eq_or_ne ij.2 0 with h2 | h2
          · obtain rfl : ij.1 = k := by omega
            refine ⟨A₁, fun _ ↦ ⟨hA₁deg, ?_⟩⟩
            rw [h2, hasseDeriv_zero', hA₁eq]
            have hexp : E + 1 - ij.1 = (E - ij.1) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          · refine ⟨f ^ (ij.2 - 1) * A₁ * hasseDeriv ij.2 f, fun _ ↦ ⟨?_, ?_⟩⟩
            · refine natDegree_mul_le.trans
                ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le f ij.2)).trans ?_)
              have hpow : (f ^ (ij.2 - 1)).natDegree ≤ (ij.2 - 1) * f.natDegree :=
                natDegree_pow_le
              have hsub : f.natDegree - ij.2 ≤ f.natDegree := Nat.sub_le _ _
              have hsum : (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree =
                  k * f.natDegree := by
                calc
                  (ij.2 - 1) * f.natDegree + ij.1 * f.natDegree + f.natDegree
                      = (ij.1 + (ij.2 - 1 + 1)) * f.natDegree := by ring
                  _ = k * f.natDegree := by congr 1; omega
              omega
            · rw [hA₁eq]
              have hexp : E - ij.1 = (E + 1 - k) + (ij.2 - 1) := by omega
              rw [hexp, pow_add]
              ring
        · exact ⟨0, fun h ↦ (hij h).elim⟩
      choose C_fn hC using hterm
      refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, C_fn ij, (natDegree_sum_le _ _).trans ?_, ?_⟩
      · rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun ij hij ↦ (hC ij hij).1⟩
      · rw [pow_succ, hasseDeriv_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ij hij ↦ (hC ij hij).2

/-- Let $S$ be a commutative semiring, $f \in S[X]$, and $E, k, j \in \mathbb{N}$ with $k \le E$.
Then there exists $B \in S[X]$ of natural degree at most $k \deg f + j$ such that
$f^k \partial^{(k)}(f^E X^j) = f^E B$. -/
theorem exists_mul_hasseDeriv_pow_mul_X_pow_eq {S : Type*} [CommSemiring S] (f : S[X]) {E k : ℕ}
    (hk : k ≤ E) (j : ℕ) :
    ∃ B : S[X], B.natDegree ≤ k * f.natDegree + j ∧
      f ^ k * hasseDeriv k (f ^ E * X ^ j) = f ^ E * B := by
  have hterm : ∀ ij : ℕ × ℕ, ∃ B_ij : S[X], ij ∈ Finset.HasAntidiagonal.antidiagonal k →
      B_ij.natDegree ≤ k * f.natDegree + j ∧
        f ^ k * (hasseDeriv ij.1 (f ^ E) * hasseDeriv ij.2 (X ^ j)) = f ^ E * B_ij := fun ij ↦ by
    by_cases hij : ij ∈ Finset.HasAntidiagonal.antidiagonal k
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      obtain ⟨A₁, hA₁deg, hA₁eq⟩ := exists_hasseDeriv_pow_eq f E ij.1 (by omega)
      refine ⟨f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j), fun _ ↦ ⟨?_, ?_⟩⟩
      · refine natDegree_mul_le.trans
          ((add_le_add natDegree_mul_le (natDegree_hasseDeriv_le (X ^ j) ij.2)).trans ?_)
        have hpow : (f ^ ij.2).natDegree ≤ ij.2 * f.natDegree := natDegree_pow_le
        have hX : (X ^ j : S[X]).natDegree - ij.2 ≤ j :=
          (Nat.sub_le _ _).trans (natDegree_X_pow_le j)
        have hsum : ij.2 * f.natDegree + ij.1 * f.natDegree = k * f.natDegree := by
          rw [← add_mul, add_comm, hij]
        omega
      · rw [hA₁eq]
        have hexp : k + (E - ij.1) = E + ij.2 := by omega
        calc
          f ^ k * (f ^ (E - ij.1) * A₁ * hasseDeriv ij.2 (X ^ j))
              = f ^ (k + (E - ij.1)) * A₁ * hasseDeriv ij.2 (X ^ j) := by rw [pow_add]; ring
          _ = f ^ E * (f ^ ij.2 * A₁ * hasseDeriv ij.2 (X ^ j)) := by rw [hexp, pow_add]; ring
    · exact ⟨0, fun h ↦ (hij h).elim⟩
  choose B_fn hB using hterm
  refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, B_fn ij, (natDegree_sum_le _ _).trans ?_, ?_⟩
  · rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun ij hij ↦ (hB ij hij).1⟩
  · rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij hij ↦ (hB ij hij).2

end HasseDeriv

/-! ### Non-squareness criteria and Stepanov auxiliary polynomial non-vanishing -/

section NonSquare

/-- Over an integral domain $R$, no polynomial of odd natural degree is a square in $R[X]$. -/
theorem not_isSquare_of_odd_natDegree {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (hodd : Odd f.natDegree) : ¬ IsSquare f := by
  rintro ⟨g, rfl⟩
  have hg0 : g ≠ 0 := by rintro rfl; simp at hodd
  rw [natDegree_mul hg0 hg0] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Over a field $K$, no separable polynomial of natural degree $\ge 1$ is a square in $K[X]$. -/
theorem Separable.not_isSquare_of_one_le_natDegree {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) (hd : 1 ≤ f.natDegree) : ¬ IsSquare f := by
  rintro ⟨g, rfl⟩
  have hunit : IsUnit g := hf.squarefree g dvd_rfl
  rw [natDegree_mul hunit.ne_zero hunit.ne_zero, natDegree_eq_zero_of_isUnit hunit] at hd
  omega

end NonSquare

section StepanovNonVanishing

/-- Over a finite field $F$, $f^{|F|} = f(X^{|F|})$ for every $f \in F[X]$. -/
theorem pow_card_eq_comp_X_pow_card {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    f ^ Fintype.card F = f.comp (X ^ Fintype.card F) := by
  set p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨s, _, hs⟩ := FiniteField.card F p
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => rw [hs, add_pow_char_pow, ← hs, ih₁, ih₂, add_comp]
  | monomial i a =>
    rw [monomial_comp, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, FiniteField.pow_card,
      ← pow_mul, mul_comm i (Fintype.card F), pow_mul]

private lemma coeff_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P : (R[X])[X]}
    (hdeg : ∀ i : ℕ, (P.coeff i).natDegree < Q) (m : ℕ) {r : ℕ} (hr : r < Q) :
    (P.eval (X ^ Q)).coeff (m * Q + r) = (P.coeff m).coeff r := by
  set N := max (P.natDegree + 1) (m + 1)
  rw [eval_eq_sum_range' (n := N) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)),
    finsetSum_coeff, Finset.sum_eq_single m]
  · rw [← pow_mul, mul_comm Q m, coeff_mul_X_pow']; simp
  · intro i _ him
    rw [← pow_mul, mul_comm Q i, coeff_mul_X_pow']
    split_ifs with hle
    · have hi_lt : i < m := by
        by_contra hge
        have := Nat.mul_le_mul_right Q (lt_of_le_of_ne (not_lt.mp hge) him.symm)
        rw [Nat.succ_mul] at this; omega
      have hQ_le : Q ≤ m * Q + r - i * Q := by
        have := Nat.mul_le_mul_right Q hi_lt; rw [Nat.succ_mul] at this; omega
      exact coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_le hQ_le)
    · rfl
  · exact fun hmN ↦ (hmN (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))).elim

/-- For $P_1, P_2 \in (R[X])[Y]$ of $X$-degree $< Q$, $P_1(X^Q) = P_2(X^Q)$ implies $P_1 = P_2$. -/
theorem eq_of_eval_X_pow_eq {R : Type*} [CommRing R] {Q : ℕ} {P₁ P₂ : (R[X])[X]}
    (hdeg₁ : ∀ i : ℕ, (P₁.coeff i).natDegree < Q)
    (hdeg₂ : ∀ i : ℕ, (P₂.coeff i).natDegree < Q)
    (heval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q)) : P₁ = P₂ := by
  rw [← sub_eq_zero]
  have hdeg : ∀ i : ℕ, ((P₁ - P₂).coeff i).natDegree < Q := fun i ↦ by
    rw [coeff_sub]; exact (natDegree_sub_le _ _).trans_lt (max_lt (hdeg₁ i) (hdeg₂ i))
  have hev0 : (P₁ - P₂).eval (X ^ Q) = 0 := by rw [eval_sub, heval, sub_self]
  ext m r; rw [coeff_zero, coeff_zero]
  by_cases hr : r < Q
  · rw [← coeff_eval_X_pow_eq hdeg m hr, hev0, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt ((hdeg m).trans_le (not_lt.mp hr))

/-- In $(R[X])[Y]$, $X$-degree bounds $d_1, d_2$ on $P_1, P_2$ yield $d_1 + d_2$ for $P_1 P_2$. -/
theorem natDegree_coeff_mul_le {R : Type*} [CommRing R] {P₁ P₂ : (R[X])[X]} {d₁ d₂ : ℕ}
    (h₁ : ∀ i : ℕ, (P₁.coeff i).natDegree ≤ d₁)
    (h₂ : ∀ i : ℕ, (P₂.coeff i).natDegree ≤ d₂) (m : ℕ) :
    ((P₁ * P₂).coeff m).natDegree ≤ d₁ + d₂ := by
  rw [coeff_mul]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun ij _ ↦ natDegree_mul_le.trans (add_le_add (h₁ ij.1) (h₂ ij.2))⟩

/-- The $i$-th coefficient of $\sum_{l < L} u_l X^l$ is $u_i$ for $i < L$ and $0$ otherwise. -/
theorem coeff_sum_monomial_fin {S : Type*} [Semiring S] {L : ℕ} (u : Fin L → S) (i : ℕ) :
    (∑ l : Fin L, monomial (l : ℕ) (u l)).coeff i = if h : i < L then u ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]
  by_cases hi : i < L
  · simp only [hi, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · exact fun l _ hne ↦ by rw [coeff_monomial, if_neg (fun h ↦ hne (Fin.ext h))]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [coeff_monomial, if_neg (show (l : ℕ) ≠ i by omega)]

/-- Over a finite field $F$ of odd cardinality $q = |F|$, if $f \in F[X]$ is monic and not a
square, and $U, V \in (F[X])[Y]$ are not both zero with $X$-degrees of all $Y$-coefficients at
most $K'$ where $2 K' + \deg f < q$, then $U(X^q) + f(X)^{(q-1)/2} V(X^q) \neq 0$. -/
theorem stepanov_two_var_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {U V : (F[X])[X]} (hUV : U ≠ 0 ∨ V ≠ 0) {K' : ℕ}
    (hU : ∀ i : ℕ, (U.coeff i).natDegree ≤ K') (hV : ∀ i : ℕ, (V.coeff i).natDegree ≤ K')
    (hK' : 2 * K' + f.natDegree < Fintype.card F) :
    U.eval (X ^ Fintype.card F) + f ^ ((Fintype.card F - 1) / 2) * V.eval (X ^ Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; intro hzero
  have h2E : 2 * E + 1 = Q := by obtain ⟨m, hm⟩ := hodd; omega
  have heq_eval : (U.eval (X ^ Q)) ^ 2 * f = (V.eval (X ^ Q)) ^ 2 * f ^ Q := by
    rw [eq_neg_of_add_eq_zero_left hzero, ← h2E]
    ring
  set P₁ : (F[X])[X] := U ^ 2 * C f; set P₂ : (F[X])[X] := V ^ 2 * f.map C
  have hP_eval : P₁.eval (X ^ Q) = P₂.eval (X ^ Q) := by
    dsimp [P₁, P₂]
    rw [eval_mul, eval_pow, eval_C, eval_mul, eval_pow, eval_map, ← comp,
      ← pow_card_eq_comp_X_pow_card, heq_eval]
  have hU2 : ∀ i : ℕ, ((U ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hU hU i
  have hV2 : ∀ i : ℕ, ((V ^ 2).coeff i).natDegree ≤ K' + K' :=
    fun i ↦ by rw [sq]; exact natDegree_coeff_mul_le hV hV i
  have hP₁_deg : ∀ i : ℕ, (P₁.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₁]; rw [coeff_mul_C]
    have := natDegree_mul_le.trans (add_le_add (hU2 i) (le_refl f.natDegree)); omega
  have hP₂_deg : ∀ i : ℕ, (P₂.coeff i).natDegree < Q := fun i ↦ by
    dsimp [P₂]
    have hfC : ∀ j : ℕ, ((f.map (C : F →+* F[X])).coeff j).natDegree ≤ 0 := fun j ↦ by
      rw [coeff_map, natDegree_C]
    have := natDegree_coeff_mul_le hV2 hfC i; omega
  have hP_eq : P₁ = P₂ := eq_of_eval_X_pow_eq hP₁_deg hP₂_deg hP_eval
  have hf_map_monic : (f.map (C : F →+* F[X])).Monic := hf_monic.map C
  have hU_ne : U ≠ 0 := fun hU0 ↦ hUV.elim (· hU0) fun hV_ne ↦ hV_ne <| by
    have h0 : V ^ 2 * f.map C = 0 := by
      dsimp [P₁, P₂] at hP_eq; rw [hU0, zero_pow (by decide), zero_mul] at hP_eq; exact hP_eq.symm
    exact (mul_eq_zero.mp h0).elim sq_eq_zero_iff.mp fun hf0 ↦ (hf_map_monic.ne_zero hf0).elim
  have hlead := congrArg leadingCoeff hP_eq; dsimp [P₁, P₂] at hlead
  rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_pow,
    hf_map_monic.leadingCoeff, mul_one] at hlead
  obtain ⟨w, hw⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    ⟨f, hlead.symm⟩
  exact hf_sq ⟨w, mul_left_cancel₀ (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hU_ne))
    (by rw [hw] at hlead; linear_combination hlead)⟩

/-- Over a finite field $F$ of odd cardinality $q = |F|$, if $f \in F[X]$ is monic and not a
square, and $u, v : \{0, \dots, L - 1\} \to F[X]$ are not both identically zero with $\deg u_l < K$
and $\deg v_l < K$ where $2(K - 1) + \deg f < q$, then
$\sum_{l < L} (u_l + f^{(q-1)/2} v_l) X^{l q} \neq 0$. -/
theorem stepanov_aux_poly_ne_zero {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K : ℕ} {u v : Fin L → F[X]} (huv : (∃ l, u l ≠ 0) ∨ (∃ l, v l ≠ 0))
    (hu : ∀ l, (u l).natDegree < K) (hv : ∀ l, (v l).natDegree < K)
    (hK : 2 * (K - 1) + f.natDegree < Fintype.card F) :
    ∑ l : Fin L, (u l + f ^ ((Fintype.card F - 1) / 2) * v l) * X ^ ((l : ℕ) * Fintype.card F) ≠
      0 := by
  set Q := Fintype.card F; set E := (Q - 1) / 2
  set U : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (u l)
  set V : (F[X])[X] := ∑ l : Fin L, monomial (l : ℕ) (v l)
  have hsum_ne {w : Fin L → F[X]} {l : Fin L} (hl : w l ≠ 0) :
      (∑ m : Fin L, monomial (m : ℕ) (w m)) ≠ 0 := fun h0 ↦ hl <| by
    have h := congrArg (·.coeff (l : ℕ)) h0
    rw [coeff_sum_monomial_fin, coeff_zero] at h
    simpa [l.isLt] using h
  have hUV : U ≠ 0 ∨ V ≠ 0 := huv.imp (fun ⟨_, hl⟩ ↦ hsum_ne hl) (fun ⟨_, hl⟩ ↦ hsum_ne hl)
  have hdeg_le {w : Fin L → F[X]} (hw : ∀ l, (w l).natDegree < K) (i : ℕ) :
      ((∑ l : Fin L, monomial (l : ℕ) (w l)).coeff i).natDegree ≤ K - 1 := by
    rw [coeff_sum_monomial_fin]
    split_ifs with hi <;> [exact Nat.le_sub_one_of_lt (hw ⟨i, hi⟩); simp]
  have hne := stepanov_two_var_ne_zero hodd hf_monic hf_sq hUV (hdeg_le hu) (hdeg_le hv) hK
  have heq : ∑ l : Fin L, (u l + f ^ E * v l) * X ^ ((l : ℕ) * Q) =
      U.eval (X ^ Q) + f ^ E * V.eval (X ^ Q) := by
    dsimp [U, V]
    rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_monomial, eval_monomial, ← pow_mul, mul_comm Q (l : ℕ)]
    ring
  rwa [heq]

end StepanovNonVanishing

/-! ### Stepanov auxiliary and reduced low-degree polynomials -/

section StepanovPolysSemiring

variable {R : Type*} [Semiring R] {L K : ℕ}

/-- Given a coefficient array $a$ indexed by $\{0, 1\} \times \{0, \dots, L - 1\} \times
\{0, \dots, K - 1\}$ over a semiring $R$, the first Stepanov coefficient polynomial at index
$l < L$ is $u_l(X) = \sum_{j < K} a(0, l, j) X^j \in R[X]$. -/
noncomputable def stepanovU (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (false, l, j))

/-- Defining expansion of `Polynomial.stepanovU` as a sum of monomials. -/
theorem stepanovU_def (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU a l = ∑ j : Fin K, monomial (j : ℕ) (a (false, l, j)) := by rfl

/-- Given a coefficient array $a$ indexed by $\{0, 1\} \times \{0, \dots, L - 1\} \times
\{0, \dots, K - 1\}$ over a semiring $R$, the second Stepanov coefficient polynomial at index
$l < L$ is $v_l(X) = \sum_{j < K} a(1, l, j) X^j \in R[X]$. -/
noncomputable def stepanovV (a : Bool × Fin L × Fin K → R) (l : Fin L) : R[X] :=
  ∑ j : Fin K, monomial (j : ℕ) (a (true, l, j))

/-- Defining expansion of `Polynomial.stepanovV` as a sum of monomials. -/
theorem stepanovV_def (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV a l = ∑ j : Fin K, monomial (j : ℕ) (a (true, l, j)) := by rfl

/-- The `i`-th coefficient of `stepanovU a l` is `a (false, l, ⟨i, h⟩)` when `i < K` and `0`
otherwise. -/
@[simp]
theorem coeff_stepanovU (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovU a l).coeff i = if h : i < K then a (false, l, ⟨i, h⟩) else 0 := by
  rw [stepanovU_def, coeff_sum_monomial_fin]

/-- The `i`-th coefficient of `stepanovV a l` is `a (true, l, ⟨i, h⟩)` when `i < K` and `0`
otherwise. -/
@[simp]
theorem coeff_stepanovV (a : Bool × Fin L × Fin K → R) (l : Fin L) (i : ℕ) :
    (stepanovV a l).coeff i = if h : i < K then a (true, l, ⟨i, h⟩) else 0 := by
  rw [stepanovV_def, coeff_sum_monomial_fin]

/-- The zero coefficient array produces `stepanovU 0 l = 0`. -/
@[simp]
theorem stepanovU_zero (l : Fin L) :
    stepanovU (0 : Bool × Fin L × Fin K → R) l = 0 := by simp [stepanovU_def]

/-- The zero coefficient array produces `stepanovV 0 l = 0`. -/
@[simp]
theorem stepanovV_zero (l : Fin L) :
    stepanovV (0 : Bool × Fin L × Fin K → R) l = 0 := by simp [stepanovV_def]

/-- `Polynomial.stepanovU` is additive in the coefficient array `a`. -/
@[simp]
theorem stepanovU_add (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU (a₁ + a₂) l = stepanovU a₁ l + stepanovU a₂ l := by
  simp only [stepanovU_def, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- `Polynomial.stepanovV` is additive in the coefficient array `a`. -/
@[simp]
theorem stepanovV_add (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV (a₁ + a₂) l = stepanovV a₁ l + stepanovV a₂ l := by
  simp only [stepanovV_def, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The natural degree of `Polynomial.stepanovU` at $a$ and $l$ is at most $K - 1$. -/
theorem stepanovU_natDegree_le (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovU a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; simp [show ¬ n < K by omega]

/-- The natural degree of `Polynomial.stepanovV` at $a$ and $l$ is at most $K - 1$. -/
theorem stepanovV_natDegree_le (a : Bool × Fin L × Fin K → R) (l : Fin L) :
    (stepanovV a l).natDegree ≤ K - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; simp [show ¬ n < K by omega]

end StepanovPolysSemiring

section StepanovPolysRing

variable {R : Type*} [Ring R] {L K : ℕ}

/-- `Polynomial.stepanovU` preserves subtraction of coefficient arrays over a ring `R`. -/
@[simp]
theorem stepanovU_sub (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovU (a₁ - a₂) l = stepanovU a₁ l - stepanovU a₂ l := by
  simp only [stepanovU_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

/-- `Polynomial.stepanovV` preserves subtraction of coefficient arrays over a ring `R`. -/
@[simp]
theorem stepanovV_sub (a₁ a₂ : Bool × Fin L × Fin K → R) (l : Fin L) :
    stepanovV (a₁ - a₂) l = stepanovV a₁ l - stepanovV a₂ l := by
  simp only [stepanovV_def, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]

end StepanovPolysRing

section StepanovAuxLowCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Given $Q, E \in \mathbb{N}$, $f \in R[X]$, and a coefficient array $a$ indexed by
$\{0, 1\} \times \{0, \dots, L - 1\} \times \{0, \dots, K - 1\}$ over a commutative semiring $R$,
the Stepanov auxiliary polynomial is $W_a(X) = \sum_{l < L} (u_l(X) + f(X)^E v_l(X)) X^{l Q}$,
where $u_l$ and $v_l$ are `Polynomial.stepanovU` and `Polynomial.stepanovV`. -/
noncomputable def stepanovAuxPoly (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) : R[X] :=
  ∑ l : Fin L, (stepanovU a l + f ^ E * stepanovV a l) * X ^ ((l : ℕ) * Q)

/-- Defining expansion of `Polynomial.stepanovAuxPoly`. -/
theorem stepanovAuxPoly_def (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E a =
      ∑ l : Fin L, (stepanovU a l + f ^ E * stepanovV a l) * X ^ ((l : ℕ) * Q) := by rfl

/-- The zero coefficient array produces `stepanovAuxPoly Q f E 0 = 0`. -/
@[simp]
theorem stepanovAuxPoly_zero (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ} :
    stepanovAuxPoly Q f E (0 : Bool × Fin L × Fin K → R) = 0 := by simp [stepanovAuxPoly_def]

/-- `Polynomial.stepanovAuxPoly` is additive in the coefficient array `a`. -/
@[simp]
theorem stepanovAuxPoly_add (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a₁ a₂ : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E (a₁ + a₂) = stepanovAuxPoly Q f E a₁ + stepanovAuxPoly Q f E a₂ := by
  simp only [stepanovAuxPoly_def, stepanovU_add, stepanovV_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The Stepanov auxiliary polynomial `Polynomial.stepanovAuxPoly` at $Q, f, E, a$ has natural
degree at most $(L - 1) Q + E \deg f + K$. -/
theorem natDegree_stepanovAuxPoly_le (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a : Bool × Fin L × Fin K → R) :
    (stepanovAuxPoly Q f E a).natDegree ≤ (L - 1) * Q + E * f.natDegree + K := by
  rw [stepanovAuxPoly_def]; refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun l _ ↦ natDegree_mul_le.trans ?_⟩
  have hX : (X ^ ((l : ℕ) * Q) : R[X]).natDegree ≤ (L - 1) * Q :=
    (natDegree_X_pow_le _).trans (Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt l.isLt))
  have hadd : (stepanovU a l + f ^ E * stepanovV a l).natDegree ≤ E * f.natDegree + K :=
    (natDegree_add_le _ _).trans (max_le (by have := stepanovU_natDegree_le a l; omega)
      (natDegree_mul_le.trans (by
        have := natDegree_pow_le (p := f) (n := E); have := stepanovV_natDegree_le a l; omega)))
  omega

/-- Given $f \in R[X]$, $c \in R$, a family of polynomials $B_{k, j} \in R[X]$ for $k < M$ and
$j < K$, and a coefficient array $a$ over a commutative semiring $R$, the $k$-th reduced low-degree
Stepanov polynomial is $\sum_{l < L} (f(X)^k \partial^{(k)} u_l(X) +
c \sum_{j < K} a(1, l, j) B_{k, j}(X)) X^l \in R[X]$. -/
noncomputable def stepanovLowPoly (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a : Bool × Fin L × Fin K → R) (k : Fin M) : R[X] :=
  ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
    C c * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ (l : ℕ)

/-- Defining expansion of `Polynomial.stepanovLowPoly`. -/
theorem stepanovLowPoly_def (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B a k =
      ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
        C c * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ (l : ℕ) := by rfl

/-- The zero coefficient array produces `stepanovLowPoly f c B 0 k = 0`. -/
@[simp]
theorem stepanovLowPoly_zero (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (k : Fin M) :
    stepanovLowPoly f c B (0 : Bool × Fin L × Fin K → R) k = 0 := by simp [stepanovLowPoly_def]

/-- `Polynomial.stepanovLowPoly` is additive in the coefficient array `a`. -/
@[simp]
theorem stepanovLowPoly_add (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a₁ a₂ : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B (a₁ + a₂) k =
      stepanovLowPoly f c B a₁ k + stepanovLowPoly f c B a₂ k := by
  simp only [stepanovLowPoly_def, stepanovU_add, map_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- When $L, K \ge 1$ and $\deg B_{k, j} \le k \deg f + j$, the reduced polynomial
`Polynomial.stepanovLowPoly` at $f, c, B, a, k$ has natural degree strictly less than
$M \deg f + K + L$. -/
theorem natDegree_stepanovLowPoly_lt (f : R[X]) (c : R) {L K M : ℕ}
    (hL : 1 ≤ L) (hK : 1 ≤ K) {B : Fin M → Fin K → R[X]}
    (hB : ∀ (k : Fin M) (j : Fin K), (B k j).natDegree ≤ (k : ℕ) * f.natDegree + (j : ℕ))
    (a : Bool × Fin L × Fin K → R) (k : Fin M) :
    (stepanovLowPoly f c B a k).natDegree < M * f.natDegree + K + L := by
  rw [stepanovLowPoly_def]; refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  refine ⟨by omega, fun l _ ↦ natDegree_mul_le.trans_lt ?_⟩
  have hX : (X ^ (l : ℕ) : R[X]).natDegree ≤ L - 1 :=
    (natDegree_X_pow_le _).trans (Nat.le_sub_one_of_lt l.isLt)
  have hkd : (k : ℕ) * f.natDegree ≤ M * f.natDegree := Nat.mul_le_mul_right _ k.isLt.le
  have h1 : (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l)).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) :=
    natDegree_mul_le.trans (add_le_add natDegree_pow_le
      ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (stepanovU_natDegree_le a l))))
  have h2 : (C c * ∑ j : Fin K, C (a (true, l, j)) * B k j).natDegree ≤
      (k : ℕ) * f.natDegree + (K - 1) := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦ (natDegree_C_mul_le _ _).trans
      ((hB k j).trans (by have := j.isLt; omega))⟩
  have hadd := (natDegree_add_le _ _).trans (max_le h1 h2)
  omega

end StepanovAuxLowCommSemiring

section StepanovAuxLowCommRing

variable {R : Type*} [CommRing R]

/-- `Polynomial.stepanovAuxPoly` preserves subtraction of coefficient arrays over a commutative
ring `R`. -/
@[simp]
theorem stepanovAuxPoly_sub (Q : ℕ) (f : R[X]) (E : ℕ) {L K : ℕ}
    (a₁ a₂ : Bool × Fin L × Fin K → R) :
    stepanovAuxPoly Q f E (a₁ - a₂) = stepanovAuxPoly Q f E a₁ - stepanovAuxPoly Q f E a₂ := by
  simp only [stepanovAuxPoly_def, stepanovU_sub, stepanovV_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `Polynomial.stepanovLowPoly` preserves subtraction of coefficient arrays over a commutative
ring `R`. -/
@[simp]
theorem stepanovLowPoly_sub (f : R[X]) (c : R) {L K M : ℕ}
    (B : Fin M → Fin K → R[X]) (a₁ a₂ : Bool × Fin L × Fin K → R) (k : Fin M) :
    stepanovLowPoly f c B (a₁ - a₂) k =
      stepanovLowPoly f c B a₁ k - stepanovLowPoly f c B a₂ k := by
  simp only [stepanovLowPoly_def, stepanovU_sub, map_sub, Pi.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end StepanovAuxLowCommRing

section StepanovMultiplicityBound

/-- Over a finite field $F$ of cardinality $q = |F|$, if
$f^k \partial^{(k)}(f^E X^j) = f^E B_{k, j}$ for all $k < M$ and $j < K$, then at any $x \in F$
with $f(x)^E = c$ and any $k < q$, $f(x)^k (\partial^{(k)} W_a)(x) = P_{a, k}(x)$. -/
theorem stepanovLowPoly_eval_eq {F : Type*} [Field F] [Fintype F] (f : F[X]) (E : ℕ) (c : F)
    {L K M : ℕ} {B : Fin M → Fin K → F[X]}
    (hB : ∀ (k : Fin M) (j : Fin K),
      f ^ (k : ℕ) * hasseDeriv (k : ℕ) (f ^ E * X ^ (j : ℕ)) = f ^ E * B k j)
    (a : Bool × Fin L × Fin K → F) (k : Fin M) (hkQ : (k : ℕ) < Fintype.card F)
    {x : F} (hx : (f.eval x) ^ E = c) :
    (f.eval x) ^ (k : ℕ) * (hasseDeriv (k : ℕ) (stepanovAuxPoly (Fintype.card F) f E a)).eval x =
      (stepanovLowPoly f c B a k).eval x := by
  set Q := Fintype.card F
  have hderiv : f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovAuxPoly Q f E a) =
      ∑ l : Fin L, (f ^ (k : ℕ) * hasseDeriv (k : ℕ) (stepanovU a l) +
        f ^ E * ∑ j : Fin K, C (a (true, l, j)) * B k j) * X ^ ((l : ℕ) * Q) := by
    rw [stepanovAuxPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcomp : (X : F[X]) ^ ((l : ℕ) * Q) = (X ^ (l : ℕ)).comp (X ^ Q) := by
      rw [X_pow_comp, ← pow_mul, mul_comm]
    rw [mul_comm _ (X ^ ((l : ℕ) * Q)), hcomp,
      hasseDeriv_comp_X_pow_card_mul (X ^ (l : ℕ)) _ hkQ, ← hcomp, mul_comm (X ^ ((l : ℕ) * Q)),
      ← mul_assoc, map_add, mul_add]
    congr 2
    rw [stepanovV_def, Finset.mul_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm (f ^ E), ← smul_eq_C_mul, LinearMap.map_smul,
      smul_eq_C_mul, mul_left_comm (f ^ (k : ℕ)), hB k j]
    ring
  have heval := congrArg (eval x) hderiv
  rw [eval_mul, eval_pow] at heval
  rw [heval, stepanovLowPoly_def, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, hx]
  rw [mul_comm (l : ℕ) Q, pow_mul, FiniteField.pow_card]

/-- Let $F$ be a finite field of odd cardinality $q = |F|$ and $f \in F[X]$ be monic and not a
square. If $L, K \ge 1$, $M \le (q - 1)/2$, $M(M \deg f + K + L) < 2 L K$, and
$2(K - 1) + \deg f < q$, then for any $c \in F$ and $S \subseteq F$ on which $f(x) \neq 0$ and
$f(x)^{(q - 1)/2} = c$, we have $M |S| \le (L - 1) q + ((q - 1)/2) \deg f + K$. -/
theorem stepanov_card_mul_le_of_forall_pow_eq {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) (c : F) {S : Finset F}
    (hS : ∀ x ∈ S, f.eval x ≠ 0 ∧ (f.eval x) ^ ((Fintype.card F - 1) / 2) = c) :
    M * S.card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K := by
  set Q := Fintype.card F; set E := (Q - 1) / 2; set N := M * f.natDegree + K + L
  choose B hB using fun p : Fin M × Fin K ↦
    exists_mul_hasseDeriv_pow_mul_X_pow_eq f (p.1.isLt.le.trans hME) (p.2 : ℕ)
  let B' : Fin M → Fin K → F[X] := fun k j ↦ B (k, j)
  have hcard_lt : Fintype.card (Fin M × Fin N → F) < Fintype.card (Bool × Fin L × Fin K → F) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ← mul_assoc]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card hdim
  obtain ⟨a₁, a₂, ha_ne, ha_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Bool × Fin L × Fin K → F) (kn : Fin M × Fin N) ↦
      (stepanovLowPoly f c B' a kn.1).coeff (kn.2 : ℕ)) hcard_lt
  set a := a₁ - a₂
  have hlow_zero : ∀ k : Fin M, stepanovLowPoly f c B' a k = 0 := fun k ↦ by
    ext n; rw [coeff_zero]
    by_cases hn : n < N
    · rw [stepanovLowPoly_sub, coeff_sub, congrFun ha_eq (k, ⟨n, hn⟩), sub_self]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_stepanovLowPoly_lt f c hL hK (fun k j ↦ (hB (k, j)).1) a k).trans_le
          (not_lt.mp hn))
  have ha0 : a ≠ 0 := sub_ne_zero.mpr ha_ne
  have huv : (∃ l, stepanovU a l ≠ 0) ∨ (∃ l, stepanovV a l ≠ 0) := by
    obtain ⟨⟨b, l, j⟩, hne⟩ := Function.ne_iff.mp ha0
    cases b
    · exact Or.inl ⟨l, fun h0 ↦ hne (by simpa using congrArg (·.coeff (j : ℕ)) h0)⟩
    · exact Or.inr ⟨l, fun h0 ↦ hne (by simpa using congrArg (·.coeff (j : ℕ)) h0)⟩
  have hW_ne : stepanovAuxPoly Q f E a ≠ 0 := stepanov_aux_poly_ne_zero hodd hf_monic hf_sq huv
    (fun l ↦ by have := stepanovU_natDegree_le a l; omega)
    (fun l ↦ by have := stepanovV_natDegree_le a l; omega) hKdeg
  have hdvd : ∀ x ∈ S, (X - C x) ^ M ∣ stepanovAuxPoly Q f E a := fun x hx ↦ by
    rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
    intro k hk
    have hkQ : k < Q := by have := Fintype.one_lt_card (α := F); omega
    have hev := stepanovLowPoly_eval_eq f E c (fun k j ↦ (hB (k, j)).2) a ⟨k, hk⟩ hkQ (hS x hx).2
    rw [hlow_zero ⟨k, hk⟩, eval_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero k (hS x hx).1)
  exact (card_mul_le_natDegree_of_forall_X_sub_C_pow_dvd hW_ne hdvd).trans
    (natDegree_stepanovAuxPoly_le Q f E a)

private lemma eval_ne_zero_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} {ε : ℤ} (hε : ε ≠ 0) {x : F} (hx : quadraticChar F (f.eval x) = ε) :
    f.eval x ≠ 0 :=
  fun h0 ↦ hε (by rw [← hx, h0, quadraticChar_zero])

private lemma stepanov_eval_pow_eq_of_quadraticChar_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} {ε : ℤ} {x : F}
    (hx : quadraticChar F (f.eval x) = ε) :
    (f.eval x) ^ ((Fintype.card F - 1) / 2) = (ε : F) := by
  have hodd : Odd (Fintype.card F) := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
  have hE : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by obtain ⟨m, hm⟩ := hodd; omega
  rw [hE, ← quadraticChar_eq_pow_of_char_ne_two' hF (f.eval x), hx]

/-- Over a finite field $F$ with $\mathrm{char}(F) \neq 2$, if $f \in F[X]$ is monic and not a
square, $L, K \ge 1$, $M \le (|F|-1)/2$, $M(M \deg f + K + L) < 2 L K$, and
$2(K - 1) + \deg f < |F|$, then for any $\varepsilon \in \mathbb{Z} \setminus \{0\}$,
$M |\{x \in F : \chi_F(f(x)) = \varepsilon\}| \le (L - 1) |F| + ((|F| - 1)/2) \deg f + K$. -/
theorem stepanov_card_mul_le_of_forall_quadraticChar_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {f : F[X]} (hf_monic : f.Monic) (hf_sq : ¬ IsSquare f)
    {L K M : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hME : M ≤ (Fintype.card F - 1) / 2)
    (hdim : M * (M * f.natDegree + K + L) < 2 * L * K)
    (hKdeg : 2 * (K - 1) + f.natDegree < Fintype.card F) {ε : ℤ} (hε : ε ≠ 0) :
    M * (Finset.univ.filter (fun x : F ↦ quadraticChar F (f.eval x) = ε)).card ≤
      (L - 1) * Fintype.card F + ((Fintype.card F - 1) / 2) * f.natDegree + K :=
  stepanov_card_mul_le_of_forall_pow_eq (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF))
    hf_monic hf_sq hL hK hME hdim hKdeg (ε : F) fun _ hx ↦
    let hx' := (Finset.mem_filter.mp hx).2
    ⟨eval_ne_zero_of_quadraticChar_eq hε hx', stepanov_eval_pow_eq_of_quadraticChar_eq hF hx'⟩

end StepanovMultiplicityBound
end Polynomial

/-! A fixed-degree square-root estimate from Stepanov's multiplicity bound. -/

namespace QuadraticResidueVC
open Polynomial

private lemma parameter_bounds {q d m : ℕ} (hm : 1 ≤ m)
    (hsize : (8 * (d + 1) * m) ^ 2 ≤ q) :
    2 * m ≤ (q - 1) / 2 ∧
    2 * m * (2 * m * d + 4 * (d + 1) * m ^ 2 + (m + 1)) <
      2 * (m + 1) * (4 * (d + 1) * m ^ 2) ∧
    2 * (4 * (d + 1) * m ^ 2 - 1) + d < q := by
  have hmm : m ≤ m^2 := by simpa [pow_two] using (Nat.le_mul_of_pos_right m hm)
  have hsq : 1 ≤ m^2 := le_trans hm hmm
  have hd : d ≤ d * m^2 := Nat.le_mul_of_pos_right _ hsq
  constructor
  · have hq : 4*m+1 ≤ q := by
      apply le_trans _ hsize
      calc
        4*m+1 ≤ (8*m)^2 := by nlinarith only [hm, hmm]
        _ ≤ (8*(d+1)*m)^2 := by gcongr; omega
    omega
  constructor
  · nlinarith only [hm, hmm, hsq]
  · have hq : 2 * (4 * (d+1)*m^2) + d < q := by
      nlinarith only [hsize, hd, hsq]
    omega

/-- The excess of either sign in a degree-d fixed quadratic-character fiber is O_d(√q). -/
theorem quadratic_fiber_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hmon : f.Monic) (hns : ¬ IsSquare f)
    {d : ℕ} (hd : f.natDegree ≤ d) {z : ℤ} (hz : z ≠ 0)
    (hlarge : 8*(d+1) ≤ Nat.sqrt (Fintype.card F)) :
    2 * (Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = z)).card ≤
      Fintype.card F + (4 * (8*(d+1))^2 * d + 4*(d+1)) * Nat.sqrt (Fintype.card F) := by
  let q := Fintype.card F
  let H := 8*(d+1)
  let m := q.sqrt / H
  have hH : 0 < H := by dsimp [H]; omega
  have hm : 1 ≤ m := (Nat.one_le_div_iff hH).mpr hlarge
  have hmq : H*m ≤ q.sqrt := by
    dsimp [m]; rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hlo : (8*(d+1)*m)^2 ≤ q := (Nat.pow_le_pow_left hmq 2).trans (Nat.sqrt_le' q)
  obtain ⟨hME, hdim, hKdeg⟩ := parameter_bounds hm hlo
  have hK : 1 ≤ 4*(d+1)*m^2 := by
    have : 0 < m := hm
    exact Nat.succ_le_of_lt (by positivity)
  have hc := stepanov_card_mul_le_of_forall_quadraticChar_eq hF hmon hns
    (L := m+1) (K := 4*(d+1)*m^2) (M := 2*m) (by omega) hK hME
    ((Nat.mul_le_mul_left _ (by gcongr : 2*m*f.natDegree + 4*(d+1)*m^2+(m+1) ≤
        2*m*d + 4*(d+1)*m^2+(m+1))).trans_lt hdim) (by omega) hz
  let s := (Finset.univ.filter (fun x : F => quadraticChar F (f.eval x) = z)).card
  change 2*m*s ≤ (m+1-1)*q+((q-1)/2)*f.natDegree+4*(d+1)*m^2 at hc
  have hq' : q.sqrt + 1 ≤ H*(m+1) := by
    have h' := Nat.lt_mul_div_succ q.sqrt hH
    simpa [m, Nat.succ_le_iff] using h'
  have hq : q ≤ (2*H*m)^2 := (Nat.lt_succ_sqrt' q).le.trans (Nat.pow_le_pow_left (by
    change q.sqrt + 1 ≤ 2*H*m
    apply hq'.trans
    have := Nat.mul_le_mul_left H (show m+1 ≤ 2*m by omega)
    nlinarith only [this]) 2)
  have hsmall : (q-1)/2*f.natDegree ≤ (2*H*m)^2*d := Nat.mul_le_mul (by omega) hd
  have hres : m * (2*s) ≤ m * (q+(4*H^2*d+4*(d+1))*m) := by
    simp only [Nat.add_sub_cancel] at hc
    nlinarith only [hc, hsmall]
  have hms : m ≤ q.sqrt := by dsimp [m]; exact Nat.div_le_self _ _
  change 2*s ≤ q + (4*H^2*d+4*(d+1))*q.sqrt
  exact (Nat.le_of_mul_le_mul_left hres hm).trans (by gcongr)

end QuadraticResidueVC

namespace QuadraticResidueVC

open Polynomial Finset

theorem char_values {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadraticChar F a = 0 ∨ quadraticChar F a = 1 ∨ quadraticChar F a = -1 := by
  by_cases h : a = 0
  · simp [h]
  · exact Or.inr (quadraticChar_dichotomy h)

theorem sign_count_eq {α : Type*} [Fintype α] (g : α → ℤ)
    (hg : ∀ a, g a = 0 ∨ g a = 1 ∨ g a = -1) :
    let c := fun z : ℤ => ((univ.filter (fun x : α => g x = z)).card : ℤ)
    (∑ x, g x) = c 1 - c (-1) ∧ c 1 + c (-1) + c 0 = Fintype.card α := by
  dsimp only
  simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · apply sum_congr rfl
    intro x _
    rcases hg x with h | h | h <;> simp [h]
  · calc
      _ = ∑ _x : α, (1 : ℤ) := by
        apply sum_congr rfl
        intro x _
        rcases hg x with h | h | h <;> simp [h]
      _ = _ := by simp

def charConst (d : ℕ) : ℕ := 4 * (8*(d+1))^2 * d + 4*(d+1) + d

theorem character_sum_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {f : F[X]} (hmon : f.Monic) (hns : ¬ IsSquare f)
    {d : ℕ} (hd : f.natDegree ≤ d)
    (hlarge : 8*(d+1) ≤ Nat.sqrt (Fintype.card F)) :
    |∑ x : F, quadraticChar F (f.eval x)| ≤
      (charConst d : ℤ) * (Nat.sqrt (Fintype.card F) : ℤ) := by
  classical
  obtain ⟨hs, hc⟩ := sign_count_eq (fun x => quadraticChar F (f.eval x)) (fun x => char_values _)
  let b (z : ℤ) := (univ.filter (fun x : F => quadraticChar F (f.eval x) = z)).card
  change (∑ x : F, quadraticChar F (f.eval x)) = (b 1 : ℤ) - b (-1) at hs
  change (b 1 : ℤ) + b (-1) + b 0 = Fintype.card F at hc
  have h0 : b 0 ≤ d := by
    apply le_trans _ hd
    apply le_trans _ (Polynomial.card_roots' f)
    apply le_trans _ (Multiset.toFinset_card_le _)
    apply card_le_card
    intro x hx
    have : quadraticChar F (f.eval x) = 0 := (mem_filter.mp hx).2
    have hev : f.eval x = 0 := by
      by_contra hn
      rcases quadraticChar_dichotomy hn with h | h <;> omega
    simpa [Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot] using hev
  have hp := quadratic_fiber_bound hF hmon hns hd (z := 1) (by decide) hlarge
  have hm := quadratic_fiber_bound hF hmon hns hd (z := -1) (by decide) hlarge
  let C := 4 * (8*(d+1))^2 * d + 4*(d+1)
  change 2 * b 1 ≤ Fintype.card F + C * Nat.sqrt (Fintype.card F) at hp
  change 2 * b (-1) ≤ Fintype.card F + C * Nat.sqrt (Fintype.card F) at hm
  have hd' : d ≤ d * Nat.sqrt (Fintype.card F) := Nat.le_mul_of_pos_right _ (by omega)
  change |∑ x : F, quadraticChar F (f.eval x)| ≤ ((C+d : ℕ) : ℤ) * _
  rw [hs, abs_le, Nat.cast_add, add_mul]
  have hp' : 2*(b 1 : ℤ) ≤ Fintype.card F + (C : ℤ) * Nat.sqrt (Fintype.card F) := by exact_mod_cast hp
  have hm' : 2*(b (-1) : ℤ) ≤ Fintype.card F + (C : ℤ) * Nat.sqrt (Fintype.card F) := by exact_mod_cast hm
  have hz' : (b 0 : ℤ) ≤ (d : ℤ)*Nat.sqrt (Fintype.card F) := by exact_mod_cast h0.trans hd'
  omega

theorem split_character_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {r : ℕ} (u : Fin r ↪ F) {I : Finset (Fin r)} (hi : I.Nonempty)
    (hlarge : 8*(r+1) ≤ Nat.sqrt (Fintype.card F)) :
    |∑ y : F, ∏ i ∈ I, quadraticChar F (y - u i)| ≤
      (charConst r : ℤ) * (Nat.sqrt (Fintype.card F) : ℤ) := by
  let f : F[X] := ∏ i ∈ I, (X - C (u i))
  have hm : f.Monic := monic_prod_X_sub_C u I
  have hs : f.Separable := separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => u.injective h)
  have hdeg : f.natDegree = I.card := natDegree_finsetProd_X_sub_C_eq_card I u
  have hn := hs.not_isSquare_of_one_le_natDegree (show 1 ≤ f.natDegree by rw [hdeg]; exact hi.card_pos)
  have hd : f.natDegree ≤ r := by rw [hdeg]; simpa using I.card_le_univ
  have h := character_sum_bound hF hm hn hd hlarge
  simpa [f, Polynomial.eval_prod, map_prod] using h

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}

private def wt (u : Fin r ↪ F) (z : ℤ) (y : F) : ℤ :=
  ∏ i, (1 + z * quadraticChar F (y-u i))

noncomputable def maskCount (u : Fin r ↪ F) (z : ℤ) : ℕ := by
  classical
  exact (univ.filter (fun y : F => ∀ i, quadraticChar F (y-u i) = z)).card

private theorem wt_count_error (u : Fin r ↪ F) {z : ℤ} (hz : z=1 ∨ z= -1) :
    0 ≤ (∑ y, wt u z y) - 2^r * (maskCount u z : ℤ) ∧
    (∑ y, wt u z y) - 2^r * (maskCount u z : ℤ) ≤ 2^r * r := by
  classical
  let bad := univ.image u
  let hit := fun y : F => ∀ i, quadraticChar F (y-u i) = z
  have hpt (y : F) :
      0 ≤ wt u z y - (if hit y then 2^r else 0) ∧
      wt u z y - (if hit y then 2^r else 0) ≤ (if y ∈ bad then 2^r else 0) := by
    have hs (i : Fin r) : 0 ≤ 1+z*quadraticChar F (y-u i) ∧ 1+z*quadraticChar F (y-u i) ≤ 2 := by
      rcases eq_or_ne (y-u i) 0 with h | h
      · simp [h]
      · rcases quadraticChar_dichotomy h with h | h <;> rcases hz with h' | h' <;> simp [h,h']
    by_cases hy : hit y
    · have hw : wt u z y = 2^r := by
        unfold wt
        have hc (i : Fin r) : 1+z*quadraticChar F (y-u i) = 2 := by
          rw [hy i]; rcases hz with h | h <;> simp [h]
        simp only [hc, prod_const, card_univ, Fintype.card_fin]
      simp only [hy, if_true, hw, sub_self, le_refl, true_and]
      split <;> positivity
    simp only [hy, if_false, sub_zero]
    refine ⟨Finset.prod_nonneg (fun i _ => (hs i).1), ?_⟩
    by_cases hb : y ∈ bad
    · simp only [hb, if_true]
      calc
        _ ≤ ∏ _i : Fin r, (2 : ℤ) := Finset.prod_le_prod (fun i _ => (hs i).1) (fun i _ => (hs i).2)
        _ = _ := by simp
    · simp only [hb, if_false]
      have hnot : ¬∀ i, quadraticChar F (y-u i) = z := hy
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      have hne : y-u i ≠ 0 := by
        intro h
        apply hb
        exact mem_image.mpr ⟨i, mem_univ _, (sub_eq_zero.mp h).symm⟩
      have hv : 1+z*quadraticChar F (y-u i) = 0 := by
        rcases quadraticChar_dichotomy hne with h | h <;> rcases hz with h' | h' <;> simp_all
      exact le_of_eq (Finset.prod_eq_zero (mem_univ i) hv)
  have hw : (∑ y, wt u z y) - 2^r * (maskCount u z : ℤ) =
      ∑ y, (wt u z y - if hit y then 2^r else 0) := by
    rw [sum_sub_distrib]
    congr 1
    simp [maskCount, hit, ← Finset.sum_boole, mul_ite, Finset.mul_sum]
  rw [hw]
  refine ⟨sum_nonneg (fun y _ => (hpt y).1), (sum_le_sum (fun y _ => (hpt y).2)).trans ?_⟩
  have hbcard : bad.card ≤ r := by simpa [bad] using (card_image_le (f := (u : Fin r → F)) (s := univ))
  rw [← sum_filter, filter_mem_eq_of_subset (subset_univ bad), sum_const, nsmul_eq_mul, mul_comm]
  gcongr

private theorem wt_center (hF : ringChar F ≠ 2) (u : Fin r ↪ F) {z : ℤ}
    (hz : z=1 ∨ z= -1) (hlarge : 8*(r+1) ≤ Nat.sqrt (Fintype.card F)) :
    |(∑ y, wt u z y) - (Fintype.card F : ℤ)| ≤
      2^r * ((charConst r : ℤ) * (Nat.sqrt (Fintype.card F) : ℤ)) := by
  classical
  let terms (I : Finset (Fin r)) := z^I.card * ∑ y : F, ∏ i ∈ I, quadraticChar F (y-u i)
  have hsum : (∑ y, wt u z y) = ∑ I : Finset (Fin r), terms I := by
    simp only [wt, prod_one_add, Finset.powerset_univ]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro I _
    simp [terms, prod_mul_distrib, Finset.mul_sum]
  have h0 : terms ∅ = Fintype.card F := by simp [terms]
  rw [hsum, ← h0, ← sum_erase_add _ _ (mem_univ ∅), add_sub_cancel_right]
  calc
    _ ≤ ∑ I ∈ univ.erase ∅, |terms I| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ (univ.erase ∅ : Finset (Finset (Fin r))), ((charConst r : ℤ) * (Nat.sqrt (Fintype.card F) : ℤ)) := by
      apply sum_le_sum
      intro I hI
      have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
      have hs := split_character_sum hF u hne hlarge
      simpa [terms, abs_mul, abs_pow, (show |z| = 1 by rcases hz with h|h <;> simp [h])] using hs
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      gcongr
      calc
        _ ≤ ((univ : Finset (Finset (Fin r))).card : ℤ) := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
        _ = _ := by simp [Fintype.card_finset]

/-- Uniform fixed-order agreement bound at distinct translations. -/
theorem mask_count_error (hF : ringChar F ≠ 2) (u : Fin r ↪ F) {z : ℤ} (hz : z=1 ∨ z= -1)
    (hlarge : 8*(r+1) ≤ Nat.sqrt (Fintype.card F)) :
    |2^r * (maskCount u z : ℤ) - (Fintype.card F : ℤ)| ≤
      2^r * ((charConst r + r : ℕ) : ℤ) * (Nat.sqrt (Fintype.card F) : ℤ) := by
  have hw := wt_center hF u hz hlarge
  obtain ⟨h0,h1⟩ := wt_count_error u hz
  have hs : r ≤ r * Nat.sqrt (Fintype.card F) := Nat.le_mul_of_pos_right _ (by omega)
  have hs' : (2:ℤ)^r * r ≤ 2^r * ((r : ℤ) * Nat.sqrt (Fintype.card F)) := by
    gcongr
    exact_mod_cast hs
  rw [abs_le] at hw ⊢
  push_cast
  constructor <;> nlinarith only [hw.1,hw.2,h0,h1,hs', (show 0 ≤ (2:ℤ)^r * r by positivity)]

end QuadraticResidueVC

/-! Double counts for the factorial moments of the number of witnesses of a pattern. -/
namespace QuadraticResidueVC
open Finset
open scoped Classical
variable {α β : Type*} [Fintype α] [Fintype β]

theorem embedding_count (T : Finset β) (r : ℕ) :
    (∑ u : Fin r ↪ β, (if ∀ i, u i ∈ T then 1 else 0 : ℕ)) = T.card.descFactorial r := by
  classical
  let E := (univ : Finset (Fin r ↪ β)).filter (fun u => ∀ i, u i ∈ T)
  have he : E ≃ (Fin r ↪ T) :=
    { toFun := fun u => ⟨fun i => ⟨u.val i, (mem_filter.mp u.property).2 i⟩,
          fun _ _ h => u.val.injective (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.trans (Function.Embedding.subtype _), mem_filter.mpr
          ⟨mem_univ _, fun i => (v i).property⟩⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun u => by ext; rfl }
  rw [Finset.sum_boole]
  change E.card = _
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin] using Fintype.card_congr he

theorem function_count (T : Finset α) (n : ℕ) :
    (∑ v : Fin n → α, (if ∀ i, v i ∈ T then 1 else 0 : ℕ)) = T.card^n := by
  classical
  let E := (univ : Finset (Fin n → α)).filter (fun v => ∀ i, v i ∈ T)
  have he : E ≃ (Fin n → T) :=
    { toFun := fun v i => ⟨v.val i, (mem_filter.mp v.property).2 i⟩
      invFun := fun w => ⟨fun i => (w i).val, mem_filter.mpr ⟨mem_univ _, fun i => (w i).property⟩⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun v => by ext; rfl }
  rw [Finset.sum_boole]
  change E.card = _
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr he

noncomputable def witnesses (R : α → β → Prop) {n : ℕ} (v : Fin n → α) : Finset β := by
  classical exact univ.filter (fun x => ∀ i, R (v i) x)

noncomputable def agreement (R : α → β → Prop) {r : ℕ} (u : Fin r ↪ β) : Finset α := by
  classical exact univ.filter (fun y => ∀ j, R y (u j))

theorem factorial_double_count (R : α → β → Prop) (n r : ℕ) :
    (∑ v : Fin n → α, (witnesses R v).card.descFactorial r) =
    ∑ u : Fin r ↪ β, (agreement R u).card^n := by
  classical
  simp_rw [← embedding_count, ← function_count]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [witnesses, agreement, mem_filter, mem_univ, true_and]
  split_ifs with h1 h2 h2 <;> first | rfl | exact False.elim (h2 (fun i j => h1 j i)) | exact False.elim (h1 (fun i j => h2 j i))

theorem agreement_total (R : α → β → Prop) (r h : ℕ)
    (hb : ∀ y : α, (witnesses R (fun _ : Fin 1 => y)).card = h) :
    (∑ u : Fin r ↪ β, (agreement R u).card) = Fintype.card α * h.descFactorial r := by
  classical
  have hn := (factorial_double_count R 1 r).symm
  simp only [pow_one] at hn
  rw [hn]
  have eqc (v : Fin 1 → α) : (witnesses R v).card = h := by
    have he : v = fun _ => v 0 := funext (fun i => congrArg v (Subsingleton.elim _ _))
    exact (congrArg (fun w => (witnesses R w).card) he).trans (hb (v 0))
  simp [eqc]

end QuadraticResidueVC

namespace QuadraticResidueVC

open Finset
open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def sign (b : Bool) : ℤ := if b then 1 else -1

def sees (y : F × Bool) (x : F) : Prop := quadraticChar F (y.1-x) = sign y.2

theorem sees_row_card (hF : ringChar F ≠ 2) (y : F × Bool) :
    (witnesses sees (fun _ : Fin 1 => y)).card = (Fintype.card F-1)/2 := by
  classical
  let f := fun x : F => quadraticChar F (y.1 - x)
  let N := fun b : ℤ => (univ.filter (fun x : F => f x = b)).card
  obtain ⟨hs,hc⟩ := sign_count_eq f (fun x => char_values _)
  change (∑ x, f x) = (N 1 : ℤ) - N (-1) at hs
  change (N 1 : ℤ) + N (-1) + N 0 = Fintype.card F at hc
  have hf : ∑ x, f x = 0 := by
    calc
      _ = ∑ a : F, quadraticChar F a := Fintype.sum_equiv (Equiv.subLeft y.1) _ _ (fun _ => rfl)
      _ = 0 := quadraticChar_sum_zero hF
  have hzero : N 0 = 1 := by
    have he : (univ.filter (fun x : F => f x = 0)) = {y.1} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, f, quadraticChar_apply,
        quadraticCharFun_eq_zero_iff, sub_eq_zero, eq_comm]
    simp only [N, he, card_singleton]
  have hcard : (witnesses sees (fun _ : Fin 1 => y)).card = N (sign y.2) := by
    simp [witnesses, sees, N, f]
  rw [hcard]
  cases hb : y.2 <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> omega

theorem agreement_card_eq {r : ℕ} (u : Fin r ↪ F) :
    (agreement sees u).card = maskCount u 1 + maskCount u (-1) := by
  classical
  simp only [agreement, maskCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  simp only [sees, sign, Bool.false_eq_true, if_false, if_true]

theorem agreement_scaled {r : ℕ} (hF : ringChar F ≠ 2) (u : Fin r ↪ F)
    (hlarge : 8*(r+1) ≤ Nat.sqrt (Fintype.card F)) :
    |(2:ℝ)^r * (agreement sees u).card - 2*(Fintype.card F : ℝ)| ≤
      (2:ℝ)^(r+1) * (charConst r + r : ℕ) * (Nat.sqrt (Fintype.card F) : ℝ) := by
  have hp := mask_count_error hF u (z := 1) (Or.inl rfl) hlarge
  have hm := mask_count_error hF u (z := -1) (Or.inr rfl) hlarge
  let C : ℤ := 2^r*((charConst r+r : ℕ) : ℤ)*(Nat.sqrt (Fintype.card F) : ℤ)
  have h : |(2:ℤ)^r * ((agreement sees u).card : ℤ) - 2 * Fintype.card F| ≤
      (2:ℤ)^(r+1)*((charConst r+r : ℕ) : ℤ)*(Nat.sqrt (Fintype.card F) : ℤ) := by
    rw [agreement_card_eq, Nat.cast_add, mul_add, abs_le]
    rw [abs_le] at hp hm
    rw [pow_succ]
    constructor <;> nlinarith only [hp.1,hp.2,hm.1,hm.2]
  exact_mod_cast h

end QuadraticResidueVC

namespace QuadraticResidueVC

/-- Count ordered distinct choices among h elements, with k colors per choice. -/
theorem colored_falling_bounds (k h q r : ℕ) (hk : k ≤ 2) (hlo : k*h ≤ q)
    (hhi : q ≤ k*h+1) (hr : r ≤ h) :
    k^r * h.descFactorial r ≤ q^r ∧
    q*q^r ≤ q*(k^r*h.descFactorial r) + r^2*q^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hu, hl⟩ := ih (by omega)
    let a := k^r*h.descFactorial r
    change a ≤ q^r at hu
    change q*q^r ≤ q*a+r^2*q^r at hl
    have hs : k^(r+1)*h.descFactorial (r+1) = k*(h-r)*a := by
      rw [Nat.descFactorial_succ, pow_succ]
      dsimp [a]; ring
    have hpar : k*(h-r)+k*r=k*h := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have hfall : k*(h-r) ≤ q := by omega
    have hdiff : q ≤ k*(h-r) + (2*r+1) := by
      have := Nat.mul_le_mul_right r hk
      omega
    rw [hs, pow_succ]
    constructor
    · exact (Nat.mul_le_mul hfall hu).trans_eq (Nat.mul_comm _ _)
    · have h1 := Nat.mul_le_mul_left q hl
      have h2 := Nat.mul_le_mul_right (q*a) hdiff
      have h3 := Nat.mul_le_mul_left ((2*r+1)*q) hu
      nlinarith only [h1,h2,h3]

/-- Elementary second-order remainder for a nonnegative base, proved by telescoping. -/
theorem power_remainder {x b : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ b) (hxb : x ≤ b) (n : ℕ) :
    |x^n - 1 - n*(x-1)| ≤ n^2 * b^n * (x-1)^2 := by
  have hb0 : 0 ≤ b := by linarith
  have hconv (i : ℕ) : |x^i-1| ≤ i * b^i * |x-1| := by
    induction i with
    | zero => simp
    | succ i h =>
      calc
        _ = |x^i*(x-1)+(x^i-1)| := by rw [pow_succ]; ring_nf
        _ ≤ |x^i*(x-1)| + |x^i-1| := abs_add_le _ _
        _ ≤ b^i*|x-1| + (i : ℝ)*b^i*|x-1| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
          gcongr
        _ ≤ _ := by
          push_cast
          calc
            _ = (i+1 : ℝ)*b^i*|x-1| := by ring
            _ ≤ _ := by gcongr; omega
  induction n with
  | zero => simp
  | succ n ih =>
    have hsum : x^(n+1)-1-(n+1 : ℕ)*(x-1) =
        (x^n-1-n*(x-1))+(x^n-1)*(x-1) := by push_cast; ring
    rw [hsum]
    calc
      _ ≤ |x^n-1-n*(x-1)| + |(x^n-1)*(x-1)| := abs_add_le _ _
      _ ≤ (n : ℝ)^2*b^n*(x-1)^2 + n*b^n*|x-1| * |x-1| := by
        rw [abs_mul]
        exact add_le_add ih (mul_le_mul_of_nonneg_right (hconv n) (abs_nonneg _))
      _ ≤ _ := by
        rw [mul_assoc _ |x-1| _, ← sq, sq_abs]
        push_cast
        calc
          _ = ((n : ℝ)^2+n)*b^n*(x-1)^2 := by ring
          _ ≤ _ := by gcongr <;> first | omega | nlinarith

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset

/-- Aggregate a uniform square-root error using the signed first moment.
All averages are kept as finite sums. -/
theorem averaged_power_bound {ι : Type*} [Fintype ι] (a : ι → ℝ) {q T B D : ℝ}
    (hq : 0 < q) (hT : 0 ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (hclose : ∀ i, |a i - 1| ≤ B / Real.sqrt q)
    (hcard : (Fintype.card ι : ℝ) ≤ T)
    (hcnt : |(Fintype.card ι : ℝ) - T| ≤ D * T / q)
    (hsum : |(∑ i, a i) - T| ≤ D * T / q)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.sqrt q) :
    |(∑ i, a i ^ n) - T| ≤ (Real.exp B * B^2 + 3*D) * ((n:ℝ)+1)^2 * T / q := by
  have hroot := Real.sqrt_pos.2 hq
  let b := 1 + B / Real.sqrt q
  have hb : 1 ≤ b := by dsimp [b]; linarith [div_nonneg hB hroot.le]
  have hb0 : 0 ≤ b := by linarith
  have hpow : b^n ≤ Real.exp B := by
    calc
      _ ≤ (Real.exp (B / Real.sqrt q))^n := by
        gcongr
        dsimp [b]
        linarith [Real.add_one_le_exp (B / Real.sqrt q)]
      _ = Real.exp ((n : ℝ) * (B / Real.sqrt q)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← mul_div_assoc, div_le_iff₀ hroot]
        nlinarith only [mul_le_mul_of_nonneg_right hn hB]
  let H : ℝ := Fintype.card ι
  let R := fun i => a i ^ n - 1 - n * (a i - 1)
  have hR (i : ι) : |R i| ≤ (n : ℝ)^2 * Real.exp B * B^2/q := by
    have h := power_remainder (ha i) hb (show a i ≤ b by
      have := (abs_le.mp (hclose i)).2; dsimp [b]; linarith) n
    have hs : (a i-1)^2 ≤ (B/Real.sqrt q)^2 := by
      rw [← sq_abs (a i-1)]; gcongr; exact hclose i
    have he : (B/Real.sqrt q)^2 = B^2/q := by rw [div_pow, Real.sq_sqrt hq.le]
    refine h.trans ?_
    rw [mul_div_assoc, ← he]
    gcongr
  have hRS : |∑ i, R i| ≤ T * ((n : ℝ)^2 * Real.exp B * B^2/q) := by
    calc
      _ ≤ ∑ i, |R i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, ((n : ℝ)^2 * Real.exp B * B^2/q) := sum_le_sum (fun i _ => hR i)
      _ = H * _ := by simp [H]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hdiff : |(∑ i, a i) - H| ≤ 2*D*T/q := by
    calc
      _ = |((∑ i, a i)-T) + (T-H)| := by ring_nf
      _ ≤ |(∑ i, a i)-T| + |T-H| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_sub_comm T H]
        calc
          _ ≤ D*T/q + D*T/q := add_le_add hsum hcnt
          _ = _ := by ring
  have heq : (∑ i, a i^n) - T = (∑ i, R i) + n*((∑ i, a i)-H) + (H-T) := by
    simp only [R, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    dsimp [H]; ring
  rw [heq]
  calc
    _ ≤ (|∑ i,R i| + |(n : ℝ)*((∑ i, a i)-H)|) + |H-T| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ T*((n : ℝ)^2*Real.exp B*B^2/q) + n*(2*D*T/q) + D*T/q := by
      rw [abs_mul (n : ℝ), abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
      exact add_le_add (add_le_add hRS (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n))) hcnt
    _ ≤ _ := by
      field_simp [hq.ne']
      have hE : 0 ≤ Real.exp B * B^2 := by positivity
      nlinarith [mul_nonneg hE hT, mul_nonneg (mul_nonneg hE (Nat.cast_nonneg n)) hT,
        mul_nonneg (mul_nonneg hD (sq_nonneg (n:ℝ))) hT,
        mul_nonneg (mul_nonneg hD (Nat.cast_nonneg n)) hT, mul_nonneg hD hT]

end QuadraticResidueVC

/-! A polynomial functional sending monomials to falling factorials. -/
namespace QuadraticResidueVC
open Polynomial

noncomputable def factorialEval (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum (fun j => (m.descFactorial j : ℝ) • LinearMap.id)

@[simp] theorem factorialEval_monomial (m j : ℕ) (c : ℝ) :
    factorialEval m (monomial j c) = m.descFactorial j * c := by
  simp [factorialEval, Polynomial.lsum_apply, sum_monomial_index]

private theorem falling_rec (m j : ℕ) :
    (m.descFactorial (j+1) : ℝ) + j * m.descFactorial j = m * m.descFactorial j := by
  by_cases hj : j ≤ m
  · rw [Nat.descFactorial_succ]
    push_cast [hj]; ring
  · have h := Nat.lt_of_not_ge hj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

private theorem umbral_raise (m : ℕ) (p : ℝ[X]) :
    factorialEval m (X*p + X*derivative p) = m * factorialEval m p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add] at hp hq ⊢
    linarith
  | monomial j c =>
    cases j with
    | zero =>
      rw [X_mul_monomial, monomial_zero_left, derivative_C, mul_zero, add_zero,
        ← monomial_zero_left, factorialEval_monomial, factorialEval_monomial]
      simp
    | succ j =>
      simp only [X_mul_monomial, derivative_monomial, Nat.add_sub_cancel, map_add,
        factorialEval_monomial, Nat.cast_succ]
      have h := falling_rec m (j+1)
      push_cast at h
      linear_combination c*h

@[simp] theorem factorialEval_C_mul (m : ℕ) (c : ℝ) (p : ℝ[X]) :
    factorialEval m (C c * p) = c * factorialEval m p := by
  rw [← smul_eq_C_mul, map_smul]; rfl

/-- The Charlier polynomial at a nonnegative integer, with leading coefficient one. -/
noncomputable def charlier (m : ℕ) (u : ℝ) (j : ℕ) : ℝ := factorialEval m ((X-C u)^j)

@[simp] theorem charlier_zero (m : ℕ) (u : ℝ) : charlier m u 0 = 1 := by
  rw [charlier, pow_zero, ← monomial_zero_one, factorialEval_monomial]
  simp

theorem charlier_one (m : ℕ) (u : ℝ) : charlier m u 1 = m-u := by
  simp [charlier, ← monomial_one_one_eq_X, ← monomial_zero_left]

theorem charlier_recurrence (m : ℕ) (u : ℝ) (j : ℕ) :
    (m-u) * charlier m u (j+1) = charlier m u (j+2) +
      (j+1 : ℕ) * charlier m u (j+1) + (j+1 : ℕ) * u * charlier m u j := by
  let Z : ℝ[X] := X-C u
  have hder : derivative (Z^(j+1)) = C (j+1 : ℝ)*Z^j := by
    rw [derivative_pow, show derivative Z = 1 from derivative_X_sub_C u, mul_one,
      Nat.add_sub_cancel, Nat.cast_succ, map_add, map_natCast, map_one]
  have hh := umbral_raise m (Z^(j+1))
  rw [hder] at hh
  have hid : X*Z^(j+1) + X*(C (j+1 : ℝ)*Z^j) =
      Z^(j+2) + C u*Z^(j+1) + C (j+1 : ℝ)*Z^(j+1) + C ((j+1 : ℝ)*u)*Z^j := by
    have : X = Z + C u := by simp [Z]
    rw [this, map_mul]; ring
  rw [hid] at hh
  repeat rw [(factorialEval m).map_add] at hh
  simp only [factorialEval_C_mul] at hh
  change ((m : ℝ)-u)*factorialEval m (Z^(j+1)) = _
  unfold charlier
  change _ = factorialEval m (Z^(j+2)) + _ * factorialEval m (Z^(j+1)) + _ * u * factorialEval m (Z^j)
  push_cast
  linarith

theorem charlier_expansion (m : ℕ) (u : ℝ) (j : ℕ) :
    charlier m u j =
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (-u)^(j-i) * m.descFactorial i := by
  rw [charlier, sub_eq_add_neg, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : X^i * (-C u)^(j-i) * (j.choose i : ℝ[X]) =
      monomial i ((j.choose i : ℝ)*(-u)^(j-i)) := by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_natCast]; ring
  rw [he, factorialEval_monomial, mul_comm]

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset
open scoped BigOperators
variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
private theorem centered_falling_estimate (M : α → ℕ) {u δ : ℝ} (hu : 1 ≤ u) (_hδ : 0 ≤ δ)
    {J : ℕ} (H : ∀ i ≤ J, |(𝔼 x, ((M x).descFactorial i : ℝ)) - u^i| ≤ δ*u^i)
    {j : ℕ} (hj : j ≤ J) (hpos : j ≠ 0) :
    |𝔼 x, charlier (M x) u j| ≤ (2:ℝ)^j * (δ*u^j) := by
  let c := fun i => (j.choose i : ℝ)*(-u)^(j-i)
  have he : (𝔼 x, charlier (M x) u j) =
      ∑ i ∈ range (j+1), c i * (𝔼 x, ((M x).descFactorial i : ℝ)) := by
    simp_rw [charlier_expansion]
    rw [Finset.expect_sum_comm]
    apply sum_congr rfl
    intro i _
    exact (Finset.mul_expect ..).symm
  have hz : (∑ i ∈ range (j+1), c i * u^i) = 0 := by
    calc
      _ = (u + -u)^j := by
        rw [add_pow]; apply sum_congr rfl; intro i _; dsimp [c]; ring
      _ = 0 := by simp [hpos]
  rw [he, ← sub_zero (∑ i ∈ range (j+1), _), ← hz, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (j+1), |c i*(𝔼 x, ((M x).descFactorial i : ℝ)) - c i*u^i| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ)*(δ*u^j) := by
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      rw [← mul_sub, abs_mul]
      refine (mul_le_mul_of_nonneg_left (H i (hij.trans hj)) (abs_nonneg _)).trans_eq ?_
      simp only [c, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.choose i) : 0 ≤ (j.choose i : ℝ)), abs_pow, abs_neg, abs_of_nonneg (by linarith : 0 ≤ u)]
      rw [show j = (j-i)+i from (Nat.sub_add_cancel hij).symm] at ⊢
      rw [Nat.add_sub_cancel, pow_add]
      ring
    _ = _ := by rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

def scale (u δ : ℝ) (d : ℕ) := δ*u^d + u^(d/2)

private theorem scale_mono {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 ≤ δ) {a b : ℕ} (h : a ≤ b) :
    scale u δ a ≤ scale u δ b := by unfold scale; gcongr

private theorem mul_scale {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 ≤ δ) (a : ℕ) :
    u*scale u δ a ≤ scale u δ (a+2) := by
  have h : u^(a+1) ≤ u^(a+2) := pow_le_pow_right₀ hu (by omega)
  have he : (a+2)/2 = a/2+1 := by omega
  unfold scale
  rw [he, pow_succ (n := a/2), mul_add]
  have h' := mul_le_mul_of_nonneg_left h hδ
  rw [pow_succ (n := a)] at h'
  linarith only [h']

/-- A fixed even-moment bound from factorial moments. No limiting distribution is assumed. -/
theorem centered_moment_bound (M : α → ℕ) {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 ≤ δ)
    (J : ℕ) (H : ∀ i ≤ J, |(𝔼 x, ((M x).descFactorial i : ℝ)) - u^i| ≤ δ*u^i) :
    |𝔼 x, ((M x : ℝ)-u)^J| ≤ (1+2*(J:ℝ))^J * 2^J * scale u δ J := by
  let mixed (s j : ℕ) := 𝔼 x, ((M x : ℝ)-u)^s * charlier (M x) u j
  let b := 1+2*(J:ℝ)
  have hb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) J]
  have hU : 0 ≤ u := by linarith
  have law (s j : ℕ) (h : s+j ≤ J) :
      |mixed s j| ≤ b^s * 2^J * scale u δ (s+j) := by
    induction s generalizing j with
    | zero =>
      simp only [mixed, pow_zero, one_mul, zero_add]
      by_cases h0 : j = 0
      · subst j
        simp only [charlier_zero, Fintype.expect_const, abs_one, scale, pow_zero, Nat.zero_div, mul_one]
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by linarith)
      · have hC := centered_falling_estimate M hu hδ H (by omega : j ≤ J) h0
        refine hC.trans ?_
        unfold scale
        apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (le_add_of_nonneg_right (pow_nonneg hU _)) (by positivity) (by positivity)
    | succ s ih =>
      have h1 := ih (j+1) (by omega)
      have hl : scale u δ (s+(j+1)) = scale u δ (s+1+j) := by congr 1; omega
      rw [hl] at h1
      cases j with
      | zero =>
        have hx : mixed (s+1) 0 = mixed s 1 := by
          simp [mixed, charlier_one, pow_succ]
        rw [hx]
        refine h1.trans ?_
        have hspos : 0 ≤ scale u δ (s+1+0) := by unfold scale; positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (Nat.le_succ _)) (by positivity)) hspos
      | succ j =>
        have h0 := ih (j+1) (by omega)
        have hm := ih j (by omega)
        let K := b^s*2^J
        let S := scale u δ (s+1+(j+1))
        have hK : 0 ≤ K := by dsimp [K]; positivity
        have hS : 0 ≤ S := by dsimp [S, scale]; positivity
        have h0' : |mixed s (j+1)| ≤ K*S := h0.trans
          (mul_le_mul_of_nonneg_left (scale_mono hu hδ (by omega)) hK)
        have hm' : u*|mixed s j| ≤ K*S := by
          calc
            _ ≤ u*(K*scale u δ (s+j)) := mul_le_mul_of_nonneg_left hm hU
            _ = K*(u*scale u δ (s+j)) := by ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ hK
              change _ ≤ scale u δ (s+1+(j+1))
              rw [show s+1+(j+1) = (s+j)+2 by omega]
              exact mul_scale hu hδ (s+j)
        have hx : mixed (s+1) (j+1) = mixed s (j+2) + (j+1 : ℕ)*mixed s (j+1) +
            (j+1 : ℕ)*u*mixed s j := by
          unfold mixed
          simp_rw [Finset.mul_expect, ← Finset.expect_add_distrib]
          apply Finset.expect_congr rfl
          intro x _
          rw [pow_succ]
          linear_combination (((M x : ℝ)-u)^s) * charlier_recurrence (M x) u j
        rw [hx]
        calc
          _ ≤ |mixed s (j+2)| + (j+1 : ℕ)*|mixed s (j+1)| + (j+1 : ℕ)*(u*|mixed s j|) := by
            apply (abs_add_le _ _).trans
            apply add_le_add
            · simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (j+1) : 0 ≤ ((j+1 : ℕ) : ℝ))] using abs_add_le (mixed s (j+2)) ((j+1 : ℕ)*mixed s (j+1))
            · simp only [abs_mul, abs_of_nonneg hU, abs_of_nonneg (Nat.cast_nonneg (j+1) : 0 ≤ ((j+1 : ℕ) : ℝ)), mul_assoc, le_refl]
          _ ≤ K*S + (j+1 : ℕ)*(K*S)+(j+1 : ℕ)*(K*S) := by gcongr
          _ ≤ _ := by
            change _ ≤ b^(s+1)*2^J*S
            rw [pow_succ]
            have hj : (j+1 : ℝ) ≤ J := by exact_mod_cast (show j+1 ≤ J by omega)
            push_cast
            have hpos := mul_le_mul_of_nonneg_right hj (mul_nonneg hK hS)
            dsimp [K,b] at *
            nlinarith only [hpos]
  simpa [mixed, b] using law J 0 (by omega)

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset
open scoped Classical BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def momentConstant (r : ℕ) : ℝ :=
  let B : ℝ := 2^r * (charConst r + r : ℕ)
  Real.exp B * B^2 + 3*(r : ℝ)^2

theorem momentConstant_nonneg (r : ℕ) : 0 ≤ momentConstant r := by unfold momentConstant; positivity

private lemma falling_approx (k h q r : ℕ) (hk : k ≤ 2) (hlo : k*h ≤ q)
    (hhi : q ≤ k*h+1) (hr : r ≤ h) (hq : 0 < q) :
    |(k : ℝ)^r*h.descFactorial r - (q : ℝ)^r| ≤ (r:ℝ)^2*(q:ℝ)^r/q := by
  obtain ⟨hx,hy⟩ := colored_falling_bounds k h q r hk hlo hhi hr
  have hx' : (k:ℝ)^r*h.descFactorial r ≤ (q:ℝ)^r := by exact_mod_cast hx
  have hy' : (q:ℝ)*q^r ≤ q*(k^r*h.descFactorial r : ℕ) + (r:ℝ)^2*q^r := by exact_mod_cast hy
  push_cast at hy'
  rw [abs_of_nonpos (sub_nonpos.mpr hx'), le_div_iff₀ (show 0 < (q : ℝ) by exact_mod_cast hq)]
  linarith only [hy']

theorem pattern_factorial_bound (hF : ringChar F ≠ 2) (n r : ℕ)
    (hlarge : 8*(r+1) ≤ Nat.sqrt (Fintype.card F))
    (hn : (n : ℝ) ≤ Real.sqrt (Fintype.card F)) :
    let q := (Fintype.card F : ℝ)
    let u := q/(2:ℝ)^n
    |(𝔼 v : Fin n → F × Bool, ((witnesses sees v).card.descFactorial r : ℝ)) - u^r| ≤
      (momentConstant r * ((n:ℝ)+1)^2 / q) * u^r := by
  classical
  let Q := Fintype.card F
  let q : ℝ := Q
  let h := (Q-1)/2
  let E := Fin r ↪ F
  let a := fun u : E => (2:ℝ)^r * (agreement sees u).card / (2*q)
  let B : ℝ := 2^r * (charConst r + r : ℕ)
  let T := q^r
  have hqN : 0 < Q := Fintype.card_pos
  have hq : 0 < q := Nat.cast_pos.mpr hqN
  have hsqrt := Nat.sqrt_le_self Q
  have hodd : Q%2=1 := FiniteField.odd_card_of_char_ne_two hF
  have hQ : Q=2*h+1 := by dsimp [h]; omega
  have hr : r ≤ h := by change 8*(r+1) ≤ Q.sqrt at hlarge; omega
  have hc : Fintype.card E = Q.descFactorial r := by simp [E, Q, Fintype.card_embedding_eq]
  have hcnt : |(Fintype.card E : ℝ)-T| ≤ (r:ℝ)^2*T/q := by
    rw [hc]; simpa [q,T] using falling_approx 1 Q Q r (by decide) (by omega) (by omega) (by omega) hqN
  have hcard : (Fintype.card E : ℝ) ≤ T := by
    rw [hc]; change _ ≤ (Q:ℝ)^r; exact_mod_cast Nat.descFactorial_le_pow Q r
  have hsum' : ∑ u : E, a u = (2:ℝ)^r * h.descFactorial r := by
    have htN := agreement_total (α := F × Bool) (β := F) sees r h (sees_row_card hF)
    have htR : (∑ u : E, ((agreement sees u).card : ℝ)) = (2*q)*h.descFactorial r := by
      dsimp [q,Q]
      exact_mod_cast (by simpa [E, Fintype.card_prod, mul_comm] using htN :
        (∑ u : E, (agreement sees u).card) = 2*Fintype.card F*h.descFactorial r)
    simp only [a, ← sum_div, ← mul_sum, htR]
    field_simp
  have hsum : |(∑ u : E, a u)-T| ≤ (r:ℝ)^2*T/q := by
    rw [hsum']
    exact falling_approx 2 h Q r (by decide) (by omega) (by omega) hr hqN
  have hclose (u : E) : |a u - 1| ≤ B/Real.sqrt q := by
    have h' := agreement_scaled hF u hlarge
    have hs : (Nat.sqrt Q : ℝ) ≤ Real.sqrt q := Real.nat_sqrt_le_real_sqrt
    have he : a u-1 = ((2:ℝ)^r * (agreement sees u).card - 2*q)/(2*q) := by
      dsimp [a]; field_simp
    rw [he, abs_div, abs_of_pos (by positivity : 0 < 2*q),
      div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hq)]
    calc
      _ ≤ ((2:ℝ)^(r+1)*(charConst r+r : ℕ) * Real.sqrt q) * Real.sqrt q := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg q)
        apply h'.trans
        gcongr
      _ = _ := by rw [mul_assoc _ (Real.sqrt q), Real.mul_self_sqrt hq.le]; dsimp [B]; ring
  have hagg := averaged_power_bound a hq (show 0 ≤ T by dsimp [T]; positivity)
    (show 0 ≤ B by dsimp [B]; positivity) (sq_nonneg (r : ℝ))
    (fun u => div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)) hclose hcard hcnt hsum n hn
  change |(∑ u : E, a u ^ n) - T| ≤ momentConstant r * ((n:ℝ)+1)^2*T/q at hagg
  let W := fun v : Fin n → F × Bool => (witnesses sees v).card
  have hfac : ∑ v : Fin n → F × Bool, ((W v).descFactorial r : ℝ) =
      ∑ u : E, ((agreement sees u).card : ℝ)^n := by
    exact_mod_cast factorial_double_count (α := F × Bool) (β := F) sees n r
  have hnum : ∑ u : E, (a u)^n =
      ((2:ℝ)^r)^n * (𝔼 v : Fin n → F × Bool, ((W v).descFactorial r : ℝ)) := by
    simp only [a, div_pow, mul_pow, ← sum_div, ← mul_sum, Fintype.expect_eq_sum_div_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat, hfac]
    dsimp [q,Q]; ring
  let u := q/(2:ℝ)^n
  have hu : ((2:ℝ)^r)^n*u^r = T := by
    dsimp [u,T]; rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r n]
    field_simp
  rw [hnum, ← hu, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < ((2:ℝ)^r)^n)] at hagg
  change |(𝔼 v, ((W v).descFactorial r : ℝ)) - u^r| ≤ momentConstant r * ((n:ℝ)+1)^2 / q * u^r
  apply (le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^r)^n))
  exact hagg.trans_eq (by ring)

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset
open scoped Classical BigOperators

noncomputable def totalMomentConstant (J : ℕ) : ℝ := ∑ r ∈ range (J+1), momentConstant r

theorem totalMomentConstant_nonneg (J : ℕ) : 0 ≤ totalMomentConstant J :=
  sum_nonneg (fun i _ => momentConstant_nonneg i)

def centralConstant (J : ℕ) : ℝ := (1+2*(J:ℝ))^J * 2^J

theorem centralConstant_nonneg (J : ℕ) : 0 ≤ centralConstant J := by unfold centralConstant; positivity

theorem missing_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (n a : ℕ) (hlarge : 8*(2*a+1) ≤ Nat.sqrt (Fintype.card F))
    (hn : (n : ℝ) ≤ Real.sqrt (Fintype.card F)) (hu : (2:ℝ)^n ≤ (Fintype.card F : ℝ)) :
    let q := (Fintype.card F : ℝ)
    let u := q/(2:ℝ)^n
    (𝔼 v : Fin n → F × Bool, if (witnesses sees v).card=0 then (1:ℝ) else 0) ≤
      centralConstant (2*a) * (totalMomentConstant (2*a) * ((n:ℝ)+1)^2 / q + 1/u^a) := by
  classical
  let q : ℝ := Fintype.card F
  let u := q/(2:ℝ)^n
  let W := fun v : Fin n → F × Bool => (witnesses sees v).card
  let δ := totalMomentConstant (2*a) * ((n:ℝ)+1)^2 / q
  have hq : 0 < q := by dsimp [q]; positivity
  have hu1 : 1 ≤ u := by dsimp [u]; exact (one_le_div (by positivity)).mpr hu
  have hu0 : 0 < u := by linarith
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg (totalMomentConstant_nonneg _) (sq_nonneg _)) hq.le
  have hfac (i : ℕ) (hi : i ≤ 2*a) :
      |(𝔼 v, ((W v).descFactorial i : ℝ)) - u^i| ≤ δ*u^i := by
    have hi' := pattern_factorial_bound (F := F) hF n i (by omega) hn
    have hc : momentConstant i ≤ totalMomentConstant (2*a) :=
      single_le_sum (fun j _ => momentConstant_nonneg j) (mem_range.mpr (by omega))
    apply hi'.trans
    dsimp [δ, u, q]
    gcongr
  let N := 𝔼 v, if W v=0 then (1:ℝ) else 0
  have hzero : N * u^(2*a) ≤ 𝔼 v, ((W v : ℝ)-u)^(2*a) := by
    dsimp [N]
    rw [Finset.expect_mul]
    apply Finset.expect_le_expect
    intro v _
    by_cases h : W v = 0
    · simp [h, pow_mul]
    · simp only [h, if_false, zero_mul]
      rw [pow_mul]
      positivity
  have hm := centered_moment_bound W hu1 hδ (2*a) hfac
  have htop := hzero.trans ((le_abs_self _).trans hm)
  have ha2 : 2*a/2 = a := by omega
  change N ≤ centralConstant (2*a)*(δ + 1/u^a)
  apply le_of_mul_le_mul_right (a := u^(2*a)) _ (by positivity)
  convert htop using 1
  rw [scale, ha2, show 2*a = a+a by omega, pow_add]
  dsimp [centralConstant]
  field_simp

end QuadraticResidueVC

namespace QuadraticResidueVC
open Finset OMA.S_arxiv_2210_03789
open scoped Classical BigOperators
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A tuple realizing every sign pattern gives a shattered set of the same size. -/
theorem shatters_from_tuple (n : ℕ) (y : Fin n → F)
    (h : ∀ b : Fin n → Bool, (witnesses sees (fun i => (y i,b i))).Nonempty) :
    ∃ Y : Finset F, Shatters Y ∧ Y.card = n := by
  classical
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    let b := fun k : Fin n => decide (k=i)
    obtain ⟨x,hx⟩ := h b
    have hvals : ∀ k, sees (y k,b k) x := (mem_filter.mp hx).2
    have h1 := hvals i
    have hm := hvals j
    change quadraticChar F (y i-x) = sign (b i) at h1
    change quadraticChar F (y j-x) = sign (b j) at hm
    rw [show sign (b i) = 1 by simp [b, sign], hij] at h1
    rw [show sign (b j) = -1 by simp [b, sign, Ne.symm hne]] at hm
    omega
  refine ⟨univ.image y, ?_, by simp [card_image_of_injective _ hinj]⟩
  intro A hA
  let b := fun i => decide (y i ∈ A)
  obtain ⟨x,hx⟩ := h b
  have hvals : ∀ k, quadraticChar F (y k - x) = sign (b k) := (mem_filter.mp hx).2
  have hne (i : Fin n) : y i - x ≠ 0 := by
    intro he
    have hi := hvals i
    rw [he, quadraticChar_zero] at hi
    have hn : sign (b i) ≠ 0 := by cases hb : b i <;> norm_num [sign]
    exact hn hi.symm
  refine ⟨x, ?_, ?_⟩
  · intro hx
    obtain ⟨i,_, hi⟩ := mem_image.mp hx
    exact hne i (sub_eq_zero.mpr hi)
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    have hi := hvals i
    rw [sign] at hi
    simp only [b, decide_eq_true_eq] at hi
    rw [IsNonzeroSquare, and_iff_right (hne i), ← quadraticChar_one_iff_isSquare (hne i), hi]
    by_cases hy : y i ∈ A <;> simp [hy]

/-- A missing-pattern probability below 2⁻ⁿ supplies a single tuple realizing all signs. -/
theorem shatters_of_missing_prob_lt {n : ℕ}
    (h : (2:ℝ)^n * (𝔼 v : Fin n → F × Bool, if (witnesses sees v).card=0 then (1:ℝ) else 0) < 1) :
    ∃ Y : Finset F, Shatters Y ∧ Y.card=n := by
  classical
  -- We argue contrapositively by assigning each tuple one failed sign pattern.
  by_contra! hno
  have hmiss (y : Fin n → F) : ∃ b : Fin n → Bool, (witnesses sees (fun i => (y i,b i))).card=0 := by
    by_contra! hnone
    obtain ⟨Y,hY,hc⟩ := shatters_from_tuple n y (fun b => card_pos.mp (Nat.pos_of_ne_zero (hnone b)))
    exact hno Y hY hc
  choose b hb using hmiss
  let bad := univ.filter (fun v : Fin n → F × Bool => (witnesses sees v).card=0)
  let f : (Fin n → F) → bad := fun y => ⟨fun i => (y i,b y i), mem_filter.mpr ⟨mem_univ _, hb y⟩⟩
  have hinj : Function.Injective f := by
    intro y y' he
    exact funext fun i => congrArg (fun z : bad => (z.val i).1) he
  have hcard : (Fintype.card F)^n ≤ bad.card := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  rw [Fintype.expect_eq_sum_div_card, sum_boole] at h
  change 2^n * ((bad.card : ℝ) / Fintype.card (Fin n → F × Bool)) < 1 at h
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow] at h
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  have hle : (Fintype.card F:ℝ)^n ≤ bad.card := by exact_mod_cast hcard
  nlinarith only [h, mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2:ℝ)^n)]

end QuadraticResidueVC

namespace QuadraticResidueVC
open Filter

private theorem exp_dominates (C : ℝ) : ∀ᶠ t : ℕ in atTop, C * (t:ℝ)^2 < (2:ℝ)^t := by
  have hh := (tendsto_const_nhds (x := C)).mul (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : 1 < (2:ℝ)))
  have hh' : Tendsto (fun t : ℕ => C*((t:ℝ)^2/2^t)) atTop (nhds 0) := by simpa using hh
  filter_upwards [hh'.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with t ht
  rwa [← mul_div_assoc, div_lt_one (by positivity)] at ht

/-- On a block 2^((a+1)t) ≤ q < 2^((a+1)(t+1)), take n=at. -/
theorem dyadic_threshold {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {a : ℕ}
    (hslope : 1 < e*(a+1:ℝ)) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∃ n : ℕ,
      (1-e)*Real.logb 2 Q ≤ n ∧
      (n : ℝ) ≤ Real.sqrt Q ∧ (2:ℝ)^n ≤ (Q : ℝ) ∧
      (2:ℝ)^n*(L*(D*((n:ℝ)+1)^2/Q+1/((Q:ℝ)/2^n)^(a+1))) < 1 := by
  let C := L*(D*(a+1:ℝ)^2+1) + (a:ℝ)^2 + 1
  have hc : ∀ᶠ t : ℕ in atTop, C*(t:ℝ)^2 < (2:ℝ)^t := exp_dominates C
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  obtain ⟨U,hU⟩ := exists_nat_gt ((a+1:ℝ)/(e*(a+1)-1))
  let b := 2^(a+1)
  have hb : 1 < b := by dsimp [b]; exact Nat.one_lt_two_pow (by omega)
  let V := max 1 (max T U)
  refine ⟨b^V, fun Q hQ => ?_⟩
  have hQp : 0 < Q := lt_of_lt_of_le (pow_pos (by omega : 0 < b) _) hQ
  let t := Nat.log b Q
  have ht : V ≤ t := (Nat.le_log_iff_pow_le hb hQp.ne').2 hQ
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hTt : T ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hUt : U ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  let n := a*t
  have hqlo : (2:ℝ)^n * 2^t ≤ (Q:ℝ) := by
    have hN := Nat.pow_log_le_self b hQp.ne'
    change (2^(a+1))^t ≤ Q at hN
    rw [← pow_mul, Nat.add_mul, one_mul, pow_add] at hN
    exact_mod_cast hN
  have hqhi : (Q : ℝ) ≤ (2:ℝ)^((a+1)*(t+1)) := by
    have hN := (Nat.lt_pow_succ_log_self hb Q).le
    change Q ≤ (2^(a+1))^(t+1) at hN
    rw [← pow_mul] at hN; exact_mod_cast hN
  have htR : 1 ≤ (t:ℝ) := by exact_mod_cast ht1
  have ht2 : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have hn2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hlt := hT t hTt
  have htQ : (2:ℝ)^t ≤ (Q:ℝ) := (le_mul_of_one_le_left (by positivity) hn2).trans hqlo
  have hc1 : (a:ℝ)^2 ≤ C := by dsimp [C]; linarith [mul_nonneg hL (by positivity : 0 ≤ D*((a:ℝ)+1)^2+1)]
  have hnR : (n : ℝ) = a*t := by simp [n]
  refine ⟨n, ?_, ?_, (le_mul_of_one_le_right (by positivity) ht2).trans hqlo, ?_⟩
  · have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (show 0 < (Q:ℝ) by exact_mod_cast hQp) hqhi
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hut : (a+1:ℝ) ≤ (e*(a+1)-1)*t := by
      have htU : ((a+1:ℝ)/(e*(a+1)-1)) ≤ t := hU.le.trans (by exact_mod_cast hUt)
      exact (div_le_iff₀ (by linarith)).mp htU |>.trans_eq (mul_comm ..)
    apply (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr he1)).trans
    push_cast; rw [hnR]; nlinarith only [hut, mul_nonneg he.le (show 0 ≤ (a:ℝ)+1 by positivity)]
  · apply Real.le_sqrt_of_sq_le
    rw [hnR, mul_pow]
    exact (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)).trans ((le_of_lt hlt).trans htQ)
  · let u := (Q:ℝ)/2^n
    have hqu : (Q:ℝ) = (2:ℝ)^n*u := by dsimp [u]; field_simp
    have hu : (2:ℝ)^t ≤ u := by
      apply (le_div_iff₀ (by positivity)).2
      rwa [mul_comm]
    have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
    have hnPow : (2:ℝ)^n = (2^t)^a := by rw [← pow_mul, Nat.mul_comm t a]
    have hv : (2:ℝ)^n*2^t ≤ u^(a+1) := by
      rw [hnPow, ← pow_succ]
      gcongr
    have hw : (2:ℝ)^n * (1/u^(a+1)) ≤ 1/2^t := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hv
    have hrat : (2:ℝ)^n / (Q:ℝ) ≤ 1/2^t := by
      rw [div_le_div_iff₀ (by exact_mod_cast hQp) (by positivity), one_mul]; exact hqlo
    have hN : (n:ℝ)+1 ≤ (a+1:ℝ)*t := by rw [hnR]; nlinarith only [htR]
    have hfinal : L*(D*((n:ℝ)+1)^2+1) ≤ C*(t:ℝ)^2 := by
      calc
        _ ≤ L*(D*(((a+1:ℝ)*t)^2)+(t:ℝ)^2) := by gcongr; nlinarith
        _ ≤ _ := by
          dsimp [C]
          nlinarith only [sq_nonneg (a:ℝ), sq_nonneg (t:ℝ), mul_nonneg (sq_nonneg (a:ℝ)) (sq_nonneg (t:ℝ))]
    change (2:ℝ)^n*(L*(D*((n:ℝ)+1)^2/Q+1/u^(a+1))) < 1
    calc
      _ = L*(D*((n:ℝ)+1)^2*(2^n/Q)+2^n*(1/u^(a+1))) := by ring
      _ ≤ L*(D*((n:ℝ)+1)^2*(1/2^t)+1/2^t) := by gcongr
      _ = (L*(D*((n:ℝ)+1)^2+1))/2^t := by ring
      _ < 1 := (div_lt_one (by positivity)).2 (hfinal.trans_lt hlt)

end QuadraticResidueVC

/-! The elementary upper bound follows @dynamicwebpaige in OMA PR 193340. -/
namespace QuadraticResidueVC

/-- Every subset `Y` shattered by nonzero squares satisfies `|Y| ≤ log₂ |F|`. -/
private theorem card_le_logb_of_shatters (F : Type) [Field F] [Fintype F]
    (Y : Finset F) (hY : OMA.S_arxiv_2210_03789.Shatters Y) :
    (Y.card : ℝ) ≤ Real.logb 2 (Fintype.card F) := by
  classical
  let f : Finset F → F := fun A =>
    if h : A ⊆ Y then Classical.choose (hY A h) else 0
  have hcard : Y.powerset.card ≤ (Finset.univ : Finset F).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    have hA_spec := Classical.choose_spec (hY A hA)
    have hB_spec := Classical.choose_spec (hY B hB)
    have hfA : f A = Classical.choose (hY A hA) := dif_pos hA
    have hfB : f B = Classical.choose (hY B hB) := dif_pos hB
    rw [hfA, hfB] at hAB
    ext y
    by_cases hy : y ∈ Y
    · rw [hA_spec.2 y hy, hAB, ← hB_spec.2 y hy]
    · exact ⟨fun h => (hy (hA h)).elim, fun h => (hy (hB h)).elim⟩
  rw [Finset.card_powerset, Finset.card_univ] at hcard
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos, Real.rpow_natCast]
  exact_mod_cast hcard

theorem card_le_one_add_mul_logb_of_shatters (F : Type) [Field F] [Fintype F]
    {ε : ℝ} (hε : 0 < ε) (Y : Finset F) (hY : OMA.S_arxiv_2210_03789.Shatters Y) :
    (Y.card : ℝ) ≤ (1 + ε) * Real.logb 2 (Fintype.card F) := by
  have hle : (Y.card : ℝ) ≤ Real.logb 2 (Fintype.card F) :=
    card_le_logb_of_shatters F Y hY
  have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card.le
  have hlog : 0 ≤ Real.logb 2 (Fintype.card F) :=
    Real.logb_nonneg (by norm_num) h1
  nlinarith

end QuadraticResidueVC

/-! Full VC dimension asymptotic, with all translation witnesses outside the shattered set. -/

namespace QuadraticResidueVC
open Finset OMA.S_arxiv_2210_03789
open scoped Classical BigOperators

theorem original : type_of% @OMA.S_arxiv_2210_03789.main := by
  classical
  intro ε hε
  let e := min ε (1/2)
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨a,ha⟩ := exists_nat_gt (1/e)
  have hslope : 1 < e*(a+1:ℝ) := by
    have h := (div_lt_iff₀ he).mp ha
    nlinarith only [h,he]
  let J := 2*(a+1)
  let L := centralConstant J
  let D := totalMomentConstant J
  obtain ⟨Q₀,hQ₀⟩ := dyadic_threshold he he1 hslope (centralConstant_nonneg J) (totalMomentConstant_nonneg J)
  refine ⟨max Q₀ ((8*(J+1))^2), fun F _ _ hF hQ => ?_⟩
  let Q := Fintype.card F
  obtain ⟨n,hl,hn,hu,hs⟩ := hQ₀ Q ((le_max_left _ _).trans hQ)
  have hlarge : 8*(J+1) ≤ Q.sqrt := Nat.le_sqrt'.mpr ((le_max_right _ _).trans hQ)
  have hm := missing_probability (F := F) hF n (a+1) hlarge hn hu
  have hp : (2:ℝ)^n * (𝔼 v : Fin n → F × Bool, if (witnesses sees v).card=0 then (1:ℝ) else 0) < 1 :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans_lt hs
  obtain ⟨Y,hY,hcard⟩ := shatters_of_missing_prob_lt hp
  have hlog : 0 ≤ Real.logb 2 Q := Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := F))
  refine ⟨⟨Y,hY, ?_⟩, fun W hW => card_le_one_add_mul_logb_of_shatters F hε W hW⟩
  rw [hcard]
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-e) hlog).trans hl

end QuadraticResidueVC

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_03789.main := QuadraticResidueVC.original
