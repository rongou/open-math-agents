/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Marcus Buffett (upstream commit 3759c2948e4b35f5be4bd3ca0987a4ada3ef271f).
Proof from @marcusbuffett (PR #136814, commit 9b7fdae02d7b683963ff2767979de8a5429fba9f).
Source: https://github.com/lefttosolve2/open-math-agents/blob/9b7fdae02d7b683963ff2767979de8a5429fba9f/proofs/arxiv-2309.17376.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2309_17376

/-!
The finite cutoff formula holds for any positive coordinate exponent over any
field. For the upper bound in the square case, choose a row of high degree
and a column whose deletion leaves high degree. Remove that row and column,
reduce the remaining monomial by induction, then use Laplace expansion to
lower the exponent at their intersection. The row degree and the total degree
outside the chosen column are preserved by taking the corresponding graded
component. Dropping a row extends the bound to rectangular matrices.
The lower bound comes from setting one column to zero.
-/

open Filter MvPolynomial
open scoped Topology BigOperators

noncomputable section

namespace OMA.S_arxiv_2309_17376

variable {K : Type*} [Field K]

private def rowDegree {n m : ℕ} (a : Exponents n m) (i : Fin n) : ℕ :=
  ∑ j, a (i,j)

private def colDegree {n m : ℕ} (a : Exponents n m) (j : Fin m) : ℕ :=
  ∑ i, a (i,j)

private theorem sum_rows {n m : ℕ} (a : Exponents n m) :
    ∑ i, rowDegree a i = degree a := by
  simp [rowDegree, degree, ← Finset.univ_product_univ, Finset.sum_product]

private theorem sum_cols {n m : ℕ} (a : Exponents n m) :
    ∑ j, colDegree a j = degree a := by
  rw [← sum_rows]
  exact Finset.sum_comm

private def lineWeight {n : ℕ} (i j : Fin (n+1)) (k : Variables (n+1) (n+1)) :
    ℕ × ℕ := (if k.1 = i then 1 else 0, if k.2 = j then 0 else 1)

private theorem line_weight_fst {n : ℕ} (i j : Fin (n+1)) (a : Exponents (n+1) (n+1)) :
    (Finsupp.weight (lineWeight i j) a).1 = rowDegree a i := by
  classical
  rw [Finsupp.weight_eq_sum, Prod.fst_sum]
  simp only [lineWeight, ← Finset.univ_product_univ, Finset.sum_product, nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp [rowDegree]

private theorem line_weight_snd {n : ℕ} (i j : Fin (n+1)) (a : Exponents (n+1) (n+1)) :
    (Finsupp.weight (lineWeight i j) a).2 = degree a - colDegree a j := by
  classical
  rw [Finsupp.weight_eq_sum, Prod.snd_sum, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_comm, ← sum_cols (a := a)]
  rw [Fin.sum_univ_succAbove (colDegree a) j]
  rw [Fin.sum_univ_succAbove (fun x => ∑ y, (a (y,x) • lineWeight i j (y,x)).2) j]
  simp [lineWeight, colDegree, Fin.succAbove_ne]

private abbrev determinant (K : Type*) [Field K] (n : ℕ) : Polys K n n :=
  Matrix.det (Matrix.of (fun i j : Fin n => X (i,j)))

private def squareIdeal (K : Type*) [Field K] (n q : ℕ) : Ideal (Polys K n n) :=
  Ideal.span ({determinant K n} : Set (Polys K n n)) ⊔ powerIdeal K n n q

private theorem det_homogeneous {n : ℕ} (i j : Fin (n+1)) :
    IsWeightedHomogeneous (lineWeight i j) (determinant K (n+1)) (1,n) := by
  classical
  unfold determinant
  rw [Matrix.det_apply']; simp only [Matrix.of_apply]
  apply IsWeightedHomogeneous.sum
  intro s _
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun k : Fin (n+1) => (X (s k,k) : Polys K (n+1) (n+1)))
    (fun k => lineWeight i j (s k,k))
    (fun k _ => isWeightedHomogeneous_X K (lineWeight i j) (s k,k))
  have hw : (∑ k : Fin (n+1), lineWeight i j (s k,k)) = (1,n) := by
    apply Prod.ext
    · simp only [lineWeight, Prod.fst_sum]
      rw [show (∑ k : Fin (n+1), if s k = i then (1 : ℕ) else 0) =
          ∑ k : Fin (n+1), if k = i then (1 : ℕ) else 0 from Equiv.sum_comp s (fun k => if k = i then (1 : ℕ) else 0)]
      simp
    · simp only [lineWeight, Prod.snd_sum]
      rw [Fin.sum_univ_succAbove _ j]
      simp [Fin.succAbove_ne]
  rw [hw] at h
  convert h.C_mul (↑(s.sign : ℤ) : K) using 2
  simp

private theorem project_mem {n q : ℕ} (i j : Fin (n+1)) (d : ℕ × ℕ)
    {f : Polys K (n+1) (n+1)} (hf : f ∈ squareIdeal K (n+1) q) :
    weightedHomogeneousComponent (lineWeight i j) d f ∈ squareIdeal K (n+1) q := by
  classical
  let _ := weightedGradedAlgebra K (lineWeight i j)
  have hI : (squareIdeal K (n+1) q).IsHomogeneous
      (weightedHomogeneousSubmodule K (lineWeight i j)) := by
    apply Ideal.IsHomogeneous.sup
    · apply Ideal.homogeneous_span
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      subst f
      exact ⟨(1,n), det_homogeneous i j⟩
    · apply Ideal.homogeneous_span
      rintro f ⟨ij, rfl⟩
      exact ⟨q • lineWeight i j ij, (isWeightedHomogeneous_X K (lineWeight i j) ij).pow q⟩
  exact weightedHomogeneousComponent_mem_of_mem K (lineWeight i j) hI hf d

private theorem power_monomial {n m q : ℕ} {a : Exponents n m} (c : K)
    (ij : Variables n m) (h : q ≤ a ij) :
    monomial a c ∈ powerIdeal K n m q := by
  classical
  let b := Finsupp.single ij q
  have ha : b ≤ a := Finsupp.single_le_iff.mpr h
  have hab : b + (a - b) = a := add_tsub_cancel_of_le ha
  have hb : monomial b (1 : K) ∈ powerIdeal K n m q := by
    rw [← X_pow_eq_monomial]
    exact Ideal.subset_span ⟨ij, rfl⟩
  rw [← hab, ← show monomial b (1 : K) * monomial (a - b) c =
    monomial (b + (a - b)) c by rw [monomial_mul, one_mul]]
  exact Ideal.mul_mem_right _ _ hb

private theorem rename_powerIdeal {n m n' m' q : ℕ}
    (f : Variables n m → Variables n' m') {a : Polys K n m}
    (ha : a ∈ powerIdeal K n m q) :
    rename f a ∈ powerIdeal K n' m' q := by
  apply show powerIdeal K n m q ≤ (powerIdeal K n' m' q).comap (rename f).toRingHom from ?_
  · exact ha
  apply Ideal.span_le.mpr
  rintro _ ⟨ij, rfl⟩
  change rename f ((X ij : Polys K n m) ^ q) ∈ powerIdeal K n' m' q
  rw [map_pow, rename_X]
  exact Ideal.subset_span ⟨f ij, rfl⟩

private theorem exists_high_row {n m Q : ℕ} (a : Exponents n m)
    (h : n * ((m - 1) * Q) < degree a) :
    ∃ i, (m - 1) * Q < rowDegree a i := by
  by_contra! hh
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hh i)
  rw [sum_rows] at hs
  simp at hs
  exact (not_le_of_gt h) hs

private theorem exists_large_remainder {n c d : ℕ}
    (hnpos : 0 < n) (v : Fin (n+1) → ℕ) (hv : ∑ i, v i = d) (hd : (n+1) * c < d) :
    ∃ i, n * c < d - v i := by
  by_contra! h
  let excess := d - n*c
  have hce : c < excess := by rw [Nat.succ_mul] at hd; omega
  have hle (i : Fin (n+1)) : excess ≤ v i := by
    have := h i
    dsimp [excess]
    omega
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hle i)
  rw [hv] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  change (n + 1) * excess ≤ d at hs
  rw [Nat.add_mul, one_mul] at hs
  have hn := Nat.mul_lt_mul_of_pos_left hce hnpos
  rw [Nat.add_mul, one_mul] at hd
  dsimp [excess] at hce hn hs
  omega

private def small {n m n' m' : ℕ} (r : Fin n' ↪ Fin n) (s : Fin m' ↪ Fin m)
    (a : Exponents n m) : Exponents n' m' :=
  Finsupp.equivFunOnFinite.symm fun ij => a (r ij.1, s ij.2)

private theorem small_apply {n m n' m' : ℕ} (r : Fin n' ↪ Fin n) (s : Fin m' ↪ Fin m)
    (a : Exponents n m) (ij : Variables n' m') :
    small r s a ij = a (r ij.1, s ij.2) := rfl

private theorem degree_small_rows {n m : ℕ} (i : Fin (n+1)) (a : Exponents (n+1) m) :
    degree (small ⟨i.succAbove, Fin.succAbove_right_injective⟩ (Function.Embedding.refl _) a)
      + rowDegree a i = degree a := by
  rw [← sum_rows, ← sum_rows (a := a)]
  rw [Fin.sum_univ_succAbove _ i]
  simp [rowDegree, small_apply, add_comm]

private theorem degree_small_square {n : ℕ} (i j : Fin (n+1)) (a : Exponents (n+1) (n+1)) :
    degree (small ⟨i.succAbove, Fin.succAbove_right_injective⟩
        ⟨j.succAbove, Fin.succAbove_right_injective⟩ a) +
      (∑ l : Fin n, a (i, j.succAbove l)) + colDegree a j = degree a := by
  rw [← sum_cols, ← sum_cols (a := a), Fin.sum_univ_succAbove _ j]
  simp only [colDegree, small_apply, Function.Embedding.coeFn_mk]
  have he (l : Fin n) : (∑ k : Fin (n+1), a (k, j.succAbove l)) =
      a (i, j.succAbove l) + ∑ k : Fin n, a (i.succAbove k, j.succAbove l) :=
    Fin.sum_univ_succAbove _ i
  simp_rw [he, Finset.sum_add_distrib]
  omega


private def skipCross {n : ℕ} (i j : Fin (n+1)) :
    Variables n n ↪ Variables (n+1) (n+1) :=
  Function.Embedding.prodMap ⟨i.succAbove, Fin.succAbove_right_injective⟩
    ⟨j.succAbove, Fin.succAbove_right_injective⟩

private theorem skipCross_ne {n : ℕ} (i j k : Fin (n+1)) :
    (i,j) ∉ Set.range (skipCross i k) := by
  rintro ⟨x,hx⟩
  exact i.succAbove_ne x.1 (congrArg Prod.fst hx)

private theorem emb_small_le {n : ℕ} (i j : Fin (n+1)) (a : Exponents (n+1) (n+1)) :
    (small ⟨i.succAbove, Fin.succAbove_right_injective⟩
      ⟨j.succAbove, Fin.succAbove_right_injective⟩ a).embDomain (skipCross i j) ≤ a := by
  intro x
  by_cases hx : x ∈ Set.range (skipCross i j)
  · obtain ⟨y,rfl⟩ := hx
    rw [Finsupp.embDomain_apply_self]
    exact le_rfl
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ hx]
    exact Nat.zero_le _

private theorem rename_det_cross {n : ℕ} (i j : Fin (n+1)) :
    rename (skipCross i j) (determinant K n) =
      ((Matrix.of (fun r s : Fin (n+1) => (X (r,s) : Polys K (n+1) (n+1)))).submatrix
        i.succAbove j.succAbove).det := by
  unfold determinant
  rw [AlgHom.map_det]
  congr 1
  ext r s
  simp [skipCross]

private theorem rename_no_coord {n m n' m' : ℕ}
    (f : Variables n m ↪ Variables n' m') (k : Variables n' m')
    (hk : k ∉ Set.range f) (b : Polys K n m) :
    IsWeightedHomogeneous (Pi.single k (1 : ℕ)) (rename f b) 0 := by
  classical
  intro e he
  rw [Finsupp.weight_single_one_apply]
  obtain ⟨d, h, _⟩ := coeff_rename_ne_zero f b e he
  rw [← h]
  exact Finsupp.mapDomain_of_notMem_range _ _ hk

private theorem project_of_support {n q : ℕ} (i j : Fin (n+1)) (w : ℕ × ℕ)
    (f : Polys K (n+1) (n+1))
    (hall : ∀ e, coeff e f ≠ 0 → Finsupp.weight (lineWeight i j) e = w →
      monomial e (1 : K) ∈ squareIdeal K (n+1) q) :
    weightedHomogeneousComponent (lineWeight i j) w f ∈ squareIdeal K (n+1) q := by
  classical
  let g := weightedHomogeneousComponent (lineWeight i j) w f
  change g ∈ _
  rw [g.as_sum]
  apply Ideal.sum_mem
  intro e he
  have hh : coeff e g ≠ 0 := mem_support_iff.mp he
  have hw : Finsupp.weight (lineWeight i j) e = w :=
    weightedHomogeneousComponent_isWeightedHomogeneous w f hh
  have hcf : coeff e f ≠ 0 := by
    simpa [g, coeff_weightedHomogeneousComponent, hw] using hh
  simpa only [C_mul_monomial, mul_one] using
    Ideal.mul_mem_left _ (C (coeff e g)) (hall e hcf hw)

/-- In the given row and column degrees, eliminate the chosen entry using a
Laplace expansion, so every term requiring induction has a smaller exponent. -/
private theorem square_eliminate {n q : ℕ} (hq : 0 < q)
    (ih : ∀ a : Exponents n n, n * ((n-1) * (q-1)) < degree a →
      monomial a (1 : K) ∈ squareIdeal K n q)
    (i j : Fin (n+1)) (a : Exponents (n+1) (n+1))
    (hrow : n * (q-1) < rowDegree a i)
    (hrest : n * (n * (q-1)) < degree a - colDegree a j) :
    monomial a (1 : K) ∈ squareIdeal K (n+1) q := by
  classical
  generalize hx : a (i,j) = x
  induction x using Nat.strong_induction_on generalizing a with
  | h x step =>
    by_cases hbound : ∀ k, a k ≤ q-1
    · let sa := small ⟨i.succAbove, Fin.succAbove_right_injective⟩
        ⟨j.succAbove, Fin.succAbove_right_injective⟩ a
      have hcap : (∑ k : Fin n, a (i,j.succAbove k)) ≤ n*(q-1) := by
        simpa using Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hbound (i,j.succAbove k))
      have hxpos : 0 < a (i,j) := by
        have he : rowDegree a i = a (i,j) + ∑ k : Fin n, a (i,j.succAbove k) :=
          Fin.sum_univ_succAbove _ j
        omega
      have ht : n*((n-1)*(q-1)) + n*(q-1) = n*(n*(q-1)) := by
        cases n with
        | zero => simp
        | succ n => simp [Nat.succ_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm]
      have hsdegree : n * ((n-1) * (q-1)) < degree sa := by
        have he := degree_small_square i j a
        change degree sa + _ + _ = _ at he
        omega
      obtain ⟨v,hv,u,hu,he⟩ := Submodule.mem_sup.mp (ih sa hsdegree)
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton'.mp hv
      have hf : sa.embDomain (skipCross i j) ≤ a := emb_small_le i j a
      let outside := a - sa.embDomain (skipCross i j)
      let out := outside - Finsupp.single (i,j) 1
      have houtside : outside (i,j) = a (i,j) := by
        simp [outside, Finsupp.embDomain_of_notMem_range _ _ _ (skipCross_ne i j j)]
      have hout : out (i,j) = a (i,j) - 1 := by simp [out, houtside]
      have hs : Finsupp.single (i,j) 1 ≤ outside :=
        Finsupp.single_le_iff.mpr (by rw [houtside]; omega)
      have hsplit : out + Finsupp.single (i,j) 1 + sa.embDomain (skipCross i j) = a :=
        (congrArg (· + sa.embDomain (skipCross i j)) (tsub_add_cancel_of_le hs)).trans
          (tsub_add_cancel_of_le hf)
      let M : Polys K (n+1) (n+1) := monomial out 1 * rename (skipCross i j) b
      let U : Polys K (n+1) (n+1) := monomial out 1 * X (i,j) * rename (skipCross i j) u
      let term (k : Fin (n+1)) : Polys K (n+1) (n+1) :=
        (-1)^(i.val+k.val) * (X (i,k) * rename (skipCross i k) (determinant K n))
      let w := Finsupp.weight (lineWeight i j) a
      let P : Polys K (n+1) (n+1) →ₗ[K] Polys K (n+1) (n+1) :=
        weightedHomogeneousComponent (lineWeight i j) w
      have hrepr : monomial a (1 : K) =
          (-1)^(i.val+j.val) * (M * term j) + U := by
        have hpoly : monomial a (1 : K) =
            monomial out 1 * X (i,j) * rename (skipCross i j) (monomial sa 1) := by
          rw [rename_monomial, ← Finsupp.embDomain_eq_mapDomain, X, monomial_mul, mul_one,
            monomial_mul, mul_one, hsplit]
        rw [hpoly, ← he, ← hb, map_add, map_mul]
        have hsign : ((-1 : Polys K (n+1) (n+1))^(i.val+j.val))^2 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        calc
          _ = (((-1 : Polys K (n+1) (n+1))^(i.val+j.val))^2) * (M * (X (i,j) *
              rename (skipCross i j) (determinant K n))) + U := by rw [hsign, one_mul]; dsimp [M,U]; ring
          _ = _ := by dsimp [term]; ring
      have hU : U ∈ squareIdeal K (n+1) q := Ideal.mem_sup_right
        (Ideal.mul_mem_left _ _ (rename_powerIdeal (skipCross i j) hu))
      have hLaplace : ∑ k, term k = determinant K (n+1) := by
        unfold determinant
        rw [Matrix.det_succ_row _ i]
        apply Finset.sum_congr rfl
        intro k _
        dsimp [term]
        rw [rename_det_cross, mul_assoc]
      have hOther (k : Fin (n+1)) (hk : k ≠ j) :
          P (M * term k) ∈ squareIdeal K (n+1) q := by
        apply project_of_support
        intro e hn hw
        have hMon : IsWeightedHomogeneous (Pi.single (i,j) (1 : ℕ))
            (monomial out (1 : K)) (a (i,j)-1) := by
          apply isWeightedHomogeneous_monomial
          rwa [Finsupp.weight_single_one_apply]
        have hX : IsWeightedHomogeneous (Pi.single (i,j) (1 : ℕ))
            (X (i,k) : Polys K (n+1) (n+1)) 0 := by
          have hne : (i,k) ≠ (i,j) := fun hh => hk (congrArg Prod.snd hh)
          simpa [Pi.single_eq_of_ne hne] using
            (isWeightedHomogeneous_X K (Pi.single (i,j) (1 : ℕ)) (i,k))
        have hSign : IsWeightedHomogeneous (Pi.single (i,j) (1 : ℕ))
            ((-1 : Polys K (n+1) (n+1))^(i.val+k.val)) 0 := by
          simpa using
            ((isWeightedHomogeneous_C (Pi.single (i,j) (1 : ℕ)) (-1 : K)).pow (i.val+k.val))
        have hSupp : IsWeightedHomogeneous (Pi.single (i,j) (1 : ℕ))
            (M * term k) (a (i,j)-1) := by
          simpa [M,term] using
            (hMon.mul (rename_no_coord _ _ (skipCross_ne i j j) b)).mul
              (hSign.mul (hX.mul (rename_no_coord _ _ (skipCross_ne i j k) (determinant K n))))
        have hcoord := hSupp hn
        rw [Finsupp.weight_single_one_apply] at hcoord
        have hDec : e (i,j) < x := by omega
        have hrow' : n * (q-1) < rowDegree e i := by
          have hh := congrArg Prod.fst hw
          rw [line_weight_fst, line_weight_fst] at hh
          rwa [hh]
        have hrest' : n * (n*(q-1)) < degree e - colDegree e j := by
          have hh := congrArg Prod.snd hw
          rw [line_weight_snd, line_weight_snd] at hh
          rwa [hh]
        exact step (e (i,j)) hDec e hrow' hrest' rfl
      have hTotal : P (M * determinant K (n+1)) ∈ squareIdeal K (n+1) q :=
        project_mem i j w (Ideal.mul_mem_left _ _ (Ideal.mem_sup_left
          (Ideal.mem_span_singleton_self _)))
      have hMain : P (M * term j) ∈ squareIdeal K (n+1) q := by
        rw [← hLaplace, Finset.mul_sum, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          at hTotal
        have hsum : (∑ k ∈ Finset.univ.erase j, P (M * term k)) ∈ squareIdeal K (n+1) q :=
          Ideal.sum_mem _ fun k hk => hOther k (Finset.mem_erase.mp hk).1
        simpa only [add_sub_cancel_left] using (squareIdeal K (n+1) q).sub_mem hTotal hsum
      have hSigned : P ((-1)^(i.val+j.val) * (M * term j)) ∈ squareIdeal K (n+1) q := by
        rw [show (-1 : Polys K (n+1) (n+1))^(i.val+j.val) = C ((-1 : K)^(i.val+j.val)) by simp,
          weightedHomogeneousComponent_C_mul]
        exact Ideal.mul_mem_left _ _ hMain
      have hproj : P (monomial a (1 : K)) = monomial a 1 :=
        (isWeightedHomogeneous_monomial (lineWeight i j) a (1 : K) rfl).weightedHomogeneousComponent_same
      rw [← hproj, hrepr, map_add]
      exact Ideal.add_mem _ hSigned (project_mem i j w hU)
    · push Not at hbound
      obtain ⟨k,hk⟩ := hbound
      exact Ideal.mem_sup_right (power_monomial 1 k (by omega))

private theorem square_upper (n q : ℕ) (hq : 0 < q) (a : Exponents n n)
    (ha : n * ((n - 1) * (q - 1)) < degree a) :
    monomial a (1 : K) ∈ squareIdeal K n q := by
  induction n with
  | zero => simp [degree] at ha
  | succ n ih =>
    by_cases hn : 0 < n
    · obtain ⟨i,hi⟩ := exists_high_row a ha
      obtain ⟨j,hj⟩ := exists_large_remainder hn (colDegree a) (sum_cols a) ha
      exact square_eliminate hq ih i j a hi hj
    · have hn' : n = 0 := by omega
      subst n
      have hpos : 0 < a (0,0) := by simpa [← sum_rows, rowDegree] using ha
      let b : Exponents 1 1 := Finsupp.single (0,0) 1
      have hb : b ≤ a := Finsupp.single_le_iff.mpr hpos
      have hdet : determinant K 1 = monomial b (1 : K) := by
        simp [determinant, b, X]
      apply Ideal.mem_sup_left
      refine Ideal.mem_span_singleton'.mpr ⟨monomial (a-b) 1, ?_⟩
      rw [hdet, monomial_mul, one_mul, tsub_add_cancel_of_le hb]


private theorem rename_minor {n n' m : ℕ} (r : Fin n ↪ Fin n') (s : Fin m ↪ Fin n) :
    rename (Function.Embedding.prodMap r (Function.Embedding.refl (Fin m))) (minor K s) =
      minor K (s.trans r) := by
  unfold minor
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

private theorem rename_cutoff {n n' m q : ℕ} (r : Fin n ↪ Fin n')
    {f : Polys K n m} (hf : f ∈ cutoff K n m q) :
    rename (Function.Embedding.prodMap r (Function.Embedding.refl (Fin m))) f ∈
      cutoff K n' m q := by
  let t := Function.Embedding.prodMap r (Function.Embedding.refl (Fin m))
  apply show cutoff K n m q ≤ (cutoff K n' m q).comap (rename t).toRingHom from ?_
  · exact hf
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change rename t (minor K s) ∈ cutoff K n' m q
    rw [rename_minor]
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨s.trans r, rfl⟩)
  · intro a ha
    exact Ideal.mem_sup_right (rename_powerIdeal t ha)

private theorem squareIdeal_le_cutoff (n q : ℕ) :
    squareIdeal K n q ≤ cutoff K n n q := by
  apply sup_le
  · apply Ideal.span_le.mpr
    intro d hd
    rw [Set.mem_singleton_iff] at hd
    subst d
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨Function.Embedding.refl _, rfl⟩)
  · exact le_sup_right

private theorem cutoff_upper {n m q : ℕ} (hnm : m ≤ n) (hm : 0 < m) (hq : 0 < q)
    (a : Exponents n m) (ha : n*((m-1)*(q-1)) < degree a) :
    monomial a (1 : K) ∈ cutoff K n m q := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hnm with h | h
    · subst m
      apply squareIdeal_le_cutoff
      exact square_upper _ _ hq a ha
    · obtain ⟨i,hi⟩ := exists_large_remainder (by omega : 0 < n) (rowDegree a) (sum_rows a) ha
      let r : Fin n ↪ Fin (n+1) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
      let s := Function.Embedding.refl (Fin m)
      let t := Function.Embedding.prodMap r s
      let b := small r s a
      have he : degree b + rowDegree a i = degree a := degree_small_rows i a
      have hb : n*((m-1)*(q-1)) < degree b := by omega
      have hsub := rename_cutoff r (ih (by omega) b hb)
      change rename t (monomial b (1 : K)) ∈ cutoff K (n+1) m q at hsub
      rw [rename_monomial, ← Finsupp.embDomain_eq_mapDomain] at hsub
      have hle : b.embDomain t ≤ a := by
        intro k
        by_cases hk : k ∈ Set.range t
        · obtain ⟨l,rfl⟩ := hk
          rw [Finsupp.embDomain_apply_self]
          exact le_rfl
        · rw [Finsupp.embDomain_of_notMem_range _ _ _ hk]
          exact Nat.zero_le _
      have hh := Ideal.mul_mem_left (cutoff K (n+1) m q)
        (monomial (a - b.embDomain t) (1 : K)) hsub
      rwa [monomial_mul, one_mul, tsub_add_cancel_of_le hle] at hh

private theorem power_coeff_zero {n m q : ℕ} (f : Polys K n m)
    (hf : f ∈ powerIdeal K n m q) (a : Exponents n m) (ha : ∀ k, a k < q) :
    coeff a f = 0 := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  rw [← hc, coeff_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
  intro h
  exact (not_le_of_gt (ha k)) (Finsupp.single_le_iff.mp h)

private theorem cutoff_lower {n m q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    ∃ a : Exponents n m, degree a = n*((m-1)*(q-1)) ∧
      monomial a (1 : K) ∉ cutoff K n m q := by
  classical
  let j : Fin m := ⟨0,hm⟩
  let a : Exponents n m := Finsupp.equivFunOnFinite.symm
    (fun k : Variables n m => if k.2 = j then 0 else q-1)
  have ha (k : Variables n m) : a k = if k.2 = j then 0 else q-1 := rfl
  refine ⟨a,?_,?_⟩
  · rw [← sum_rows]
    have hh (i : Fin n) : rowDegree a i = (m-1)*(q-1) := by
      unfold rowDegree
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ha, if_pos rfl, add_zero]
      calc
        _ = ∑ _x ∈ Finset.univ.erase j, (q-1) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ha, if_neg (Finset.mem_erase.mp hk).1]
        _ = _ := by simp
    simp [hh]
  · let f : Polys K n m →ₐ[K] Polys K n m :=
      aeval (fun k : Variables n m => if k.2 = j then 0 else X k)
    have hvar (k : Variables n m) : f (X k) = if k.2 = j then 0 else X k := by
      simp [f]
    have hf : cutoff K n m q ≤ (powerIdeal K n m q).comap f.toRingHom := by
      apply sup_le
      · apply Ideal.span_le.mpr
        rintro _ ⟨r,rfl⟩
        change f (minor K r) ∈ powerIdeal K n m q
        unfold minor
        rw [AlgHom.map_det]
        rw [Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simp [hvar])]
        exact Ideal.zero_mem _
      · apply Ideal.span_le.mpr
        rintro _ ⟨k,rfl⟩
        change f ((X k : Polys K n m)^q) ∈ powerIdeal K n m q
        rw [map_pow, hvar]
        split_ifs
        · simp [zero_pow (Nat.ne_of_gt hq)]
        · exact Ideal.subset_span ⟨k,rfl⟩
    intro hc
    have hh : f (monomial a (1 : K)) ∈ powerIdeal K n m q := hf hc
    have hid : f (monomial a (1 : K)) = monomial a 1 := by
      rw [← prod_X_pow_eq_monomial]
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro k _
      rw [map_pow, hvar, ha]
      split_ifs <;> simp
    rw [hid] at hh
    have hc' := power_coeff_zero _ hh a (fun k => by rw [ha]; split_ifs <;> omega)
    simp [coeff_monomial] at hc'

private theorem diagonalNu_eq (K : Type*) [Field K] {n m q : ℕ}
    (hnm : m ≤ n) (hm : 0 < m) (hq : 0 < q) :
    diagonalNu K n m q = n*((m-1)*(q-1)) := by
  have hb : ∀ d ∈ {d : ℕ | ∃ a : Exponents n m, degree a = d ∧
        monomial a (1 : K) ∉ cutoff K n m q}, d ≤ n*((m-1)*(q-1)) := by
    intro d hd
    obtain ⟨a, rfl, ha⟩ := hd
    exact le_of_not_gt (fun hh => ha (cutoff_upper hnm hm hq a hh))
  have hm' := cutoff_lower (K := K) (n := n) hm hq
  unfold diagonalNu
  exact le_antisymm (csSup_le ⟨_,hm'⟩ hb) (le_csSup ⟨_,hb⟩ hm')

end OMA.S_arxiv_2309_17376

open OMA.S_arxiv_2309_17376

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_17376.main := by
  intro K _ p _ hp _ n m hm hnm
  let c : ℝ := (n : ℝ) * (m - 1 : ℕ)
  have hp0 : 0 < p := hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpow : Tendsto (fun e : ℕ => (p : ℝ)^e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp1
  have hlim : Tendsto (fun e : ℕ => c - c / (p : ℝ)^e) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub ((tendsto_const_nhds (x := c)).div_atTop hpow)
  convert hlim using 1
  funext e
  rw [diagonalNu_eq K hnm (by omega) (pow_pos hp0 _)]
  have hq : 1 ≤ p^e := by exact Nat.one_le_pow _ _ hp0
  push_cast [Nat.cast_sub hq]
  dsimp [c]
  field_simp

