import OMAStatements.S_mo_291467
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# Disproof of the "weak strong regularity lemma" (MathOverflow #291467)

We disprove `OMA.S_mo_291467.main` by taking the linear regularity function
`f α β = (α + β) / 12`. For any `δ ∈ (0, 1]` and sufficiently large `n`, we consider the
inhomogeneous random graph `G` on `Fin n` where each unordered pair `{u, v}` (`u < v`) is
included independently with probability `p(u, v) = (u + v) / (2n)`.

By an elementary finite-sum moment generating function (Hoeffding) bound and a union bound
over all `4^n` pairs of subsets `(X, Y)` of `Fin n`, there exists a graph `G` on `Fin n`
whose edge density `d_G(X, Y)` approximates the ideal graphon density
`d_ideal(X, Y) = (avg(X) + avg(Y)) / (2n)` within `2 * (δ / 100)` simultaneously for all
`X, Y` of size at least `(δ / 3) * n`.

On the other hand, for any subsets `A, B ⊆ Fin n` of size at least `δ n`, splitting `A` into
its bottom and top halves `A₁, A₂` of size `⌊|A| / 2⌋` (and similarly `B` into `B₁, B₂`)
forces `avg(A₂) - avg(A₁) ≥ |A| / 2` and `avg(B₂) - avg(B₁) ≥ |B| / 2`, hence
`d_ideal(A₂, B₂) - d_ideal(A₁, B₁) ≥ (|A| + |B|) / (4n)`. Thus
`d_G(A₂, B₂) - d_G(A₁, B₁) ≥ (23 / 100) * (α + β) > 2 * f α β`, so `(A, B)` cannot be
`f α β`-uniform.
-/

namespace OMA.P_mo_291467

open Finset

/-! ### 1. Elementary exponential / Hoeffding MGF bound -/

private lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.factorial_two,
    Nat.cast_ofNat, sq_abs] at h
  have h1 : Real.exp u - (1 + u) ≤ u ^ 2 * ((2 + 1 : ℕ) / (2 * 2 : ℝ)) :=
    (abs_le.mp h).2
  have hsq : 0 ≤ u ^ 2 := sq_nonneg u
  norm_num at h1
  linarith

private lemma bernoulli_mgf_bound {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : |s| ≤ 1) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p) ≤ Real.exp (s ^ 2) := by
  have h1 : |s * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - p by linarith)]
    nlinarith [abs_nonneg s]
  have h2 : |-s * p| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg s]
  have he1 := exp_le_one_add_add_sq h1
  have he2 := exp_le_one_add_add_sq h2
  have hcomb :
      p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-s * p) ≤
        p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2) +
          (1 - p) * (1 + (-s * p) + (-s * p) ^ 2) :=
    add_le_add (mul_le_mul_of_nonneg_left he1 hp0) (mul_le_mul_of_nonneg_left he2 (by linarith))
  have halg :
      p * (1 + s * (1 - p) + (s * (1 - p)) ^ 2) +
          (1 - p) * (1 + (-s * p) + (-s * p) ^ 2) =
        1 + s ^ 2 * (p * (1 - p)) := by
    ring
  have hpq : p * (1 - p) ≤ 1 := by nlinarith
  have h3 : 1 + s ^ 2 * (p * (1 - p)) ≤ 1 + s ^ 2 := by
    nlinarith [sq_nonneg s]
  have h4 : 1 + s ^ 2 ≤ Real.exp (s ^ 2) := by
    linarith [Real.add_one_le_exp (s ^ 2)]
  linarith

/-! ### 2. Finite product probability space of inhomogeneous random graphs -/

/-- Ordered pairs `(u, v)` in `Fin n` with `u < v`. -/
private abbrev EdgeIdx (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- The simple graph on `Fin n` associated to a Boolean assignment on `EdgeIdx n`. -/
private def graphOf {n : ℕ} (ω : EdgeIdx n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h : u < v then ω ⟨(u, v), h⟩ = true
    else if h' : v < u then ω ⟨(v, u), h'⟩ = true
    else False
  symm := ⟨fun u v h => by
    by_cases huv : u < v
    · have hvu : ¬ v < u := not_lt_of_gt huv
      simp only [huv, ↓reduceDIte] at h
      simp only [hvu, ↓reduceDIte, huv]
      exact h
    · by_cases hvu : v < u
      · simp only [huv, ↓reduceDIte, hvu] at h
        simp only [hvu, ↓reduceDIte]
        exact h
      · simp only [huv, ↓reduceDIte, hvu] at h⟩
  loopless := ⟨fun u h => by simp at h⟩

private instance instDecidableRelGraphOf {n : ℕ} (ω : EdgeIdx n → Bool) :
    DecidableRel (graphOf ω).Adj := fun u v => by
  unfold graphOf
  dsimp only
  infer_instance

/-- Target edge probability `p(u, v) = (u + v) / (2n)`. -/
private noncomputable def edgeProb (n : ℕ) (e : EdgeIdx n) : ℝ :=
  ((e.1.1.val : ℝ) + (e.1.2.val : ℝ)) / (2 * (n : ℝ))

private lemma edgeProb_nonneg (n : ℕ) (e : EdgeIdx n) : 0 ≤ edgeProb n e := by
  unfold edgeProb
  positivity

private lemma edgeProb_le_one (n : ℕ) (e : EdgeIdx n) : edgeProb n e ≤ 1 := by
  unfold edgeProb
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le _ |>.trans_lt e.1.1.isLt)
  have h1 : (e.1.1.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast e.1.1.isLt.le
  have h2 : (e.1.2.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast e.1.2.isLt.le
  rw [div_le_one (by positivity)]
  linarith

/-- Single-edge probability weight. -/
private noncomputable def edgeWeight (n : ℕ) (e : EdgeIdx n) (b : Bool) : ℝ :=
  if b then edgeProb n e else 1 - edgeProb n e

private lemma edgeWeight_nonneg (n : ℕ) (e : EdgeIdx n) (b : Bool) :
    0 ≤ edgeWeight n e b := by
  unfold edgeWeight
  split_ifs
  · exact edgeProb_nonneg n e
  · linarith [edgeProb_le_one n e]

/-- Probability weight of a graph `ω : EdgeIdx n → Bool`. -/
private noncomputable def graphWeight {n : ℕ} (ω : EdgeIdx n → Bool) : ℝ :=
  ∏ e : EdgeIdx n, edgeWeight n e (ω e)

private lemma graphWeight_nonneg {n : ℕ} (ω : EdgeIdx n → Bool) :
    0 ≤ graphWeight ω :=
  Finset.prod_nonneg fun e _ => edgeWeight_nonneg n e (ω e)

private lemma sum_graphWeight (n : ℕ) :
    ∑ ω : EdgeIdx n → Bool, graphWeight ω = 1 := by
  unfold graphWeight
  rw [← Fintype.prod_sum (fun e b => edgeWeight n e b)]
  apply Finset.prod_eq_one
  intro e _
  simp [edgeWeight]

/-- Centered indicator of edge `e` in `ω`. -/
private noncomputable def centeredInd {n : ℕ} (e : EdgeIdx n) (b : Bool) : ℝ :=
  (if b then (1 : ℝ) else 0) - edgeProb n e

/-- Moment generating function bound for any linear combination of centered edge indicators. -/
private lemma mgf_bound {n : ℕ} (c : EdgeIdx n → ℝ) (t : ℝ)
    (htc : ∀ e : EdgeIdx n, |t * c e| ≤ 1) :
    ∑ ω : EdgeIdx n → Bool,
      graphWeight ω * Real.exp (t * ∑ e : EdgeIdx n, c e * centeredInd e (ω e)) ≤
      Real.exp (∑ e : EdgeIdx n, (t * c e) ^ 2) := by
  have hrewrite :
      ∀ ω : EdgeIdx n → Bool,
        graphWeight ω * Real.exp (t * ∑ e : EdgeIdx n, c e * centeredInd e (ω e)) =
          ∏ e : EdgeIdx n,
            edgeWeight n e (ω e) * Real.exp (t * c e * centeredInd e (ω e)) := by
    intro ω
    unfold graphWeight
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    ring_nf
  simp_rw [hrewrite]
  rw [← Fintype.prod_sum (fun e b => edgeWeight n e b * Real.exp (t * c e * centeredInd e b))]
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun e _ => ?_) (fun e _ => ?_)
  · exact Finset.sum_nonneg fun b _ => mul_nonneg (edgeWeight_nonneg n e b) (Real.exp_nonneg _)
  · simp only [Fintype.sum_bool, edgeWeight, centeredInd, ↓reduceIte, Bool.false_eq_true]
    have hcalc1 : t * c e * (1 - edgeProb n e) = (t * c e) * (1 - edgeProb n e) := rfl
    have hcalc2 : t * c e * (0 - edgeProb n e) = -(t * c e) * edgeProb n e := by ring
    rw [hcalc1, hcalc2]
    exact bernoulli_mgf_bound (edgeProb_nonneg n e) (edgeProb_le_one n e) (htc e)

/-! ### 3. Edge count, expectation, and tail bound for a fixed pair `(X, Y)` -/

/-- Multiplicity of unordered edge `e = (u, v)` (`u < v`) in `X × Y`. -/
private def pairCoeff {n : ℕ} (X Y : Finset (Fin n)) (e : EdgeIdx n) : ℝ :=
  (if e.1.1 ∈ X ∧ e.1.2 ∈ Y then (1 : ℝ) else 0) +
    (if e.1.2 ∈ X ∧ e.1.1 ∈ Y then (1 : ℝ) else 0)

private lemma pairCoeff_nonneg {n : ℕ} (X Y : Finset (Fin n)) (e : EdgeIdx n) :
    0 ≤ pairCoeff X Y e := by
  unfold pairCoeff
  split_ifs <;> norm_num

private lemma pairCoeff_le_two {n : ℕ} (X Y : Finset (Fin n)) (e : EdgeIdx n) :
    pairCoeff X Y e ≤ 2 := by
  unfold pairCoeff
  split_ifs <;> norm_num

private lemma pairCoeff_sq_le {n : ℕ} (X Y : Finset (Fin n)) (e : EdgeIdx n) :
    (pairCoeff X Y e) ^ 2 ≤ 2 * pairCoeff X Y e := by
  have h0 := pairCoeff_nonneg X Y e
  have h2 := pairCoeff_le_two X Y e
  nlinarith

/-- Universal identity converting a sum over unordered edges `EdgeIdx n` weighted by
`pairCoeff X Y` into a sum over distinct ordered pairs in `X ×ˢ Y`. -/
private lemma sum_pairCoeff_mul {n : ℕ} (X Y : Finset (Fin n)) (g : Fin n → Fin n → ℝ)
    (hg : ∀ u v, g u v = g v u) :
    ∑ e : EdgeIdx n, pairCoeff X Y e * g e.1.1 e.1.2 =
      ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 ≠ p.2), g p.1 p.2 := by
  have hsplit :
      ∑ e : EdgeIdx n, pairCoeff X Y e * g e.1.1 e.1.2 =
        (∑ e : EdgeIdx n, (if e.1.1 ∈ X ∧ e.1.2 ∈ Y then g e.1.1 e.1.2 else 0)) +
        (∑ e : EdgeIdx n, (if e.1.2 ∈ X ∧ e.1.1 ∈ Y then g e.1.1 e.1.2 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold pairCoeff
    split_ifs <;> ring
  rw [hsplit]
  have hS1 :
      ∑ e : EdgeIdx n, (if e.1.1 ∈ X ∧ e.1.2 ∈ Y then g e.1.1 e.1.2 else 0) =
        ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 < p.2), g p.1 p.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (by simp) (fun p => if p.1 ∈ X ∧ p.2 ∈ Y then g p.1 p.2 else 0)]
    rw [Finset.sum_filter, Finset.sum_filter]
    trans ∑ p : Fin n × Fin n, if p ∈ X ×ˢ Y then if p.1 < p.2 then g p.1 p.2 else 0 else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hmem : p ∈ X ×ˢ Y
      · have hp' := Finset.mem_product.mp hmem
        simp only [hmem, hp'.1, hp'.2, and_self, ↓reduceIte]
      · have hnot : ¬ (p.1 ∈ X ∧ p.2 ∈ Y) := fun h => hmem (Finset.mem_product.mpr h)
        simp only [hmem, hnot, ↓reduceIte, ite_self]
    · rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hS2 :
      ∑ e : EdgeIdx n, (if e.1.2 ∈ X ∧ e.1.1 ∈ Y then g e.1.1 e.1.2 else 0) =
        ∑ p ∈ (X ×ˢ Y).filter (fun p => p.2 < p.1), g p.1 p.2 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (by simp) (fun p => if p.2 ∈ X ∧ p.1 ∈ Y then g p.1 p.2 else 0)]
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    trans ∑ p : Fin n × Fin n, if p ∈ X ×ˢ Y then if p.2 < p.1 then g p.1 p.2 else 0 else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      change (if p.2 < p.1 then if p.1 ∈ X ∧ p.2 ∈ Y then g p.2 p.1 else 0 else 0) =
        if p ∈ X ×ˢ Y then if p.2 < p.1 then g p.1 p.2 else 0 else 0
      by_cases hmem : p ∈ X ×ˢ Y
      · have hp' := Finset.mem_product.mp hmem
        simp only [hmem, hp'.1, hp'.2, and_self, ↓reduceIte, hg p.2 p.1]
      · have hnot : ¬ (p.1 ∈ X ∧ p.2 ∈ Y) := fun h => hmem (Finset.mem_product.mpr h)
        simp only [hmem, hnot, ↓reduceIte, ite_self]
    · rw [← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hS1, hS2, ← Finset.sum_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, ne_iff_lt_or_gt]
    tauto
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2

private lemma sum_pairCoeff_le {n : ℕ} (X Y : Finset (Fin n)) :
    ∑ e : EdgeIdx n, pairCoeff X Y e ≤ (X.card : ℝ) * (Y.card : ℝ) := by
  have h := sum_pairCoeff_mul X Y (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  have hle : ((X ×ˢ Y).filter (fun p => p.1 ≠ p.2)).card ≤ (X ×ˢ Y).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_product] at hle
  exact_mod_cast hle

private lemma interedges_card_eq {n : ℕ} (ω : EdgeIdx n → Bool) (X Y : Finset (Fin n)) :
    (((graphOf ω).interedges X Y).card : ℝ) =
      ∑ e : EdgeIdx n, pairCoeff X Y e * (if ω e then (1 : ℝ) else 0) := by
  have h := sum_pairCoeff_mul X Y (fun u v => if (graphOf ω).Adj u v then (1 : ℝ) else 0)
    (fun u v => by simp only [(graphOf ω).adj_comm])
  have h1 :
      ∑ e : EdgeIdx n, pairCoeff X Y e * (if ω e then (1 : ℝ) else 0) =
        ∑ e : EdgeIdx n, pairCoeff X Y e * (if (graphOf ω).Adj e.1.1 e.1.2 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have hadj : (graphOf ω).Adj e.1.1 e.1.2 ↔ ω e = true := by
      unfold graphOf
      simp [e.2]
    simp [hadj]
  rw [h1, h]
  have heq :
      (X ×ˢ Y).filter (fun p => (graphOf ω).Adj p.1 p.2) =
        ((X ×ˢ Y).filter (fun p => p.1 ≠ p.2)).filter (fun p => (graphOf ω).Adj p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (graphOf ω).ne_of_adj h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  unfold SimpleGraph.interedges Rel.interedges
  rw [heq, Finset.card_filter, Nat.cast_sum]
  simp

/-- Expected ordered edge count between `X` and `Y`. -/
private noncomputable def expectedEdges {n : ℕ} (X Y : Finset (Fin n)) : ℝ :=
  ∑ e : EdgeIdx n, pairCoeff X Y e * edgeProb n e

private lemma expectedEdges_eq {n : ℕ} (X Y : Finset (Fin n)) :
    expectedEdges X Y =
      ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 ≠ p.2),
        ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) := by
  unfold expectedEdges edgeProb
  exact sum_pairCoeff_mul X Y (fun u v => ((u.val : ℝ) + (v.val : ℝ)) / (2 * (n : ℝ)))
    (fun u v => by ring)

private lemma centered_sum_eq {n : ℕ} (ω : EdgeIdx n → Bool) (X Y : Finset (Fin n)) :
    ∑ e : EdgeIdx n, pairCoeff X Y e * centeredInd e (ω e) =
      (((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y := by
  rw [interedges_card_eq, expectedEdges, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold centeredInd
  ring

/-- Two-sided Hoeffding tail bound for a single pair `(X, Y)`. -/
private lemma pair_tail_bound {n : ℕ} (X Y : Finset (Fin n)) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
        η * ((X.card : ℝ) * (Y.card : ℝ)) <
          |(((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y|),
      graphWeight ω ≤
      2 * Real.exp (-(η ^ 2 / 8) * ((X.card : ℝ) * (Y.card : ℝ))) := by
  set M : ℝ := (X.card : ℝ) * (Y.card : ℝ)
  have hM0 : 0 ≤ M := by positivity
  have hsq_sum : ∑ e : EdgeIdx n, (pairCoeff X Y e) ^ 2 ≤ 2 * M := by
    calc ∑ e : EdgeIdx n, (pairCoeff X Y e) ^ 2
        ≤ ∑ e : EdgeIdx n, 2 * pairCoeff X Y e :=
          Finset.sum_le_sum fun e _ => pairCoeff_sq_le X Y e
      _ = 2 * ∑ e : EdgeIdx n, pairCoeff X Y e := by rw [← Finset.mul_sum]
      _ ≤ 2 * M := by linarith [sum_pairCoeff_le X Y]
  have one_sided :
      ∀ sgn : ℝ, |sgn| = 1 →
        ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
            η * M < sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
          graphWeight ω ≤ Real.exp (-(η ^ 2 / 8) * M) := by
    intro sgn hsgn
    set t : ℝ := sgn * (η / 4)
    have ht_abs : |t| = η / 4 := by
      rw [abs_mul, hsgn, one_mul, abs_of_pos (by positivity)]
    have htc : ∀ e : EdgeIdx n, |t * pairCoeff X Y e| ≤ 1 := by
      intro e
      rw [abs_mul, ht_abs, abs_of_nonneg (pairCoeff_nonneg X Y e)]
      have h2 := pairCoeff_le_two X Y e
      nlinarith
    have hmgf := mgf_bound (pairCoeff X Y) t htc
    have htsq : t ^ 2 = η ^ 2 / 16 := by
      have hsgn2 : sgn ^ 2 = 1 := by
        rw [← sq_abs, hsgn]; norm_num
      dsimp only [t]
      nlinarith
    have hexp_bound :
        ∑ e : EdgeIdx n, (t * pairCoeff X Y e) ^ 2 ≤ (η ^ 2 / 8) * M := by
      have hrewrite :
          ∑ e : EdgeIdx n, (t * pairCoeff X Y e) ^ 2 =
            t ^ 2 * ∑ e : EdgeIdx n, (pairCoeff X Y e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hrewrite, htsq]
      nlinarith
    have hmarkov :
        Real.exp ((η ^ 2 / 4) * M) *
          ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
            graphWeight ω ≤
          Real.exp ((η ^ 2 / 8) * M) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
            Real.exp ((η ^ 2 / 4) * M) * graphWeight ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
            graphWeight ω * Real.exp (t * ∑ e : EdgeIdx n, pairCoeff X Y e * centeredInd e (ω e)) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              rw [Finset.mem_filter] at hω
              rw [centered_sum_eq, mul_comm (Real.exp _)]
              refine mul_le_mul_of_nonneg_left ?_ (graphWeight_nonneg ω)
              apply Real.exp_le_exp.mpr
              have hmul :
                  t * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y) =
                    (η / 4) * (sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)) := by
                dsimp only [t]; ring
              rw [hmul]
              nlinarith [hω.2]
        _ ≤ ∑ ω : EdgeIdx n → Bool,
            graphWeight ω * Real.exp (t * ∑ e : EdgeIdx n, pairCoeff X Y e * centeredInd e (ω e)) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun ω =>
                mul_nonneg (graphWeight_nonneg ω) (Real.exp_nonneg _)
        _ ≤ Real.exp (∑ e : EdgeIdx n, (t * pairCoeff X Y e) ^ 2) := hmgf
        _ ≤ Real.exp ((η ^ 2 / 8) * M) := Real.exp_le_exp.mpr hexp_bound
    have hpos : 0 < Real.exp ((η ^ 2 / 4) * M) := Real.exp_pos _
    rw [← mul_le_mul_iff_right₀ hpos]
    calc Real.exp ((η ^ 2 / 4) * M) *
          ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < sgn * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
            graphWeight ω
        ≤ Real.exp ((η ^ 2 / 8) * M) := hmarkov
      _ = Real.exp ((η ^ 2 / 4) * M) * Real.exp (-(η ^ 2 / 8) * M) := by
          rw [← Real.exp_add]; congr 1; ring
  have hpos_tail := one_sided 1 (by norm_num)
  have hneg_tail := one_sided (-1) (by norm_num)
  have hsub :
      Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
        η * M < |(((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y|) ⊆
      Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
        η * M < 1 * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)) ∪
      Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
        η * M < (-1) * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h | h
    · left; linarith
    · right; linarith
  calc ∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
          η * M < |(((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y|),
        graphWeight ω
      ≤ ∑ ω ∈ (Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
          η * M < 1 * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)) ∪
        Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
          η * M < (-1) * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y))),
        graphWeight ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => graphWeight_nonneg ω
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
          η * M < 1 * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
          graphWeight ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
          η * M < (-1) * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
          graphWeight ω) := by
          have hu := Finset.sum_union_inter
            (s₁ := Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < 1 * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)))
            (s₂ := Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
              η * M < (-1) * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)))
            (f := graphWeight)
          have hnn : 0 ≤ ∑ ω ∈
              Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
                η * M < 1 * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)) ∩
              Finset.univ.filter (fun ω : EdgeIdx n → Bool =>
                η * M < (-1) * ((((graphOf ω).interedges X Y).card : ℝ) - expectedEdges X Y)),
              graphWeight ω :=
            Finset.sum_nonneg fun ω _ => graphWeight_nonneg ω
          linarith
    _ ≤ Real.exp (-(η ^ 2 / 8) * M) + Real.exp (-(η ^ 2 / 8) * M) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(η ^ 2 / 8) * M) := by ring

/-! ### 4. Ideal graphon density and existence of an approximating graph -/

/-- The ideal density `d_ideal(X, Y) = (avg(X) + avg(Y)) / (2n)`. -/
private noncomputable def idealDensity {n : ℕ} (X Y : Finset (Fin n)) : ℝ :=
  ((∑ u ∈ X, (u.val : ℝ)) / (X.card : ℝ) + (∑ v ∈ Y, (v.val : ℝ)) / (Y.card : ℝ)) / (2 * (n : ℝ))

private lemma sum_ideal_eq {n : ℕ} (X Y : Finset (Fin n))
    (hX : 0 < X.card) (hY : 0 < Y.card) :
    ∑ p ∈ X ×ˢ Y, ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) =
      ((X.card : ℝ) * (Y.card : ℝ)) * idealDensity X Y := by
  have hX' : (X.card : ℝ) ≠ 0 := by positivity
  have hY' : (Y.card : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_product]
  have h1 :
      ∑ u ∈ X, ∑ v ∈ Y, ((u.val : ℝ) + (v.val : ℝ)) / (2 * (n : ℝ)) =
        ((Y.card : ℝ) * ∑ u ∈ X, (u.val : ℝ) + (X.card : ℝ) * ∑ v ∈ Y, (v.val : ℝ)) /
          (2 * (n : ℝ)) := by
    simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  rw [h1]
  unfold idealDensity
  field_simp

private lemma expected_vs_ideal {n : ℕ} (hn : 0 < n) (X Y : Finset (Fin n))
    (hX : 0 < X.card) (hY : 0 < Y.card) :
    |expectedEdges X Y / ((X.card : ℝ) * (Y.card : ℝ)) - idealDensity X Y| ≤
      1 / (Y.card : ℝ) := by
  have hX' : 0 < (X.card : ℝ) := by positivity
  have hY' : 0 < (Y.card : ℝ) := by positivity
  have hXY : 0 < (X.card : ℝ) * (Y.card : ℝ) := by positivity
  have hdiff :
      ∑ p ∈ X ×ˢ Y, ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) - expectedEdges X Y =
        ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
          ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) := by
    rw [expectedEdges_eq]
    have hunion :
        X ×ˢ Y =
          (X ×ˢ Y).filter (fun p => p.1 ≠ p.2) ∪ (X ×ˢ Y).filter (fun p => p.1 = p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj :
        Disjoint ((X ×ˢ Y).filter (fun p => p.1 ≠ p.2))
          ((X ×ˢ Y).filter (fun p => p.1 = p.2)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h1 h2
    conv_lhs => arg 1; rw [hunion, Finset.sum_union hdisj]
    ring
  have hnonneg :
      0 ≤ ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
        ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) :=
    Finset.sum_nonneg fun p _ => by positivity
  have hle_card :
      ∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
        ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) ≤ (X.card : ℝ) := by
    have hterm :
        ∀ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
          ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ)) ≤ 1 := by
      intro p _
      have hn' : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (p.1.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast p.1.isLt.le
      have h2 : (p.2.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast p.2.isLt.le
      rw [div_le_one (by positivity)]
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
    have hcard : ((X ×ˢ Y).filter (fun p => p.1 = p.2)).card ≤ X.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact hp.1.1
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext hpq (by rw [← hp.2, ← hq.2, hpq])
    have hcardR : (((X ×ˢ Y).filter (fun p => p.1 = p.2)).card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hsub_eq :
      idealDensity X Y - expectedEdges X Y / ((X.card : ℝ) * (Y.card : ℝ)) =
        (∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
          ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ)) := by
    rw [← hdiff, sum_ideal_eq X Y hX hY]
    field_simp
  rw [abs_sub_comm, abs_of_nonneg (by rw [hsub_eq]; exact div_nonneg hnonneg hXY.le), hsub_eq]
  calc (∑ p ∈ (X ×ˢ Y).filter (fun p => p.1 = p.2),
          ((p.1.val : ℝ) + (p.2.val : ℝ)) / (2 * (n : ℝ))) / ((X.card : ℝ) * (Y.card : ℝ))
      ≤ (X.card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) :=
        div_le_div_of_nonneg_right hle_card hXY.le
    _ = 1 / (Y.card : ℝ) := by field_simp

/-- Existence of a deterministic graph `G` on `Fin n` approximating `idealDensity` on all
pairs `(X, Y)` of size at least `(δ / 3) * n`. -/
private lemma exists_good_graph {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : ℕ} (hn : (2160000 : ℝ) < δ ^ 4 * (n : ℝ)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      ∀ X Y : Finset (Fin n),
        (δ / 3) * (n : ℝ) ≤ (X.card : ℝ) →
        (δ / 3) * (n : ℝ) ≤ (Y.card : ℝ) →
        |(G.edgeDensity X Y : ℝ) - idealDensity X Y| ≤ 2 * (δ / 100) := by
  set η : ℝ := δ / 100
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  have hδ4_le1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hn_real : (2160000 : ℝ) < (n : ℝ) := by nlinarith
  have hn_pos : 0 < n := by
    by_contra h
    have h0 : n = 0 := by omega
    subst h0
    norm_num at hn_real
  have hδ2n : (300 : ℝ) ≤ δ ^ 2 * (n : ℝ) := by
    have hδ4_le2 : δ ^ 4 ≤ δ ^ 2 := by
      have : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg δ]
    nlinarith
  let largePairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter (fun p =>
      (δ / 3) * (n : ℝ) ≤ (p.1.card : ℝ) ∧ (δ / 3) * (n : ℝ) ≤ (p.2.card : ℝ))
  let badFor : Finset (Fin n) × Finset (Fin n) → Finset (EdgeIdx n → Bool) := fun p =>
    Finset.univ.filter (fun ω =>
      η * ((p.1.card : ℝ) * (p.2.card : ℝ)) <
        |(((graphOf ω).interedges p.1 p.2).card : ℝ) - expectedEdges p.1 p.2|)
  let allBad : Finset (EdgeIdx n → Bool) := largePairs.biUnion badFor
  have hbad_weight : ∑ ω ∈ allBad, graphWeight ω < 1 := by
    have h1 :
        ∑ ω ∈ allBad, graphWeight ω ≤
          ∑ p ∈ largePairs, ∑ ω ∈ badFor p, graphWeight ω := by
      dsimp only [allBad]
      induction largePairs using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := badFor a) (s₂ := s.biUnion badFor) (f := graphWeight)
        have hnn : 0 ≤ ∑ ω ∈ badFor a ∩ s.biUnion badFor, graphWeight ω :=
          Finset.sum_nonneg fun ω _ => graphWeight_nonneg ω
        linarith
    have h2 :
        ∑ p ∈ largePairs, ∑ ω ∈ badFor p, graphWeight ω ≤
          ∑ _p ∈ largePairs, 2 * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have htail := pair_tail_bound p.1 p.2 hη0 hη1
      refine htail.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hprod : ((δ / 3) * (n : ℝ)) * ((δ / 3) * (n : ℝ)) ≤ (p.1.card : ℝ) * (p.2.card : ℝ) :=
        mul_le_mul hp.2.1 hp.2.2 (by positivity) (by positivity)
      have heq : -(η ^ 2 / 8) * (((δ / 3) * (n : ℝ)) * ((δ / 3) * (n : ℝ))) =
          -(δ ^ 4 / 720000) * ((n : ℝ) ^ 2) := by
        dsimp only [η]; ring
      rw [← heq]
      nlinarith
    have hcard_large : (largePairs.card : ℝ) ≤ (4 : ℝ) ^ n := by
      have hle : largePairs.card ≤ Fintype.card (Finset (Fin n) × Finset (Fin n)) :=
        Finset.card_le_univ _
      have hcard_eq : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4 ^ n := by
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
        norm_num
      rw [hcard_eq] at hle
      exact_mod_cast hle
    have h3 :
        ∑ _p ∈ largePairs, 2 * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) ≤
          2 * (4 : ℝ) ^ n * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hexp_pos : 0 ≤ Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) := Real.exp_nonneg _
      nlinarith
    have h4 : (2 : ℝ) * (4 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ (2 * n + 1) ≤ (Real.exp 1) ^ (2 * n + 1) :=
        pow_le_pow_left₀ (by norm_num) h2e (2 * n + 1)
      have h24 : (2 : ℝ) * (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n + 1) := by
        rw [pow_succ', pow_mul]
        norm_num
      rw [h24]
      calc (2 : ℝ) ^ (2 * n + 1)
          ≤ (Real.exp 1) ^ (2 * n + 1) := hpow
        _ = Real.exp ((2 * n + 1 : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (3 * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          push_cast
          linarith
    have h5 :
        Real.exp (3 * (n : ℝ)) * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) < 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      have hn' : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    calc ∑ ω ∈ allBad, graphWeight ω
        ≤ 2 * (4 : ℝ) ^ n * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) :=
          h1.trans (h2.trans h3)
      _ ≤ Real.exp (3 * (n : ℝ)) * Real.exp (-(δ ^ 4 / 720000) * ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ < 1 := h5
  have hexists : ∃ ω : EdgeIdx n → Bool, ω ∉ allBad := by
    by_contra hall
    push Not at hall
    have huniv : allBad = Finset.univ := by
      ext ω
      simp [hall ω]
    rw [huniv, sum_graphWeight] at hbad_weight
    linarith
  obtain ⟨ω, hω⟩ := hexists
  refine ⟨graphOf ω, inferInstance, ?_⟩
  intro X Y hX hY
  have hp_mem : (X, Y) ∈ largePairs := by
    simp only [largePairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hX, hY⟩
  have hnot_bad : ω ∉ badFor (X, Y) := fun h => hω (Finset.mem_biUnion.mpr ⟨(X, Y), hp_mem, h⟩)
  simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_bad
  have hXpos : 0 < (X.card : ℝ) := lt_of_lt_of_le (by positivity) hX
  have hYpos : 0 < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) hY
  have hXnat : 0 < X.card := by exact_mod_cast hXpos
  have hYnat : 0 < Y.card := by exact_mod_cast hYpos
  have hXYpos : 0 < (X.card : ℝ) * (Y.card : ℝ) := by positivity
  have hdens :
      ((graphOf ω).edgeDensity X Y : ℝ) =
        (((graphOf ω).interedges X Y).card : ℝ) / ((X.card : ℝ) * (Y.card : ℝ)) := by
    unfold SimpleGraph.edgeDensity Rel.edgeDensity
    push_cast
    rfl
  have hprob_err :
      |((graphOf ω).edgeDensity X Y : ℝ) - expectedEdges X Y / ((X.card : ℝ) * (Y.card : ℝ))| ≤ η := by
    rw [hdens, ← sub_div, abs_div, abs_of_pos hXYpos, div_le_iff₀ hXYpos]
    exact hnot_bad
  have hdiag_err :
      |expectedEdges X Y / ((X.card : ℝ) * (Y.card : ℝ)) - idealDensity X Y| ≤ η := by
    refine (expected_vs_ideal hn_pos X Y hXnat hYnat).trans ?_
    have hY_le : 1 / (Y.card : ℝ) ≤ 1 / ((δ / 3) * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hY
    refine hY_le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    dsimp only [η]
    nlinarith
  have htri := abs_sub_le ((graphOf ω).edgeDensity X Y : ℝ)
    (expectedEdges X Y / ((X.card : ℝ) * (Y.card : ℝ))) (idealDensity X Y)
  linarith

/-! ### 5. Splitting a subset of `Fin n` into bottom and top halves -/

private lemma strictMono_val_gap {m n : ℕ} (e : Fin m ↪o Fin n)
    {i j : Fin m} (hij : i.val ≤ j.val) :
    (e i).val + (j.val - i.val) ≤ (e j).val := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  induction k generalizing j with
  | zero =>
    have hij_eq : i = j := Fin.ext (by omega)
    subst hij_eq
    omega
  | succ k ih =>
    have hj_prev_lt : i.val + k < m := by omega
    have hj'_lt : (⟨i.val + k, hj_prev_lt⟩ : Fin m) < j := by
      show i.val + k < j.val
      omega
    have hstep : (e ⟨i.val + k, hj_prev_lt⟩).val < (e j).val := e.strictMono hj'_lt
    have hprev := ih (j := ⟨i.val + k, hj_prev_lt⟩)
      (show i.val ≤ (⟨i.val + k, hj_prev_lt⟩ : Fin m).val by dsimp; omega)
      (show (⟨i.val + k, hj_prev_lt⟩ : Fin m).val = i.val + k by rfl)
    change (e i).val + (i.val + k - i.val) ≤ (e ⟨i.val + k, hj_prev_lt⟩).val at hprev
    omega

/-- Any `A : Finset (Fin n)` with `|A| ≥ 2` contains subsets `A₁, A₂ ⊆ A` of size `|A| / 2`
whose average coordinates differ by at least `|A| / 2`. -/
private lemma exists_half_split {n : ℕ} (A : Finset (Fin n)) (hA : 2 ≤ A.card) :
    ∃ A₁ A₂ : Finset (Fin n),
      A₁ ⊆ A ∧ A₂ ⊆ A ∧
      A₁.card = A.card / 2 ∧ A₂.card = A.card / 2 ∧
      (A.card : ℝ) / 2 ≤
        (∑ u ∈ A₂, (u.val : ℝ)) / (A₂.card : ℝ) - (∑ u ∈ A₁, (u.val : ℝ)) / (A₁.card : ℝ) := by
  set m : ℕ := A.card
  set r : ℕ := m / 2
  have hr_pos : 0 < r := by omega
  have hrm : r ≤ m := Nat.div_le_self m 2
  let e : Fin m ↪o Fin n := A.orderEmbOfFin rfl
  let f₁ : Fin r ↪ Fin n :=
    ⟨fun k => e ⟨k.val, by omega⟩, fun k₁ k₂ h => by
      have h1 := e.injective h
      exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
  let f₂ : Fin r ↪ Fin n :=
    ⟨fun k => e ⟨m - r + k.val, by omega⟩, fun k₁ k₂ h => by
      have h1 := e.injective h
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact Fin.ext (by omega)⟩
  let A₁ : Finset (Fin n) := Finset.univ.map f₁
  let A₂ : Finset (Fin n) := Finset.univ.map f₂
  refine ⟨A₁, A₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨k, _, rfl⟩ := hu
    exact Finset.orderEmbOfFin_mem A rfl _
  · intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨k, _, rfl⟩ := hu
    exact Finset.orderEmbOfFin_mem A rfl _
  · simp [A₁]
  · simp [A₂]
  · have hc1 : A₁.card = r := by simp [A₁]
    have hc2 : A₂.card = r := by simp [A₂]
    rw [hc1, hc2, ← sub_div, le_div_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]
    rw [Finset.sum_map, Finset.sum_map, ← Finset.sum_sub_distrib]
    have hterm :
        ∀ k : Fin r, ((m : ℝ) / 2) ≤ ((f₂ k).val : ℝ) - ((f₁ k).val : ℝ) := by
      intro k
      have hgap := strictMono_val_gap e
        (i := ⟨k.val, by omega⟩) (j := ⟨m - r + k.val, by omega⟩) (by dsimp; omega)
      have hgapR :
          ((e ⟨k.val, by omega⟩).val : ℝ) + ((m - r : ℕ) : ℝ) ≤
            ((e ⟨m - r + k.val, by omega⟩).val : ℝ) := by
        have hnat : (e ⟨k.val, by omega⟩).val + (m - r) ≤ (e ⟨m - r + k.val, by omega⟩).val := by
          have : m - r + k.val - k.val = m - r := by omega
          simpa [this] using hgap
        exact_mod_cast hnat
      have hmr : (m : ℝ) / 2 ≤ ((m - r : ℕ) : ℝ) := by
        have hnat : m ≤ 2 * (m - r) := by omega
        have hR : (m : ℝ) ≤ 2 * ((m - r : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      change ((m : ℝ) / 2) ≤
        ((e ⟨m - r + k.val, by omega⟩).val : ℝ) - ((e ⟨k.val, by omega⟩).val : ℝ)
      linarith
    calc (m : ℝ) / 2 * (r : ℝ)
        = ∑ _k : Fin r, (m : ℝ) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k : Fin r, (((f₂ k).val : ℝ) - ((f₁ k).val : ℝ)) :=
          Finset.sum_le_sum fun k _ => hterm k

/-! ### 6. Main disproof -/

end OMA.P_mo_291467

open Finset OMA.P_mo_291467 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291467.main) := by
  intro hmain
  let f : ℝ → ℝ → ℝ := fun α β => (α + β) / 12
  have hf_pos : ∀ α β, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < f α β ∧ f α β < 1 := by
    intro α β hα0 hα1 hβ0 hβ1
    dsimp only [f]
    constructor <;> linarith
  have hf_mono : ∀ α₁ α₂ β₁ β₂, 0 < α₁ → α₁ ≤ α₂ → α₂ ≤ 1 →
      0 < β₁ → β₁ ≤ β₂ → β₂ ≤ 1 → f α₁ β₁ ≤ f α₂ β₂ := by
    intro α₁ α₂ β₁ β₂ _ hα _ _ hβ _
    dsimp only [f]
    linarith
  obtain ⟨δ, hδ0, N₀, hN₀⟩ := hmain f hf_pos hf_mono
  -- First observe `δ ≤ 1` using the empty graph on `max N₀ 1` vertices.
  have hδ1 : δ ≤ 1 := by
    let n₀ : ℕ := max N₀ 1
    have hn₀_ge : N₀ ≤ n₀ := le_max_left N₀ 1
    have hn₀_pos : 0 < (n₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
    obtain ⟨A, _, hA, _, _⟩ := hN₀ n₀ hn₀_ge (⊥ : SimpleGraph (Fin n₀))
    have hAle : (A.card : ℝ) ≤ (n₀ : ℝ) := by
      have := Finset.card_le_univ A
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  -- Choose `n` large enough for both `N₀ ≤ n` and the concentration threshold.
  let n : ℕ := max N₀ (Nat.ceil ((2160000 : ℝ) / δ ^ 4) + 1)
  have hn_ge : N₀ ≤ n := le_max_left _ _
  have hn_big : (2160000 : ℝ) < δ ^ 4 * (n : ℝ) := by
    have hceil : (2160000 : ℝ) / δ ^ 4 < (Nat.ceil ((2160000 : ℝ) / δ ^ 4) + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil ((2160000 : ℝ) / δ ^ 4)]
    have hle : ((Nat.ceil ((2160000 : ℝ) / δ ^ 4) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (le_max_right N₀ (Nat.ceil ((2160000 : ℝ) / δ ^ 4) + 1))
    have hlt : (2160000 : ℝ) / δ ^ 4 < (n : ℝ) := lt_of_lt_of_le hceil hle
    have hδ4 : 0 < δ ^ 4 := by positivity
    rwa [div_lt_iff₀ hδ4, mul_comm] at hlt
  have hδ4_le1 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hδn_ge2 : (2 : ℝ) ≤ δ * (n : ℝ) := by
    have hδ4_le_δ : δ ^ 4 ≤ δ := by
      have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      nlinarith
    nlinarith
  -- Obtain a deterministic graph `G` approximating `idealDensity`.
  obtain ⟨G, hdecG, hG⟩ := exists_good_graph hδ0 hδ1 hn_big
  obtain ⟨A, B, hA, hB, hunif⟩ := @hN₀ n hn_ge G hdecG
  have hA2 : 2 ≤ A.card := by
    have : (2 : ℝ) ≤ (A.card : ℝ) := by linarith
    exact_mod_cast this
  have hB2 : 2 ≤ B.card := by
    have : (2 : ℝ) ≤ (B.card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨A₁, A₂, hA₁sub, hA₂sub, hA₁card, hA₂card, hAgap⟩ := exists_half_split A hA2
  obtain ⟨B₁, B₂, hB₁sub, hB₂sub, hB₁card, hB₂card, hBgap⟩ := exists_half_split B hB2
  have hA_third : (A.card : ℝ) / 3 ≤ (A.card / 2 : ℕ) := by
    have hnat : A.card ≤ 3 * (A.card / 2) := by omega
    have hR : (A.card : ℝ) ≤ 3 * ((A.card / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hB_third : (B.card : ℝ) / 3 ≤ (B.card / 2 : ℕ) := by
    have hnat : B.card ≤ 3 * (B.card / 2) := by omega
    have hR : (B.card : ℝ) ≤ 3 * ((B.card / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  set α : ℝ := (A.card : ℝ) / (n : ℝ)
  set β : ℝ := (B.card : ℝ) / (n : ℝ)
  have hα_ge : δ ≤ α := by
    dsimp only [α]
    rwa [le_div_iff₀ hn_pos]
  have hβ_ge : δ ≤ β := by
    dsimp only [β]
    rwa [le_div_iff₀ hn_pos]
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hn_pos]
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one hn_pos]
    have := Finset.card_le_univ B
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hf_le : f α β ≤ 1 / 3 := by
    dsimp only [f]
    linarith
  have hA₁_size : (A.card : ℝ) * f α β ≤ (A₁.card : ℝ) := by
    rw [hA₁card]
    nlinarith
  have hA₂_size : (A.card : ℝ) * f α β ≤ (A₂.card : ℝ) := by
    rw [hA₂card]
    nlinarith
  have hB₁_size : (B.card : ℝ) * f α β ≤ (B₁.card : ℝ) := by
    rw [hB₁card]
    nlinarith
  have hB₂_size : (B.card : ℝ) * f α β ≤ (B₂.card : ℝ) := by
    rw [hB₂card]
    nlinarith
  have hu1 := hunif hA₁sub hB₁sub hA₁_size hB₁_size
  have hu2 := hunif hA₂sub hB₂sub hA₂_size hB₂_size
  have hA₁_large : (δ / 3) * (n : ℝ) ≤ (A₁.card : ℝ) := by rw [hA₁card]; linarith
  have hA₂_large : (δ / 3) * (n : ℝ) ≤ (A₂.card : ℝ) := by rw [hA₂card]; linarith
  have hB₁_large : (δ / 3) * (n : ℝ) ≤ (B₁.card : ℝ) := by rw [hB₁card]; linarith
  have hB₂_large : (δ / 3) * (n : ℝ) ≤ (B₂.card : ℝ) := by rw [hB₂card]; linarith
  have hG1 := hG A₁ B₁ hA₁_large hB₁_large
  have hG2 := hG A₂ B₂ hA₂_large hB₂_large
  have hideal_gap : (α + β) / 4 ≤ idealDensity A₂ B₂ - idealDensity A₁ B₁ := by
    unfold idealDensity
    have hcomb :
        (A.card : ℝ) / 2 + (B.card : ℝ) / 2 ≤
          ((∑ u ∈ A₂, (u.val : ℝ)) / (A₂.card : ℝ) + (∑ v ∈ B₂, (v.val : ℝ)) / (B₂.card : ℝ)) -
          ((∑ u ∈ A₁, (u.val : ℝ)) / (A₁.card : ℝ) + (∑ v ∈ B₁, (v.val : ℝ)) / (B₁.card : ℝ)) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    rw [sub_div] at hdiv
    have hlhs : ((A.card : ℝ) / 2 + (B.card : ℝ) / 2) / (2 * (n : ℝ)) = (α + β) / 4 := by
      dsimp only [α, β]
      field_simp
      ring
    linarith
  have hG1_ub : (G.edgeDensity A₁ B₁ : ℝ) ≤ idealDensity A₁ B₁ + 2 * (δ / 100) :=
    by linarith [(abs_sub_le_iff.mp hG1).1]
  have hG2_lb : idealDensity A₂ B₂ - 2 * (δ / 100) ≤ (G.edgeDensity A₂ B₂ : ℝ) :=
    by linarith [(abs_sub_le_iff.mp hG2).2]
  have hGgap : (α + β) / 4 - 4 * (δ / 100) ≤
      (G.edgeDensity A₂ B₂ : ℝ) - (G.edgeDensity A₁ B₁ : ℝ) := by
    linarith
  have hu_bound : (G.edgeDensity A₂ B₂ : ℝ) - (G.edgeDensity A₁ B₁ : ℝ) < 2 * f α β := by
    have h1 := (abs_sub_lt_iff.mp hu1).2
    have h2 := (abs_sub_lt_iff.mp hu2).1
    linarith
  dsimp only [f] at hu_bound
  linarith
