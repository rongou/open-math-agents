import OMAReductions.R_arxiv_2504_08938_R1_H3_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/561ea11a522d962ad19679fab5f6c94b5dfc4876/proofs/arxiv-2504.08938.lean (author @deetilya)
-- The merged root proof is copied below with its own header; lemmas the step does not use are left out,
-- and its final theorem is replaced by the step, which uses `R3.FPP.normalized_le`.
-- SPDX-License-Identifier: Apache-2.0
-- Upstream statement: @romechenko, commit 66113df997c16ee5a4275e8507fecff4224a55fa.
-- Proof adapted from lefttosolve2/open-math-agents PR #166284 by @yohann-bearzi, Apache-2.0.


/-
Extremal mixed differences of first passage times.

The edges of the box {-2n,...,2n}^d have weights a or b, 0 < a < b. For a set S of k grid edges the mixed difference of
the passage time between x and y is the sum over T, a subset of S, of (-1)^(k - |T|) f(T), where f(T) is the passage time
when the edges of T have weight b, the edges of S minus T have weight a, and the other edges are given by the environment.
Theorem: for d at least 3 and k at least 2 the largest value of (mixed difference)/(b - a) is C(k-2, floor((k-1)/2)),
and the smallest value is minus this number.

Upper bound (it holds for every connected graph).
1. Pivot (pivot). Give all edges of S the weight a and let z be the endpoint of an edge of S which is nearest to x, at
   distance rho; let e = zq be such an edge. The distance from x to z is rho for all choices T (reach): a nearly
   shortest walk cannot use an edge of S, since it would reach an endpoint of this edge before, at cost at least rho. For
   T inside S - e, with D the distance for T + e, one gets f(T) = min(D(x,y), rho + a + D(q,y)) by looking at the last
   use of e. Hence f(T+e) - f(T) = max(0, D(x,y) - (rho + a + D(q,y))), and this number is at most b - a. So it is the
   integral over s in (0, b - a) of the indicator of the event U_s : rho + a + s + D(q,y) < D(x,y).
2. Competition (comp, good_comp). For fixed s the event U_s says that of two sources, q with delay rho + a + s and x with
   delay 0, the first one reaches y earlier. Every restriction of U_s to a subcube (some edges of S - e are fixed, the
   set R of the other ones is not empty) is monotone in at least one coordinate: give the edges of R the weight a and
   take the endpoint z' of an edge e' of R which is reached first by one of the sources. If it is reached first by x
   (ties included), a walk from q through z' is never better than the walk from x through z'; so a higher weight of e'
   can only help q, and U_s is increasing in e'. Otherwise U_s is decreasing in e'.
3. Combinatorics (chain_bound). Call a family P of subsets of an m-set good if every restriction to a subcube of positive
   dimension is monotone (increasing or decreasing) in at least one coordinate. Let alt(P) be the sum of (-1)^|T| over T
   in P. Let P_0 contain P_1 contain ... contain P_(l-1), all good, m = n + 1. Then the absolute value of the sum of
   (-1)^i alt(P_i) is at most W(n,l), the number of n-step walks with steps +1 and -1 which start at l and stay positive.
   Proof by induction on n: P_0 is monotone in some coordinate j. Let P_i^0, P_i^1 be the restrictions to the two halves.
   If P_0 is increasing in j, the chains P_0^1, P_0^0, P_1^0, ..., P_(l-1)^0 and P_1^1, ..., P_(l-1)^1 are nested, and
   the sum is the difference of their alternating sums, hence at most W(n-1,l+1) + W(n-1,l-1). If P_0 is decreasing in j,
   exchange the halves. For l = 1 this gives |alt(P)| <= W(n,1) = C(n, floor(n/2)) (W_eq, W_one).
4. With m = k - 1 = n + 1 the mixed difference is at most (b - a) C(k-2, floor((k-2)/2)) in absolute value (upper), and
   this binomial coefficient equals C(k-2, floor((k-1)/2)).

Lower bound (square_dist, env_dist, value_pos, value_neg). Let N = k and c = floor((k-1)/2).
5. Consider the square with corners x = (0,0) and y = (N,N) in the plane of the first two coordinates. All edges have
   weight b, except the four sides, which have weight a; but the first c + 1 edges of the left side have weight b. The
   special edges lie on the bottom side (and possibly the first edge of the left side is special too). If A edges of the
   bottom side and B edges of the left side have weight b, the passage time is 2Na + (b-a) min(A,B). The two paths along
   the sides give the upper bound. The lower bound comes from the potential a(X + Y) + (b-a) min(m, max(g(X), h(Y))),
   where m = min(A,B), and g(X), h(Y) count the heavy edges of the bottom side up to X and of the left side up to Y: along
   every edge it grows by at most the weight of the edge.
6. If all k special edges are on the bottom side, f(T) = const + (b-a) min(|T|, c+1), and two differences give
   the mixed difference -(b-a) (-1)^(k-2-c) C(k-2,c). If k - 1 special edges are on the bottom side and one is the first
   edge of the left side, one gets +(b-a) (-1)^(k-2-c) C(k-2,c). So both extreme values are attained, for all 0 < a < b.

Reference for the problem: I. Matic, R. Radoicic, D. Stefanica, Fourier levels and almost sure bounds on higher-order
derivatives in first-passage percolation, arXiv:2504.08938, Conjecture 1.4 (Edge Perturbation Conjecture). The source
proves the cases k = 2, 3, 4, the bound 2^(k-2) for all k, and shows by explicit environments that the conjectured values
are attained. The bound of steps 1 to 4 for all k is the part that was open there.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace R3.FPP

open Finset

/-- Number of `n`-step walks from `l` that stay positive. -/
def W : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 0 => 0
  | n + 1, l + 1 => W n (l + 2) + W n l

/-- Closed form of `W`. -/
def V (n l : ℕ) : ℕ :=
  ∑ i ∈ range (n + 1), if n ≤ 2 * i + l ∧ 2 * i + 1 ≤ n + l then n.choose i else 0

lemma V_succ (n l : ℕ) : V (n + 1) (l + 1) = V n (l + 2) + V n l := by
  unfold V
  rw [sum_range_succ' _ (n + 1)]
  have h1 : ∀ i ∈ range (n + 1),
      (if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
        then (n + 1).choose (i + 1) else 0)
      = (if n ≤ 2 * i + l + 2 ∧ 2 * i + 1 ≤ n + l then n.choose i else 0)
        + (if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
            then n.choose (i + 1) else 0) := by
    intro i _
    rw [Nat.choose_succ_succ]
    by_cases h : n ≤ 2 * i + l + 2 ∧ 2 * i + 1 ≤ n + l
    · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), if_neg (by omega)]
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : (∑ i ∈ range (n + 1), if n + 1 ≤ 2 * (i + 1) + (l + 1) ∧ 2 * (i + 1) + 1 ≤ n + 1 + (l + 1)
            then n.choose (i + 1) else 0)
      + (if n + 1 ≤ 2 * 0 + (l + 1) ∧ 2 * 0 + 1 ≤ n + 1 + (l + 1) then (n + 1).choose 0 else 0)
      = ∑ i ∈ range (n + 1), if n + 1 ≤ 2 * i + (l + 1) ∧ 2 * i + 1 ≤ n + 1 + (l + 1)
            then n.choose i else 0 := by
    have := sum_range_succ' (fun i => if n + 1 ≤ 2 * i + (l + 1) ∧ 2 * i + 1 ≤ n + 1 + (l + 1)
            then n.choose i else 0) (n + 1)
    rw [Nat.choose_zero_right] at *
    rw [← this, sum_range_succ]
    simp
  rw [add_assoc, h2, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> omega

lemma W_eq (n : ℕ) : ∀ l, W n l = V n l := by
  induction n with
  | zero =>
    intro l
    cases l with
    | zero => simp [W, V]
    | succ l => simp [W, V]
  | succ n ih =>
    intro l
    cases l with
    | zero =>
      simp only [W, V]
      symm
      apply sum_eq_zero
      intro i _
      rw [if_neg (by omega)]
    | succ l => rw [V_succ, ← ih, ← ih, W]

lemma W_one (n : ℕ) : W n 1 = n.choose (n / 2) := by
  rw [W_eq, V, sum_eq_single (n / 2)]
  · rw [if_pos (by omega)]
  · intro i _ hi
    rw [if_neg (by omega)]
  · intro h
    exfalso
    apply h
    rw [mem_range]
    omega

/-! ### Alternating sums over a power set -/

section comb

variable {E : Type*} [DecidableEq E]

open Classical in
/-- Indicator of a predicate. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_false {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

/-- Signed sum of a set function over the subsets of `S`. -/
noncomputable def alt (S : Finset E) (f : Finset E → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * f T

lemma alt_insert {S : Finset E} {j : E} (hj : j ∉ S) (f : Finset E → ℝ) :
    alt (insert j S) f = alt S f - alt S (fun T => f (insert j T)) := by
  unfold alt
  rw [sum_powerset_insert hj, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro T hT
  have : j ∉ T := fun h => hj (mem_powerset.1 hT h)
  rw [card_insert_of_notMem this, pow_succ]
  ring

/-- Every restriction to a subcube is monotone in some coordinate. -/
def Good (S : Finset E) (P : Finset E → Prop) : Prop :=
  ∀ R ⊆ S, R.Nonempty → ∀ B ⊆ S, Disjoint B R → ∃ e ∈ R,
    (∀ T ⊆ R.erase e, P (B ∪ T) → P (insert e (B ∪ T))) ∨
    (∀ T ⊆ R.erase e, P (insert e (B ∪ T)) → P (B ∪ T))

lemma Good.del {S : Finset E} {P : Finset E → Prop} (h : Good S P) (j : E) :
    Good (S.erase j) P := by
  intro R hR hne B hB hd
  exact h R (hR.trans (erase_subset _ _)) hne B (hB.trans (erase_subset _ _)) hd

lemma Good.con {S : Finset E} {P : Finset E → Prop} (h : Good S P) {j : E} (hj : j ∈ S) :
    Good (S.erase j) (fun T => P (insert j T)) := by
  intro R hR hne B hB hd
  have hjR : j ∉ R := fun hh => (mem_erase.1 (hR hh)).1 rfl
  obtain ⟨e, he, hor⟩ := h R (hR.trans (erase_subset _ _)) hne (insert j B)
    (insert_subset hj (hB.trans (erase_subset _ _))) (by
      rw [disjoint_insert_left]; exact ⟨hjR, hd⟩)
  refine ⟨e, he, ?_⟩
  rcases hor with hor | hor
  · left
    intro T hT hP
    have := hor T hT (by rw [insert_union]; exact hP)
    rw [insert_union, insert_comm] at this
    exact this
  · right
    intro T hT hP
    have := hor T hT (by rw [insert_union, insert_comm]; exact hP)
    rw [insert_union] at this
    exact this

lemma alt_bits (l : ℕ) : ∀ (b : ℕ → Prop), (∀ i, b (i + 1) → b i) →
    0 ≤ ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) ∧ ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) ≤ 1 ∧
      (¬ b 0 → ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b i) = 0) := by
  induction l with
  | zero => intro b _; simp
  | succ l ih =>
    intro b hb
    obtain ⟨h0, h1, h2⟩ := ih (fun i => b (i + 1)) (fun i => hb (i + 1))
    have key : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * ind (b i)
        = ind (b 0) - ∑ i ∈ range l, (-1 : ℝ) ^ i * ind (b (i + 1)) := by
      rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
      simp only [pow_zero, one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [key]
    by_cases hb0 : b 0
    · rw [ind_true hb0]
      refine ⟨by linarith, by linarith, fun h => absurd hb0 h⟩
    · rw [ind_false hb0, h2 (fun h => hb0 (hb 0 h))]
      simp

/-- The main combinatorial estimate. -/
theorem chain_bound (n : ℕ) : ∀ (S : Finset E), S.card = n + 1 →
    ∀ (P : ℕ → Finset E → Prop), (∀ i, Good S (P i)) → (∀ i, ∀ T ⊆ S, P (i + 1) T → P i T) →
    ∀ l, |∑ i ∈ range l, (-1 : ℝ) ^ i * alt S (fun T => ind (P i T))| ≤ W n l := by
  induction n with
  | zero =>
    intro S hS P hG hN l
    obtain ⟨e, rfl⟩ := card_eq_one.1 hS
    cases l with
    | zero => simp
    | succ l =>
      have hval : ∀ i, alt {e} (fun T => ind (P i T)) = ind (P i ∅) - ind (P i {e}) := by
        intro i
        have := alt_insert (S := (∅ : Finset E)) (j := e) (by simp) (fun T => ind (P i T))
        simpa [alt] using this
      obtain ⟨a0, a1, _⟩ := alt_bits (l + 1) (fun i => P i ∅) (fun i => hN i ∅ (by simp))
      obtain ⟨b0, b1, _⟩ := alt_bits (l + 1) (fun i => P i {e}) (fun i => hN i {e} (by simp))
      simp only [hval, mul_sub, sum_sub_distrib]
      rw [abs_le]
      have : ((W 0 (l + 1) : ℕ) : ℝ) = 1 := by simp [W]
      rw [this]
      constructor <;> linarith
  | succ n ih =>
    intro S hS P hG hN l
    cases l with
    | zero => simp
    | succ l =>
      have hne : S.Nonempty := card_pos.1 (by omega)
      obtain ⟨j, hj, hor⟩ := hG 0 S (subset_refl S) hne ∅ (by simp) (by simp)
      have hcard : (S.erase j).card = n + 1 := by rw [card_erase_of_mem hj]; omega
      have hjn : j ∉ S.erase j := notMem_erase j S
      have hsplit : ∀ i, alt S (fun T => ind (P i T))
          = alt (S.erase j) (fun T => ind (P i T)) - alt (S.erase j) (fun T => ind (P i (insert j T))) := by
        intro i
        have := alt_insert hjn (fun T => ind (P i T))
        rwa [insert_erase hj] at this
      set X : ℕ → ℝ := fun i => alt (S.erase j) (fun T => ind (P i T)) with hX
      set Y : ℕ → ℝ := fun i => alt (S.erase j) (fun T => ind (P i (insert j T))) with hY
      have hins : ∀ T ⊆ S.erase j, insert j T ⊆ S := fun T hT =>
        insert_subset hj (hT.trans (erase_subset _ _))
      have hsub : ∀ T ⊆ S.erase j, T ⊆ S := fun T hT => hT.trans (erase_subset _ _)
      have alg : ∀ Z : ℕ → ℝ, ∀ z : ℝ, ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * (Nat.casesOn i z Z : ℝ)
          = z - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Z i := by
        intro Z z
        rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
        simp only [pow_zero, one_mul]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      have alg2 : ∀ Z : ℕ → ℝ, ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Z i
          = Z 0 - ∑ i ∈ range l, (-1 : ℝ) ^ i * Z (i + 1) := by
        intro Z
        rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
        simp only [pow_zero, one_mul]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      have htot : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * alt S (fun T => ind (P i T))
          = ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        rw [hsplit i, mul_sub]
      have hW : ((W (n + 1) (l + 1) : ℕ) : ℝ) = (W n (l + 2) : ℝ) + (W n l : ℝ) := by
        rw [W]; push_cast; ring
      simp only [empty_union] at hor
      rcases hor with hup | hdn
      · -- P 0 increases in the coordinate j
        have hA := ih (S.erase j) hcard
          (fun i => Nat.casesOn i (fun T => P 0 (insert j T)) (fun k => P k))
          (by
            intro i
            cases i with
            | zero => exact (hG 0).con hj
            | succ i => exact (hG i).del j)
          (by
            intro i T hT
            cases i with
            | zero => exact hup T hT
            | succ i => exact hN i T (hsub T hT))
          (l + 2)
        have hB := ih (S.erase j) hcard (fun i T => P (i + 1) (insert j T))
          (fun i => (hG (i + 1)).con hj)
          (fun i T hT => hN (i + 1) (insert j T) (hins T hT)) l
        have hA' : ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind
            ((Nat.casesOn i (fun T => P 0 (insert j T)) (fun k => P k) : Finset E → Prop) T))
            = Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i := by
          rw [← alg X (Y 0)]
          apply sum_congr rfl
          intro i _
          cases i with
          | zero => rfl
          | succ i => rfl
        rw [hA'] at hA
        have hB' : ∑ i ∈ range l, (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind (P (i + 1) (insert j T)))
            = Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
          rw [alg2 Y]; ring
        rw [hB'] at hB
        rw [htot, hW]
        have : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i
            = (Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i)
              - (Y 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith
      · have hA := ih (S.erase j) hcard
          (fun i => Nat.casesOn i (fun T => P 0 T) (fun k T => P k (insert j T)))
          (by
            intro i
            cases i with
            | zero => exact (hG 0).del j
            | succ i => exact (hG i).con hj)
          (by
            intro i T hT
            cases i with
            | zero => exact hdn T hT
            | succ i => exact hN i _ (hins T hT))
          (l + 2)
        have hB := ih (S.erase j) hcard (fun i T => P (i + 1) T)
          (fun i => (hG (i + 1)).del j)
          (fun i T hT => hN (i + 1) T (hsub T hT)) l
        have hA' : ∑ i ∈ range (l + 2), (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind
            ((Nat.casesOn i (fun T => P 0 T) (fun k T => P k (insert j T)) : Finset E → Prop) T))
            = X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i := by
          rw [← alg Y (X 0)]
          apply sum_congr rfl
          intro i _
          cases i with
          | zero => rfl
          | succ i => rfl
        rw [hA'] at hA
        have hB' : ∑ i ∈ range l, (-1 : ℝ) ^ i * alt (S.erase j) (fun T => ind (P (i + 1) T))
            = X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i := by
          rw [alg2 X]; ring
        rw [hB'] at hB
        rw [htot, hW]
        have : ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i
            = (X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * Y i)
              - (X 0 - ∑ i ∈ range (l + 1), (-1 : ℝ) ^ i * X i) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        linarith

/-- A good family has a small signed sum. -/
theorem good_bound {n : ℕ} {S : Finset E} (hS : S.card = n + 1) {P : Finset E → Prop} (hP : Good S P) :
    |alt S (fun T => ind (P T))| ≤ n.choose (n / 2) := by
  have h := chain_bound n S hS (fun i => Nat.casesOn i P (fun _ _ => False))
    (by
      intro i
      cases i with
      | zero => exact hP
      | succ i =>
        intro R hR hne B hB hd
        obtain ⟨e, he⟩ := hne
        exact ⟨e, he, Or.inl (fun T hT h => h)⟩)
    (by
      intro i T hT h
      cases i with
      | zero => exact h.elim
      | succ i => exact h.elim) 1
  rw [W_one] at h
  simpa using h

end comb

section dist

variable {V : Type*} {G : SimpleGraph V}

/-- Total weight of a walk. -/
noncomputable def cost (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ := (p.edges.map w).sum

/-- Distance for the edge weights `w`. -/
noncomputable def dd (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) : ℝ := ⨅ p : G.Walk u v, cost w p

lemma cost_nonneg {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) : 0 ≤ cost w p := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact hw e

lemma cost_append (w : Sym2 V → ℝ) {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    cost w (p.append q) = cost w p + cost w q := by
  simp [cost, SimpleGraph.Walk.edges_append]

lemma cost_cons (w : Sym2 V → ℝ) {u v z : V} (h : G.Adj u v) (q : G.Walk v z) :
    cost w (SimpleGraph.Walk.cons h q) = w s(u, v) + cost w q := by
  simp [cost]

lemma cost_mono {w w' : Sym2 V → ℝ} (hw : ∀ e, w e ≤ w' e) {u v : V} (p : G.Walk u v) :
    cost w p ≤ cost w' p := by
  unfold cost
  apply List.sum_le_sum
  intro e _
  exact hw e

lemma cost_congr {w w' : Sym2 V → ℝ} {u v : V} (p : G.Walk u v) (h : ∀ e ∈ p.edges, w e = w' e) :
    cost w p = cost w' p := by
  unfold cost
  rw [List.map_congr_left h]

lemma bdd {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u v : V) :
    BddBelow (Set.range fun p : G.Walk u v => cost w p) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact cost_nonneg hw p⟩

lemma dd_le {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) : dd G w u v ≤ cost w p :=
  ciInf_le (bdd hw u v) p

lemma le_dd (hG : G.Preconnected) {w : Sym2 V → ℝ} {u v : V} {r : ℝ} (h : ∀ p : G.Walk u v, r ≤ cost w p) :
    r ≤ dd G w u v := by
  have : Nonempty (G.Walk u v) := hG u v
  exact le_ciInf h

lemma exists_walk (hG : G.Preconnected) {w : Sym2 V → ℝ} {u v : V} {r : ℝ} (h : dd G w u v < r) :
    ∃ p : G.Walk u v, cost w p < r := by
  have : Nonempty (G.Walk u v) := hG u v
  exact exists_lt_of_ciInf_lt h

lemma dd_self {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) : dd G w u u ≤ 0 := by
  have := dd_le hw (SimpleGraph.Walk.nil : G.Walk u u)
  simpa [cost] using this

lemma dd_edge {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V} (h : G.Adj u v) :
    dd G w u v ≤ w s(u, v) := by
  have := dd_le hw (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
  simpa [cost] using this

lemma dd_tri (hG : G.Preconnected) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u v z : V) :
    dd G w u z ≤ dd G w u v + dd G w v z := by
  have : Nonempty (G.Walk u v) := hG u v
  have : Nonempty (G.Walk v z) := hG v z
  apply le_ciInf_add_ciInf
  intro p q
  rw [← cost_append]
  exact dd_le hw _

lemma dd_mono (hG : G.Preconnected) {w w' : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (h : ∀ e, w e ≤ w' e) (u v : V) :
    dd G w u v ≤ dd G w' u v :=
  le_dd hG (fun p => (dd_le hw p).trans (cost_mono h p))

/-- A walk through `z` is at least as long as the two distances. -/
lemma through {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    dd G w u z + dd G w z v ≤ cost w p := by
  classical
  conv_rhs => rw [← p.take_spec hz]
  rw [cost_append]
  exact add_le_add (dd_le hw _) (dd_le hw _)

lemma split_edge (hG : G.Preconnected) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {e : Sym2 V} {u v : V} (p : G.Walk u v)
    (he : e ∈ p.edges) : ∃ z ∈ e, dd G w u z + w e ≤ cost w p := by
  induction p with
  | nil => simp at he
  | @cons u u' v h p ih =>
    rw [cost_cons]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨u, Sym2.mem_mk_left u u', ?_⟩
      have h1 := dd_self (G := G) hw u
      have h2 := cost_nonneg hw p
      linarith
    · obtain ⟨z, hz, hle⟩ := ih he
      refine ⟨z, hz, ?_⟩
      have h1 := dd_tri hG hw u u' z
      have h2 := dd_edge hw h
      linarith

/-- Splitting at the last use of an edge. -/
lemma split_last (hG : G.Preconnected) {w w' : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (hw' : ∀ e, 0 ≤ w' e) {e : Sym2 V}
    (hag : ∀ f, f ≠ e → w f = w' f) {u v : V} (p : G.Walk u v)
    (he : e ∈ p.edges) : ∃ z z', e = s(z, z') ∧ dd G w u z + w e + dd G w' z' v ≤ cost w p := by
  induction p with
  | nil => simp at he
  | @cons u u' v h p ih =>
    rw [cost_cons]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    by_cases hp : e ∈ p.edges
    · obtain ⟨z, z', hz, hle⟩ := ih hp
      refine ⟨z, z', hz, ?_⟩
      have h1 := dd_tri hG hw u u' z
      have h2 := dd_edge hw h
      linarith
    · rcases he with rfl | he
      · refine ⟨u, u', rfl, ?_⟩
        have h1 := dd_self (G := G) hw u
        have h2 : cost w p = cost w' p :=
          cost_congr p (fun f hf => hag f (fun h => hp (h ▸ hf)))
        have h3 := dd_le hw' p
        linarith
      · exact absurd he hp

variable [DecidableEq V]

/-- Weights: `b` on `T`, `a` on the rest of `S`, and `w0` elsewhere. -/
noncomputable def wt (S T : Finset (Sym2 V)) (w0 : Sym2 V → ℝ) (a b : ℝ) : Sym2 V → ℝ :=
  fun e => if e ∈ S then (if e ∈ T then b else a) else w0 e

lemma wt_nonneg {S T : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) (e : Sym2 V) : 0 ≤ wt S T w0 a b e := by
  unfold wt
  split_ifs
  · linarith
  · linarith
  · exact h0 e

lemma wt_mono {S T T' : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : T ⊆ T') (e : Sym2 V) : wt S T w0 a b e ≤ wt S T' w0 a b e := by
  unfold wt
  split_ifs with h1 h2 h3 h3
  · exact le_rfl
  · exact absurd (h h2) h3
  · exact hab
  · exact le_rfl
  · exact le_rfl

lemma wt_insert {S T : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} {e f : Sym2 V} (h : f ≠ e) :
    wt S T w0 a b f = wt S (insert e T) w0 a b f := by
  unfold wt
  simp [h]

/-- The minimal reaching cost does not depend on the weights of the special edges. -/
lemma reach (hG : G.Preconnected) {S : Finset (Sym2 V)} {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) {x z : V} {c ρ : ℝ} (h1 : c + dd G (wt S ∅ w0 a b) x z ≤ ρ)
    (h2 : ∀ e ∈ S, ∀ u ∈ e, ρ ≤ c + dd G (wt S ∅ w0 a b) x u) (T : Finset (Sym2 V)) :
    c + dd G (wt S T w0 a b) x z ≤ ρ := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, hp⟩ := exists_walk hG (w := wt S ∅ w0 a b) (u := x) (v := z)
    (r := dd G (wt S ∅ w0 a b) x z + min ε a) (by have := lt_min hε ha; linarith)
  have havoid : ∀ e ∈ p.edges, e ∉ S := by
    intro e he heS
    obtain ⟨u, hu, hle⟩ := split_edge hG (hn ∅) p he
    have hwe : wt S ∅ w0 a b e = a := by simp [wt, heS]
    have := h2 e heS u hu
    have := min_le_right ε a
    rw [hwe] at hle
    linarith
  have hc : cost (wt S T w0 a b) p = cost (wt S ∅ w0 a b) p := by
    apply cost_congr
    intro e he
    simp [wt, havoid e he]
  have h3 := dd_le (hn T) p
  have := min_le_left ε a
  linarith

/-- Competition of two sources: the outcome is monotone in the special edge which is reached first. -/
lemma comp (hG : G.Preconnected) {S : Finset (Sym2 V)} (hS : S.Nonempty) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e)
    (ha : 0 < a) (hab : a ≤ b) (x q y : V) (c : ℝ) : ∃ e ∈ S,
    (∀ T ⊆ S.erase e, c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y →
      c + dd G (wt S (insert e T) w0 a b) q y < dd G (wt S (insert e T) w0 a b) x y) ∨
    (∀ T ⊆ S.erase e, c + dd G (wt S (insert e T) w0 a b) q y < dd G (wt S (insert e T) w0 a b) x y →
      c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y) := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  set A : Finset V := S.biUnion (fun e => e.toFinset) with hA
  have hmemA : ∀ u, u ∈ A ↔ ∃ e ∈ S, u ∈ e := by
    intro u
    simp [hA]
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hS
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, (hmemA u).2 ⟨_, he, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨z, hzA, hzmin⟩ := exists_min_image A
    (fun u => min (dd G (wt S ∅ w0 a b) x u) (c + dd G (wt S ∅ w0 a b) q u)) hAne
  obtain ⟨e, heS, hze⟩ := (hmemA z).1 hzA
  have hmin : ∀ f ∈ S, ∀ u ∈ f, min (dd G (wt S ∅ w0 a b) x z) (c + dd G (wt S ∅ w0 a b) q z)
      ≤ min (dd G (wt S ∅ w0 a b) x u) (c + dd G (wt S ∅ w0 a b) q u) :=
    fun f hf u hu => hzmin u ((hmemA u).2 ⟨f, hf, hu⟩)
  have hvis : ∀ {u v : V} (p : G.Walk u v), e ∈ p.edges → z ∈ p.support := by
    intro u v p hp
    exact p.mem_support_of_mem_edges hp hze
  refine ⟨e, heS, ?_⟩
  rcases le_or_gt (dd G (wt S ∅ w0 a b) x z) (c + dd G (wt S ∅ w0 a b) q z) with hD | hC
  · left
    rw [min_eq_left hD] at hmin
    have hr : ∀ T, dd G (wt S T w0 a b) x z ≤ dd G (wt S ∅ w0 a b) x z := by
      intro T
      have := reach hG h0 ha hab (S := S) (x := x) (z := z) (c := 0) (ρ := dd G (wt S ∅ w0 a b) x z)
        (by simp) (fun f hf u hu => by
          have := (hmin f hf u hu).trans (min_le_left _ _); simpa using this) T
      simpa using this
    intro T hT hU
    obtain ⟨p, hp⟩ := exists_walk hG (w := wt S T w0 a b) (u := q) (v := y)
      (r := dd G (wt S T w0 a b) x y - c) (by linarith)
    by_cases hep : e ∈ p.edges
    · exfalso
      have h1 := through (hn T) p (hvis p hep)
      have h2 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) q z
      have h3 := dd_tri hG (hn T) x z y
      have h4 := hr T
      linarith
    · have h1 : cost (wt S T w0 a b) p = cost (wt S (insert e T) w0 a b) p :=
        cost_congr p (fun f hf => wt_insert (fun h => hep (h ▸ hf)))
      have h2 := dd_le (hn (insert e T)) p
      have h3 := dd_mono hG (hn T) (wt_mono (S := S) (w0 := w0) hab (subset_insert e T)) x y
      linarith
  · right
    rw [min_eq_right hC.le] at hmin
    have hr : ∀ T, c + dd G (wt S T w0 a b) q z ≤ c + dd G (wt S ∅ w0 a b) q z := by
      intro T
      exact reach hG h0 ha hab (S := S) (x := q) (z := z) (c := c) le_rfl
        (fun f hf u hu => (hmin f hf u hu).trans (min_le_right _ _)) T
    intro T hT hU
    set δ := dd G (wt S ∅ w0 a b) x z - (c + dd G (wt S ∅ w0 a b) q z) with hδ
    have hδ0 : 0 < δ := by linarith
    have hlow : min (dd G (wt S (insert e T) w0 a b) x y) (c + dd G (wt S T w0 a b) q y + δ)
        ≤ dd G (wt S T w0 a b) x y := by
      apply le_dd hG
      intro p
      by_cases hep : e ∈ p.edges
      · refine (min_le_right _ _).trans ?_
        have h1 := through (hn T) p (hvis p hep)
        have h2 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x z
        have h3 := dd_tri hG (hn T) q z y
        have h4 := hr T
        linarith
      · refine (min_le_left _ _).trans ?_
        have h1 : cost (wt S T w0 a b) p = cost (wt S (insert e T) w0 a b) p :=
          cost_congr p (fun f hf => wt_insert (fun h => hep (h ▸ hf)))
        rw [h1]
        exact dd_le (hn (insert e T)) p
    have h3 := dd_mono hG (hn T) (wt_mono (S := S) (w0 := w0) hab (subset_insert e T)) q y
    refine lt_of_lt_of_le (lt_min ?_ ?_) hlow
    · linarith
    · linarith

/-- The events of the competition form a good family. -/
lemma good_comp (hG : G.Preconnected) (S : Finset (Sym2 V)) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e)
    (ha : 0 < a) (hab : a ≤ b) (x q y : V) (c : ℝ) :
    Good S (fun T => c + dd G (wt S T w0 a b) q y < dd G (wt S T w0 a b) x y) := by
  intro R hR hne B hB hd
  have hw : ∀ T ⊆ R, wt S (B ∪ T) w0 a b = wt R T (wt S B w0 a b) a b := by
    intro T hT
    funext e
    unfold wt
    by_cases heR : e ∈ R
    · have heB : e ∉ B := fun h => (disjoint_left.1 hd h heR).elim
      simp [hR heR, heR, heB]
    · have heT : e ∉ T := fun h => heR (hT h)
      simp [heR, heT]
  obtain ⟨e, he, hor⟩ := comp hG hne (w0 := wt S B w0 a b) (wt_nonneg h0 ha hab) ha hab x q y c
  refine ⟨e, he, ?_⟩
  have hins : ∀ T ⊆ R.erase e, insert e T ⊆ R := fun T hT =>
    insert_subset he (hT.trans (erase_subset _ _))
  rcases hor with hor | hor
  · left
    intro T hT hP
    rw [← union_insert]
    rw [hw _ (hins T hT)]
    rw [hw _ (hT.trans (erase_subset _ _))] at hP
    exact hor T hT hP
  · right
    intro T hT hP
    rw [← union_insert] at hP
    rw [hw _ (hins T hT)] at hP
    rw [hw _ (hT.trans (erase_subset _ _))]
    exact hor T hT hP

/-- The pivot edge. -/
lemma pivot (hG : G.Preconnected) {S : Finset (Sym2 V)} (hS : S.Nonempty) (hSG : ∀ e ∈ S, e ∈ G.edgeSet) {w0 : Sym2 V → ℝ} {a b : ℝ}
    (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a) (hab : a ≤ b) (x y : V) : ∃ e ∈ S, ∃ (q : V) (ρ : ℝ),
    ∀ T ⊆ S.erase e, dd G (wt S (insert e T) w0 a b) x y - dd G (wt S T w0 a b) x y
        = max 0 (dd G (wt S (insert e T) w0 a b) x y - (ρ + a + dd G (wt S (insert e T) w0 a b) q y)) ∧
      dd G (wt S (insert e T) w0 a b) x y - (ρ + a + dd G (wt S (insert e T) w0 a b) q y) ≤ b - a := by
  have hn : ∀ T e, 0 ≤ wt S T w0 a b e := fun T e => wt_nonneg h0 ha hab e
  set A : Finset V := S.biUnion (fun e => e.toFinset) with hA
  have hmemA : ∀ u, u ∈ A ↔ ∃ e ∈ S, u ∈ e := by
    intro u
    simp [hA]
  have hAne : A.Nonempty := by
    obtain ⟨e, he⟩ := hS
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, (hmemA u).2 ⟨_, he, Sym2.mem_mk_left u v⟩⟩
  obtain ⟨z, hzA, hzmin⟩ := exists_min_image A (fun u => dd G (wt S ∅ w0 a b) x u) hAne
  obtain ⟨e, heS, hze⟩ := (hmemA z).1 hzA
  obtain ⟨q, rfl⟩ := Sym2.mem_iff_exists.1 hze
  have hadj : G.Adj z q := hSG _ heS
  have hmin : ∀ f ∈ S, ∀ u ∈ f, dd G (wt S ∅ w0 a b) x z ≤ dd G (wt S ∅ w0 a b) x u :=
    fun f hf u hu => hzmin u ((hmemA u).2 ⟨f, hf, hu⟩)
  have hr : ∀ T, dd G (wt S T w0 a b) x z = dd G (wt S ∅ w0 a b) x z := by
    intro T
    apply le_antisymm
    · have := reach hG h0 ha hab (S := S) (x := x) (z := z) (c := 0) (ρ := dd G (wt S ∅ w0 a b) x z)
        (by simp) (fun f hf u hu => by simpa using hmin f hf u hu) T
      simpa using this
    · exact dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x z
  refine ⟨s(z, q), heS, q, dd G (wt S ∅ w0 a b) x z, ?_⟩
  intro T hT
  set e : Sym2 V := s(z, q) with he
  have heT : e ∉ T := fun h => (mem_erase.1 (hT h)).1 rfl
  set w := wt S T w0 a b with hw
  set w' := wt S (insert e T) w0 a b with hw'
  have hww : ∀ f, w f ≤ w' f := wt_mono hab (subset_insert e T)
  have hag : ∀ f, f ≠ e → w f = w' f := fun f hf => wt_insert hf
  have hwe : w e = a := by simp [hw, wt, heS, heT]
  have hwe' : w' e = b := by simp [hw', wt, heS]
  have hα : dd G w x y ≤ dd G w' x y := dd_mono hG (hn T) hww x y
  have hβ : dd G w x y ≤ dd G (wt S ∅ w0 a b) x z + a + dd G w' q y := by
    have h1 := dd_tri hG (hn T) x z y
    have h2 := dd_tri hG (hn T) z q y
    have h3 : dd G w z q ≤ a := by
      have := dd_edge (hn T) hadj
      rw [← he] at this
      rwa [← hw, hwe] at this
    have h4 := dd_mono hG (hn T) hww q y
    have h5 := hr T
    linarith
  have hlow : min (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) ≤ dd G w x y := by
    apply le_dd hG
    intro p
    by_cases hep : e ∈ p.edges
    · obtain ⟨u, u', huu, hle⟩ := split_last hG (hn T) (hn (insert e T)) hag p hep
      rw [← hw, hwe, ← hw'] at hle
      rw [he, Sym2.eq_iff] at huu
      rcases huu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine (min_le_right _ _).trans ?_
        have := hr T
        linarith
      · refine (min_le_left _ _).trans ?_
        have h1 := dd_mono hG (hn ∅) (wt_mono (S := S) (w0 := w0) hab (empty_subset T)) x q
        have h2 := hmin _ heS q (Sym2.mem_mk_right _ _)
        have h3 := dd_tri hG (hn (insert e T)) x z y
        have h4 := hr (insert e T)
        linarith
    · refine (min_le_left _ _).trans ?_
      have h1 : cost w p = cost w' p := cost_congr p (fun f hf => hag f (fun h => hep (h ▸ hf)))
      rw [h1]
      exact dd_le (hn (insert e T)) p
  have heq : dd G w x y = min (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) :=
    le_antisymm (le_min hα hβ) hlow
  constructor
  · rw [heq]
    rcases le_total (dd G w' x y) (dd G (wt S ∅ w0 a b) x z + a + dd G w' q y) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  · have h1 := dd_tri hG (hn (insert e T)) x z y
    have h2 := dd_tri hG (hn (insert e T)) z q y
    have h3 : dd G w' z q ≤ b := by
      have := dd_edge (hn (insert e T)) hadj
      rw [← he] at this
      rwa [← hw', hwe'] at this
    have h4 := hr (insert e T)
    linarith

end dist

section integral

lemma alt_congr {E : Type*} [DecidableEq E] {S : Finset E} {f g : Finset E → ℝ} (h : ∀ T ⊆ S, f T = g T) :
    alt S f = alt S g :=
  sum_congr rfl (fun T hT => by rw [h T (mem_powerset.1 hT)])

lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

lemma ind_integrable (z u v : ℝ) : IntervalIntegrable (fun s => ind (s < z)) MeasureTheory.volume u v := by
  apply Antitone.intervalIntegrable
  intro s t hst
  by_cases ht : t < z
  · simp only [ind_true ht, ind_true (lt_of_le_of_lt hst ht), le_refl]
  · simp only [ind_false ht]
    by_cases hs : s < z
    · simp [ind_true hs]
    · simp [ind_false hs]

lemma integral_ind {z h : ℝ} (hh : 0 ≤ h) (hz : z ≤ h) : ∫ s in (0 : ℝ)..h, ind (s < z) = max 0 z := by
  rw [intervalIntegral.integral_of_le hh]
  have h1 : (fun s : ℝ => ind (s < z)) = (Set.Iio z).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases hs : s < z
    · rw [ind_true hs, Set.indicator_of_mem (by exact hs)]
    · rw [ind_false hs, Set.indicator_of_notMem (by exact hs)]
  rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Iio, MeasureTheory.setIntegral_const]
  have h2 : Set.Ioc (0 : ℝ) h ∩ Set.Iio z = Set.Ioo 0 z := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h3, _⟩, h4⟩
      exact ⟨h3, h4⟩
    · rintro ⟨h3, h4⟩
      exact ⟨⟨h3, by linarith⟩, h4⟩
  rw [h2, Real.volume_real_Ioo, sub_zero, smul_eq_mul, mul_one, max_comm]

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

/-- The upper bound for the mixed difference of a distance function. -/
theorem upper (hG : G.Preconnected) {n : ℕ} {S : Finset (Sym2 V)} (hS : S.card = n + 2)
    (hSG : ∀ e ∈ S, e ∈ G.edgeSet) {w0 : Sym2 V → ℝ} {a b : ℝ} (h0 : ∀ e, 0 ≤ w0 e) (ha : 0 < a)
    (hab : a ≤ b) (x y : V) :
    |∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * dd G (wt S T w0 a b) x y|
      ≤ (b - a) * (n.choose (n / 2) : ℕ) := by
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨e, heS, q, ρ, hp⟩ := pivot hG hne hSG h0 ha hab x y
  have heS' : e ∉ S.erase e := notMem_erase e S
  have hcard : (S.erase e).card = n + 1 := by rw [card_erase_of_mem heS]; omega
  set z : Finset (Sym2 V) → ℝ := fun T => dd G (wt S (insert e T) w0 a b) x y
    - (ρ + a + dd G (wt S (insert e T) w0 a b) q y) with hz
  have hsum : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * dd G (wt S T w0 a b) x y
      = (-1 : ℝ) ^ (n + 1) * alt (S.erase e) (fun T => max 0 (z T)) := by
    conv_lhs => rw [← insert_erase heS]
    rw [sum_powerset_insert heS', insert_erase heS, ← sum_add_distrib, alt, mul_sum]
    apply sum_congr rfl
    intro T hT
    have hTS := mem_powerset.1 hT
    have heT : e ∉ T := fun h => heS' (hTS h)
    have htc : T.card ≤ n + 1 := hcard ▸ card_le_card hTS
    rw [card_insert_of_notMem heT, hS, ← (hp T hTS).1]
    have e1 : n + 2 - T.card = (n + 1 - T.card) + 1 := by omega
    have e2 : n + 2 - (T.card + 1) = n + 1 - T.card := by omega
    have e3 : (-1 : ℝ) ^ (n + 1) * (-1) ^ T.card = (-1) ^ (n + 1 - T.card) := by
      have : n + 1 = (n + 1 - T.card) + T.card := by omega
      conv_lhs => rw [this, pow_add, mul_assoc, ← mul_pow]
      simp
    rw [e1, e2, pow_succ, ← mul_assoc, e3]
    ring
  have hh : 0 ≤ b - a := by linarith
  have hint : alt (S.erase e) (fun T => max 0 (z T))
      = ∫ s in (0 : ℝ)..(b - a), alt (S.erase e) (fun T => ind (s < z T)) := by
    unfold alt
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl
      intro T hT
      rw [intervalIntegral.integral_const_mul, integral_ind hh (hp T (mem_powerset.1 hT)).2]
    · intro T _
      exact (ind_integrable _ _ _).const_mul _
  set w1 : Sym2 V → ℝ := fun f => if f = e then b else w0 f with hw1
  have h1 : ∀ f, 0 ≤ w1 f := by
    intro f
    simp only [hw1]
    split_ifs
    · linarith
    · exact h0 f
  have hwt : ∀ T ⊆ S.erase e, wt S (insert e T) w0 a b = wt (S.erase e) T w1 a b := by
    intro T hT
    funext f
    unfold wt
    by_cases hf : f = e
    · subst hf
      simp [heS, hw1]
    · simp [hf, hw1]
  have hpt : ∀ s : ℝ, |alt (S.erase e) (fun T => ind (s < z T))| ≤ (n.choose (n / 2) : ℕ) := by
    intro s
    have hgood := good_comp hG (S.erase e) h1 ha hab x q y (ρ + a + s)
    have := good_bound hcard hgood
    rw [alt_congr (g := fun T => ind (ρ + a + s + dd G (wt (S.erase e) T w1 a b) q y
      < dd G (wt (S.erase e) T w1 a b) x y))]
    · exact this
    · intro T hT
      apply ind_congr
      simp only [hz]
      rw [hwt T hT]
      constructor <;> intro h <;> linarith
  rw [hsum, hint, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b - a)
    (f := fun s => alt (S.erase e) (fun T => ind (s < z T))) (C := (n.choose (n / 2) : ℕ))
    (fun s _ => by rw [Real.norm_eq_abs]; exact hpt s)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hh] at this
  linarith

end integral

abbrev Box (d n : ℕ) :=
  {x : Fin d → ℤ // ∀ i, (x i).natAbs ≤ 2 * n}

abbrev Edge (d n : ℕ) := Sym2 (Box d n)

def adjacent {d n : ℕ} (x y : Box d n) : Prop :=
  (∑ i : Fin d, (x.val i - y.val i).natAbs) = 1

def isGridEdge {d n : ℕ} (e : Edge d n) : Prop :=
  ∃ x y : Box d n, adjacent x y ∧ e = s(x, y)

noncomputable def passageTime {d n : ℕ} (a b : ℝ)
    (ω : Edge d n → Bool) (x y : Box d n) : ℝ :=
  sInf {t : ℝ | ∃ p : List (Box d n), p.head? = some x ∧ p.getLast? = some y ∧
    p.Nodup ∧ p.IsChain adjacent ∧
    t = ((p.zip p.tail).map fun uv => if ω (s(uv.1, uv.2)) then b else a).sum}

noncomputable def mixedDifference {d n : ℕ} (a b : ℝ)
    (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool) : ℝ := by
  classical
  exact ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y

def normalizedValues (d k : ℕ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x y : Box d n) (S : Finset (Edge d n)) (ω : Edge d n → Bool),
    0 < n ∧ x ≠ y ∧ S.card = k ∧ (∀ e ∈ S, isGridEdge e) ∧
      r = mixedDifference a b x y S ω / (b - a)}

lemma adjacent_symm {d n : ℕ} {x y : Box d n} (h : adjacent x y) : adjacent y x := by
  unfold adjacent at *
  rw [← h]
  apply sum_congr rfl
  intro i _
  omega

/-- The grid graph of the box. -/
def grid (d n : ℕ) : SimpleGraph (Box d n) where
  Adj := adjacent
  symm := ⟨fun _ _ h => adjacent_symm h⟩
  loopless := ⟨fun x h => by simp [adjacent] at h⟩

def origin (d n : ℕ) : Box d n := ⟨fun _ => 0, fun _ => by simp⟩

lemma reach_origin {d n : ℕ} (N : ℕ) : ∀ u : Box d n, (∑ i, (u.val i).natAbs) = N →
    (grid d n).Reachable u (origin d n) := by
  induction N with
  | zero =>
    intro u hu
    have : u = origin d n := by
      apply Subtype.ext
      funext i
      have := (sum_eq_zero_iff.1 hu) i (mem_univ i)
      simpa [origin] using this
    rw [this]
  | succ N ih =>
    intro u hu
    have hex : ∃ i, u.val i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at hu
    obtain ⟨i, hi⟩ := hex
    set z : ℤ := u.val i - (u.val i).sign with hz
    have hsgn : (u.val i).sign = 1 ∧ 0 < u.val i ∨ (u.val i).sign = -1 ∧ u.val i < 0 := by
      rcases lt_trichotomy (u.val i) 0 with h | h | h
      · right; exact ⟨Int.sign_eq_neg_one_of_neg h, h⟩
      · exact absurd h hi
      · left; exact ⟨Int.sign_eq_one_of_pos h, h⟩
    have hzb : z.natAbs + 1 = (u.val i).natAbs := by
      rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hz, h1] <;> omega
    have hzd : (u.val i - z).natAbs = 1 := by
      rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hz, h1] <;> omega
    let v : Box d n := ⟨Function.update u.val i z, by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have := u.2 j
        omega
      · rw [Function.update_of_ne hj]
        exact u.2 j⟩
    have hadj : adjacent u v := by
      unfold adjacent
      rw [sum_eq_single i]
      · simpa [v] using hzd
      · intro j _ hj
        simp [v, Function.update_of_ne hj]
      · intro h
        exact absurd (mem_univ i) h
    have hv : (∑ j, (v.val j).natAbs) = N := by
      have h1 := add_sum_erase univ (fun j => (u.val j).natAbs) (mem_univ i)
      have h2 := add_sum_erase univ (fun j => (v.val j).natAbs) (mem_univ i)
      have h3 : ∑ j ∈ univ.erase i, (v.val j).natAbs = ∑ j ∈ univ.erase i, (u.val j).natAbs := by
        apply sum_congr rfl
        intro j hj
        simp [v, Function.update_of_ne (ne_of_mem_erase hj)]
      have h4 : (v.val i).natAbs = z.natAbs := by simp [v]
      omega
    have : (grid d n).Adj u v := hadj
    exact this.reachable.trans (ih v hv)

lemma grid_preconnected (d n : ℕ) : (grid d n).Preconnected := fun u v =>
  (reach_origin _ u rfl).trans (reach_origin _ v rfl).symm

/-- Loop erasure. -/
lemma exists_path {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V}
    (p : G.Walk u v) : ∃ q : G.Walk u v, q.IsPath ∧ cost w q ≤ cost w p := by
  classical
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp, le_rfl⟩
  | @cons u u' v h p ih =>
    obtain ⟨q, hq, hle⟩ := ih
    rw [cost_cons]
    by_cases hu : u ∈ q.support
    · refine ⟨q.dropUntil u hu, hq.dropUntil hu, ?_⟩
      have h1 : cost w q = cost w (q.takeUntil u hu) + cost w (q.dropUntil u hu) := by
        conv_lhs => rw [← q.take_spec hu]
        rw [cost_append]
      have h2 := cost_nonneg hw (q.takeUntil u hu)
      have h3 := hw s(u, u')
      linarith
    · refine ⟨SimpleGraph.Walk.cons h q, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hq, hu⟩
      · rw [cost_cons]
        linarith

lemma cost_zip {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) :
    cost w p = ((p.support.zip p.support.tail).map fun uv => w s(uv.1, uv.2)).sum := by
  unfold cost
  rw [SimpleGraph.Walk.edges_eq_zipWith_support, List.map_zipWith, List.zip_eq_zipWith, List.map_zipWith]

lemma passageTime_eq {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n) :
    passageTime a b ω x y = dd (grid d n) (fun e => if ω e then b else a) x y := by
  have hw : ∀ e, 0 ≤ (fun e : Edge d n => if ω e then b else a) e := by
    intro e
    dsimp only
    split_ifs <;> linarith
  apply le_antisymm
  · apply le_dd (grid_preconnected d n)
    intro p
    obtain ⟨q, hq, hle⟩ := exists_path hw p
    refine le_trans (csInf_le ?_ ?_) hle
    · refine ⟨0, ?_⟩
      rintro t ⟨l, _, _, _, _, rfl⟩
      apply List.sum_nonneg
      intro z hz
      obtain ⟨uv, _, rfl⟩ := List.mem_map.1 hz
      exact hw s(uv.1, uv.2)
    · refine ⟨q.support, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← SimpleGraph.Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_eq_some_getLast q.support_ne_nil, SimpleGraph.Walk.getLast_support]
      · exact hq.support_nodup
      · exact q.isChain_adj_support
      · exact cost_zip _ q
  · apply le_csInf
    · obtain ⟨p⟩ := grid_preconnected d n x y
      obtain ⟨q, hq, _⟩ := exists_path hw p
      refine ⟨_, q.support, ?_, ?_, ?_, ?_, rfl⟩
      · rw [← SimpleGraph.Walk.cons_tail_support]
        rfl
      · rw [List.getLast?_eq_some_getLast q.support_ne_nil, SimpleGraph.Walk.getLast_support]
      · exact hq.support_nodup
      · exact q.isChain_adj_support
    · rintro t ⟨l, h1, h2, _, h4, rfl⟩
      cases l with
      | nil => simp at h1
      | cons u l =>
        have hu : u = x := by simpa using h1
        subst hu
        have hl : (u :: l).getLast (List.cons_ne_nil u l) = y := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u l)] at h2
          exact Option.some.inj h2
        subst hl
        have h4' : List.IsChain (grid d n).Adj (u :: l) := h4
        have h5 := dd_le hw (SimpleGraph.Walk.ofSupport (u :: l) (List.cons_ne_nil u l) h4')
        rw [cost_zip, SimpleGraph.Walk.support_ofSupport] at h5
        exact h5

lemma passageTime_wt {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n)
    (S T : Finset (Edge d n)) :
    passageTime a b (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y
      = dd (grid d n) (wt S T (fun e => if ω e then b else a) a b) x y := by
  rw [passageTime_eq ha hab]
  congr 1
  funext e
  unfold wt
  by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ T <;> simp [h1, h2]

lemma mixed_eq {d n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : Edge d n → Bool) (x y : Box d n)
    (S : Finset (Edge d n)) :
    mixedDifference a b x y S ω = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      dd (grid d n) (wt S T (fun e => if ω e then b else a) a b) x y := by
  unfold mixedDifference
  apply sum_congr rfl
  intro T _
  rw [← passageTime_wt ha hab]

/-- Upper bound for all normalized values. -/
theorem normalized_le {d k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) {r : ℝ}
    (hr : r ∈ normalizedValues d k a b) : |r| ≤ ((k - 2).choose ((k - 1) / 2) : ℕ) := by
  obtain ⟨n, x, y, S, ω, _, _, hcard, hS, rfl⟩ := hr
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [mixed_eq ha hab]
  have h := upper (grid_preconnected d n) hcard (w0 := fun e => if ω e then b else a) (a := a) (b := b)
    (by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := hS e he
      exact huv)
    (by intro e; split_ifs <;> linarith) ha hab.le x y
  have hba : 0 < b - a := by linarith
  rw [abs_div, abs_of_pos hba, div_le_iff₀ hba]
  have hc : (m + 2 - 2).choose ((m + 2 - 1) / 2) = m.choose (m / 2) := by
    have e1 : m + 2 - 2 = m := by omega
    have e2 : m + 2 - 1 = m + 1 := by omega
    rw [e1, e2]
    apply Nat.choose_symm_of_eq_add
    omega
  rw [hc]
  exact h.trans (le_of_eq (mul_comm _ _))

section square

variable {d N : ℕ}

/-- The lattice point `(i, j, 0, ..., 0)`. -/
def pt (d N : ℕ) (i j : ℕ) : Box d N :=
  ⟨fun t => if t.val = 0 then ((min i (2 * N) : ℕ) : ℤ)
    else if t.val = 1 then ((min j (2 * N) : ℕ) : ℤ) else 0, by
    intro t
    dsimp only
    split_ifs <;> omega⟩

/-- First coordinate. -/
def cX (hd : 2 ≤ d) (v : Box d N) : ℤ := v.val ⟨0, by omega⟩
/-- Second coordinate. -/
def cY (hd : 2 ≤ d) (v : Box d N) : ℤ := v.val ⟨1, by omega⟩

/-- The four sides of the square. -/
def eB (d N i : ℕ) : Edge d N := s(pt d N i 0, pt d N (i + 1) 0)
def eL (d N j : ℕ) : Edge d N := s(pt d N 0 j, pt d N 0 (j + 1))
def eR (d N j : ℕ) : Edge d N := s(pt d N N j, pt d N N (j + 1))
def eT (d N i : ℕ) : Edge d N := s(pt d N i N, pt d N (i + 1) N)

/-- Partial sums of a 0-1 sequence, as a function of an integer coordinate. -/
def part (N : ℕ) (α : ℕ → ℕ) (z : ℤ) : ℕ := ∑ i ∈ range (min z.toNat N), α i

end square

section comb2

variable {E : Type*} [DecidableEq E]

/-- Mixed difference of a set function. -/
noncomputable def mix (S : Finset E) (F : Finset E → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * F T

end comb2

section sides

variable {d N : ℕ}

/-- The first `m` edges of the bottom side. -/
def bset (d N m : ℕ) : Finset (Edge d N) := (range m).image (eB d N)

open Classical in
/-- The environment: all edges are heavy, except the sides of the square, where only the first `c + 1`
edges of the left side are heavy. -/
noncomputable def env (d N c : ℕ) : Edge d N → Bool := fun e =>
  decide (¬ ((∃ i < N, e = eB d N i) ∨ (∃ j < N, e = eR d N j) ∨ (∃ i < N, e = eT d N i) ∨
    (∃ j < N, c + 1 ≤ j ∧ e = eL d N j)))

end sides

end R3.FPP




/-- A list sum of two-valued terms: the base value per entry plus one per marked entry. -/
theorem R3.FPP.sum_map_ite_succ {α : Type*} (l : List α) (f : α → Bool) (a : ℝ) :
    (l.map fun x => if f x then a + 1 else a).sum = (l.length : ℝ) * a + ((l.filter f).length : ℝ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : f x <;> simp [hx, ih] <;> ring


/-- The box is finite. -/
theorem R3.FPP.box_finite (d n : ℕ) : Finite (R3.FPP.Box d n) := by
  refine Finite.of_injective (β := Fin d → Set.Icc (-(2 * n : ℤ)) (2 * n))
    (fun z i => ⟨z.val i, by
      have h1 : ((z.val i).natAbs : ℤ) ≤ 2 * n := by exact_mod_cast z.property i
      rw [← Int.abs_eq_natAbs] at h1
      exact abs_le.mp h1⟩) ?_
  intro u v huv
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun huv i)

/-- Passage times with weights `a` and `a+1` lie within `L*a` of the high-edge counts,
when every simple path has at most `L` vertices. -/
theorem R3.FPP.passage_close {α : Type*} (A B D : List α → Prop) (h : α × α → Bool) {a : ℝ}
    (ha : 0 ≤ a) (L : ℕ) (hL : ∀ p : List α, p.Nodup → p.length ≤ L) :
    |sInf {t : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        t = ((p.zip p.tail).map fun uv => if h uv then a + 1 else a).sum} -
      sInf {c : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        c = (((p.zip p.tail).filter h).length : ℝ)}| ≤ L * a := by
  have hg : ∀ p : List α, ((p.zip p.tail).map fun uv => if h uv then a + 1 else a).sum
      = ((p.zip p.tail).length : ℝ) * a + (((p.zip p.tail).filter h).length : ℝ) :=
    fun p => R3.FPP.sum_map_ite_succ _ _ _
  by_cases hne : ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p
  · obtain ⟨p0, h0⟩ := hne
    set G := {t : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        t = ((p.zip p.tail).map fun uv => if h uv then a + 1 else a).sum} with hG
    set F := {c : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        c = (((p.zip p.tail).filter h).length : ℝ)} with hF
    have hFne : F.Nonempty := ⟨_, p0, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, rfl⟩
    have hGne : G.Nonempty := ⟨_, p0, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, rfl⟩
    have hFb : BddBelow F := ⟨0, by
      rintro c ⟨p, -, -, -, -, rfl⟩
      positivity⟩
    have hGb : BddBelow G := ⟨0, by
      rintro c ⟨p, -, -, -, -, rfl⟩
      rw [hg]
      positivity⟩
    have h1 : sInf F ≤ sInf G := le_csInf hGne (by
      rintro c ⟨p, hA, hB, hC, hD, rfl⟩
      have h3 := csInf_le hFb ⟨p, hA, hB, hC, hD, rfl⟩
      rw [hg]
      have : 0 ≤ ((p.zip p.tail).length : ℝ) * a := by positivity
      linarith)
    have h2 : sInf G - L * a ≤ sInf F := le_csInf hFne (by
      rintro c ⟨p, hA, hB, hC, hD, rfl⟩
      have h3 := csInf_le hGb ⟨p, hA, hB, hC, hD, rfl⟩
      rw [hg] at h3
      have hlen : ((p.zip p.tail).length : ℝ) ≤ L := by
        have : (p.zip p.tail).length ≤ L := by
          rw [List.length_zip]
          exact (min_le_left _ _).trans (hL p hC)
        exact_mod_cast this
      have : ((p.zip p.tail).length : ℝ) * a ≤ L * a := mul_le_mul_of_nonneg_right hlen ha
      linarith)
    rw [abs_le]
    have : 0 ≤ (L : ℝ) * a := by positivity
    constructor <;> linarith
  · push_neg at hne
    have hG : {t : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        t = ((p.zip p.tail).map fun uv => if h uv then a + 1 else a).sum} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hA hB hC hD _
      exact hne p hA hB hC hD
    have hF : {c : ℝ | ∃ p : List α, A p ∧ B p ∧ p.Nodup ∧ D p ∧
        c = (((p.zip p.tail).filter h).length : ℝ)} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hA hB hC hD _
      exact hne p hA hB hC hD
    rw [hG, hF, Real.sInf_empty, sub_zero, abs_zero]
    positivity

/-- An alternating sum moves by at most `card * δ` when each term moves by at most `δ`. -/
theorem R3.FPP.alt_sum_close {ι : Type*} (U : Finset ι) (s u v : ι → ℝ)
    (hs : ∀ T ∈ U, |s T| ≤ 1) (δ C : ℝ) (huv : ∀ T ∈ U, |u T - v T| ≤ δ)
    (hv : |∑ T ∈ U, s T * v T| ≤ C) :
    |∑ T ∈ U, s T * u T| ≤ C + U.card * δ := by
  have h1 : |∑ T ∈ U, s T * u T - ∑ T ∈ U, s T * v T| ≤ U.card * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ δ ?_
    intro T hT
    rw [← mul_sub, abs_mul]
    have h2 := huv T hT
    have h3 := hs T hT
    have h4 := abs_nonneg (u T - v T)
    nlinarith
  have := abs_sub_abs_le_abs_sub (∑ T ∈ U, s T * u T) (∑ T ∈ U, s T * v T)
  linarith

/-- The step: the case of weights `0` and `1`. For `a > 0` the root bound `normalized_le`
holds for weights `a` and `a+1`; each passage time is within `L*a` of the high-edge count,
where `L` bounds the number of vertices of a simple path, and `a` can be taken arbitrarily small. -/
theorem OMA.solution : OMA.R_arxiv_2504_08938_R1_H3_R1.H1 := by
  classical
  intro d n k hd hn hk V near x y hxy S hcard hS ω
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ p : List (R3.FPP.Box d n), p.Nodup → p.length ≤ L := by
    haveI : Finite (R3.FPP.Box d n) := R3.FPP.box_finite d n
    letI : Fintype (R3.FPP.Box d n) := Fintype.ofFinite _
    exact ⟨Fintype.card (R3.FPP.Box d n), fun p hp => hp.length_le_card⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  set M : ℝ := (S.powerset.card : ℝ) * L + 1 with hM
  have hMpos : 0 < M := by positivity
  set a : ℝ := ε / M with ha_def
  have ha : 0 < a := div_pos hε hMpos
  have hv : |∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
      R3.FPP.passageTime (d := d) (n := n) a (a + 1)
        (fun e => if e ∈ S then decide (e ∈ T) else ω e) x y|
      ≤ ((k - 2).choose ((k - 1) / 2) : ℕ) := by
    have hmem : R3.FPP.mixedDifference (d := d) (n := n) a (a + 1) x y S ω / ((a + 1) - a) ∈
        R3.FPP.normalizedValues d k a (a + 1) :=
      ⟨n, x, y, S, ω, hn, hxy, hcard, fun e he => by
        obtain ⟨u, v, huv, rfl⟩ := hS e he
        exact ⟨u, v, huv, rfl⟩, rfl⟩
    have hle := R3.FPP.normalized_le (by omega) ha (by linarith) hmem
    rw [show (a + 1) - a = 1 by ring, div_one] at hle
    exact hle
  refine (R3.FPP.alt_sum_close S.powerset _ _ _ ?_ ((L : ℝ) * a) _ ?_ hv).trans ?_
  · intro T _
    simp
  · intro T _
    rw [abs_sub_comm]
    unfold R3.FPP.passageTime
    exact R3.FPP.passage_close _ _ _ _ ha.le L hL
  · have haM : a * M = ε := by rw [ha_def]; exact div_mul_cancel₀ ε hMpos.ne'
    have hexp : (S.powerset.card : ℝ) * ((L : ℝ) * a) = a * M - a := by rw [hM]; ring
    linarith

