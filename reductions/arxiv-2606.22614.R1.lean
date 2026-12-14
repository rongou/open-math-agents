import OMAStatements.S_arxiv_2606_22614

open scoped BigOperators

namespace OMA.R_arxiv_2606_22614_R1

/-!
# Reduction R1 for `arxiv-2606.22614` (Miura-ori flip graph height counts and correction degrees)

We establish five unconditional combinatorial and algebraic pillars in Lean 4 for Chakshu Gupta's
*Height functions on the m x n Miura-ori flip graph: degree sequence and diameter*
(`arXiv:2606.22614`), reducing `OMA.S_arxiv_2606_22614.main` (Conjecture 5.18) to three
self-contained coefficient-polynomial hypotheses (`H1`, `H2`, `H3`):
- Pillar 1: Discrete curl-free path integration (`liftHeight`), proving the exact bijection between
  pinned proper `ZMod 3` 3-colorings and normalized integer Lipschitz heights (`Proposition 2.3`),
  grid transposition symmetry `E_d(m, n) = E_d(n, m)`, and `2 <= heightExtremumCount h`.
- Pillar 2: Maximal constant-offset boundary extremum theorem (`Lemma 3.3`), frozen interior column
  classification (`Lemma 3.2`), and exact degree-2 count `E_2(m, n) = 4` (`Proposition 2.6`).
- Pillar 3: Elementary column-primitive compression and gap-expansion bijection (`expandPrim`,
  `compRaw`, `compLen`), boundary uniform-gap forcing at `v = d` (`c >= 2`) and `v = d - 1`
  (`c >= 1`), and stars-and-bars polynomiality of `rowPoly d m` for all `n >= d - 1` of degree
  at most `d - 2` (`Lemma 3.5` without matrix resolvents).
- Pillar 4: Exact classification of top-layer (`v = d`, `c = d - 1`) primitives as the 4 alternating
  horizontal zigzags (`zigHeight`), proving the single-side lower bound (`Proposition 3.1`) and
  showing `(rowPoly d m).coeff (d - 2) = 4 / (d - 2)!` independently of `m >= 2`.
- Pillar 5: Bivariate Lagrange interpolation (`Lemma 3.6`), unconditional construction, symmetry,
  and uniqueness of the high-region polynomial `highPoly d` (`Main Theorem 3.7`), unconditional
  correction degree bound `(corrPoly d s).natDegree <= d - 3` (`Theorem 5.1` cap, discharging
  `s = 2` and all of `d = 4`), and sharp degree derivation from `H1`, `H2`, `H3`.
-/

def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ r : ℕ, 1 ≤ r → r ≤ d - 4 →
    ∃ g : Polynomial ℚ, g.natDegree ≤ r ∧
      ∀ m : ℕ, d - 1 ≤ m → ∀ q : Polynomial ℚ, q.natDegree ≤ d - 2 →
        (∀ n : ℕ, d - 1 ≤ n →
          q.eval (n : ℚ) =
            (Nat.card {h : Fin m × Fin n → ℤ //
              (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
              (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
                (h u - h v).natAbs = 1) ∧
              (Finset.univ.filter fun u =>
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} : ℚ)) →
        q.coeff (d - 2 - r) = g.eval (m : ℚ)

def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ r : ℕ, 1 ≤ r → r ≤ d - 4 →
    ∀ g : Polynomial ℚ, g.natDegree ≤ r →
      (∀ m : ℕ, d - 1 ≤ m → ∀ q : Polynomial ℚ, q.natDegree ≤ d - 2 →
        (∀ n : ℕ, d - 1 ≤ n →
          q.eval (n : ℚ) =
            (Nat.card {h : Fin m × Fin n → ℤ //
              (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
              (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
                (h u - h v).natAbs = 1) ∧
              (Finset.univ.filter fun u =>
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} : ℚ)) →
        q.coeff (d - 2 - r) = g.eval (m : ℚ)) →
      ∀ s : ℕ, r + 2 ≤ s → s ≤ d - 2 → (r ≤ 2 ∨ d - 4 ≤ s) →
        ∀ q : Polynomial ℚ, q.natDegree ≤ d - 2 →
          (∀ n : ℕ, d - 1 ≤ n →
            q.eval (n : ℚ) =
              (Nat.card {h : Fin s × Fin n → ℤ //
                (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
                (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
                  (h u - h v).natAbs = 1) ∧
                (Finset.univ.filter fun u =>
                  (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
                  (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} : ℚ)) →
          q.coeff (d - 2 - r) = g.eval (s : ℚ)

def H3 : Prop :=
  ∀ d : ℕ, 10 ≤ d → ∀ r : ℕ, 3 ≤ r → r ≤ d - 7 →
    ∀ g : Polynomial ℚ, g.natDegree ≤ r →
      (∀ m : ℕ, d - 1 ≤ m → ∀ q : Polynomial ℚ, q.natDegree ≤ d - 2 →
        (∀ n : ℕ, d - 1 ≤ n →
          q.eval (n : ℚ) =
            (Nat.card {h : Fin m × Fin n → ℤ //
              (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
              (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
                (h u - h v).natAbs = 1) ∧
              (Finset.univ.filter fun u =>
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
                (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} : ℚ)) →
        q.coeff (d - 2 - r) = g.eval (m : ℚ)) →
      ∀ s : ℕ, r + 2 ≤ s → s ≤ d - 5 →
        ∀ q : Polynomial ℚ, q.natDegree ≤ d - 2 →
          (∀ n : ℕ, d - 1 ≤ n →
            q.eval (n : ℚ) =
              (Nat.card {h : Fin s × Fin n → ℤ //
                (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
                (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
                  (h u - h v).natAbs = 1) ∧
                (Finset.univ.filter fun u =>
                  (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
                  (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)).card = d} : ℚ)) →
          q.coeff (d - 2 - r) = g.eval (s : ℚ)

lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma eval_map_C (f : Polynomial ℚ) (x : ℚ) :
    (f.map Polynomial.C).eval (Polynomial.C x) = Polynomial.C (f.eval x) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, Polynomial.C_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
        ← map_pow, ← map_mul]

/-! ## Replica of Upstream Private Definitions and Normalized Integer Height Model -/

private def stmtAdj {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

private noncomputable def stmtExtremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u =>
    ∀ v w, stmtAdj u v → stmtAdj u w → color v = color w).card

private noncomputable def stmtDegreeCount (d m n : ℕ) : ℕ :=
  Nat.card {color : Fin m × Fin n → ZMod 3 //
    (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
    (∀ u v, stmtAdj u v → color u ≠ color v) ∧ stmtExtremumCount color = d}

private def adj1 {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1

lemma adj1_mk {m n : ℕ} {i i' : ℕ} (hi : i < m) (hi' : i' < m)
    {j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : ((i : ℤ) - i').natAbs + ((j : ℤ) - j').natAbs = 1) :
    adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i', hi'⟩, ⟨j', hj'⟩) := h

lemma stmtAdj_iff_adj1 {m n : ℕ} (u v : Fin m × Fin n) :
    stmtAdj u v ↔ adj1 u v := by
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rcases v with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
  simp only [stmtAdj, adj1, Fin.ext_iff]
  omega

lemma exists_adj1 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u : Fin m × Fin n) :
    ∃ v : Fin m × Fin n, adj1 u v := by
  let _ := hm
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  by_cases hj0 : j = 0
  · refine ⟨(⟨i, hi⟩, ⟨1, by omega⟩), ?_⟩
    unfold adj1; dsimp; omega
  · refine ⟨(⟨i, hi⟩, ⟨j - 1, by omega⟩), ?_⟩
    unfold adj1; dsimp; omega

private def IsNormHeight {m n : ℕ} (h : Fin m × Fin n → ℤ) : Prop :=
  (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
  (∀ u v, adj1 u v → (h u - h v).natAbs = 1)

private def isHeightExtremum {m n : ℕ} (h : Fin m × Fin n → ℤ) (u : Fin m × Fin n) : Prop :=
  (∀ v, adj1 u v → h v = h u + 1) ∨ (∀ v, adj1 u v → h v = h u - 1)

private instance instDecidableAdj1 {m n : ℕ} (u v : Fin m × Fin n) : Decidable (adj1 u v) := by
  unfold adj1; infer_instance

private instance instDecidableIsHeightExtremum {m n : ℕ} (h : Fin m × Fin n → ℤ)
    (u : Fin m × Fin n) : Decidable (isHeightExtremum h u) := by
  unfold isHeightExtremum; infer_instance

private def heightExtremumFinset {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (isHeightExtremum h)

private def heightExtremumCount {m n : ℕ} (h : Fin m × Fin n → ℤ) : ℕ :=
  (heightExtremumFinset h).card

private noncomputable def normHeightCount (d m n : ℕ) : ℕ :=
  Nat.card {h : Fin m × Fin n → ℤ // IsNormHeight h ∧ heightExtremumCount h = d}

/-! ## Pillar 1: Discrete Curl-Free Path Integral and Height-Coloring Bijection -/

private def stepZ (x y : ZMod 3) : ℤ :=
  if y - x = 1 then 1 else -1

lemma stepZ_natAbs (x y : ZMod 3) : (stepZ x y).natAbs = 1 := by
  unfold stepZ; split_ifs <;> rfl

lemma stepZ_cast {x y : ZMod 3} (hne : x ≠ y) : (stepZ x y : ZMod 3) = y - x := by
  revert x y; decide

lemma int_mod3_ne {a b : ℤ} (h : (a - b).natAbs = 1) : (a : ZMod 3) ≠ (b : ZMod 3) := by
  have h1 : a - b = 1 ∨ a - b = -1 := by omega
  intro heq
  have hsub : ((a - b : ℤ) : ZMod 3) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  rcases h1 with hpos | hneg
  · rw [hpos] at hsub; revert hsub; decide
  · rw [hneg] at hsub; revert hsub; decide

lemma stepZ_of_int {a b : ℤ} (h : (a - b).natAbs = 1) :
    stepZ (a : ZMod 3) (b : ZMod 3) = b - a := by
  have h1 : b - a = 1 ∨ b - a = -1 := by omega
  rcases h1 with hpos | hneg
  · have hsub : (b : ZMod 3) - (a : ZMod 3) = 1 := by
      have : ((b - a : ℤ) : ZMod 3) = (1 : ZMod 3) := by rw [hpos]; rfl
      push_cast at this; exact this
    unfold stepZ; rw [if_pos hsub]; omega
  · have hsub : (b : ZMod 3) - (a : ZMod 3) ≠ 1 := by
      have : ((b - a : ℤ) : ZMod 3) = (-1 : ZMod 3) := by rw [hneg]; rfl
      push_cast at this
      rw [this]; decide
    unfold stepZ; rw [if_neg hsub]; omega

lemma unit_square_curl (c00 c01 c10 c11 : ZMod 3) :
    c00 ≠ c01 → c01 ≠ c11 → c00 ≠ c10 → c10 ≠ c11 →
    stepZ c00 c01 + stepZ c01 c11 = stepZ c00 c10 + stepZ c10 c11 := by
  revert c00 c01 c10 c11; decide

private def liftHeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : Fin m × Fin n → ZMod 3) (u : Fin m × Fin n) : ℤ :=
  let _ := hm
  (∑ p ∈ Finset.range u.1.val,
    if hp : p + 1 < m then stepZ (c (⟨p, by omega⟩, ⟨0, hn⟩)) (c (⟨p + 1, hp⟩, ⟨0, hn⟩)) else 0) +
  (∑ q ∈ Finset.range u.2.val,
    if hq : q + 1 < n then stepZ (c (u.1, ⟨q, by omega⟩)) (c (u.1, ⟨q + 1, hq⟩)) else 0)

lemma liftHeight_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : Fin m × Fin n → ZMod 3) {u : Fin m × Fin n} (hu : u.1.val + u.2.val = 0) :
    liftHeight hm hn c u = 0 := by
  have hu1 : u.1.val = 0 := by omega
  have hu2 : u.2.val = 0 := by omega
  simp [liftHeight, hu1, hu2]

lemma liftHeight_horiz_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : Fin m × Fin n → ZMod 3) (i : Fin m) (q : ℕ) (hq : q + 1 < n) :
    liftHeight hm hn c (i, ⟨q + 1, hq⟩) - liftHeight hm hn c (i, ⟨q, by omega⟩) =
      stepZ (c (i, ⟨q, by omega⟩)) (c (i, ⟨q + 1, hq⟩)) := by
  simp only [liftHeight, Finset.sum_range_succ, dif_pos hq]
  ring

lemma liftHeight_vert_succ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : ∀ u v, adj1 u v → c u ≠ c v)
    (p : ℕ) (hp : p + 1 < m) (q : ℕ) (hq : q < n) :
    liftHeight hm hn c (⟨p + 1, hp⟩, ⟨q, hq⟩) -
      liftHeight hm hn c (⟨p, by omega⟩, ⟨q, hq⟩) =
      stepZ (c (⟨p, by omega⟩, ⟨q, hq⟩)) (c (⟨p + 1, hp⟩, ⟨q, hq⟩)) := by
  induction q with
  | zero =>
    simp only [liftHeight, Finset.range_zero, Finset.sum_empty, add_zero,
      Finset.sum_range_succ, dif_pos hp]
    ring
  | succ q ih =>
    have hq0 : q < n := by omega
    have ih0 := ih hq0
    have hh1 := liftHeight_horiz_succ hm hn c ⟨p + 1, hp⟩ q hq
    have hh0 := liftHeight_horiz_succ hm hn c ⟨p, by omega⟩ q hq
    have hcurl := unit_square_curl
      (c (⟨p, by omega⟩, ⟨q, hq0⟩))
      (c (⟨p, by omega⟩, ⟨q + 1, hq⟩))
      (c (⟨p + 1, hp⟩, ⟨q, hq0⟩))
      (c (⟨p + 1, hp⟩, ⟨q + 1, hq⟩))
      (hc _ _ (adj1_mk (by omega) (by omega) hq0 hq (by omega)))
      (hc _ _ (adj1_mk (by omega) hp hq hq (by omega)))
      (hc _ _ (adj1_mk (by omega) hp hq0 hq0 (by omega)))
      (hc _ _ (adj1_mk hp hp hq0 hq (by omega)))
    linarith

lemma liftHeight_isNormHeight {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c : Fin m × Fin n → ZMod 3} (hc : ∀ u v, adj1 u v → c u ≠ c v) :
    IsNormHeight (liftHeight hm hn c) := by
  refine ⟨fun u hu => liftHeight_zero hm hn c hu, fun u v huv => ?_⟩
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rcases v with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
  unfold adj1 at huv
  dsimp at huv
  have hcases : (i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i)) := by
    omega
  rcases hcases with ⟨rfl, hj1 | hj2⟩ | ⟨rfl, hi1 | hi2⟩
  · subst hj1
    have hdiff := liftHeight_horiz_succ hm hn c ⟨i, hi⟩ j hj'
    have : liftHeight hm hn c (⟨i, hi⟩, ⟨j, hj⟩) - liftHeight hm hn c (⟨i, hi⟩, ⟨j + 1, hj'⟩) =
        - stepZ (c (⟨i, hi⟩, ⟨j, hj⟩)) (c (⟨i, hi⟩, ⟨j + 1, hj'⟩)) := by linarith
    rw [this, Int.natAbs_neg]; exact stepZ_natAbs _ _
  · subst hj2
    have hdiff := liftHeight_horiz_succ hm hn c ⟨i, hi⟩ j' hj
    rw [hdiff]; exact stepZ_natAbs _ _
  · subst hi1
    have hdiff := liftHeight_vert_succ hm hn hc i hi' j hj
    have : liftHeight hm hn c (⟨i, hi⟩, ⟨j, hj⟩) - liftHeight hm hn c (⟨i + 1, hi'⟩, ⟨j, hj⟩) =
        - stepZ (c (⟨i, hi⟩, ⟨j, hj⟩)) (c (⟨i + 1, hi'⟩, ⟨j, hj⟩)) := by linarith
    rw [this, Int.natAbs_neg]; exact stepZ_natAbs _ _
  · subst hi2
    have hdiff := liftHeight_vert_succ hm hn hc i' hi j hj
    rw [hdiff]; exact stepZ_natAbs _ _

lemma liftHeight_mod_three {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c : Fin m × Fin n → ZMod 3}
    (hpin : ∀ u, u.1.val = 0 → u.2.val = 0 → c u = 0)
    (hc : ∀ u v, adj1 u v → c u ≠ c v) (u : Fin m × Fin n) :
    (liftHeight hm hn c u : ZMod 3) = c u := by
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hcol0 : ∀ p (hp : p < m), (liftHeight hm hn c (⟨p, hp⟩, ⟨0, hn⟩) : ZMod 3) =
      c (⟨p, hp⟩, ⟨0, hn⟩) := by
    intro p
    induction p with
    | zero =>
      intro hp
      have hz : liftHeight hm hn c (⟨0, hp⟩, ⟨0, hn⟩) = 0 := liftHeight_zero hm hn c rfl
      rw [hz, Int.cast_zero, hpin _ rfl rfl]
    | succ p ih =>
      intro hp
      have hp0 : p < m := by omega
      have hv := liftHeight_vert_succ hm hn hc p hp 0 hn
      have hne : c (⟨p, hp0⟩, ⟨0, hn⟩) ≠ c (⟨p + 1, hp⟩, ⟨0, hn⟩) :=
        hc _ _ (adj1_mk hp0 hp hn hn (by omega))
      have heq : liftHeight hm hn c (⟨p + 1, hp⟩, ⟨0, hn⟩) =
          liftHeight hm hn c (⟨p, hp0⟩, ⟨0, hn⟩) +
          stepZ (c (⟨p, hp0⟩, ⟨0, hn⟩)) (c (⟨p + 1, hp⟩, ⟨0, hn⟩)) := by linarith
      rw [heq, Int.cast_add, ih hp0, stepZ_cast hne, add_sub_cancel]
  induction j with
  | zero => exact hcol0 i hi
  | succ j ih =>
    have hj0 : j < n := by omega
    have hh := liftHeight_horiz_succ hm hn c ⟨i, hi⟩ j hj
    have hne : c (⟨i, hi⟩, ⟨j, hj0⟩) ≠ c (⟨i, hi⟩, ⟨j + 1, hj⟩) :=
      hc _ _ (adj1_mk hi hi hj0 hj (by omega))
    have heq : liftHeight hm hn c (⟨i, hi⟩, ⟨j + 1, hj⟩) =
        liftHeight hm hn c (⟨i, hi⟩, ⟨j, hj0⟩) +
        stepZ (c (⟨i, hi⟩, ⟨j, hj0⟩)) (c (⟨i, hi⟩, ⟨j + 1, hj⟩)) := by linarith
    rw [heq, Int.cast_add, ih hj0, stepZ_cast hne, add_sub_cancel]

lemma liftHeight_unique {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    liftHeight hm hn (fun u => (h u : ZMod 3)) = h := by
  funext u
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  let c : Fin m × Fin n → ZMod 3 := fun x => (h x : ZMod 3)
  have hc : ∀ x y, adj1 x y → c x ≠ c y := fun x y hxy => int_mod3_ne (hh.2 x y hxy)
  have hcol0 : ∀ p (hp : p < m), liftHeight hm hn c (⟨p, hp⟩, ⟨0, hn⟩) = h (⟨p, hp⟩, ⟨0, hn⟩) := by
    intro p
    induction p with
    | zero =>
      intro hp
      rw [liftHeight_zero hm hn c rfl, hh.1 _ rfl]
    | succ p ih =>
      intro hp
      have hp0 : p < m := by omega
      have hv := liftHeight_vert_succ hm hn hc p hp 0 hn
      have hadj : adj1 (⟨p, hp0⟩, ⟨0, hn⟩) (⟨p + 1, hp⟩, ⟨0, hn⟩) := adj1_mk hp0 hp hn hn (by omega)
      have hstep := stepZ_of_int (hh.2 _ _ hadj)
      change stepZ (c (⟨p, hp0⟩, ⟨0, hn⟩)) (c (⟨p + 1, hp⟩, ⟨0, hn⟩)) = _ at hstep
      have ih0 := ih hp0
      linarith
  induction j with
  | zero => exact hcol0 i hi
  | succ j ih =>
    have hj0 : j < n := by omega
    have hh_succ := liftHeight_horiz_succ hm hn c ⟨i, hi⟩ j hj
    have hadj : adj1 (⟨i, hi⟩, ⟨j, hj0⟩) (⟨i, hi⟩, ⟨j + 1, hj⟩) := adj1_mk hi hi hj0 hj (by omega)
    have hstep := stepZ_of_int (hh.2 _ _ hadj)
    change stepZ (c (⟨i, hi⟩, ⟨j, hj0⟩)) (c (⟨i, hi⟩, ⟨j + 1, hj⟩)) = _ at hstep
    have ih0 := ih hj0
    linarith

lemma color_extremum_iff_height_extremum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (u : Fin m × Fin n) :
    (∀ v w, stmtAdj u v → stmtAdj u w → (h v : ZMod 3) = (h w : ZMod 3)) ↔
      isHeightExtremum h u := by
  constructor
  · intro hcol
    obtain ⟨v0, hv0⟩ := exists_adj1 hm hn u
    have hv0_step : h v0 = h u + 1 ∨ h v0 = h u - 1 := by
      have habs := hh.2 u v0 hv0; omega
    rcases hv0_step with hpos | hneg
    · left
      intro v hv
      have hv_step : h v = h u + 1 ∨ h v = h u - 1 := by
        have habs := hh.2 u v hv; omega
      rcases hv_step with hp | hn'
      · exact hp
      · exfalso
        have heq := hcol v v0 ((stmtAdj_iff_adj1 u v).mpr hv) ((stmtAdj_iff_adj1 u v0).mpr hv0)
        have hdiff : ((h v0 - h v : ℤ) : ZMod 3) = 0 := by
          push_cast; exact sub_eq_zero.mpr heq.symm
        have htwo : h v0 - h v = 2 := by omega
        rw [htwo] at hdiff; revert hdiff; decide
    · right
      intro v hv
      have hv_step : h v = h u + 1 ∨ h v = h u - 1 := by
        have habs := hh.2 u v hv; omega
      rcases hv_step with hp | hn'
      · exfalso
        have heq := hcol v v0 ((stmtAdj_iff_adj1 u v).mpr hv) ((stmtAdj_iff_adj1 u v0).mpr hv0)
        have hdiff : ((h v - h v0 : ℤ) : ZMod 3) = 0 := by
          push_cast; exact sub_eq_zero.mpr heq
        have htwo : h v - h v0 = 2 := by omega
        rw [htwo] at hdiff; revert hdiff; decide
      · exact hn'
  · intro hext v w hv hw
    rw [stmtAdj_iff_adj1] at hv hw
    rcases hext with hall_pos | hall_neg
    · rw [hall_pos v hv, hall_pos w hw]
    · rw [hall_neg v hv, hall_neg w hw]

lemma stmtDegreeCount_eq_normHeightCount (d : ℕ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stmtDegreeCount d m n = normHeightCount d m n := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  unfold stmtDegreeCount normHeightCount
  refine Nat.card_congr
    { toFun := fun ⟨c, hpin, hprop, hd⟩ =>
        ⟨liftHeight hm1 hn1 c, ⟨?_, ?_⟩⟩
      invFun := fun ⟨h, hh, hd⟩ =>
        ⟨fun u => (h u : ZMod 3), ⟨?_, ?_, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · exact liftHeight_isNormHeight hm1 hn1 (fun u v huv => hprop u v ((stmtAdj_iff_adj1 u v).mpr huv))
  · have hcast_pt : ∀ w, (liftHeight hm1 hn1 c w : ZMod 3) = c w := fun w =>
      liftHeight_mod_three hm1 hn1 hpin
        (fun x y hxy => hprop x y ((stmtAdj_iff_adj1 x y).mpr hxy)) w
    have hcard : stmtExtremumCount c = heightExtremumCount (liftHeight hm1 hn1 c) := by
      unfold stmtExtremumCount heightExtremumCount heightExtremumFinset
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hiff := color_extremum_iff_height_extremum hm hn
        (liftHeight_isNormHeight hm1 hn1 (fun x y hxy => hprop x y ((stmtAdj_iff_adj1 x y).mpr hxy))) u
      simp only [hcast_pt] at hiff
      exact hiff
    omega
  · intro u hu1 hu2
    dsimp
    rw [hh.1 u (by omega)]; rfl
  · intro u v huv
    exact int_mod3_ne (hh.2 u v ((stmtAdj_iff_adj1 u v).mp huv))
  · rw [← hd]
    unfold stmtExtremumCount heightExtremumCount heightExtremumFinset
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact color_extremum_iff_height_extremum hm hn hh u
  · rintro ⟨c, hpin, hprop, _⟩
    ext u
    exact liftHeight_mod_three hm1 hn1 hpin
      (fun x y hxy => hprop x y ((stmtAdj_iff_adj1 x y).mpr hxy)) u
  · rintro ⟨h, hh, _⟩
    ext u
    exact congr_fun (liftHeight_unique hm1 hn1 hh) u

/-! ### Grid Transposition Symmetry and Minimum Extremum Bound -/

private def transposeHeight {m n : ℕ} (h : Fin m × Fin n → ℤ) : Fin n × Fin m → ℤ :=
  fun u => h (u.2, u.1)

lemma adj1_swap {m n : ℕ} (u v : Fin n × Fin m) :
    adj1 u v ↔ adj1 (u.2, u.1) (v.2, v.1) := by
  unfold adj1; dsimp; omega

lemma isNormHeight_transpose {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    IsNormHeight (transposeHeight h) := by
  refine ⟨fun u hu => hh.1 (u.2, u.1) (by dsimp; omega), fun u v huv => ?_⟩
  exact hh.2 (u.2, u.1) (v.2, v.1) ((adj1_swap u v).mp huv)

lemma heightExtremumCount_transpose {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    heightExtremumCount (transposeHeight h) = heightExtremumCount h := by
  unfold heightExtremumCount heightExtremumFinset
  refine Finset.card_bij (fun u _ => (u.2, u.1)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hu.2 with hp | hn'
    · left; intro v hv; exact hp (v.2, v.1) ((adj1_swap u (v.2, v.1)).mpr hv)
    · right; intro v hv; exact hn' (v.2, v.1) ((adj1_swap u (v.2, v.1)).mpr hv)
  · intro u1 _ u2 _ heq
    rcases u1 with ⟨a1, b1⟩; rcases u2 with ⟨a2, b2⟩
    simpa [Prod.mk.injEq, and_comm] using heq
  · intro v hv
    refine ⟨(v.2, v.1), ?_, rfl⟩
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hv.2 with hp | hn'
    · left; intro w hw; exact hp (w.2, w.1) ((adj1_swap (v.2, v.1) w).mp hw)
    · right; intro w hw; exact hn' (w.2, w.1) ((adj1_swap (v.2, v.1) w).mp hw)

lemma normHeightCount_comm (d m n : ℕ) :
    normHeightCount d m n = normHeightCount d n m := by
  unfold normHeightCount
  refine Nat.card_congr
    { toFun := fun ⟨h, hh, hd⟩ =>
        ⟨transposeHeight h, isNormHeight_transpose hh, (heightExtremumCount_transpose h).trans hd⟩
      invFun := fun ⟨h, hh, hd⟩ =>
        ⟨transposeHeight h, isNormHeight_transpose hh, (heightExtremumCount_transpose h).trans hd⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma stmtDegreeCount_comm (d : ℕ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    stmtDegreeCount d m n = stmtDegreeCount d n m := by
  rw [stmtDegreeCount_eq_normHeightCount d hm hn,
      stmtDegreeCount_eq_normHeightCount d hn hm,
      normHeightCount_comm]

lemma two_le_heightExtremumCount {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    2 ≤ heightExtremumCount h := by
  have hne : (Finset.univ : Finset (Fin m × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨umin, _, hmin⟩ := Finset.exists_min_image Finset.univ h hne
  obtain ⟨umax, _, hmax⟩ := Finset.exists_max_image Finset.univ h hne
  have hext_min : umin ∈ heightExtremumFinset h := by
    rw [heightExtremumFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl fun v hv => ?_⟩
    have hle := hmin v (Finset.mem_univ _)
    have habs := hh.2 umin v hv
    omega
  have hext_max : umax ∈ heightExtremumFinset h := by
    rw [heightExtremumFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inr fun v hv => ?_⟩
    have hge := hmax v (Finset.mem_univ _)
    have habs := hh.2 umax v hv
    omega
  have hne_pair : umin ≠ umax := by
    obtain ⟨v0, hv0⟩ := exists_adj1 hm hn umin
    have hge := hmax v0 (Finset.mem_univ _)
    have hle := hmin v0 (Finset.mem_univ _)
    have habs := hh.2 umin v0 hv0
    intro heq
    rw [heq] at hle habs
    omega
  exact Finset.one_lt_card.mpr ⟨umin, hext_min, umax, hext_max, hne_pair⟩

/-! ## Pillar 2: Boundary Extremum Theorem, Frozen Columns, Degree-2 Count, and Single-Side Bound -/

lemma boundary_block_has_extremum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h)
    (j0 j1 : Fin n)
    (hj_only : ∀ j : Fin n, ((j0.val : ℤ) - j.val).natAbs = 1 ↔ j = j1)
    (a b : ℕ) (hab : a ≤ b) (hb : b < m) (r : ℤ) (hr : r = 1 ∨ r = -1)
    (hconst : ∀ i (hi : i < m), a ≤ i → i ≤ b → h (⟨i, hi⟩, j1) - h (⟨i, hi⟩, j0) = r)
    (hentry : ∀ ha : 0 < a, h (⟨a - 1, by omega⟩, j0) - h (⟨a, by omega⟩, j0) = r)
    (hexit : ∀ hbm : b + 1 < m, h (⟨b + 1, hbm⟩, j0) - h (⟨b, hb⟩, j0) = r) :
    ∃ i : ℕ, ∃ hi : i < m, a ≤ i ∧ i ≤ b ∧ isHeightExtremum h (⟨i, hi⟩, j0) := by
  let _ := hm; let _ := hn
  by_contra hno
  push Not at hno
  have hind : ∀ k : ℕ, (hk : a + k ≤ b) →
      ∀ hpos : 0 < a + k,
        h (⟨a + k - 1, by omega⟩, j0) - h (⟨a + k, by omega⟩, j0) = r := by
    intro k
    induction k with
    | zero =>
      intro _ hpos
      simpa using hentry hpos
    | succ k ih =>
      intro hk _
      have hk0 : a + k ≤ b := by omega
      have hkm : a + k < m := by omega
      have hkm1 : a + k + 1 < m := by omega
      let u : Fin m × Fin n := (⟨a + k, hkm⟩, j0)
      let udn : Fin m × Fin n := (⟨a + k + 1, hkm1⟩, j0)
      have hadj_dn : adj1 u udn := by unfold adj1; dsimp [u, udn]; omega
      have habs_dn := hh.2 u udn hadj_dn
      by_cases hstep : h udn - h u = r
      · exfalso
        apply hno (a + k) hkm (by omega) hk0
        have hall : ∀ v : Fin m × Fin n, adj1 u v → h v = h u + r := by
          intro v hv
          rcases v with ⟨⟨vi, hvi⟩, vj⟩
          unfold adj1 at hv; dsimp [u] at hv
          by_cases hvj : vj = j0
          · subst hvj
            have hv_cases : (0 < a + k ∧ vi = a + k - 1) ∨ vi = a + k + 1 := by omega
            rcases hv_cases with ⟨hpos_k, rfl⟩ | rfl
            · have hup := ih hk0 hpos_k; linarith
            · linarith
          · have hvi_eq : vi = a + k := by
              by_contra hne
              have h0 : ((j0.val : ℤ) - vj.val).natAbs = 0 := by omega
              apply hvj; ext; omega
            subst hvi_eq
            have hvj1 : vj = j1 := (hj_only vj).mp (by omega)
            subst hvj1
            have hc := hconst (a + k) hkm (by omega) hk0
            linarith
        rcases hr with rfl | rfl
        · exact Or.inl hall
        · exact Or.inr fun v hv => by have := hall v hv; linarith
      · have hneg_step : h u - h udn = r := by
          rcases hr with h1 | hm1 <;> omega
        have heq_u : (⟨a + (k + 1) - 1, by omega⟩ : Fin m) = ⟨a + k, hkm⟩ :=
          Fin.ext (show a + (k + 1) - 1 = a + k by omega)
        have heq_udn : (⟨a + (k + 1), by omega⟩ : Fin m) = ⟨a + k + 1, hkm1⟩ :=
          Fin.ext (show a + (k + 1) = a + k + 1 by omega)
        rw [heq_u, heq_udn]
        exact hneg_step
  have hup_b := hind (b - a) (by omega)
  apply hno b hb hab (le_refl b)
  let ub : Fin m × Fin n := (⟨b, hb⟩, j0)
  have hall : ∀ v : Fin m × Fin n, adj1 ub v → h v = h ub + r := by
    intro v hv
    rcases v with ⟨⟨vi, hvi⟩, vj⟩
    unfold adj1 at hv; dsimp [ub] at hv
    by_cases hvj : vj = j0
    · subst hvj
      have hv_cases : (0 < b ∧ vi = b - 1) ∨ (b + 1 < m ∧ vi = b + 1) := by omega
      rcases hv_cases with ⟨hpos_b, rfl⟩ | ⟨hbm, rfl⟩
      · have hup := hup_b (by omega)
        have heq1 : (⟨a + (b - a) - 1, by omega⟩ : Fin m) = ⟨b - 1, hvi⟩ :=
          Fin.ext (show a + (b - a) - 1 = b - 1 by omega)
        have heq2 : (⟨a + (b - a), by omega⟩ : Fin m) = ⟨b, hb⟩ :=
          Fin.ext (show a + (b - a) = b by omega)
        rw [heq1, heq2] at hup
        linarith
      · have hex := hexit hbm; linarith
    · have hvi_eq : vi = b := by
        by_contra hne
        have h0 : ((j0.val : ℤ) - vj.val).natAbs = 0 := by omega
        apply hvj; ext; omega
      subst vi
      have hvj1 : vj = j1 := (hj_only vj).mp (by omega)
      subst hvj1
      have hc := hconst b hb hab (le_refl b)
      linarith
  rcases hr with rfl | rfl
  · exact Or.inl hall
  · exact Or.inr fun v hv => by have := hall v hv; linarith

lemma horiz_switch_forces_vert {m n : ℕ} {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h)
    (j0 j1 : Fin n) (hj : ((j0.val : ℤ) - j1.val).natAbs = 1)
    (i : ℕ) (hi : i + 1 < m)
    (hsw : h (⟨i, by omega⟩, j1) - h (⟨i, by omega⟩, j0) ≠
           h (⟨i + 1, hi⟩, j1) - h (⟨i + 1, hi⟩, j0)) :
    h (⟨i + 1, hi⟩, j0) - h (⟨i, by omega⟩, j0) =
      h (⟨i, by omega⟩, j1) - h (⟨i, by omega⟩, j0) := by
  have h1 := hh.2 (⟨i, by omega⟩, j0) (⟨i, by omega⟩, j1) (by unfold adj1; dsimp; omega)
  have h2 := hh.2 (⟨i + 1, hi⟩, j0) (⟨i + 1, hi⟩, j1) (by unfold adj1; dsimp; omega)
  have h3 := hh.2 (⟨i, by omega⟩, j0) (⟨i + 1, hi⟩, j0) (by unfold adj1; dsimp; omega)
  have h4 := hh.2 (⟨i, by omega⟩, j1) (⟨i + 1, hi⟩, j1) (by unfold adj1; dsimp; omega)
  omega

lemma boundary_col_properties {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h)
    (j0 j1 : Fin n)
    (hj_only : ∀ j : Fin n, ((j0.val : ℤ) - j.val).natAbs = 1 ↔ j = j1) :
    (∃ i : Fin m, isHeightExtremum h (i, j0)) ∧
    ((Finset.univ.filter fun i : Fin m => isHeightExtremum h (i, j0)).card ≤ 1 →
      ∀ i : Fin m, h (i, j1) - h (i, j0) = h (⟨0, by omega⟩, j1) - h (⟨0, by omega⟩, j0)) := by
  classical
  have hj_adj : ((j0.val : ℤ) - j1.val).natAbs = 1 := (hj_only j1).mpr rfl
  let eps : Fin m → ℤ := fun i => h (i, j1) - h (i, j0)
  have heps_unit : ∀ i : Fin m, eps i = 1 ∨ eps i = -1 := by
    intro i
    have habs := hh.2 (i, j0) (i, j1) (by unfold adj1; dsimp; omega)
    dsimp [eps]; omega
  by_cases hall_const : ∀ i : Fin m, eps i = eps ⟨0, by omega⟩
  · refine ⟨?_, fun _ => hall_const⟩
    obtain ⟨i, hi, _, _, hext⟩ := boundary_block_has_extremum hm hn hh j0 j1 hj_only
      0 (m - 1) (by omega) (by omega) (eps ⟨0, by omega⟩) (heps_unit ⟨0, by omega⟩)
      (fun i hi _ _ => hall_const ⟨i, hi⟩)
      (fun ha => by omega)
      (fun hbm => by omega)
    exact ⟨⟨i, hi⟩, hext⟩
  · push Not at hall_const
    have hex1 : ∃ k : ℕ, ∃ hk : k < m, eps ⟨k, hk⟩ ≠ eps ⟨0, by omega⟩ := by
      rcases hall_const with ⟨⟨k, hk⟩, hne⟩
      exact ⟨k, hk, hne⟩
    obtain ⟨k1, hk1_def⟩ : ∃ k1, Nat.find hex1 = k1 := ⟨_, rfl⟩
    have hk1_spec := Nat.find_spec hex1
    have hk1_lt : k1 < m := hk1_def ▸ hk1_spec.1
    have hk1_ne : eps ⟨k1, hk1_lt⟩ ≠ eps ⟨0, by omega⟩ := by
      have h := hk1_spec.2
      have heq_f : (⟨Nat.find hex1, hk1_spec.1⟩ : Fin m) = ⟨k1, hk1_lt⟩ := Fin.ext hk1_def
      rwa [heq_f] at h
    have hk1_pos : 0 < k1 := by
      by_contra h0
      have hk10 : k1 = 0 := by omega
      subst hk10
      exact hk1_ne rfl
    have hprefix : ∀ i (hi : i < m), i ≤ k1 - 1 → eps ⟨i, hi⟩ = eps ⟨0, by omega⟩ := by
      intro i hi hle
      by_contra hne
      have hlt : i < Nat.find hex1 := by omega
      exact Nat.find_min hex1 hlt ⟨hi, hne⟩
    obtain ⟨e1, he1_lt, _, he1_ub, he1_ext⟩ := boundary_block_has_extremum hm hn hh j0 j1 hj_only
      0 (k1 - 1) (by omega) (by omega) (eps ⟨0, by omega⟩) (heps_unit ⟨0, by omega⟩)
      (fun i hi _ hle => hprefix i hi hle)
      (fun ha => by omega)
      (fun hbm => by
        have heq_f : (⟨k1 - 1 + 1, hbm⟩ : Fin m) = ⟨k1, hk1_lt⟩ := Fin.ext (by dsimp; omega)
        have hsw : eps ⟨k1 - 1, by omega⟩ ≠ eps ⟨k1 - 1 + 1, hbm⟩ := by
          rw [hprefix (k1 - 1) (by omega) (le_refl _), heq_f]
          exact hk1_ne.symm
        exact (horiz_switch_forces_vert hh j0 j1 hj_adj (k1 - 1) hbm hsw).trans
          (hprefix (k1 - 1) (by omega) (le_refl _)))
    refine ⟨⟨⟨e1, he1_lt⟩, he1_ext⟩, fun hcard_le => False.elim ?_⟩
    have hex2 : ∃ d : ℕ, ∃ hd : d < m, eps ⟨m - 1 - d, by omega⟩ ≠ eps ⟨m - 1, by omega⟩ := by
      by_cases hm_eq : eps ⟨m - 1, by omega⟩ = eps ⟨0, by omega⟩
      · refine ⟨m - 1 - k1, by omega, ?_⟩
        have heq_f : (⟨m - 1 - (m - 1 - k1), by omega⟩ : Fin m) = ⟨k1, hk1_lt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_f, hm_eq]
        exact hk1_ne
      · refine ⟨m - 1, by omega, ?_⟩
        have heq_f : (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq_f]
        exact Ne.symm hm_eq
    obtain ⟨d2, hd2_def⟩ : ∃ d2, Nat.find hex2 = d2 := ⟨_, rfl⟩
    have hd2_spec := Nat.find_spec hex2
    have hd2_lt : d2 < m := by rw [← hd2_def]; exact hd2_spec.1
    have hd2_ne : eps ⟨m - 1 - d2, by omega⟩ ≠ eps ⟨m - 1, by omega⟩ := by
      have h := hd2_spec.2
      have heq_f : (⟨m - 1 - Nat.find hex2, by omega⟩ : Fin m) = ⟨m - 1 - d2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq_f] at h
    have hd2_pos : 0 < d2 := by
      by_contra h0
      have hd20 : d2 = 0 := by omega
      subst hd20
      exact hd2_ne rfl
    have hsuffix : ∀ i (hi : i < m), m - d2 ≤ i → eps ⟨i, hi⟩ = eps ⟨m - 1, by omega⟩ := by
      intro i hi hge
      by_contra hne
      have hlt : m - 1 - i < Nat.find hex2 := by omega
      apply Nat.find_min hex2 hlt
      refine ⟨by omega, ?_⟩
      have heq_f : (⟨m - 1 - (m - 1 - i), by omega⟩ : Fin m) = ⟨i, hi⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq_f]
    obtain ⟨e2, he2_lt, he2_lb, _, he2_ext⟩ := boundary_block_has_extremum hm hn hh j0 j1 hj_only
      (m - d2) (m - 1) (by omega) (by omega) (eps ⟨m - 1, by omega⟩) (heps_unit ⟨m - 1, by omega⟩)
      (fun i hi hge _ => hsuffix i hi hge)
      (fun _ => by
        have heq1 : (⟨m - d2 - 1, by omega⟩ : Fin m) = ⟨m - 1 - d2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨m - d2 - 1 + 1, by omega⟩ : Fin m) = ⟨m - d2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hsuf0 := hsuffix (m - d2) (by omega) (le_refl _)
        have hsw : eps ⟨m - d2 - 1, by omega⟩ ≠ eps ⟨m - d2 - 1 + 1, by omega⟩ := by
          rw [heq1, heq2, hsuf0]
          exact hd2_ne
        have hv := horiz_switch_forces_vert hh j0 j1 hj_adj (m - d2 - 1) (by omega) hsw
        change h (⟨m - d2 - 1 + 1, by omega⟩, j0) - h (⟨m - d2 - 1, by omega⟩, j0) =
          eps ⟨m - d2 - 1, by omega⟩ at hv
        rw [heq2] at hv
        have hu1 := heps_unit ⟨m - d2 - 1, by omega⟩
        have hu2 := heps_unit ⟨m - 1, by omega⟩
        have hne_val : eps ⟨m - d2 - 1, by omega⟩ ≠ eps ⟨m - 1, by omega⟩ := by
          rwa [heq1]
        omega)
      (fun hbm => by omega)
    have hsep : k1 - 1 < m - d2 := by
      by_contra hge
      have hov1 := hprefix (k1 - 1) (by omega) (le_refl _)
      have hov2 := hsuffix (k1 - 1) (by omega) (by omega)
      have heq0m : eps ⟨0, by omega⟩ = eps ⟨m - 1, by omega⟩ := hov1.symm.trans hov2
      have hk1_min : k1 ≤ m - 1 - d2 := by
        by_contra hlt_k1
        exact hd2_ne ((hprefix (m - 1 - d2) (by omega) (by omega)).trans heq0m)
      omega
    have he_ne : (⟨e1, he1_lt⟩ : Fin m) ≠ ⟨e2, he2_lt⟩ := by
      intro heq
      have : e1 = e2 := Fin.ext_iff.mp heq
      omega
    have htwo : 1 < (Finset.univ.filter fun i : Fin m => isHeightExtremum h (i, j0)).card :=
      Finset.one_lt_card.mpr ⟨⟨e1, he1_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_ext⟩,
        ⟨e2, he2_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_ext⟩, he_ne⟩
    omega

/-! ### Lemma 3.2: Frozen Interior Column Classification -/

lemma frozen_interior_column_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h)
    (j : Fin n) (hj_pos : 0 < j.val) (hj_lt : j.val + 1 < n) :
    (∀ i : Fin m, ¬ isHeightExtremum h (i, j)) ↔
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ∀ i : Fin m,
          h (i, j) - h (i, ⟨j.val - 1, by omega⟩) = s ∧
          h (i, ⟨j.val + 1, hj_lt⟩) - h (i, j) = s := by
  classical
  let _ := hn
  let jL : Fin n := ⟨j.val - 1, by omega⟩
  let jR : Fin n := ⟨j.val + 1, hj_lt⟩
  let alpha : Fin m → ℤ := fun i => h (i, jL) - h (i, j)
  let gamma : Fin m → ℤ := fun i => h (i, jR) - h (i, j)
  have halpha_u : ∀ i : Fin m, alpha i = 1 ∨ alpha i = -1 := fun i => by
    have := hh.2 (i, j) (i, jL) (by unfold adj1; dsimp [jL]; omega)
    dsimp [alpha]; omega
  have hgamma_u : ∀ i : Fin m, gamma i = 1 ∨ gamma i = -1 := fun i => by
    have := hh.2 (i, j) (i, jR) (by unfold adj1; dsimp [jR]; omega)
    dsimp [gamma]; omega
  constructor
  · intro hno
    have hno_align : ∀ i : Fin m, alpha i ≠ gamma i := by
      by_contra halign
      push Not at halign
      have hex : ∃ k : ℕ, ∃ hk : k < m, alpha ⟨k, hk⟩ = gamma ⟨k, hk⟩ := by
        rcases halign with ⟨⟨k, hk⟩, heq⟩
        exact ⟨k, hk, heq⟩
      obtain ⟨k0, hk0_def⟩ : ∃ k0, Nat.find hex = k0 := ⟨_, rfl⟩
      have hk0_spec := Nat.find_spec hex
      have hk0_lt : k0 < m := hk0_def ▸ hk0_spec.1
      have hk0_eq : alpha ⟨k0, hk0_lt⟩ = gamma ⟨k0, hk0_lt⟩ := by
        have h := hk0_spec.2
        have heq_f : (⟨Nat.find hex, hk0_spec.1⟩ : Fin m) = ⟨k0, hk0_lt⟩ := Fin.ext hk0_def
        rwa [heq_f] at h
      let r := alpha ⟨k0, hk0_lt⟩
      have hr_u : r = 1 ∨ r = -1 := halpha_u ⟨k0, hk0_lt⟩
      have hprop : ∀ t : ℕ, (ht : k0 + t < m) →
          alpha ⟨k0 + t, ht⟩ = r ∧ gamma ⟨k0 + t, ht⟩ = r ∧
          (∀ hpos : 0 < k0 + t, h (⟨k0 + t - 1, by omega⟩, j) - h (⟨k0 + t, ht⟩, j) = r) := by
        intro t
        induction t with
        | zero =>
          intro ht
          have heq0 : (⟨k0 + 0, ht⟩ : Fin m) = ⟨k0, hk0_lt⟩ :=
            Fin.ext (show k0 + 0 = k0 by omega)
          rw [heq0]
          refine ⟨rfl, hk0_eq.symm, fun hpos => ?_⟩
          have hk0_pos : 0 < k0 := by omega
          have hk0_prev : k0 - 1 < Nat.find hex := by omega
          have hprev_ne : alpha ⟨k0 - 1, by omega⟩ ≠ gamma ⟨k0 - 1, by omega⟩ := by
            intro heq
            exact Nat.find_min hex hk0_prev ⟨by omega, heq⟩
          have hv_mid := hh.2 (⟨k0 - 1, by omega⟩, j) (⟨k0, hk0_lt⟩, j)
            (by unfold adj1; dsimp; omega)
          have hv_L := hh.2 (⟨k0 - 1, by omega⟩, jL) (⟨k0, hk0_lt⟩, jL)
            (by unfold adj1; dsimp; omega)
          have hv_R := hh.2 (⟨k0 - 1, by omega⟩, jR) (⟨k0, hk0_lt⟩, jR)
            (by unfold adj1; dsimp; omega)
          have ha_prev := halpha_u ⟨k0 - 1, by omega⟩
          have hg_prev := hgamma_u ⟨k0 - 1, by omega⟩
          have ha_cur := halpha_u ⟨k0, hk0_lt⟩
          have heq_prev : (⟨k0 + 0 - 1, by omega⟩ : Fin m) = ⟨k0 - 1, by omega⟩ :=
            Fin.ext (show k0 + 0 - 1 = k0 - 1 by omega)
          rw [heq_prev]
          dsimp [r, alpha, gamma] at hprev_ne hk0_eq ha_prev hg_prev ha_cur ⊢
          omega
        | succ t ih =>
          intro ht
          have ht0 : k0 + t < m := by omega
          have ht1 : k0 + t + 1 < m := by omega
          obtain ⟨ha_t, hg_t, hup_t⟩ := ih ht0
          let u : Fin m × Fin n := (⟨k0 + t, ht0⟩, j)
          let udn : Fin m × Fin n := (⟨k0 + t + 1, ht1⟩, j)
          have hv_mid := hh.2 u udn (by unfold adj1; dsimp [u, udn]; omega)
          have hdn_ne : h udn - h u ≠ r := by
            intro hdn_eq
            apply hno ⟨k0 + t, ht0⟩
            have hall : ∀ v : Fin m × Fin n, adj1 u v → h v = h u + r := by
              intro v hv
              rcases v with ⟨⟨vi, hvi⟩, vj⟩
              unfold adj1 at hv; dsimp [u] at hv
              by_cases hvj : vj = j
              · subst hvj
                have hvc : (0 < k0 + t ∧ vi = k0 + t - 1) ∨ vi = k0 + t + 1 := by omega
                rcases hvc with ⟨hpos, rfl⟩ | rfl
                · have := hup_t hpos; linarith
                · linarith
              · have hvi_eq : vi = k0 + t := by
                  by_contra hne
                  have h0 : ((j.val : ℤ) - vj.val).natAbs = 0 := by omega
                  apply hvj; ext; omega
                subst hvi_eq
                have hvj_cases : vj = jL ∨ vj = jR := by
                  rcases vj with ⟨vj_val, hvj_lt⟩
                  dsimp at hv
                  simp only [Fin.ext_iff, jL, jR]; omega
                rcases hvj_cases with rfl | rfl
                · dsimp [alpha] at ha_t; linarith
                · dsimp [gamma] at hg_t; linarith
            rcases hr_u with h1 | hm1
            · exact Or.inl fun v hv => by rw [hall v hv, h1]
            · exact Or.inr fun v hv => by rw [hall v hv, hm1]; ring
          have hdn_neg : h udn - h u = -r := by
            rcases hr_u with h1 | hm1 <;> omega
          have hv_L := hh.2 (⟨k0 + t, ht0⟩, jL) (⟨k0 + t + 1, ht1⟩, jL)
            (by unfold adj1; dsimp; omega)
          have hv_R := hh.2 (⟨k0 + t, ht0⟩, jR) (⟨k0 + t + 1, ht1⟩, jR)
            (by unfold adj1; dsimp; omega)
          have ha_nxt := halpha_u ⟨k0 + t + 1, ht1⟩
          have hg_nxt := hgamma_u ⟨k0 + t + 1, ht1⟩
          have heq_s : (⟨k0 + (t + 1), ht⟩ : Fin m) = ⟨k0 + t + 1, ht1⟩ :=
            Fin.ext (show k0 + (t + 1) = k0 + t + 1 by omega)
          have heq_p : (⟨k0 + (t + 1) - 1, by omega⟩ : Fin m) = ⟨k0 + t, ht0⟩ :=
            Fin.ext (show k0 + (t + 1) - 1 = k0 + t by omega)
          rw [heq_s]
          dsimp [alpha, gamma, u, udn] at ha_t hg_t ha_nxt hg_nxt hdn_neg
          refine ⟨?_, ?_, fun _ => ?_⟩
          · dsimp [alpha]; rcases hr_u with h1 | hm1 <;> omega
          · dsimp [gamma]; rcases hr_u with h1 | hm1 <;> omega
          · rw [heq_p]; omega
      obtain ⟨ha_last, hg_last, hup_last⟩ := hprop (m - 1 - k0) (by omega)
      have heq_m : (⟨k0 + (m - 1 - k0), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have heq_mp : (⟨k0 + (m - 1 - k0) - 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq_m] at ha_last hg_last
      apply hno ⟨m - 1, by omega⟩
      let um : Fin m × Fin n := (⟨m - 1, by omega⟩, j)
      have hall : ∀ v : Fin m × Fin n, adj1 um v → h v = h um + r := by
        intro v hv
        rcases v with ⟨⟨vi, hvi⟩, vj⟩
        unfold adj1 at hv; dsimp [um] at hv
        by_cases hvj : vj = j
        · subst hvj
          have hvi_eq : vi = m - 2 := by omega
          subst hvi_eq
          have hup := hup_last (by omega)
          rw [heq_mp, heq_m] at hup
          linarith
        · have hvi_eq : vi = m - 1 := by
            by_contra hne
            have h0 : ((j.val : ℤ) - vj.val).natAbs = 0 := by omega
            apply hvj; ext; omega
          subst hvi_eq
          have hvj_cases : vj = jL ∨ vj = jR := by
            rcases vj with ⟨vj_val, hvj_lt⟩
            dsimp at hv
            simp only [Fin.ext_iff, jL, jR]; omega
          rcases hvj_cases with rfl | rfl
          · dsimp [alpha] at ha_last; linarith
          · dsimp [gamma] at hg_last; linarith
      rcases hr_u with h1 | hm1
      · exact Or.inl fun v hv => by rw [hall v hv, h1]
      · exact Or.inr fun v hv => by rw [hall v hv, hm1]; ring
    have hgamma_neg : ∀ i : Fin m, gamma i = - alpha i := fun i => by
      have hne := hno_align i
      have ha := halpha_u i; have hg := hgamma_u i
      omega
    have halpha_const : ∀ p : ℕ, (hp : p < m) → alpha ⟨p, hp⟩ = alpha ⟨0, by omega⟩ := by
      intro p
      induction p with
      | zero => intro _; rfl
      | succ p ih =>
        intro hp
        have hp0 : p < m := by omega
        have hv_mid := hh.2 (⟨p, hp0⟩, j) (⟨p + 1, hp⟩, j) (by unfold adj1; dsimp; omega)
        have hv_L := hh.2 (⟨p, hp0⟩, jL) (⟨p + 1, hp⟩, jL) (by unfold adj1; dsimp; omega)
        have hv_R := hh.2 (⟨p, hp0⟩, jR) (⟨p + 1, hp⟩, jR) (by unfold adj1; dsimp; omega)
        have hg0 := hgamma_neg ⟨p, hp0⟩
        have hg1 := hgamma_neg ⟨p + 1, hp⟩
        have ha0 := halpha_u ⟨p, hp0⟩
        have ha1 := halpha_u ⟨p + 1, hp⟩
        dsimp [alpha, gamma] at hg0 hg1 ha0 ha1
        have hstep_eq : alpha ⟨p + 1, hp⟩ = alpha ⟨p, hp0⟩ := by
          dsimp [alpha]; omega
        exact hstep_eq.trans (ih hp0)
    refine ⟨- alpha ⟨0, by omega⟩, ?_, fun i => ?_⟩
    · rcases halpha_u ⟨0, by omega⟩ with h1 | hm1 <;> omega
    · have ha_i := halpha_const i.val i.isLt
      have hg_i := hgamma_neg i
      dsimp [alpha, gamma, jL, jR] at ha_i hg_i ⊢
      omega
  · rintro ⟨s, hs, hconst⟩ i hext
    have ⟨hL, hR⟩ := hconst i
    have hadjL : adj1 (i, j) (i, jL) := by unfold adj1; dsimp [jL]; omega
    have hadjR : adj1 (i, j) (i, jR) := by unfold adj1; dsimp [jR]; omega
    rcases hext with hall_pos | hall_neg
    · have pL := hall_pos (i, jL) hadjL
      have pR := hall_pos (i, jR) hadjR
      dsimp [jL, jR] at pL pR; omega
    · have pL := hall_neg (i, jL) hadjL
      have pR := hall_neg (i, jR) hadjR
      dsimp [jL, jR] at pL pR; omega




/-! ## Stars-and-Bars Weak Compositions and Recursive Binomial Polynomials -/

lemma finite_sum_eq (n K : ℕ) : Finite {f : Fin n → ℕ // ∑ i : Fin n, f i = K} := by
  refine Finite.of_injective
    (fun (x : {f : Fin n → ℕ // ∑ i : Fin n, f i = K}) (i : Fin n) =>
      (⟨x.1 i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans x.2.le)⟩ :
        Fin (K + 1))) ?_
  intro ⟨f1, _⟩ ⟨f2, _⟩ heq
  ext i
  exact Fin.ext_iff.mp (congr_fun heq i)

lemma compCard : ∀ (d K : ℕ),
    Nat.card {f : Fin (d + 1) → ℕ // ∑ i : Fin (d + 1), f i = K} = (K + d).choose d
  | 0, K => by
    have huniq : Unique {f : Fin 1 → ℕ // ∑ i : Fin 1, f i = K} :=
      { default := ⟨fun _ => K, by simp⟩
        uniq := fun ⟨f, hf⟩ => by
          ext i
          fin_cases i
          simpa using hf }
    rw [Nat.card_unique, add_zero, Nat.choose_zero_right]
  | d + 1, 0 => by
    have huniq : Unique {f : Fin (d + 2) → ℕ // ∑ i : Fin (d + 2), f i = 0} :=
      { default := ⟨fun _ => 0, by simp⟩
        uniq := fun ⟨f, hf⟩ => by
          ext i
          exact Finset.sum_eq_zero_iff.mp hf i (Finset.mem_univ i) }
    rw [Nat.card_unique, zero_add, Nat.choose_self]
  | d + 1, K + 1 => by
    let S := {f : Fin (d + 2) → ℕ // ∑ i : Fin (d + 2), f i = K + 1}
    have : Finite S := finite_sum_eq (d + 2) (K + 1)
    have hsplit : Nat.card S =
        Nat.card {x : S // x.1 0 = 0} + Nat.card {x : S // ¬ x.1 0 = 0} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl (fun x : S => x.1 0 = 0)).symm
    have hzero : Nat.card {x : S // x.1 0 = 0} = (K + 1 + d).choose d := by
      rw [← compCard d (K + 1)]
      refine Nat.card_congr
        { toFun := fun ⟨⟨f, hf⟩, hf0⟩ =>
            ⟨Fin.tail f, by
              change f 0 = 0 at hf0
              rw [Fin.sum_univ_succ, hf0, zero_add] at hf
              exact hf⟩
          invFun := fun ⟨g, hg⟩ =>
            ⟨⟨Fin.cons 0 g, by
              rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
              simpa [Fin.cons_succ] using hg⟩,
             by simp⟩
          left_inv := fun ⟨⟨f, _⟩, hf0⟩ => by
            change f 0 = 0 at hf0
            ext i
            refine Fin.cases ?_ ?_ i
            · exact hf0.symm
            · intro j; simp [Fin.tail]
          right_inv := fun ⟨g, _⟩ => by
            ext i; simp [Fin.tail] }
    have hpos : Nat.card {x : S // ¬ x.1 0 = 0} = (K + (d + 1)).choose (d + 1) := by
      rw [← compCard (d + 1) K]
      refine Nat.card_congr
        { toFun := fun ⟨⟨f, hf⟩, hne⟩ =>
            ⟨Fin.cons (f 0 - 1) (Fin.tail f), by
              change f 0 ≠ 0 at hne
              rw [Fin.sum_univ_succ] at hf ⊢
              simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
              omega⟩
          invFun := fun ⟨g, hg⟩ =>
            ⟨⟨Fin.cons (g 0 + 1) (Fin.tail g), by
              rw [Fin.sum_univ_succ] at hg ⊢
              simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
              omega⟩, by simp⟩
          left_inv := fun ⟨⟨f, _⟩, hne⟩ => by
            change f 0 ≠ 0 at hne
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero]; omega
            · intro j; simp [Fin.tail]
          right_inv := fun ⟨g, _⟩ => by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.cons_zero]; omega
            · intro j; simp [Fin.tail] }
    rw [hsplit, hzero, hpos]
    have hpas : (K + d + 1).choose d + (K + d + 1).choose (d + 1) =
        (K + d + 2).choose (d + 1) := Nat.choose_succ_succ (K + d + 1) d
    have heq1 : K + 1 + d = K + d + 1 := by omega
    have heq2 : K + (d + 1) = K + d + 1 := by omega
    have heq3 : K + 1 + (d + 1) = K + d + 2 := by omega
    rw [heq1, heq2, heq3, hpas]

lemma supportedCompCard {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (hc : 1 ≤ U.card) (K : ℕ) :
    Nat.card {ℓ : α → ℕ // (∀ t, t ∉ U → ℓ t = 0) ∧ ∑ t : α, ℓ t = K} =
      (K + U.card - 1).choose (U.card - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, U.card = d + 1 := ⟨U.card - 1, by omega⟩
  have e : {t : α // t ∈ U} ≃ Fin (d + 1) := U.equivFinOfCardEq hd
  have hsub_idx : K + (d + 1) - 1 = K + d := by omega
  rw [hd, Nat.add_sub_cancel, hsub_idx, ← compCard d K]
  refine Nat.card_congr
    { toFun := fun ⟨ℓ, hsupp, hsum⟩ =>
        ⟨fun i => ℓ (e.symm i).1, by
          have hsub : ∑ t : α, ℓ t = ∑ t ∈ U, ℓ t := by
            symm
            refine Finset.sum_subset (Finset.subset_univ U) ?_
            intro x _ hxU
            exact hsupp x hxU
          rw [← hsum, hsub, ← Finset.sum_coe_sort U]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)⟩
      invFun := fun ⟨f, hf⟩ =>
        ⟨fun t => if ht : t ∈ U then f (e ⟨t, ht⟩) else 0,
         ⟨fun t ht => dif_neg ht, by
          have hsub : (∑ t : α, if ht : t ∈ U then f (e ⟨t, ht⟩) else 0) =
              ∑ t ∈ U, (if ht : t ∈ U then f (e ⟨t, ht⟩) else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ U) ?_
            intro x _ hxU
            exact dif_neg hxU
          rw [hsub, ← Finset.sum_attach U]
          have hatt : (∑ x ∈ U.attach, if ht : x.1 ∈ U then f (e ⟨x.1, ht⟩) else 0) =
              ∑ x ∈ U.attach, f (e x) :=
            Finset.sum_congr rfl (fun x _ => dif_pos x.2)
          rw [hatt, ← Finset.univ_eq_attach, ← hf]
          exact Fintype.sum_equiv e _ _ (fun _ => rfl)⟩⟩
      left_inv := fun ⟨ℓ, hsupp, _⟩ => by
        ext t
        by_cases ht : t ∈ U
        · simp [ht]
        · simp [ht, hsupp t ht]
      right_inv := fun ⟨f, _⟩ => by
        ext i
        simp [(e.symm i).2] }

/-! ### Recursive Binomial Polynomial `choosePoly k` -/

lemma choose_mul_succ_eq : ∀ (n k : ℕ),
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]
    simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have h1 : (n + 1 + 1).choose (k + 1 + 1) = (n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1) :=
      Nat.choose_succ_succ (n + 1) (k + 1)
    have h2 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
      Nat.choose_succ_succ n k
    have ih1 := choose_mul_succ_eq n (k + 1)
    have ih2 := choose_mul_succ_eq n k
    calc (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1)
        = ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by rw [h1]
      _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
            (n + 1).choose (k + 1 + 1) * (k + 1 + 1) := by ring
      _ = (n + 1) * n.choose k + (n.choose k + n.choose (k + 1)) +
            (n + 1) * n.choose (k + 1) := by rw [ih2, h2, ih1]
      _ = (n + 1 + 1) * (n.choose k + n.choose (k + 1)) := by ring
      _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [← h2]

private noncomputable def choosePoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
    Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) *
      (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ)) * choosePoly k

lemma choosePoly_eval_nat (k m : ℕ) :
    (choosePoly k).eval (m : ℚ) = ((m + k).choose k : ℚ) := by
  induction k with
  | zero => simp [choosePoly]
  | succ k ih =>
    simp only [choosePoly, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, ih]
    have hsucc : ((m + (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((m + (k + 1) : ℕ) : ℚ) * ((m + k).choose k : ℚ) := by
      exact_mod_cast (by
        have h := choose_mul_succ_eq (m + k) k
        have heq : m + k + 1 = m + (k + 1) := by omega
        rwa [heq] at h)
    have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (((k + 1 : ℕ) : ℚ)⁻¹ * ((m : ℚ) + ((k + 1 : ℕ) : ℚ)) * ((m + k).choose k : ℚ))
        = (((k + 1 : ℕ) : ℚ)⁻¹ * (((m + (k + 1) : ℕ) : ℚ) * ((m + k).choose k : ℚ))) := by
          push_cast; ring
      _ = (((k + 1 : ℕ) : ℚ)⁻¹ * (((m + (k + 1)).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ))) := by
          rw [hsucc]
      _ = ((m + (k + 1)).choose (k + 1) : ℚ) := by
          field_simp [hne]

lemma choosePoly_eval_neg_one {k : ℕ} (hk : 1 ≤ k) :
    (choosePoly k).eval (-1 : ℚ) = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' with
  | zero =>
    simp [choosePoly]
  | succ k' ih =>
    rw [choosePoly, Polynomial.eval_mul, ih, mul_zero]

lemma choosePoly_natDegree_and_lead (k : ℕ) :
    (choosePoly k).natDegree = k ∧
    (choosePoly k).coeff k = ((k.factorial : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero => simp [choosePoly]
  | succ k ih =>
    obtain ⟨hdeg, hcoeff⟩ := ih
    have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((k.factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    let lin : Polynomial ℚ :=
      Polynomial.C (((k + 1 : ℕ) : ℚ)⁻¹) * (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℚ))
    have hlin_deg : lin.natDegree = 1 := by
      dsimp [lin]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hk_ne), Polynomial.natDegree_X_add_C]
    have hlin_lead : lin.leadingCoeff = ((k + 1 : ℕ) : ℚ)⁻¹ := by
      unfold Polynomial.leadingCoeff
      rw [hlin_deg]
      dsimp [lin]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_one,
          Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero, mul_one]
    have hcp_ne : choosePoly k ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact inv_ne_zero hfac_ne hcoeff.symm
    have hlin_ne : lin ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlin_lead
      exact inv_ne_zero hk_ne hlin_lead.symm
    have hdeg_succ : (choosePoly (k + 1)).natDegree = k + 1 := by
      change (lin * choosePoly k).natDegree = k + 1
      rw [Polynomial.natDegree_mul hlin_ne hcp_ne, hlin_deg, hdeg, add_comm]
    refine ⟨hdeg_succ, ?_⟩
    have hlead : (lin * choosePoly k).leadingCoeff =
        lin.leadingCoeff * (choosePoly k).leadingCoeff := Polynomial.leadingCoeff_mul _ _
    have hcp_lead : (choosePoly k).leadingCoeff = ((k.factorial : ℕ) : ℚ)⁻¹ := by
      unfold Polynomial.leadingCoeff; rw [hdeg, hcoeff]
    have hcoeff_eq_lead : (choosePoly (k + 1)).coeff (k + 1) = (lin * choosePoly k).leadingCoeff := by
      change (lin * choosePoly k).coeff (k + 1) =
        (lin * choosePoly k).coeff (lin * choosePoly k).natDegree
      have hdeg_mul : (lin * choosePoly k).natDegree = k + 1 := hdeg_succ
      rw [hdeg_mul]
    rw [hcoeff_eq_lead, hlead, hlin_lead, hcp_lead, Nat.factorial_succ, ← mul_inv]
    congr 1
    push_cast
    ring

private noncomputable def primColPoly (v c : ℕ) : Polynomial ℚ :=
  if c = 0 then 0 else (choosePoly (c - 1)).comp (Polynomial.X - Polynomial.C (v : ℚ))

lemma primColPoly_natDegree_le {v c : ℕ} :
    (primColPoly v c).natDegree ≤ c - 1 := by
  unfold primColPoly
  split_ifs with hc
  · simp
  · rw [Polynomial.natDegree_comp, (choosePoly_natDegree_and_lead (c - 1)).1,
        Polynomial.natDegree_X_sub_C, mul_one]

lemma primColPoly_coeff_top {v c : ℕ} (hc : 1 ≤ c) :
    (primColPoly v c).coeff (c - 1) = (((c - 1).factorial : ℕ) : ℚ)⁻¹ := by
  have hc0 : c ≠ 0 := by omega
  unfold primColPoly
  rw [if_neg hc0]
  let compP := (choosePoly (c - 1)).comp (Polynomial.X - Polynomial.C (v : ℚ))
  have hdeg_lin : (Polynomial.X - Polynomial.C (v : ℚ)).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  have hlead_lin : (Polynomial.X - Polynomial.C (v : ℚ)).leadingCoeff = 1 :=
    Polynomial.leadingCoeff_X_sub_C _
  obtain ⟨hdeg_cp, hcoeff_cp⟩ := choosePoly_natDegree_and_lead (c - 1)
  have hcp_lead : (choosePoly (c - 1)).leadingCoeff = (((c - 1).factorial : ℕ) : ℚ)⁻¹ := by
    unfold Polynomial.leadingCoeff; rw [hdeg_cp, hcoeff_cp]
  have hdeg_comp : compP.natDegree = c - 1 := by
    dsimp [compP]
    rw [Polynomial.natDegree_comp, hdeg_cp, hdeg_lin, mul_one]
  have hcoeff_eq_lead : compP.coeff (c - 1) = compP.leadingCoeff := by
    unfold Polynomial.leadingCoeff; rw [hdeg_comp]
  change compP.coeff (c - 1) = _
  rw [hcoeff_eq_lead]
  dsimp [compP]
  rw [Polynomial.leadingCoeff_comp (by rw [hdeg_lin]; norm_num),
      hlead_lin, one_pow, mul_one, hcp_lead]

lemma primColPoly_eval_ge {v c n : ℕ} (hc : 1 ≤ c) (hn : v ≤ n) :
    (primColPoly v c).eval (n : ℚ) = (((n - v + (c - 1)).choose (c - 1) : ℕ) : ℚ) := by
  have hc0 : c ≠ 0 := by omega
  unfold primColPoly
  rw [if_neg hc0, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub : (n : ℚ) - (v : ℚ) = ((n - v : ℕ) : ℚ) := (Nat.cast_sub hn).symm
  rw [hsub, choosePoly_eval_nat]

lemma primColPoly_eval_pred_self {d c : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) :
    (primColPoly d c).eval ((d - 1 : ℕ) : ℚ) = 0 := by
  have hc0 : c ≠ 0 := by omega
  unfold primColPoly
  rw [if_neg hc0, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hsub : ((d - 1 : ℕ) : ℚ) - (d : ℚ) = -1 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  rw [hsub]
  exact choosePoly_eval_neg_one (by omega)

/-! ### Univariate Uniqueness and Bivariate Lagrange Interpolation (`Lemma 3.6`) -/

private def interpNodes (d : ℕ) : Finset ℕ :=
  Finset.Icc (d - 1) (2 * d - 3)

lemma interpNodes_card {d : ℕ} (hd : 3 ≤ d) :
    (interpNodes d).card = d - 1 := by
  unfold interpNodes
  rw [Nat.card_Icc]
  omega

lemma poly_eq_of_agree_on_interpNodes {d : ℕ} (hd : 3 ≤ d)
    {f g : Polynomial ℚ}
    (hf : f.natDegree ≤ d - 2) (hg : g.natDegree ≤ d - 2)
    (hagree : ∀ a ∈ interpNodes d, f.eval (a : ℚ) = g.eval (a : ℚ)) :
    f = g := by
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (interpNodes d).image (Nat.cast : ℕ → ℚ)
  have hS_card : S.card = d - 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, interpNodes_card hd]
  have hS_sub : S ⊆ (f - g).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hagree a ha, sub_self]
  have hcard_le : S.card ≤ (f - g).natDegree := by
    calc S.card ≤ (f - g).roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
  have hdeg_le : (f - g).natDegree ≤ d - 2 :=
    (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  omega

private noncomputable def lagBasis (d a : ℕ) : Polynomial ℚ :=
  ∏ b ∈ (interpNodes d).erase a,
    Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (b : ℚ))

lemma lagBasis_eval_self {d a : ℕ} :
    (lagBasis d a).eval (a : ℚ) = 1 := by
  unfold lagBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  rw [Finset.mem_erase] at hb
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have hne : (a : ℚ) - (b : ℚ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne hb.1.symm)
  exact inv_mul_cancel₀ hne

lemma lagBasis_eval_other {d a b : ℕ} (hb : b ∈ interpNodes d) (hne : b ≠ a) :
    (lagBasis d a).eval (b : ℚ) = 0 := by
  unfold lagBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hb⟩) ?_
  simp

lemma lagBasis_natDegree_le {d a : ℕ} (hd : 3 ≤ d) (ha : a ∈ interpNodes d) :
    (lagBasis d a).natDegree ≤ d - 2 := by
  unfold lagBasis
  calc (∏ b ∈ (interpNodes d).erase a,
          Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (b : ℚ))).natDegree
      ≤ ∑ b ∈ (interpNodes d).erase a,
          (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) *
            (Polynomial.X - Polynomial.C (b : ℚ))).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _b ∈ (interpNodes d).erase a, 1 := by
        refine Finset.sum_le_sum fun b _ => ?_
        calc (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹) *
                (Polynomial.X - Polynomial.C (b : ℚ))).natDegree
            ≤ (Polynomial.C (((a : ℚ) - (b : ℚ))⁻¹)).natDegree +
                (Polynomial.X - Polynomial.C (b : ℚ)).natDegree := Polynomial.natDegree_mul_le
          _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C]
          _ = 1 := zero_add 1
    _ = ((interpNodes d).erase a).card := by simp
    _ = d - 2 := by
        rw [Finset.card_erase_of_mem ha, interpNodes_card hd]
        omega

lemma sum_lagBasis_eq_one {d : ℕ} (hd : 3 ≤ d) :
    ∑ a ∈ interpNodes d, lagBasis d a = 1 := by
  refine poly_eq_of_agree_on_interpNodes hd ?_ ?_ ?_
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun a ha => lagBasis_natDegree_le hd ha⟩
  · simp
  · intro b hb
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one, Finset.sum_eq_single b]
    · exact lagBasis_eval_self
    · intro a _ hne; exact lagBasis_eval_other hb hne.symm
    · intro hnot; exact False.elim (hnot hb)

/-! ## Column Extremum Decomposition and Degree-2 Classification (`degreeCount 2 m n = 4`) -/

private def colExtSet {m n : ℕ} (h : Fin m × Fin n → ℤ) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => isHeightExtremum h (i, j)

lemma heightExtremumCount_eq_sum_cols {m n : ℕ} (h : Fin m × Fin n → ℤ) :
    heightExtremumCount h = ∑ j : Fin n, (colExtSet h j).card := by
  unfold heightExtremumCount heightExtremumFinset colExtSet
  have hbij : (Finset.univ.filter fun u : Fin m × Fin n => isHeightExtremum h u).card =
      (Finset.univ.biUnion fun j : Fin n =>
        (Finset.univ.filter fun i : Fin m => isHeightExtremum h (i, j)).map
          ⟨fun i => (i, j), fun _ _ heq => (Prod.mk.inj heq).1⟩).card := by
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · intro h0
      exact ⟨j, i, h0, rfl⟩
    · rintro ⟨j', i', h0, heq⟩
      change (i', j') = (i, j) at heq
      cases heq
      exact h0
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => Finset.card_map _
  · intro j1 _ j2 _ hne s hs1 hs2 x hx
    have h1 := hs1 hx
    have h2 := hs2 hx
    simp only [Finset.mem_map] at h1 h2
    rcases h1 with ⟨i1, _, eq1⟩
    rcases h2 with ⟨i2, _, eq2⟩
    change (i1, j1) = x at eq1
    change (i2, j2) = x at eq2
    exact False.elim (hne ((Prod.mk.inj (eq1.trans eq2.symm)).2))

private def occCols {m n : ℕ} (h : Fin m × Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun j => 0 < (colExtSet h j).card

lemma left_boundary_occ_and_uniform {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    ⟨0, by omega⟩ ∈ occCols h ∧
    ((colExtSet h ⟨0, by omega⟩).card ≤ 1 →
      ∀ i : Fin m, h (i, ⟨1, by omega⟩) - h (i, ⟨0, by omega⟩) =
        h (⟨0, by omega⟩, ⟨1, by omega⟩) - h (⟨0, by omega⟩, ⟨0, by omega⟩)) := by
  have hprop := boundary_col_properties hm hn hh ⟨0, by omega⟩ ⟨1, by omega⟩ (by
    intro ⟨j, hj⟩
    simp only [Fin.ext_iff]
    omega)
  refine ⟨?_, hprop.2⟩
  rw [occCols, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Finset.card_pos.mpr ?_⟩
  rcases hprop.1 with ⟨i, hi⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

lemma right_boundary_occ_and_uniform {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    ⟨n - 1, by omega⟩ ∈ occCols h ∧
    ((colExtSet h ⟨n - 1, by omega⟩).card ≤ 1 →
      ∀ i : Fin m, h (i, ⟨n - 1, by omega⟩) - h (i, ⟨n - 2, by omega⟩) =
        h (⟨0, by omega⟩, ⟨n - 1, by omega⟩) - h (⟨0, by omega⟩, ⟨n - 2, by omega⟩)) := by
  have hprop := boundary_col_properties hm hn hh ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ (by
    intro ⟨j, hj⟩
    simp only [Fin.ext_iff]
    omega)
  refine ⟨?_, fun hle i => ?_⟩
  · rw [occCols, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.card_pos.mpr ?_⟩
    rcases hprop.1 with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · have heq := hprop.2 hle i
    linarith

lemma occCols_card_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) :
    2 ≤ (occCols h).card ∧ (occCols h).card ≤ heightExtremumCount h := by
  have hL := (left_boundary_occ_and_uniform hm hn hh).1
  have hR := (right_boundary_occ_and_uniform hm hn hh).1
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro heq; have := Fin.ext_iff.mp heq; dsimp at this; omega
  refine ⟨Finset.one_lt_card.mpr ⟨_, hL, _, hR, hne⟩, ?_⟩
  rw [heightExtremumCount_eq_sum_cols]
  calc (occCols h).card = ∑ _j ∈ occCols h, 1 := by simp
    _ ≤ ∑ j ∈ occCols h, (colExtSet h j).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [occCols, Finset.mem_filter] at hj
        exact hj.2
    _ ≤ ∑ j ∈ Finset.univ, (colExtSet h j).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### Exact Classification of Minimum-Flip Heights (`degreeCount 2 m n = 4`) -/

private def flatHeight (m n : ℕ) (p : Bool × Bool) (u : Fin m × Fin n) : ℤ :=
  (if p.1 then 1 else -1) * (u.1.val : ℤ) + (if p.2 then 1 else -1) * (u.2.val : ℤ)

lemma flatHeight_isNormHeight {m n : ℕ} (p : Bool × Bool) :
    IsNormHeight (flatHeight m n p) := by
  refine ⟨fun u hu => ?_, fun u v huv => ?_⟩
  · have h1 : u.1.val = 0 := by omega
    have h2 : u.2.val = 0 := by omega
    simp [flatHeight, h1, h2]
  · rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases v with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    unfold adj1 at huv; dsimp at huv
    unfold flatHeight; dsimp
    cases p.1 <;> cases p.2 <;> simp <;> omega

lemma flatHeight_extremumCount {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Bool × Bool) :
    heightExtremumCount (flatHeight m n p) = 2 := by
  rcases p with ⟨b1, b2⟩
  let umin : Fin m × Fin n :=
    (⟨if b1 then 0 else m - 1, by split_ifs <;> omega⟩,
     ⟨if b2 then 0 else n - 1, by split_ifs <;> omega⟩)
  let umax : Fin m × Fin n :=
    (⟨if b1 then m - 1 else 0, by split_ifs <;> omega⟩,
     ⟨if b2 then n - 1 else 0, by split_ifs <;> omega⟩)
  have hne : umin ≠ umax := by
    intro heq
    have hfst : umin.1.val = umax.1.val := congr_arg (fun x => x.1.val) heq
    dsimp [umin, umax] at hfst
    cases b1 <;> simp at hfst <;> omega
  have hset : heightExtremumFinset (flatHeight m n (b1, b2)) = {umin, umax} := by
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [heightExtremumFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    dsimp [umin, umax]
    constructor
    · intro hext
      have h_no_int_i : ¬ (0 < i ∧ i + 1 < m) := by
        rintro ⟨hi0, hi1⟩
        have hadj_up : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i - 1, by omega⟩, ⟨j, hj⟩) := by
          unfold adj1; dsimp; omega
        have hadj_dn : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i + 1, hi1⟩, ⟨j, hj⟩) := by
          unfold adj1; dsimp; omega
        rcases hext with hp | hn'
        · have e1 := hp _ hadj_up; have e2 := hp _ hadj_dn
          unfold flatHeight at e1 e2; dsimp at e1 e2
          cases b1 <;> cases b2 <;> simp at e1 e2 <;> omega
        · have e1 := hn' _ hadj_up; have e2 := hn' _ hadj_dn
          unfold flatHeight at e1 e2; dsimp at e1 e2
          cases b1 <;> cases b2 <;> simp at e1 e2 <;> omega
      have h_no_int_j : ¬ (0 < j ∧ j + 1 < n) := by
        rintro ⟨hj0, hj1⟩
        have hadj_L : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i, hi⟩, ⟨j - 1, by omega⟩) := by
          unfold adj1; dsimp; omega
        have hadj_R : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i, hi⟩, ⟨j + 1, hj1⟩) := by
          unfold adj1; dsimp; omega
        rcases hext with hp | hn'
        · have e1 := hp _ hadj_L; have e2 := hp _ hadj_R
          unfold flatHeight at e1 e2; dsimp at e1 e2
          cases b1 <;> cases b2 <;> simp at e1 e2 <;> omega
        · have e1 := hn' _ hadj_L; have e2 := hn' _ hadj_R
          unfold flatHeight at e1 e2; dsimp at e1 e2
          cases b1 <;> cases b2 <;> simp at e1 e2 <;> omega
      let iv : Fin m := ⟨if i = 0 then 1 else m - 2, by split_ifs <;> omega⟩
      let jv : Fin n := ⟨if j = 0 then 1 else n - 2, by split_ifs <;> omega⟩
      have hadj_v : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (iv, ⟨j, hj⟩) := by
        unfold adj1; dsimp [iv]; split_ifs <;> omega
      have hadj_h : adj1 (⟨i, hi⟩, ⟨j, hj⟩) (⟨i, hi⟩, jv) := by
        unfold adj1; dsimp [jv]; split_ifs <;> omega
      rcases hext with hp | hn'
      · have ev := hp _ hadj_v; have eh := hp _ hadj_h
        unfold flatHeight at ev eh; dsimp [iv, jv] at ev eh
        cases b1 <;> cases b2 <;> simp at ev eh ⊢ <;> split_ifs at ev eh <;> omega
      · have ev := hn' _ hadj_v; have eh := hn' _ hadj_h
        unfold flatHeight at ev eh; dsimp [iv, jv] at ev eh
        cases b1 <;> cases b2 <;> simp at ev eh ⊢ <;> split_ifs at ev eh <;> omega
    · rintro (⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩)
      · left
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold flatHeight; dsimp
        cases b1 <;> cases b2 <;> simp at hi_eq hj_eq ⊢ <;> omega
      · right
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold flatHeight; dsimp
        cases b1 <;> cases b2 <;> simp at hi_eq hj_eq ⊢ <;> omega
  unfold heightExtremumCount
  rw [hset, Finset.card_pair hne]

lemma normHeightCount_two_eq_four {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    normHeightCount 2 m n = 4 := by
  have hcard4 : Nat.card (Bool × Bool) = 4 := by simp [Nat.card_eq_fintype_card]
  rw [← hcard4]
  unfold normHeightCount
  refine Nat.card_congr
    { toFun := fun ⟨h, _hh, _hd⟩ =>
        (decide (h (⟨1, by omega⟩, ⟨0, by omega⟩) = 1),
         decide (h (⟨0, by omega⟩, ⟨1, by omega⟩) = 1))
      invFun := fun p =>
        ⟨flatHeight m n p, flatHeight_isNormHeight p, flatHeight_extremumCount hm hn p⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨h, hh, hd⟩
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hsum : ∑ j0 : Fin n, (colExtSet h j0).card = 2 :=
      (heightExtremumCount_eq_sum_cols h).symm.trans hd
    have hL := left_boundary_occ_and_uniform hm hn hh
    have hR := right_boundary_occ_and_uniform hm hn hh
    have hL_pos : 0 < (colExtSet h ⟨0, by omega⟩).card :=
      (Finset.mem_filter.mp hL.1).2
    have hR_pos : 0 < (colExtSet h ⟨n - 1, by omega⟩).card :=
      (Finset.mem_filter.mp hR.1).2
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro heq; have := Fin.ext_iff.mp heq; dsimp at this; omega
    have hpair_le : (colExtSet h ⟨0, by omega⟩).card +
        (colExtSet h ⟨n - 1, by omega⟩).card ≤ 2 := by
      have hsub : ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun j0 => (colExtSet h j0).card) hsub
      rw [Finset.sum_pair h0_ne, hsum] at this
      exact this
    have hL1 : (colExtSet h ⟨0, by omega⟩).card ≤ 1 := by omega
    have hmid_zero : ∀ q : ℕ, (hq : 0 < q) → (hq_lt : q + 1 < n) →
        (colExtSet h ⟨q, by omega⟩).card = 0 := by
      intro q hq hq_lt
      by_contra hne0
      have hq_pos : 0 < (colExtSet h ⟨q, by omega⟩).card := by omega
      have hsub : ({⟨0, by omega⟩, ⟨q, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆
          Finset.univ := Finset.subset_univ _
      have hsum3 := Finset.sum_le_sum_of_subset (f := fun j0 => (colExtSet h j0).card) hsub
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_pair (by simp [Fin.ext_iff]; omega), hsum] at hsum3
      omega
    let s2 : ℤ := h (⟨0, by omega⟩, ⟨1, by omega⟩) - h (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hs2_step : ∀ q : ℕ, (hq : q + 1 < n) → ∀ r : Fin m,
        h (r, ⟨q + 1, hq⟩) - h (r, ⟨q, by omega⟩) = s2 := by
      intro q
      induction q with
      | zero =>
        intro hq r
        exact hL.2 hL1 r
      | succ q ih =>
        intro hq r
        have hq0 : q + 1 < n := by omega
        have hn3 : 3 ≤ n := by omega
        have hno_ext : ∀ r' : Fin m, ¬ isHeightExtremum h (r', ⟨q + 1, hq0⟩) := by
          intro r' hr'
          have hmem : r' ∈ colExtSet h ⟨q + 1, hq0⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
          have hpos : 0 < (colExtSet h ⟨q + 1, hq0⟩).card := Finset.card_pos.mpr ⟨r', hmem⟩
          have hz := hmid_zero (q + 1) (by omega) hq
          omega
        obtain ⟨s, _, hs⟩ := (frozen_interior_column_iff hm hn3 hh ⟨q + 1, hq0⟩
          (show 0 < q + 1 by omega) hq).mp hno_ext
        have ⟨h_in, h_out⟩ := hs r
        have ih_r := ih hq0 r
        have heq_q : (⟨(⟨q + 1, hq0⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨q, by omega⟩ :=
          Fin.ext (show q + 1 - 1 = q by omega)
        rw [heq_q] at h_in
        linarith
    -- Same argument on transposeHeight h gives constant vertical step s1!
    let ht := transposeHeight h
    have hht : IsNormHeight ht := isNormHeight_transpose hh
    have hdt : heightExtremumCount ht = 2 := (heightExtremumCount_transpose h).trans hd
    have hsum_t : ∑ i0 : Fin m, (colExtSet ht i0).card = 2 :=
      (heightExtremumCount_eq_sum_cols ht).symm.trans hdt
    have hLt := left_boundary_occ_and_uniform hn hm hht
    have hRt := right_boundary_occ_and_uniform hn hm hht
    have hLt_pos : 0 < (colExtSet ht ⟨0, by omega⟩).card := (Finset.mem_filter.mp hLt.1).2
    have hRt_pos : 0 < (colExtSet ht ⟨m - 1, by omega⟩).card := (Finset.mem_filter.mp hRt.1).2
    have h0_net : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      intro heq; have := Fin.ext_iff.mp heq; dsimp at this; omega
    have hLt1 : (colExtSet ht ⟨0, by omega⟩).card ≤ 1 := by
      have hsub : ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun i0 => (colExtSet ht i0).card) hsub
      rw [Finset.sum_pair h0_net, hsum_t] at this
      omega
    have hmidt_zero : ∀ p : ℕ, (hp : 0 < p) → (hp_lt : p + 1 < m) →
        (colExtSet ht ⟨p, by omega⟩).card = 0 := by
      intro p hp hp_lt
      by_contra hne0
      have hp_pos : 0 < (colExtSet ht ⟨p, by omega⟩).card := by omega
      have hsub : ({⟨0, by omega⟩, ⟨p, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ⊆
          Finset.univ := Finset.subset_univ _
      have hsum3 := Finset.sum_le_sum_of_subset (f := fun i0 => (colExtSet ht i0).card) hsub
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
          Finset.sum_pair (by simp [Fin.ext_iff]; omega), hsum_t] at hsum3
      omega
    let s1 : ℤ := h (⟨1, by omega⟩, ⟨0, by omega⟩) - h (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hs1_col0 : ∀ p : ℕ, (hp : p + 1 < m) →
        h (⟨p + 1, hp⟩, ⟨0, by omega⟩) - h (⟨p, by omega⟩, ⟨0, by omega⟩) = s1 := by
      intro p
      induction p with
      | zero =>
        intro _hp
        rfl
      | succ p ih =>
        intro hp
        have hp0 : p + 1 < m := by omega
        have hm3 : 3 ≤ m := by omega
        have hno_ext : ∀ c' : Fin n, ¬ isHeightExtremum ht (c', ⟨p + 1, hp0⟩) := by
          intro c' hc'
          have hmem : c' ∈ colExtSet ht ⟨p + 1, hp0⟩ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
          have hpos : 0 < (colExtSet ht ⟨p + 1, hp0⟩).card := Finset.card_pos.mpr ⟨c', hmem⟩
          have hz := hmidt_zero (p + 1) (by omega) hp
          omega
        obtain ⟨s, _, hs⟩ := (frozen_interior_column_iff hn hm3 hht ⟨p + 1, hp0⟩
          (show 0 < p + 1 by omega) hp).mp hno_ext
        have ⟨h_in, h_out⟩ := hs ⟨0, by omega⟩
        have ih0 := ih hp0
        have heq_p : (⟨(⟨p + 1, hp0⟩ : Fin m).val - 1, by omega⟩ : Fin m) = ⟨p, by omega⟩ :=
          Fin.ext (show p + 1 - 1 = p by omega)
        rw [heq_p] at h_in
        dsimp [ht, transposeHeight] at h_in h_out
        linarith
    have h00 : h (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := hh.1 _ rfl
    have hcol0_val : ∀ p (hp : p < m), h (⟨p, hp⟩, ⟨0, by omega⟩) = s1 * (p : ℤ) := by
      intro p
      induction p with
      | zero => intro _hp; simp [h00]
      | succ p ih =>
        intro hp
        have hstep := hs1_col0 p hp
        have ih0 := ih (by omega)
        push_cast; linarith
    have h_val : ∀ q (hq : q < n), h (⟨i, hi⟩, ⟨q, hq⟩) = s1 * (i : ℤ) + s2 * (q : ℤ) := by
      intro q
      induction q with
      | zero => intro _hq; simp [hcol0_val i hi]
      | succ q ih =>
        intro hq
        have hstep := hs2_step q hq ⟨i, hi⟩
        have ih0 := ih (by omega)
        push_cast; linarith
    have hs1_u : s1 = 1 ∨ s1 = -1 := by
      have := hh.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩)
        (by unfold adj1; dsimp)
      dsimp [s1]; omega
    have hs2_u : s2 = 1 ∨ s2 = -1 := by
      have := hh.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
        (by unfold adj1; dsimp)
      dsimp [s2]; omega
    have h10 : h (⟨1, by omega⟩, ⟨0, by omega⟩) = s1 := by linarith [h00]
    have h01 : h (⟨0, by omega⟩, ⟨1, by omega⟩) = s2 := by linarith [h00]
    dsimp [flatHeight]
    rw [h10, h01, h_val j hj]
    rcases hs1_u with h1 | h1 <;> rcases hs2_u with h2 | h2 <;> simp [h1, h2]
  · rintro ⟨b1, b2⟩
    ext <;> dsimp [flatHeight] <;> cases b1 <;> cases b2 <;> simp

/-! ## Column-Primitive Heights, Uniform Column Gaps, and Exact Expansion Bijection -/

private def isUniformColGap {m v : ℕ} (P : Fin m × Fin v → ℤ) (t : Fin (v - 1)) : Prop :=
  ∀ i1 i2 : Fin m,
    P (i1, ⟨t.val + 1, by omega⟩) - P (i1, ⟨t.val, by omega⟩) =
    P (i2, ⟨t.val + 1, by omega⟩) - P (i2, ⟨t.val, by omega⟩)

private instance instDecidableIsUniformColGap {m v : ℕ} (P : Fin m × Fin v → ℤ) (t : Fin (v - 1)) :
    Decidable (isUniformColGap P t) := by
  unfold isUniformColGap; infer_instance

private def uniformGapFinset {m v : ℕ} (P : Fin m × Fin v → ℤ) : Finset (Fin (v - 1)) :=
  Finset.univ.filter (isUniformColGap P)

private def IsPrimHeight {m v : ℕ} (d : ℕ) (P : Fin m × Fin v → ℤ) : Prop :=
  IsNormHeight P ∧ (∀ j : Fin v, 0 < (colExtSet P j).card) ∧ heightExtremumCount P = d

private abbrev PrimHeight (m v d : ℕ) : Type :=
  {P : Fin m × Fin v → ℤ // IsPrimHeight d P}

lemma finite_normHeight_subtype {m v : ℕ} (hm : 1 ≤ m) (hv : 1 ≤ v)
    (Q : (Fin m × Fin v → ℤ) → Prop) :
    Finite {P : Fin m × Fin v → ℤ // IsNormHeight P ∧ Q P} := by
  refine Finite.of_injective
    (fun (x : {P : Fin m × Fin v → ℤ // IsNormHeight P ∧ Q P}) (u : Fin m × Fin v) =>
      (x.1 u : ZMod 3)) ?_
  intro ⟨P1, h1, _⟩ ⟨P2, h2, _⟩ heq
  ext u
  have u1 := liftHeight_unique hm hv h1
  have u2 := liftHeight_unique hm hv h2
  have hfn : (fun w => (P1 w : ZMod 3)) = (fun w => (P2 w : ZMod 3)) := heq
  calc P1 u = liftHeight hm hv (fun w => (P1 w : ZMod 3)) u := (congr_fun u1 u).symm
    _ = liftHeight hm hv (fun w => (P2 w : ZMod 3)) u := by rw [hfn]
    _ = P2 u := congr_fun u2 u

lemma finite_primHeight {m v : ℕ} (hm : 1 ≤ m) (hv : 1 ≤ v) (d : ℕ) :
    Finite (PrimHeight m v d) :=
  finite_normHeight_subtype hm hv (fun P => (∀ j : Fin v, 0 < (colExtSet P j).card) ∧ heightExtremumCount P = d)

private abbrev ExpVec {m v d : ℕ} (P : PrimHeight m v d) (n : ℕ) : Type :=
  {ℓ : Fin (v - 1) → ℕ //
    (∀ t, t ∉ uniformGapFinset P.1 → ℓ t = 0) ∧ (∑ t : Fin (v - 1), ℓ t) + v = n}

lemma finite_expVec {m v d : ℕ} (P : PrimHeight m v d) (n : ℕ) :
    Finite (ExpVec P n) := by
  refine Finite.of_injective
    (fun (x : ExpVec P n) (t : Fin (v - 1)) =>
      (⟨x.1 t, Nat.lt_succ_of_le (by
        have hle : x.1 t ≤ ∑ s : Fin (v - 1), x.1 s :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        have hsum := x.2.2
        omega)⟩ : Fin (n + 1))) ?_
  intro ⟨ℓ1, _⟩ ⟨ℓ2, _⟩ heq
  ext t
  exact Fin.ext_iff.mp (congr_fun heq t)

lemma card_expVec_of_lt {m v d n : ℕ} (P : PrimHeight m v d) (hlt : n < v) :
    Nat.card (ExpVec P n) = 0 := by
  have hemp : IsEmpty (ExpVec P n) := ⟨fun ⟨ℓ, _, hsum⟩ => by omega⟩
  exact @Nat.card_of_isEmpty _ hemp

lemma card_expVec_of_zero_gaps {m v d n : ℕ} (P : PrimHeight m v d)
    (hc : (uniformGapFinset P.1).card = 0) (hne : v < n) :
    Nat.card (ExpVec P n) = 0 := by
  have hemp : IsEmpty (ExpVec P n) := ⟨fun ⟨ℓ, hsupp, hsum⟩ => by
    have hempty : uniformGapFinset P.1 = ∅ := Finset.card_eq_zero.mp hc
    have hall0 : ∀ t : Fin (v - 1), ℓ t = 0 := fun t => hsupp t (by simp [hempty])
    have hsum0 : ∑ t : Fin (v - 1), ℓ t = 0 := Finset.sum_eq_zero fun t _ => hall0 t
    omega⟩
  exact @Nat.card_of_isEmpty _ hemp

lemma card_expVec_of_pos_gaps {m v d n : ℕ} (P : PrimHeight m v d)
    (hc : 1 ≤ (uniformGapFinset P.1).card) (hvn : v ≤ n) :
    Nat.card (ExpVec P n) =
      (n - v + (uniformGapFinset P.1).card - 1).choose ((uniformGapFinset P.1).card - 1) := by
  rw [← supportedCompCard (uniformGapFinset P.1) hc (n - v)]
  refine Nat.card_congr
    { toFun := fun ⟨ℓ, hsupp, hsum⟩ => ⟨ℓ, hsupp, by omega⟩
      invFun := fun ⟨ℓ, hsupp, hsum⟩ => ⟨ℓ, hsupp, by omega⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-! ### Position Map `posOf` and Gap Lookup `gapIdx` -/

private def posOf {v : ℕ} (ℓ : Fin (v - 1) → ℕ) (k : ℕ) : ℕ :=
  k + ∑ t ∈ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k), ℓ t

lemma posOf_zero {v : ℕ} (ℓ : Fin (v - 1) → ℕ) : posOf ℓ 0 = 0 := by
  simp [posOf]

lemma posOf_succ {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k : ℕ} (hk : k < v - 1) :
    posOf ℓ (k + 1) = posOf ℓ k + 1 + ℓ ⟨k, hk⟩ := by
  unfold posOf
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
      insert (⟨k, hk⟩ : Fin (v - 1)) (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
    ext ⟨t, ht⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]
  omega

lemma posOf_mono_lt {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k1 k2 : ℕ}
    (hlt : k1 < k2) (hk2 : k2 ≤ v - 1) :
    posOf ℓ k1 < posOf ℓ k2 := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    have hk2_lt : k2 < v - 1 := by omega
    rw [posOf_succ ℓ hk2_lt]
    by_cases heq : k1 = k2
    · subst heq; omega
    · have := ih (by omega) (by omega); omega

lemma posOf_mono_le {v : ℕ} (ℓ : Fin (v - 1) → ℕ) {k1 k2 : ℕ}
    (hle : k1 ≤ k2) (hk2 : k2 ≤ v - 1) :
    posOf ℓ k1 ≤ posOf ℓ k2 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact (posOf_mono_lt ℓ hlt hk2).le

lemma posOf_last {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) :
    posOf ℓ (v - 1) = n - 1 := by
  unfold posOf
  have huniv : (Finset.univ.filter fun t : Fin (v - 1) => t.val < v - 1) = Finset.univ := by
    ext t; simp
  rw [huniv]
  omega

private noncomputable def gapIdx {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (q : ℕ) (hq : q + 1 < n) : Fin (v - 1) := by
  classical
  have hex : ∃ k : ℕ, k < v - 1 ∧ q < posOf ℓ (k + 1) := by
    refine ⟨v - 2, by omega, ?_⟩
    have heq : v - 2 + 1 = v - 1 := by omega
    rw [heq, posOf_last hv ℓ hsum]
    omega
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

lemma gapIdx_bounds {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (q : ℕ) (hq : q + 1 < n) :
    posOf ℓ (gapIdx hv ℓ hsum q hq).val ≤ q ∧
    q < posOf ℓ ((gapIdx hv ℓ hsum q hq).val + 1) := by
  classical
  unfold gapIdx
  let hex : ∃ k : ℕ, k < v - 1 ∧ q < posOf ℓ (k + 1) := ⟨v - 2, by omega, by
    have heq : v - 2 + 1 = v - 1 := by omega
    rw [heq, posOf_last hv ℓ hsum]; omega⟩
  have hspec := Nat.find_spec hex
  refine ⟨?_, hspec.2⟩
  dsimp
  by_cases h0 : Nat.find hex = 0
  · rw [h0, posOf_zero]; exact Nat.zero_le q
  · have hprev : Nat.find hex - 1 < Nat.find hex := by omega
    have hnot := Nat.find_min hex hprev
    push Not at hnot
    have heq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    have hle := hnot (by omega)
    rwa [heq] at hle

lemma gapIdx_eq_iff {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (q : ℕ) (hq : q + 1 < n) (t : Fin (v - 1)) :
    gapIdx hv ℓ hsum q hq = t ↔ posOf ℓ t.val ≤ q ∧ q < posOf ℓ (t.val + 1) := by
  constructor
  · rintro rfl
    exact gapIdx_bounds hv ℓ hsum q hq
  · rintro ⟨hlo, hhi⟩
    have ⟨glo, ghi⟩ := gapIdx_bounds hv ℓ hsum q hq
    set g := gapIdx hv ℓ hsum q hq
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_pos := posOf_mono_le ℓ (by omega : g.val + 1 ≤ t.val) (by omega)
      omega
    · have hle_pos := posOf_mono_le ℓ (by omega : t.val + 1 ≤ g.val) (by omega)
      omega

/-! ### Expansion Map `expandPrim` and Its Exact Properties -/

private noncomputable def expandPrim {m v d n : ℕ} (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n) (u : Fin m × Fin n) : ℤ :=
  P.1 (u.1, ⟨0, by omega⟩) +
    ∑ q ∈ Finset.range u.2.val,
      if hq : q + 1 < n then
        let t := gapIdx hv ℓ.1 ℓ.2.2 q hq
        P.1 (u.1, ⟨t.val + 1, by omega⟩) - P.1 (u.1, ⟨t.val, by omega⟩)
      else 0

lemma expandPrim_horiz_succ {m v d n : ℕ} (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n) (i : Fin m) (q : ℕ) (hq : q + 1 < n) :
    expandPrim hv P ℓ (i, ⟨q + 1, hq⟩) - expandPrim hv P ℓ (i, ⟨q, by omega⟩) =
      P.1 (i, ⟨(gapIdx hv ℓ.1 ℓ.2.2 q hq).val + 1, by omega⟩) -
        P.1 (i, ⟨(gapIdx hv ℓ.1 ℓ.2.2 q hq).val, by omega⟩) := by
  simp only [expandPrim, Finset.sum_range_succ, dif_pos hq]
  ring

lemma expandPrim_at_pos {m v d n : ℕ} (hm : 1 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n)
    (k : ℕ) (hk : k < v) (hpos_lt : posOf ℓ.1 k < n) (i : Fin m) :
    expandPrim hv P ℓ (i, ⟨posOf ℓ.1 k, hpos_lt⟩) =
      P.1 (i, ⟨k, hk⟩) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k),
          (ℓ.1 t : ℤ) * (P.1 (⟨0, hm⟩, ⟨t.val + 1, by omega⟩) - P.1 (⟨0, hm⟩, ⟨t.val, by omega⟩)) := by
  induction k with
  | zero =>
    have hp0 : (⟨posOf ℓ.1 0, hpos_lt⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext (posOf_zero ℓ.1)
    rw [hp0]
    simp [expandPrim]
  | succ k ih =>
    have hk_lt : k < v - 1 := by omega
    have hpos_k_lt : posOf ℓ.1 k < n := by
      have := posOf_mono_lt ℓ.1 (by omega : k < k + 1) (by omega)
      omega
    have ih_k := ih (by omega) hpos_k_lt
    have hp_succ := posOf_succ ℓ.1 hk_lt
    -- Sum of steps from posOf k to posOf (k + 1) has (ℓ k + 1) identical steps using gap k!
    have hblock : ∀ r : ℕ, (hr : r ≤ ℓ.1 ⟨k, hk_lt⟩ + 1) →
        (hr_lt : posOf ℓ.1 k + r < n) →
        expandPrim hv P ℓ (i, ⟨posOf ℓ.1 k + r, hr_lt⟩) =
          expandPrim hv P ℓ (i, ⟨posOf ℓ.1 k, hpos_k_lt⟩) +
            (r : ℤ) * (P.1 (i, ⟨k + 1, hk⟩) - P.1 (i, ⟨k, by omega⟩)) := by
      intro r
      induction r with
      | zero =>
        intro _ hr_lt
        have heq : (⟨posOf ℓ.1 k + 0, hr_lt⟩ : Fin n) = ⟨posOf ℓ.1 k, hpos_k_lt⟩ :=
          Fin.ext (show posOf ℓ.1 k + 0 = posOf ℓ.1 k by omega)
        rw [heq]; simp
      | succ r ihr =>
        intro hr hr_lt
        have hr0_lt : posOf ℓ.1 k + r < n := by omega
        have ihr0 := ihr (by omega) hr0_lt
        have hstep := expandPrim_horiz_succ hv P ℓ i (posOf ℓ.1 k + r) hr_lt
        have hg_eq : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 k + r) hr_lt = ⟨k, hk_lt⟩ := by
          rw [gapIdx_eq_iff]
          dsimp
          omega
        have heq_f : (⟨posOf ℓ.1 k + (r + 1), hr_lt⟩ : Fin n) = ⟨posOf ℓ.1 k + r + 1, hr_lt⟩ :=
          Fin.ext (show posOf ℓ.1 k + (r + 1) = posOf ℓ.1 k + r + 1 by omega)
        rw [heq_f]
        have hstep' : expandPrim hv P ℓ (i, ⟨posOf ℓ.1 k + r + 1, hr_lt⟩) -
            expandPrim hv P ℓ (i, ⟨posOf ℓ.1 k + r, hr0_lt⟩) =
            P.1 (i, ⟨k + 1, hk⟩) - P.1 (i, ⟨k, by omega⟩) := by
          simpa [hg_eq] using hstep
        push_cast
        linarith
    have hb := hblock (ℓ.1 ⟨k, hk_lt⟩ + 1) (le_refl _) (by omega)
    have heq_pos : (⟨posOf ℓ.1 (k + 1), hpos_lt⟩ : Fin n) =
        ⟨posOf ℓ.1 k + (ℓ.1 ⟨k, hk_lt⟩ + 1), by omega⟩ :=
      Fin.ext (show posOf ℓ.1 (k + 1) = posOf ℓ.1 k + (ℓ.1 ⟨k, hk_lt⟩ + 1) by omega)
    rw [heq_pos, hb, ih_k]
    have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
        insert (⟨k, hk_lt⟩ : Fin (v - 1)) (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
      ext ⟨t, ht⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_insert (by simp)]
    by_cases hℓ0 : ℓ.1 ⟨k, hk_lt⟩ = 0
    · simp only [hℓ0, Nat.cast_zero, zero_add, zero_mul]
      ring
    · have hunif : ⟨k, hk_lt⟩ ∈ uniformGapFinset P.1 := by
        by_contra hnot
        exact hℓ0 (ℓ.2.1 ⟨k, hk_lt⟩ hnot)
      rw [uniformGapFinset, Finset.mem_filter] at hunif
      have heq_step := hunif.2 i ⟨0, hm⟩
      dsimp at heq_step
      have heq_mul :
          (ℓ.1 ⟨k, hk_lt⟩ : ℤ) * (P.1 (i, ⟨k + 1, hk⟩) - P.1 (i, ⟨k, by omega⟩)) =
            (ℓ.1 ⟨k, hk_lt⟩ : ℤ) *
              (P.1 (⟨0, hm⟩, ⟨k + 1, by omega⟩) - P.1 (⟨0, hm⟩, ⟨k, by omega⟩)) :=
        congr_arg _ heq_step
      push_cast
      linarith
  
lemma expandPrim_vert_diff {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n)
    (p : ℕ) (hp : p + 1 < m) (j : Fin n) :
    ∃ k : Fin v,
      expandPrim hv P ℓ (⟨p + 1, hp⟩, j) - expandPrim hv P ℓ (⟨p, by omega⟩, j) =
        P.1 (⟨p + 1, hp⟩, k) - P.1 (⟨p, by omega⟩, k) := by
  have hm1 : 1 ≤ m := by omega
  have hlast := posOf_last hv ℓ.1 ℓ.2.2
  by_cases hj_end : j.val = n - 1
  · refine ⟨⟨v - 1, by omega⟩, ?_⟩
    have hj_eq : j = ⟨posOf ℓ.1 (v - 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq, expandPrim_at_pos hm1 hv P ℓ (v - 1) (by omega) (by omega),
        expandPrim_at_pos hm1 hv P ℓ (v - 1) (by omega) (by omega)]
    ring
  · have hj_lt : j.val + 1 < n := by omega
    obtain ⟨t, ht_eq⟩ : ∃ t, gapIdx hv ℓ.1 ℓ.2.2 j.val hj_lt = t := ⟨_, rfl⟩
    have ⟨hlo, hhi⟩ := gapIdx_bounds hv ℓ.1 ℓ.2.2 j.val hj_lt
    rw [ht_eq] at hlo hhi
    refine ⟨⟨t.val, by omega⟩, ?_⟩
    by_cases heq_lo : j.val = posOf ℓ.1 t.val
    · have hpos_t_lt : posOf ℓ.1 t.val < n := heq_lo ▸ j.isLt
      have he1 := expandPrim_at_pos hm1 hv P ℓ t.val (by omega) hpos_t_lt ⟨p + 1, hp⟩
      have he0 := expandPrim_at_pos hm1 hv P ℓ t.val (by omega) hpos_t_lt ⟨p, by omega⟩
      have hj_eq : (⟨posOf ℓ.1 t.val, hpos_t_lt⟩ : Fin n) = j := Fin.ext heq_lo.symm
      rw [hj_eq] at he1 he0
      linarith
    · -- Strictly inside gap t: ℓ t > 0 so gap t is uniform!
      have hp_succ := posOf_succ ℓ.1 t.isLt
      simp only [Fin.eta] at hp_succ
      have hℓ_pos : ℓ.1 t ≠ 0 := by omega
      have hunif : t ∈ uniformGapFinset P.1 := by
        by_contra hnot
        exact hℓ_pos (ℓ.2.1 t hnot)
      rw [uniformGapFinset, Finset.mem_filter] at hunif
      -- Induct on r = j.val - posOf ℓ t.val
      have hconst_in_gap : ∀ r : ℕ, (hr : posOf ℓ.1 t.val + r < posOf ℓ.1 (t.val + 1)) →
          (hr_n : posOf ℓ.1 t.val + r < n) →
          expandPrim hv P ℓ (⟨p + 1, hp⟩, ⟨posOf ℓ.1 t.val + r, hr_n⟩) -
            expandPrim hv P ℓ (⟨p, by omega⟩, ⟨posOf ℓ.1 t.val + r, hr_n⟩) =
            P.1 (⟨p + 1, hp⟩, ⟨t.val, by omega⟩) - P.1 (⟨p, by omega⟩, ⟨t.val, by omega⟩) := by
        intro r
        induction r with
        | zero =>
          intro _ hr_n
          have heq0 : (⟨posOf ℓ.1 t.val + 0, hr_n⟩ : Fin n) = ⟨posOf ℓ.1 t.val, by omega⟩ :=
            Fin.ext (show posOf ℓ.1 t.val + 0 = posOf ℓ.1 t.val by omega)
          rw [heq0, expandPrim_at_pos hm1 hv P ℓ t.val (by omega) (by omega),
              expandPrim_at_pos hm1 hv P ℓ t.val (by omega) (by omega)]
          ring
        | succ r ihr =>
          intro hr hr_n
          have hr0_n : posOf ℓ.1 t.val + r + 1 < n := hr_n
          have ihr0 := ihr (by omega) (by omega)
          have hs1 := expandPrim_horiz_succ hv P ℓ ⟨p + 1, hp⟩ (posOf ℓ.1 t.val + r) hr0_n
          have hs0 := expandPrim_horiz_succ hv P ℓ ⟨p, by omega⟩ (posOf ℓ.1 t.val + r) hr0_n
          have hg_r : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 t.val + r) hr0_n = t := by
            rw [gapIdx_eq_iff]; omega
          have heq_f : (⟨posOf ℓ.1 t.val + (r + 1), hr_n⟩ : Fin n) =
              ⟨posOf ℓ.1 t.val + r + 1, hr0_n⟩ :=
            Fin.ext (show posOf ℓ.1 t.val + (r + 1) = posOf ℓ.1 t.val + r + 1 by omega)
          rw [heq_f]
          simp only [hg_r] at hs1 hs0
          have hu_eq := hunif.2 ⟨p + 1, hp⟩ ⟨p, by omega⟩
          linarith
      have hres := hconst_in_gap (j.val - posOf ℓ.1 t.val) (by omega) (by omega)
      have hj_eq : (⟨posOf ℓ.1 t.val + (j.val - posOf ℓ.1 t.val), by omega⟩ : Fin n) = j :=
        Fin.ext (show posOf ℓ.1 t.val + (j.val - posOf ℓ.1 t.val) = j.val by omega)
      rwa [hj_eq] at hres

lemma expandPrim_isNormHeight {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n) :
    IsNormHeight (expandPrim hv P ℓ) := by
  refine ⟨fun u hu => ?_, fun u v' huv => ?_⟩
  · have hu1 : u.1.val = 0 := by omega
    have hu2 : u.2.val = 0 := by omega
    have hp0 := P.2.1.1 (u.1, ⟨0, by omega⟩) (by dsimp; omega)
    simp [expandPrim, hu2, hp0]
  · rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases v' with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    unfold adj1 at huv; dsimp at huv
    have hcases : (i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨ (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i)) := by
      omega
    rcases hcases with ⟨rfl, hj1 | hj2⟩ | ⟨rfl, hi1 | hi2⟩
    · subst hj1
      have hs := expandPrim_horiz_succ hv P ℓ ⟨i, hi⟩ j hj'
      let t := gapIdx hv ℓ.1 ℓ.2.2 j hj'
      have hp_abs := P.2.1.2 (⟨i, hi⟩, ⟨t.val, by omega⟩) (⟨i, hi⟩, ⟨t.val + 1, by omega⟩)
        (by unfold adj1; dsimp; omega)
      change (P.1 (⟨i, hi⟩, ⟨t.val, by omega⟩) - P.1 (⟨i, hi⟩, ⟨t.val + 1, by omega⟩)).natAbs = 1 at hp_abs
      change expandPrim hv P ℓ (⟨i, hi⟩, ⟨j + 1, hj'⟩) - expandPrim hv P ℓ (⟨i, hi⟩, ⟨j, hj⟩) =
        P.1 (⟨i, hi⟩, ⟨t.val + 1, by omega⟩) - P.1 (⟨i, hi⟩, ⟨t.val, by omega⟩) at hs
      omega
    · subst hj2
      have hs := expandPrim_horiz_succ hv P ℓ ⟨i, hi⟩ j' hj
      let t := gapIdx hv ℓ.1 ℓ.2.2 j' hj
      have hp_abs := P.2.1.2 (⟨i, hi⟩, ⟨t.val + 1, by omega⟩) (⟨i, hi⟩, ⟨t.val, by omega⟩)
        (by unfold adj1; dsimp; omega)
      change (P.1 (⟨i, hi⟩, ⟨t.val + 1, by omega⟩) - P.1 (⟨i, hi⟩, ⟨t.val, by omega⟩)).natAbs = 1 at hp_abs
      change expandPrim hv P ℓ (⟨i, hi⟩, ⟨j' + 1, hj⟩) - expandPrim hv P ℓ (⟨i, hi⟩, ⟨j', hj'⟩) =
        P.1 (⟨i, hi⟩, ⟨t.val + 1, by omega⟩) - P.1 (⟨i, hi⟩, ⟨t.val, by omega⟩) at hs
      omega
    · subst hi1
      obtain ⟨k, hk⟩ := expandPrim_vert_diff hm hv P ℓ i hi' ⟨j, hj⟩
      have hp_abs := P.2.1.2 (⟨i, hi⟩, k) (⟨i + 1, hi'⟩, k) (by unfold adj1; dsimp; omega)
      omega
    · subst hi2
      obtain ⟨k, hk⟩ := expandPrim_vert_diff hm hv P ℓ i' hi ⟨j, hj⟩
      have hp_abs := P.2.1.2 (⟨i' + 1, hi⟩, k) (⟨i', hi'⟩, k) (by unfold adj1; dsimp; omega)
      omega

/-! ### Extremum Preservation at Primitive Positions and Absence Inside Stretched Gaps -/

lemma expandPrim_extremum_iff_at_pos {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n)
    (k : Fin v) (hpos_lt : posOf ℓ.1 k.val < n) (i : Fin m) :
    isHeightExtremum (expandPrim hv P ℓ) (i, ⟨posOf ℓ.1 k.val, hpos_lt⟩) ↔
      isHeightExtremum P.1 (i, k) := by
  have hm1 : 1 ≤ m := by omega
  let h := expandPrim hv P ℓ
  let j : Fin n := ⟨posOf ℓ.1 k.val, hpos_lt⟩
  -- Show neighbor differences of h at (i, j) match neighbor differences of P.1 at (i, k)
  have h_to_P : ∀ r : ℤ,
      (∀ w : Fin m × Fin n, adj1 (i, j) w → h w = h (i, j) + r) ↔
      (∀ wP : Fin m × Fin v, adj1 (i, k) wP → P.1 wP = P.1 (i, k) + r) := by
    intro r
    constructor
    · intro hall ⟨⟨wi, hwi⟩, ⟨wk, hwk⟩⟩ hadjP
      unfold adj1 at hadjP; dsimp at hadjP
      have hcases : (i.val = wi ∧ (k.val + 1 = wk ∨ wk + 1 = k.val)) ∨
          (k.val = wk ∧ (i.val + 1 = wi ∨ wi + 1 = i.val)) := by omega
      rcases hcases with ⟨hi_eq, hk1 | hk2⟩ | ⟨hk_eq, hi1 | hi2⟩
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]; subst wk
        have hk_lt : k.val < v - 1 := by omega
        have hj1_lt : posOf ℓ.1 k.val + 1 < n := by
          have hlast := posOf_last hv ℓ.1 ℓ.2.2
          have hmono := posOf_mono_le ℓ.1 (by omega : k.val + 1 ≤ v - 1) (by omega)
          have hsucc := posOf_succ ℓ.1 hk_lt
          omega
        have hadj_h : adj1 (i, j) (i, ⟨posOf ℓ.1 k.val + 1, hj1_lt⟩) := by
          unfold adj1; dsimp [j]; omega
        have heq_h := hall _ hadj_h
        have hs := expandPrim_horiz_succ hv P ℓ i (posOf ℓ.1 k.val) hj1_lt
        have hg : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 k.val) hj1_lt = ⟨k.val, hk_lt⟩ := by
          rw [gapIdx_eq_iff]; have := posOf_succ ℓ.1 hk_lt; dsimp; omega
        simp only [hg] at hs
        change h (i, ⟨posOf ℓ.1 k.val + 1, hj1_lt⟩) - h (i, j) =
          P.1 (i, ⟨k.val + 1, hwk⟩) - P.1 (i, k) at hs
        linarith
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        have hwk_lt : wk < v - 1 := by omega
        have hj_pos : 0 < posOf ℓ.1 k.val := by
          have := posOf_mono_lt ℓ.1 (by omega : 0 < k.val) (by omega)
          rw [posOf_zero] at this; exact this
        have hprev_lt : posOf ℓ.1 k.val - 1 + 1 < n := by omega
        have hadj_h : adj1 (i, j) (i, ⟨posOf ℓ.1 k.val - 1, by omega⟩) := by
          unfold adj1; dsimp [j]; omega
        have heq_h := hall _ hadj_h
        have hs := expandPrim_horiz_succ hv P ℓ i (posOf ℓ.1 k.val - 1) hprev_lt
        have hg : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 k.val - 1) hprev_lt = ⟨wk, hwk_lt⟩ := by
          rw [gapIdx_eq_iff]
          have hsucc := posOf_succ ℓ.1 hwk_lt
          dsimp
          rw [← hk2]
          omega
        have heq_j : (⟨posOf ℓ.1 k.val - 1 + 1, hprev_lt⟩ : Fin n) = j :=
          Fin.ext (show posOf ℓ.1 k.val - 1 + 1 = posOf ℓ.1 k.val by omega)
        rw [heq_j] at hs
        simp only [hg] at hs
        have hkeq : (⟨wk + 1, by omega⟩ : Fin v) = k := Fin.ext hk2
        rw [hkeq] at hs
        change h (i, j) - h (i, ⟨posOf ℓ.1 k.val - 1, by omega⟩) =
          P.1 (i, k) - P.1 (i, ⟨wk, hwk⟩) at hs
        linarith
      · have hwk_eq : (⟨wk, hwk⟩ : Fin v) = k := Fin.ext hk_eq.symm
        rw [hwk_eq]
        have hadj_h : adj1 (i, j) (⟨wi, hwi⟩, j) := by unfold adj1; dsimp; omega
        have heq_h := hall _ hadj_h
        have hp1 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt ⟨wi, hwi⟩
        have hp0 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt i
        change h (⟨wi, hwi⟩, j) = _ at hp1
        change h (i, j) = _ at hp0
        linarith
      · have hwk_eq : (⟨wk, hwk⟩ : Fin v) = k := Fin.ext hk_eq.symm
        rw [hwk_eq]
        have hadj_h : adj1 (i, j) (⟨wi, hwi⟩, j) := by unfold adj1; dsimp; omega
        have heq_h := hall _ hadj_h
        have hp1 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt ⟨wi, hwi⟩
        have hp0 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt i
        change h (⟨wi, hwi⟩, j) = _ at hp1
        change h (i, j) = _ at hp0
        linarith
    · intro hallP ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj_h
      unfold adj1 at hadj_h; dsimp [j] at hadj_h
      have hcases : (i.val = wi ∧ (posOf ℓ.1 k.val + 1 = wj ∨ wj + 1 = posOf ℓ.1 k.val)) ∨
          (posOf ℓ.1 k.val = wj ∧ (i.val + 1 = wi ∨ wi + 1 = i.val)) := by omega
      rcases hcases with ⟨hi_eq, hj1 | hj2⟩ | ⟨hj_eq, hi1 | hi2⟩
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        have hk_lt : k.val < v - 1 := by
          by_contra hge
          have hk_end : k.val = v - 1 := by omega
          have hlast := posOf_last hv ℓ.1 ℓ.2.2
          rw [hk_end] at hj1
          omega
        have hadjP : adj1 (i, k) (i, ⟨k.val + 1, by omega⟩) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        subst wj
        have hs := expandPrim_horiz_succ hv P ℓ i (posOf ℓ.1 k.val) hwj
        have hg : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 k.val) hwj = ⟨k.val, hk_lt⟩ := by
          rw [gapIdx_eq_iff]; have := posOf_succ ℓ.1 hk_lt; dsimp; omega
        simp only [hg] at hs
        change h (i, ⟨posOf ℓ.1 k.val + 1, hwj⟩) - h (i, j) =
          P.1 (i, ⟨k.val + 1, by omega⟩) - P.1 (i, k) at hs
        linarith
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        have hk_pos : 0 < k.val := by
          by_contra h0
          have hk0 : k.val = 0 := by omega
          have hp0 := posOf_zero ℓ.1
          rw [hk0] at hj2
          omega
        have hadjP : adj1 (i, k) (i, ⟨k.val - 1, by omega⟩) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hs := expandPrim_horiz_succ hv P ℓ i wj (by omega)
        have hg : gapIdx hv ℓ.1 ℓ.2.2 wj (by omega) = ⟨k.val - 1, by omega⟩ := by
          rw [gapIdx_eq_iff]
          have hsucc := posOf_succ ℓ.1 (by omega : k.val - 1 < v - 1)
          have heq_k : k.val - 1 + 1 = k.val := by omega
          rw [heq_k] at hsucc
          dsimp; rw [heq_k]; omega
        have heq_j : (⟨wj + 1, by omega⟩ : Fin n) = j := Fin.ext hj2
        rw [heq_j] at hs
        simp only [hg] at hs
        have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin v) = k :=
          Fin.ext (show k.val - 1 + 1 = k.val by omega)
        rw [hkeq] at hs
        change h (i, j) - h (i, ⟨wj, hwj⟩) = P.1 (i, k) - P.1 (i, ⟨k.val - 1, by omega⟩) at hs
        linarith
      · have hwj_eq : (⟨wj, hwj⟩ : Fin n) = j := Fin.ext hj_eq.symm
        rw [hwj_eq]
        have hadjP : adj1 (i, k) (⟨wi, hwi⟩, k) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hp1 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt ⟨wi, hwi⟩
        have hp0 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt i
        change h (⟨wi, hwi⟩, j) = _ at hp1
        change h (i, j) = _ at hp0
        linarith
      · have hwj_eq : (⟨wj, hwj⟩ : Fin n) = j := Fin.ext hj_eq.symm
        rw [hwj_eq]
        have hadjP : adj1 (i, k) (⟨wi, hwi⟩, k) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hp1 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt ⟨wi, hwi⟩
        have hp0 := expandPrim_at_pos hm1 hv P ℓ k.val k.isLt hpos_lt i
        change h (⟨wi, hwi⟩, j) = _ at hp1
        change h (i, j) = _ at hp0
        linarith
  unfold isHeightExtremum
  have h1 := h_to_P 1
  have hm1' := h_to_P (-1)
  have hsub_eq : ∀ (a b : ℤ), a = b + (-1) ↔ a = b - 1 := fun _ _ => by omega
  simp only [hsub_eq] at hm1'
  constructor
  · rintro (hp | hn')
    · exact Or.inl (h1.mp hp)
    · exact Or.inr (hm1'.mp hn')
  · rintro (hp | hn')
    · exact Or.inl (h1.mpr hp)
    · exact Or.inr (hm1'.mpr hn')

lemma expandPrim_no_extremum_outside_pos {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n)
    (j : Fin n) (hnot : ∀ k : Fin v, j.val ≠ posOf ℓ.1 k.val) (i : Fin m) :
    ¬ isHeightExtremum (expandPrim hv P ℓ) (i, j) := by
  have _ := hm
  have hlast := posOf_last hv ℓ.1 ℓ.2.2
  have hj_pos : 0 < j.val := by
    have h0 := hnot ⟨0, by omega⟩
    rw [posOf_zero] at h0; omega
  have hj_lt : j.val + 1 < n := by
    have hend := hnot ⟨v - 1, by omega⟩
    dsimp at hend
    rw [hlast] at hend
    omega
  let t := gapIdx hv ℓ.1 ℓ.2.2 j.val hj_lt
  have ⟨hlo, hhi⟩ := gapIdx_bounds hv ℓ.1 ℓ.2.2 j.val hj_lt
  change posOf ℓ.1 t.val ≤ j.val at hlo
  change j.val < posOf ℓ.1 (t.val + 1) at hhi
  have hne_lo : j.val ≠ posOf ℓ.1 t.val := hnot ⟨t.val, by omega⟩
  have hprev_eq : gapIdx hv ℓ.1 ℓ.2.2 (j.val - 1) (by omega) = t := by
    rw [gapIdx_eq_iff]; omega
  have hsR := expandPrim_horiz_succ hv P ℓ i j.val hj_lt
  have hsL := expandPrim_horiz_succ hv P ℓ i (j.val - 1) (by omega)
  simp only [hprev_eq] at hsL
  have heq_j : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j :=
    Fin.ext (show j.val - 1 + 1 = j.val by omega)
  rw [heq_j] at hsL
  have hadjL : adj1 (i, j) (i, ⟨j.val - 1, by omega⟩) := by unfold adj1; dsimp; omega
  have hadjR : adj1 (i, j) (i, ⟨j.val + 1, hj_lt⟩) := by unfold adj1; dsimp; omega
  have hp_abs := P.2.1.2 (i, ⟨t.val, by omega⟩) (i, ⟨t.val + 1, by omega⟩)
    (by unfold adj1; dsimp; omega)
  intro hext
  rcases hext with hp | hn'
  · have eL := hp _ hadjL; have eR := hp _ hadjR
    change expandPrim hv P ℓ (i, ⟨j.val + 1, hj_lt⟩) - expandPrim hv P ℓ (i, j) =
      P.1 (i, ⟨t.val + 1, by omega⟩) - P.1 (i, ⟨t.val, by omega⟩) at hsR
    omega
  · have eL := hn' _ hadjL; have eR := hn' _ hadjR
    change expandPrim hv P ℓ (i, ⟨j.val + 1, hj_lt⟩) - expandPrim hv P ℓ (i, j) =
      P.1 (i, ⟨t.val + 1, by omega⟩) - P.1 (i, ⟨t.val, by omega⟩) at hsR
    omega

/-! ## Order-Embedding Uniqueness and Occupied-Column Characterization of `expandPrim` -/

lemma strictMono_eq_orderEmbOfFin {n v : ℕ} (S : Finset (Fin n)) (hv_eq : S.card = v)
    (f : Fin v → Fin n) (hf_mono : StrictMono f) (hf_img : Finset.univ.image f = S) :
    ∀ k : Fin v, S.orderEmbOfFin hv_eq k = f k := by
  let emb := S.orderEmbOfFin hv_eq
  have hemb_sub : Finset.univ.image emb ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.orderEmbOfFin_mem S hv_eq k
  have hemb_img : Finset.univ.image emb = S :=
    Finset.eq_of_subset_of_card_le hemb_sub (by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, hv_eq])
  have hlt_card : ∀ (g : Fin v → Fin n), StrictMono g → Finset.univ.image g = S →
      ∀ k : Fin v, (S.filter (· < g k)).card = (Finset.univ.filter (· < k)).card := by
    intro g hg_m hg_i k
    have hset : S.filter (· < g k) = (Finset.univ.filter (· < k)).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, hlt⟩
        rw [← hg_i, Finset.mem_image] at hxS
        rcases hxS with ⟨j, _, rfl⟩
        exact ⟨j, hg_m.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rw [← hg_i]
        exact ⟨Finset.mem_image_of_mem g (Finset.mem_univ j), hg_m hj⟩
    rw [hset, Finset.card_image_of_injective _ hg_m.injective]
  intro k
  have hc1 := hlt_card emb emb.strictMono hemb_img k
  have hc2 := hlt_card f hf_mono hf_img k
  have hcards_eq : (S.filter (· < emb k)).card = (S.filter (· < f k)).card := hc1.trans hc2.symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : S.filter (· < emb k) ⊂ S.filter (· < f k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩
      · have hmem : emb k ∈ S.filter (· < f k) :=
          Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hv_eq k, hlt⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    have := Finset.card_lt_card hsub
    omega
  · have hsub : S.filter (· < f k) ⊂ S.filter (· < emb k) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hgt⟩
      · have hf_mem : f k ∈ S := by
          rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ k)
        have hmem : f k ∈ S.filter (· < emb k) := Finset.mem_filter.mpr ⟨hf_mem, hgt⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact lt_irrefl _ hmem.2
    have := Finset.card_lt_card hsub
    omega

lemma posOf_lt_n {v n : ℕ} (hv : 2 ≤ v) (ℓ : Fin (v - 1) → ℕ)
    (hsum : (∑ t : Fin (v - 1), ℓ t) + v = n) (k : Fin v) :
    posOf ℓ k.val < n := by
  have hlast := posOf_last hv ℓ hsum
  have hle := posOf_mono_le ℓ (by omega : k.val ≤ v - 1) (by omega)
  omega

lemma expandPrim_occCols_and_count {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n) :
    occCols (expandPrim hv P ℓ) =
      Finset.univ.image (fun k : Fin v => (⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩ : Fin n)) ∧
    heightExtremumCount (expandPrim hv P ℓ) = d := by
  let h := expandPrim hv P ℓ
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_mono : StrictMono f := by
    intro k1 k2 hlt
    exact posOf_mono_lt ℓ.1 hlt (by omega)
  have hcol_at : ∀ k : Fin v, colExtSet h (f k) = colExtSet P.1 k := by
    intro k
    ext i
    simp only [colExtSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact expandPrim_extremum_iff_at_pos hm hv P ℓ k (posOf_lt_n hv ℓ.1 ℓ.2.2 k) i
  have hcol_out : ∀ j : Fin n, j ∉ Finset.univ.image f → (colExtSet h j).card = 0 := by
    intro j hj_not
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi_mem
    rw [colExtSet, Finset.mem_filter] at hi_mem
    refine expandPrim_no_extremum_outside_pos hm hv P ℓ j ?_ i hi_mem.2
    intro k hk_eq
    apply hj_not
    rw [Finset.mem_image]
    exact ⟨k, Finset.mem_univ k, Fin.ext hk_eq.symm⟩
  have hocc_eq : occCols h = Finset.univ.image f := by
    ext j
    simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hpos
      by_contra hnot
      have hz := hcol_out j hnot
      omega
    · intro hj_in
      rcases Finset.mem_image.mp hj_in with ⟨k, _, rfl⟩
      rw [hcol_at k]
      exact P.2.2.1 k
  refine ⟨hocc_eq, ?_⟩
  rw [heightExtremumCount_eq_sum_cols]
  have hsum_sub : ∑ j : Fin n, (colExtSet h j).card =
      ∑ j ∈ Finset.univ.image f, (colExtSet h j).card := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj_not
    exact hcol_out j hj_not
  rw [hsum_sub, Finset.sum_image (fun k1 _ k2 _ heq => hf_mono.injective heq)]
  calc ∑ k : Fin v, (colExtSet h (f k)).card
      = ∑ k : Fin v, (colExtSet P.1 k).card := Finset.sum_congr rfl (fun k _ => by rw [hcol_at k])
    _ = heightExtremumCount P.1 := (heightExtremumCount_eq_sum_cols P.1).symm
    _ = d := P.2.2.2

/-! ### Compression Map (`compPrim`, `compExp`) and Full Bijection -/

lemma emb_endpoints {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v) :
    have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
    (occCols h).orderEmbOfFin hv_eq ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    (occCols h).orderEmbOfFin hv_eq ⟨v - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
  let emb := (occCols h).orderEmbOfFin hv_eq
  have hemb_sub : Finset.univ.image emb ⊆ occCols h := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.orderEmbOfFin_mem (occCols h) hv_eq k
  have hemb_img : Finset.univ.image emb = occCols h :=
    Finset.eq_of_subset_of_card_le hemb_sub (by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, hv_eq])
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.image emb := by
    rw [hemb_img]; exact (left_boundary_occ_and_uniform hm hn hh).1
  rcases Finset.mem_image.mp h0_mem with ⟨k0, _, hk0_eq⟩
  have hemb0 : emb ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    ext
    have hle : (emb ⟨0, by omega⟩).val ≤ (emb k0).val :=
      emb.strictMono.monotone (Nat.zero_le k0.val)
    rw [hk0_eq] at hle; dsimp at hle ⊢; omega
  have hn_mem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.image emb := by
    rw [hemb_img]; exact (right_boundary_occ_and_uniform hm hn hh).1
  rcases Finset.mem_image.mp hn_mem with ⟨kn, _, hkn_eq⟩
  have hembn : emb ⟨v - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
    ext
    have hle : (emb kn).val ≤ (emb ⟨v - 1, by omega⟩).val :=
      emb.strictMono.monotone (show kn.val ≤ v - 1 by omega)
    have hlt := (emb ⟨v - 1, by omega⟩).isLt
    rw [hkn_eq] at hle; dsimp at hle ⊢; omega
  exact ⟨hemb0, hembn⟩

lemma emb_step_lt_n {m n v : ℕ} (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) :
    (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val + 1 < n := by
  set emb := (occCols h).orderEmbOfFin hv_eq
  have h1 : (emb ⟨t.val, by omega⟩).val < (emb ⟨t.val + 1, by omega⟩).val :=
    emb.strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ by simp)
  have h2 := (emb ⟨t.val + 1, by omega⟩).isLt
  omega

private def compStep {m n v : ℕ} (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) (i : Fin m) : ℤ :=
  h (i, ⟨(((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val + 1, emb_step_lt_n h hv_eq t⟩) -
    h (i, ((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩)

private def compRaw {m n v : ℕ} (hn : 2 ≤ n) (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v)
    (u : Fin m × Fin v) : ℤ :=
  h (u.1, ⟨0, by omega⟩) +
    ∑ t ∈ Finset.univ.filter (fun t : Fin (v - 1) => t.val < u.2.val),
      compStep h hv_eq t u.1

private def compLen {m n v : ℕ} (h : Fin m × Fin n → ℤ) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) : ℕ :=
  (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val -
    (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val - 1

lemma compRaw_horiz_succ {m n v : ℕ} (hn : 2 ≤ n) (h : Fin m × Fin n → ℤ)
    (hv_eq : (occCols h).card = v) (i : Fin m) (k : ℕ) (hk : k + 1 < v) :
    compRaw hn h hv_eq (i, ⟨k + 1, hk⟩) - compRaw hn h hv_eq (i, ⟨k, by omega⟩) =
      compStep h hv_eq ⟨k, by omega⟩ i := by
  unfold compRaw
  dsimp
  have hfilt : (Finset.univ.filter fun t : Fin (v - 1) => t.val < k + 1) =
      insert (⟨k, by omega⟩ : Fin (v - 1))
        (Finset.univ.filter fun t : Fin (v - 1) => t.val < k) := by
    ext ⟨t, ht⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

lemma compress_gap_const {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v)
    (t : Fin (v - 1)) (q : ℕ)
    (hq_lo : (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val ≤ q)
    (hq_hi : q < (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val)
    (hq1 : q + 1 < n) (i : Fin m) :
    h (i, ⟨q + 1, hq1⟩) - h (i, ⟨q, by omega⟩) = compStep h hv_eq t i ∧
    ((((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val + 1 <
      (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val →
      compStep h hv_eq t i = compStep h hv_eq t ⟨0, by omega⟩) := by
  set emb := (occCols h).orderEmbOfFin hv_eq
  have hemb_sub : Finset.univ.image emb ⊆ occCols h := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Finset.orderEmbOfFin_mem (occCols h) hv_eq k
  have hemb_img : Finset.univ.image emb = occCols h :=
    Finset.eq_of_subset_of_card_le hemb_sub (by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, hv_eq])
  set a := (emb ⟨t.val, by omega⟩).val
  set b := (emb ⟨t.val + 1, by omega⟩).val
  have hab : a < b := emb.strictMono (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ by simp)
  have hbn : b < n := (emb ⟨t.val + 1, by omega⟩).isLt
  have hunocc : ∀ p : ℕ, (hp_lo : a < p) → (hp_hi : p < b) →
      ∀ r0 : Fin m, ¬ isHeightExtremum h (r0, ⟨p, by omega⟩) := by
    intro p hp_lo hp_hi r0 hext
    have hmem_occ : (⟨p, by omega⟩ : Fin n) ∈ occCols h := by
      rw [occCols, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext⟩⟩⟩
    rw [← hemb_img, Finset.mem_image] at hmem_occ
    rcases hmem_occ with ⟨k, _, hk_eq⟩
    have hkp : (emb k).val = p := congr_arg Fin.val hk_eq
    have hlt1 : (⟨t.val, by omega⟩ : Fin v) < k := by
      by_contra hge
      have hle := emb.strictMono.monotone (le_of_not_gt hge)
      change (emb k).val ≤ a at hle; omega
    have hlt2 : k < (⟨t.val + 1, by omega⟩ : Fin v) := by
      by_contra hge
      have hle := emb.strictMono.monotone (le_of_not_gt hge)
      change b ≤ (emb k).val at hle; omega
    change t.val < k.val at hlt1
    change k.val < t.val + 1 at hlt2
    omega
  have hfirst_unif : a + 1 < b → compStep h hv_eq t i = compStep h hv_eq t ⟨0, by omega⟩ := by
    intro hab1
    have hn3 : 3 ≤ n := by omega
    obtain ⟨s, _, hs⟩ := (frozen_interior_column_iff hm hn3 hh ⟨a + 1, by omega⟩
      (show 0 < a + 1 by omega) (show (a + 1) + 1 < n by omega)).mp (hunocc (a + 1) (by omega) hab1)
    have ⟨hi_in, _⟩ := hs i
    have ⟨h0_in, _⟩ := hs ⟨0, by omega⟩
    have heq_emb : (⟨(⟨a + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = emb ⟨t.val, by omega⟩ :=
      Fin.ext (show a + 1 - 1 = a by omega)
    rw [heq_emb] at hi_in h0_in
    unfold compStep
    change h (i, ⟨a + 1, _⟩) - h (i, emb ⟨t.val, _⟩) =
      h (⟨0, by omega⟩, ⟨a + 1, _⟩) - h (⟨0, by omega⟩, emb ⟨t.val, _⟩)
    linarith
  have hind : ∀ r : ℕ, (hr : a + r < b) → (hr1 : a + r + 1 < n) →
      h (i, ⟨a + r + 1, hr1⟩) - h (i, ⟨a + r, by omega⟩) = compStep h hv_eq t i := by
    intro r
    induction r with
    | zero =>
      intro _ hr1
      unfold compStep
      have heq1 : (⟨a + 0 + 1, hr1⟩ : Fin n) = ⟨a + 1, emb_step_lt_n h hv_eq t⟩ :=
        Fin.ext (show a + 0 + 1 = a + 1 by omega)
      have heq0 : (⟨a + 0, by omega⟩ : Fin n) = emb ⟨t.val, by omega⟩ :=
        Fin.ext (show a + 0 = a by omega)
      rw [heq1, heq0]
    | succ r ihr =>
      intro hr hr1
      have hn3 : 3 ≤ n := by omega
      have ihr0 := ihr (by omega) (by omega)
      obtain ⟨s, _, hs⟩ := (frozen_interior_column_iff hm hn3 hh ⟨a + r + 1, by omega⟩
        (show 0 < a + r + 1 by omega) (show (a + r + 1) + 1 < n from hr1)).mp
        (hunocc (a + r + 1) (by omega) hr)
      have ⟨h_in, h_out⟩ := hs i
      have heq_in : (⟨(⟨a + r + 1, by omega⟩ : Fin n).val - 1, by omega⟩ : Fin n) = ⟨a + r, by omega⟩ :=
        Fin.ext (show a + r + 1 - 1 = a + r by omega)
      have heq_out : (⟨a + (r + 1) + 1, hr1⟩ : Fin n) = ⟨a + r + 1 + 1, hr1⟩ :=
        Fin.ext (show a + (r + 1) + 1 = a + r + 1 + 1 by omega)
      have heq_mid : (⟨a + (r + 1), by omega⟩ : Fin n) = ⟨a + r + 1, by omega⟩ :=
        Fin.ext (show a + (r + 1) = a + r + 1 by omega)
      rw [heq_in] at h_in
      rw [heq_out, heq_mid]
      linarith
  have hstep_r := hind (q - a) (by omega) (by omega)
  have heq_q1 : (⟨a + (q - a) + 1, by omega⟩ : Fin n) = ⟨q + 1, hq1⟩ :=
    Fin.ext (show a + (q - a) + 1 = q + 1 by omega)
  have heq_q0 : (⟨a + (q - a), by omega⟩ : Fin n) = ⟨q, by omega⟩ :=
    Fin.ext (show a + (q - a) = q by omega)
  rw [heq_q1, heq_q0] at hstep_r
  exact ⟨hstep_r, hfirst_unif⟩

lemma posOf_compLen {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v)
    (k : ℕ) (hk : k < v) :
    posOf (compLen h hv_eq) k = (((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩).val := by
  let emb := (occCols h).orderEmbOfFin hv_eq
  induction k with
  | zero =>
    rw [posOf_zero]
    have hend := (emb_endpoints hm hn hh hv_eq).1
    exact (congr_arg Fin.val hend).symm
  | succ k ih =>
    have hk_lt : k < v - 1 := by omega
    rw [posOf_succ (compLen h hv_eq) hk_lt, ih (by omega)]
    unfold compLen
    have hab : (emb ⟨k, by omega⟩).val < (emb ⟨k + 1, hk⟩).val :=
      emb.strictMono (show (⟨k, by omega⟩ : Fin v) < ⟨k + 1, hk⟩ by simp)
    change (emb ⟨k, by omega⟩).val + 1 + ((emb ⟨k + 1, hk⟩).val - (emb ⟨k, by omega⟩).val - 1) =
      (emb ⟨k + 1, hk⟩).val
    omega

lemma compLen_sum {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v) :
    (∑ t : Fin (v - 1), compLen h hv_eq t) + v = n := by
  have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
  have hp := posOf_compLen hm hn hh hv_eq (v - 1) (by omega)
  have hend := congr_arg Fin.val (emb_endpoints hm hn hh hv_eq).2
  dsimp at hend
  rw [hend] at hp
  unfold posOf at hp
  have huniv : (Finset.univ.filter fun t : Fin (v - 1) => t.val < v - 1) = Finset.univ := by
    ext t; simp
  rw [huniv] at hp
  omega

lemma h_at_emb_eq_compRaw_add_offset {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v)
    (k : ℕ) (hk : k < v) (i : Fin m) :
    h (i, ((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩) =
      compRaw hn h hv_eq (i, ⟨k, hk⟩) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin (v - 1) => t.val < k),
          (compLen h hv_eq t : ℤ) * compStep h hv_eq t ⟨0, by omega⟩ := by
  let emb := (occCols h).orderEmbOfFin hv_eq
  induction k with
  | zero =>
    have hend0 := (emb_endpoints hm hn hh hv_eq).1
    change h (i, emb ⟨0, hk⟩) = _
    rw [hend0]
    simp [compRaw]
  | succ k ih =>
    have hk_lt : k < v - 1 := by omega
    let t : Fin (v - 1) := ⟨k, hk_lt⟩
    let a := (((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩).val
    let b := (((occCols h).orderEmbOfFin hv_eq) ⟨k + 1, hk⟩).val
    have hab : a < b :=
      ((occCols h).orderEmbOfFin hv_eq).strictMono
        (show (⟨k, by omega⟩ : Fin v) < ⟨k + 1, hk⟩ by simp)
    have hbn : b < n := (((occCols h).orderEmbOfFin hv_eq) ⟨k + 1, hk⟩).isLt
    -- Telescope h across gap t from a to b!
    have hgap_tel : ∀ r : ℕ, (hr : a + r ≤ b) →
        h (i, ⟨a + r, by omega⟩) =
          h (i, ((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩) +
            (r : ℤ) * compStep h hv_eq t i := by
      intro r
      induction r with
      | zero =>
        intro _
        have heq : (⟨a + 0, by omega⟩ : Fin n) = ((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩ :=
          Fin.ext (show a + 0 = a by omega)
        rw [heq]; simp
      | succ r ihr =>
        intro hr
        have ihr0 := ihr (by omega)
        have hc := (compress_gap_const hm hn hh hv_eq t (a + r)
          (by dsimp [t, a]; omega) (by dsimp [t, b]; omega) (by omega) i).1
        have heq1 : (⟨a + (r + 1), by omega⟩ : Fin n) = ⟨a + r + 1, by omega⟩ :=
          Fin.ext (show a + (r + 1) = a + r + 1 by omega)
        rw [heq1]
        push_cast; linarith
    have htel := hgap_tel (b - a) (by omega)
    have heq_b : (⟨a + (b - a), by omega⟩ : Fin n) = ((occCols h).orderEmbOfFin hv_eq) ⟨k + 1, hk⟩ :=
      Fin.ext (show a + (b - a) = b by omega)
    rw [heq_b] at htel
    have hba_eq : ((b - a : ℕ) : ℤ) = 1 + (compLen h hv_eq t : ℤ) := by
      unfold compLen
      dsimp [t, a, b]
      omega
    rw [hba_eq] at htel
    have hmul_unif : (compLen h hv_eq t : ℤ) * compStep h hv_eq t i =
        (compLen h hv_eq t : ℤ) * compStep h hv_eq t ⟨0, by omega⟩ := by
      by_cases h0 : compLen h hv_eq t = 0
      · simp [h0]
      · have hab1 : a + 1 < b := by
          unfold compLen at h0
          dsimp [t, a, b] at h0
          omega
        have hun := (compress_gap_const hm hn hh hv_eq t a
          (by dsimp [t, a]; exact le_rfl) (by dsimp [t, b]; exact hab) (by omega) i).2
          (by dsimp [t, a, b] at hab1 ⊢; exact hab1)
        rw [hun]
    have hcs := compRaw_horiz_succ hn h hv_eq i k hk
    have ih0 := ih (by omega)
    have hfilt : (Finset.univ.filter fun s : Fin (v - 1) => s.val < k + 1) =
        insert t (Finset.univ.filter fun s : Fin (v - 1) => s.val < k) := by
      ext ⟨s, hs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t]
      omega
    rw [hfilt, Finset.sum_insert (by simp [t])]
    linarith

lemma compRaw_vert_diff {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v)
    (i1 i2 : Fin m) (k : Fin v) :
    compRaw hn h hv_eq (i1, k) - compRaw hn h hv_eq (i2, k) =
      h (i1, ((occCols h).orderEmbOfFin hv_eq) k) -
      h (i2, ((occCols h).orderEmbOfFin hv_eq) k) := by
  have e1 := h_at_emb_eq_compRaw_add_offset hm hn hh hv_eq k.val k.isLt i1
  have e2 := h_at_emb_eq_compRaw_add_offset hm hn hh hv_eq k.val k.isLt i2
  linarith

lemma compRaw_isNormHeight {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v) :
    IsNormHeight (compRaw hn h hv_eq) := by
  refine ⟨fun u hu => ?_, fun u w huv => ?_⟩
  · have hu1 : u.1.val = 0 := by omega
    have hu2 : u.2.val = 0 := by omega
    have h00 : h (u.1, ⟨0, by omega⟩) = 0 := hh.1 _ (by dsimp; omega)
    unfold compRaw
    have hemp : (Finset.univ.filter fun t : Fin (v - 1) => t.val < u.2.val) = ∅ := by
      ext t; simp [hu2]
    rw [hemp, Finset.sum_empty, h00, add_zero]
  · rcases u with ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    rcases w with ⟨⟨i', hi'⟩, ⟨k', hk'⟩⟩
    unfold adj1 at huv; dsimp at huv
    have hcases : (i = i' ∧ (k + 1 = k' ∨ k' + 1 = k)) ∨
        (k = k' ∧ (i + 1 = i' ∨ i' + 1 = i)) := by omega
    rcases hcases with ⟨rfl, hk1 | hk2⟩ | ⟨rfl, hi1 | hi2⟩
    · subst hk1
      have hs := compRaw_horiz_succ hn h hv_eq ⟨i, hi⟩ k hk'
      unfold compStep at hs
      have hp := hh.2 (⟨i, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩)
        (⟨i, hi⟩, ⟨(((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩).val + 1,
          emb_step_lt_n h hv_eq ⟨k, by omega⟩⟩)
        (by unfold adj1; dsimp; omega)
      have hneg : compRaw hn h hv_eq (⟨i, hi⟩, ⟨k, hk⟩) -
          compRaw hn h hv_eq (⟨i, hi⟩, ⟨k + 1, hk'⟩) =
          h (⟨i, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩) -
          h (⟨i, hi⟩, ⟨(((occCols h).orderEmbOfFin hv_eq) ⟨k, by omega⟩).val + 1,
            emb_step_lt_n h hv_eq ⟨k, by omega⟩⟩) := by linarith
      rw [hneg]; exact hp
    · subst hk2
      have hs := compRaw_horiz_succ hn h hv_eq ⟨i, hi⟩ k' hk
      unfold compStep at hs
      have hp := hh.2
        (⟨i, hi⟩, ⟨(((occCols h).orderEmbOfFin hv_eq) ⟨k', by omega⟩).val + 1,
          emb_step_lt_n h hv_eq ⟨k', by omega⟩⟩)
        (⟨i, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k', by omega⟩)
        (by unfold adj1; dsimp; omega)
      have hpos : compRaw hn h hv_eq (⟨i, hi⟩, ⟨k' + 1, hk⟩) -
          compRaw hn h hv_eq (⟨i, hi⟩, ⟨k', hk'⟩) =
          h (⟨i, hi⟩, ⟨(((occCols h).orderEmbOfFin hv_eq) ⟨k', by omega⟩).val + 1,
            emb_step_lt_n h hv_eq ⟨k', by omega⟩⟩) -
          h (⟨i, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k', by omega⟩) := by linarith
      rw [hpos]; exact hp
    · subst hi1
      have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨i, hi⟩ ⟨i + 1, hi'⟩ ⟨k, hk⟩
      have hp := hh.2 (⟨i, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩)
        (⟨i + 1, hi'⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩)
        (by unfold adj1; dsimp; omega)
      rw [hv_d]; exact hp
    · subst hi2
      have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨i' + 1, hi⟩ ⟨i', hi'⟩ ⟨k, hk⟩
      have hp := hh.2 (⟨i' + 1, hi⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩)
        (⟨i', hi'⟩, ((occCols h).orderEmbOfFin hv_eq) ⟨k, hk⟩)
        (by unfold adj1; dsimp; omega)
      rw [hv_d]; exact hp

lemma compRaw_extremum_iff {m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hv_eq : (occCols h).card = v)
    (k : Fin v) (i : Fin m) :
    isHeightExtremum (compRaw hn h hv_eq) (i, k) ↔
      isHeightExtremum h (i, ((occCols h).orderEmbOfFin hv_eq) k) := by
  have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
  let emb := (occCols h).orderEmbOfFin hv_eq
  let P := compRaw hn h hv_eq
  let j := emb k
  have hend := emb_endpoints hm hn hh hv_eq
  have h_equiv : ∀ r : ℤ,
      (∀ wP : Fin m × Fin v, adj1 (i, k) wP → P wP = P (i, k) + r) ↔
      (∀ wh : Fin m × Fin n, adj1 (i, j) wh → h wh = h (i, j) + r) := by
    intro r
    constructor
    · intro hallP ⟨⟨wi, hwi⟩, ⟨wj, hwj⟩⟩ hadj_h
      unfold adj1 at hadj_h; dsimp [j] at hadj_h
      have hcases : (i.val = wi ∧ ((emb k).val + 1 = wj ∨ wj + 1 = (emb k).val)) ∨
          ((emb k).val = wj ∧ (i.val + 1 = wi ∨ wi + 1 = i.val)) := by omega
      rcases hcases with ⟨hi_eq, hj1 | hj2⟩ | ⟨hj_eq, hi1 | hi2⟩
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        have hk_lt : k.val + 1 < v := by
          by_contra hge
          have hkeq : k = ⟨v - 1, by omega⟩ := Fin.ext (show k.val = v - 1 by omega)
          have hjeq : (emb k).val = n - 1 := by rw [hkeq]; exact congr_arg Fin.val hend.2
          omega
        have hadjP : adj1 (i, k) (i, ⟨k.val + 1, hk_lt⟩) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hs := compRaw_horiz_succ hn h hv_eq i k.val hk_lt
        unfold compStep at hs
        have hwj_eq : (⟨wj, hwj⟩ : Fin n) =
            ⟨(emb ⟨k.val, by omega⟩).val + 1, emb_step_lt_n h hv_eq ⟨k.val, by omega⟩⟩ :=
          Fin.ext hj1.symm
        rw [hwj_eq]
        change h (i, _) = h (i, emb k) + r
        change P (i, ⟨k.val + 1, hk_lt⟩) - P (i, k) =
          h (i, _) - h (i, emb k) at hs
        linarith
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        have hk_pos : 0 < k.val := by
          by_contra h0
          have hkeq : k = ⟨0, by omega⟩ := Fin.ext (show k.val = 0 by omega)
          have hjeq : (emb k).val = 0 := by rw [hkeq]; exact congr_arg Fin.val hend.1
          omega
        let t : Fin (v - 1) := ⟨k.val - 1, by omega⟩
        have hadjP : adj1 (i, k) (i, ⟨t.val, by omega⟩) := by unfold adj1; dsimp [t]; omega
        have heqP := hallP _ hadjP
        have hs := compRaw_horiz_succ hn h hv_eq i t.val (show t.val + 1 < v by dsimp [t]; omega)
        have htk : (⟨t.val + 1, by omega⟩ : Fin v) = k := Fin.ext (show k.val - 1 + 1 = k.val by omega)
        rw [htk] at hs
        have hlt_emb : (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val <
            (((occCols h).orderEmbOfFin hv_eq) k).val :=
          ((occCols h).orderEmbOfFin hv_eq).strictMono
            (show (⟨t.val, by omega⟩ : Fin v) < k by simp [Fin.lt_def, t]; omega)
        have hc := (compress_gap_const hm hn hh hv_eq t wj (by dsimp [emb] at hj2; omega)
          (by rw [htk]; dsimp [emb] at hj2; omega) (by omega) i).1
        have hwj1 : (⟨wj + 1, by omega⟩ : Fin n) = j := Fin.ext hj2
        rw [hwj1] at hc
        change P (i, k) - P (i, ⟨t.val, _⟩) = compStep h hv_eq t i at hs
        linarith
      · have hwj_eq : (⟨wj, hwj⟩ : Fin n) = j := Fin.ext hj_eq.symm
        rw [hwj_eq]
        have hadjP : adj1 (i, k) (⟨wi, hwi⟩, k) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨wi, hwi⟩ i k
        change P (⟨wi, hwi⟩, k) - P (i, k) = h (⟨wi, hwi⟩, j) - h (i, j) at hv_d
        linarith
      · have hwj_eq : (⟨wj, hwj⟩ : Fin n) = j := Fin.ext hj_eq.symm
        rw [hwj_eq]
        have hadjP : adj1 (i, k) (⟨wi, hwi⟩, k) := by unfold adj1; dsimp; omega
        have heqP := hallP _ hadjP
        have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨wi, hwi⟩ i k
        change P (⟨wi, hwi⟩, k) - P (i, k) = h (⟨wi, hwi⟩, j) - h (i, j) at hv_d
        linarith
    · intro hall_h ⟨⟨wi, hwi⟩, ⟨wk, hwk⟩⟩ hadjP
      unfold adj1 at hadjP; dsimp at hadjP
      have hcases : (i.val = wi ∧ (k.val + 1 = wk ∨ wk + 1 = k.val)) ∨
          (k.val = wk ∧ (i.val + 1 = wi ∨ wi + 1 = i.val)) := by omega
      rcases hcases with ⟨hi_eq, hk1 | hk2⟩ | ⟨hk_eq, hi1 | hi2⟩
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]; subst wk
        let t : Fin (v - 1) := ⟨k.val, by omega⟩
        have hj1_lt : (emb k).val + 1 < n := emb_step_lt_n h hv_eq t
        have hadj_h : adj1 (i, j) (i, ⟨(emb k).val + 1, hj1_lt⟩) := by unfold adj1; dsimp [j]; omega
        have heq_h := hall_h _ hadj_h
        have hs := compRaw_horiz_succ hn h hv_eq i k.val hwk
        unfold compStep at hs
        change P (i, ⟨k.val + 1, hwk⟩) - P (i, k) =
          h (i, ⟨(emb k).val + 1, hj1_lt⟩) - h (i, j) at hs
        linarith
      · have hwi_eq : (⟨wi, hwi⟩ : Fin m) = i := Fin.ext hi_eq.symm
        rw [hwi_eq]
        let t : Fin (v - 1) := ⟨wk, by omega⟩
        have htk : (⟨t.val + 1, by omega⟩ : Fin v) = k := Fin.ext hk2
        have hlt_emb : (((occCols h).orderEmbOfFin hv_eq) ⟨wk, hwk⟩).val <
            (((occCols h).orderEmbOfFin hv_eq) k).val :=
          ((occCols h).orderEmbOfFin hv_eq).strictMono
            (show (⟨wk, hwk⟩ : Fin v) < k by simp [Fin.lt_def]; omega)
        have hj_pos : 0 < (emb k).val := by dsimp [emb]; omega
        have hadj_h : adj1 (i, j) (i, ⟨(emb k).val - 1, by omega⟩) := by unfold adj1; dsimp [j]; omega
        have heq_h := hall_h _ hadj_h
        have hc := (compress_gap_const hm hn hh hv_eq t ((emb k).val - 1)
          (by dsimp [t, emb]; omega)
          (by rw [htk]; dsimp [emb]; omega)
          (by have := (emb k).isLt; omega) i).1
        have heq_jk : (⟨(emb k).val - 1 + 1, by have := (emb k).isLt; omega⟩ : Fin n) = j :=
          Fin.ext (show (emb k).val - 1 + 1 = (emb k).val by omega)
        rw [heq_jk] at hc
        have hs := compRaw_horiz_succ hn h hv_eq i wk (by omega)
        have hkeq : (⟨wk + 1, by omega⟩ : Fin v) = k := Fin.ext hk2
        rw [hkeq] at hs
        change P (i, k) - P (i, ⟨wk, hwk⟩) = compStep h hv_eq t i at hs
        linarith
      · have hwk_eq : (⟨wk, hwk⟩ : Fin v) = k := Fin.ext hk_eq.symm
        rw [hwk_eq]
        have hadj_h : adj1 (i, j) (⟨wi, hwi⟩, j) := by unfold adj1; dsimp; omega
        have heq_h := hall_h _ hadj_h
        have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨wi, hwi⟩ i k
        change P (⟨wi, hwi⟩, k) - P (i, k) = h (⟨wi, hwi⟩, j) - h (i, j) at hv_d
        linarith
      · have hwk_eq : (⟨wk, hwk⟩ : Fin v) = k := Fin.ext hk_eq.symm
        rw [hwk_eq]
        have hadj_h : adj1 (i, j) (⟨wi, hwi⟩, j) := by unfold adj1; dsimp; omega
        have heq_h := hall_h _ hadj_h
        have hv_d := compRaw_vert_diff hm hn hh hv_eq ⟨wi, hwi⟩ i k
        change P (⟨wi, hwi⟩, k) - P (i, k) = h (⟨wi, hwi⟩, j) - h (i, j) at hv_d
        linarith
  unfold isHeightExtremum
  have h1 := h_equiv 1
  have hm1' := h_equiv (-1)
  have hsub_eq : ∀ (a b : ℤ), a = b + (-1) ↔ a = b - 1 := fun _ _ => by omega
  simp only [hsub_eq] at hm1'
  exact ⟨fun hx => hx.elim (fun hp => Or.inl (h1.mp hp)) (fun hn0 => Or.inr (hm1'.mp hn0)),
         fun hx => hx.elim (fun hp => Or.inl (h1.mpr hp)) (fun hn0 => Or.inr (hm1'.mpr hn0))⟩

lemma compRaw_isPrimHeight {m n v d : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hd : heightExtremumCount h = d)
    (hv_eq : (occCols h).card = v) :
    IsPrimHeight d (compRaw hn h hv_eq) := by
  let emb := (occCols h).orderEmbOfFin hv_eq
  have hcol_eq : ∀ k : Fin v, colExtSet (compRaw hn h hv_eq) k = colExtSet h (emb k) := by
    intro k; ext i
    simp only [colExtSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact compRaw_extremum_iff hm hn hh hv_eq k i
  refine ⟨compRaw_isNormHeight hm hn hh hv_eq, fun k => ?_, ?_⟩
  · rw [hcol_eq k]
    have hmem := Finset.orderEmbOfFin_mem (occCols h) hv_eq k
    simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · rw [heightExtremumCount_eq_sum_cols]
    have hemb_sub : Finset.univ.image emb ⊆ occCols h := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Finset.orderEmbOfFin_mem (occCols h) hv_eq k
    have hemb_img : Finset.univ.image emb = occCols h :=
      Finset.eq_of_subset_of_card_le hemb_sub (by
        rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin, hv_eq])
    calc ∑ k : Fin v, (colExtSet (compRaw hn h hv_eq) k).card
        = ∑ k : Fin v, (colExtSet h (emb k)).card :=
            Finset.sum_congr rfl (fun k _ => by rw [hcol_eq k])
      _ = ∑ j ∈ Finset.univ.image emb, (colExtSet h j).card :=
            (Finset.sum_image (f := fun j => (colExtSet h j).card)
              (s := Finset.univ) (g := emb) (fun _ _ _ _ heq => emb.injective heq)).symm
      _ = ∑ j ∈ occCols h, (colExtSet h j).card := by rw [hemb_img]
      _ = ∑ j : Fin n, (colExtSet h j).card := by
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not => ?_
            simp only [occCols, Finset.mem_filter, Finset.mem_univ, true_and] at hj_not
            omega
      _ = heightExtremumCount h := (heightExtremumCount_eq_sum_cols h).symm
      _ = d := hd

lemma compLen_isExpVec {m n v d : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hd : heightExtremumCount h = d)
    (hv_eq : (occCols h).card = v) :
    (∀ t, t ∉ uniformGapFinset (compRaw hn h hv_eq) → compLen h hv_eq t = 0) ∧
      (∑ t : Fin (v - 1), compLen h hv_eq t) + v = n := by
  have _ := hd
  refine ⟨fun t hnot => ?_, compLen_sum hm hn hh hv_eq⟩
  by_contra hne0
  apply hnot
  rw [uniformGapFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ t, fun i1 i2 => ?_⟩
  have hab : (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val <
      (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val :=
    ((occCols h).orderEmbOfFin hv_eq).strictMono
      (show (⟨t.val, by omega⟩ : Fin v) < ⟨t.val + 1, by omega⟩ by simp)
  have hab1 : (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val + 1 <
      (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val := by
    unfold compLen at hne0
    omega
  have hs1 := compRaw_horiz_succ hn h hv_eq i1 t.val (by omega)
  have hs2 := compRaw_horiz_succ hn h hv_eq i2 t.val (by omega)
  have hun1 := (compress_gap_const hm hn hh hv_eq t
    (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val
    (le_refl _) hab (emb_step_lt_n h hv_eq t) i1).2 hab1
  have hun2 := (compress_gap_const hm hn hh hv_eq t
    (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val
    (le_refl _) hab (emb_step_lt_n h hv_eq t) i2).2 hab1
  linarith

lemma expand_comp_eq {m n v d : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {h : Fin m × Fin n → ℤ} (hh : IsNormHeight h) (hd : heightExtremumCount h = d)
    (hv_eq : (occCols h).card = v) :
    have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
    expandPrim hv ⟨compRaw hn h hv_eq, compRaw_isPrimHeight hm hn hh hd hv_eq⟩
      ⟨compLen h hv_eq, compLen_isExpVec hm hn hh hd hv_eq⟩ = h := by
  have hv : 2 ≤ v := hv_eq ▸ (occCols_card_bounds hm hn hh).1
  let P : PrimHeight m v d := ⟨compRaw hn h hv_eq, compRaw_isPrimHeight hm hn hh hd hv_eq⟩
  let ℓ : ExpVec P n := ⟨compLen h hv_eq, compLen_isExpVec hm hn hh hd hv_eq⟩
  ext ⟨i, ⟨j, hj⟩⟩
  induction j with
  | zero =>
    change expandPrim hv P ℓ (i, ⟨0, hj⟩) = h (i, ⟨0, hj⟩)
    unfold expandPrim
    simp [P, compRaw]
  | succ q ih =>
    have ih0 := ih (by omega)
    have hs := expandPrim_horiz_succ hv P ℓ i q hj
    let t := gapIdx hv ℓ.1 ℓ.2.2 q hj
    have ⟨hlo, hhi⟩ := gapIdx_bounds hv ℓ.1 ℓ.2.2 q hj
    change posOf (compLen h hv_eq) t.val ≤ q at hlo
    change q < posOf (compLen h hv_eq) (t.val + 1) at hhi
    rw [posOf_compLen hm hn hh hv_eq t.val (by omega)] at hlo
    rw [posOf_compLen hm hn hh hv_eq (t.val + 1) (by omega)] at hhi
    have hc := (compress_gap_const hm hn hh hv_eq t q hlo hhi hj i).1
    have hp_step := compRaw_horiz_succ hn h hv_eq i t.val (by omega)
    change expandPrim hv P ℓ (i, ⟨q + 1, hj⟩) - expandPrim hv P ℓ (i, ⟨q, by omega⟩) =
      compRaw hn h hv_eq (i, ⟨t.val + 1, by omega⟩) - compRaw hn h hv_eq (i, ⟨t.val, by omega⟩) at hs
    linarith

lemma comp_expand_eq {m v d n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n)
    (hv_eq : (occCols (expandPrim hv P ℓ)).card = v) :
    compRaw hn (expandPrim hv P ℓ) hv_eq = P.1 ∧
    compLen (expandPrim hv P ℓ) hv_eq = ℓ.1 := by
  let h := expandPrim hv P ℓ
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_mono : StrictMono f := fun k1 k2 hlt => posOf_mono_lt ℓ.1 hlt (by omega)
  have hocc := (expandPrim_occCols_and_count hm hv P ℓ).1
  have hemb_eq : ∀ k : Fin v, (occCols h).orderEmbOfFin hv_eq k = f k :=
    strictMono_eq_orderEmbOfFin (occCols h) hv_eq f hf_mono hocc.symm
  have hstep_eq : ∀ (t : Fin (v - 1)) (i : Fin m),
      compStep h hv_eq t i = P.1 (i, ⟨t.val + 1, by omega⟩) - P.1 (i, ⟨t.val, by omega⟩) := by
    intro t i
    unfold compStep
    have ht_emb := hemb_eq ⟨t.val, by omega⟩
    have hpos1_lt : posOf ℓ.1 t.val + 1 < n := by
      have ht1 := congr_arg Fin.val ht_emb
      have := emb_step_lt_n h hv_eq t
      dsimp [f] at ht1
      omega
    have heq_f1 : (⟨(((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val + 1,
        emb_step_lt_n h hv_eq t⟩ : Fin n) = ⟨posOf ℓ.1 t.val + 1, hpos1_lt⟩ :=
      Fin.ext (by have := congr_arg Fin.val ht_emb; dsimp [f] at this ⊢; omega)
    have heq_f0 : ((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩ =
        ⟨posOf ℓ.1 t.val, by omega⟩ :=
      Fin.ext (by have := congr_arg Fin.val ht_emb; dsimp [f] at this ⊢; omega)
    rw [heq_f1, heq_f0]
    have hs := expandPrim_horiz_succ hv P ℓ i (posOf ℓ.1 t.val) hpos1_lt
    have hg : gapIdx hv ℓ.1 ℓ.2.2 (posOf ℓ.1 t.val) hpos1_lt = t := by
      rw [gapIdx_eq_iff]
      have := posOf_succ ℓ.1 t.isLt
      omega
    simpa [hg] using hs
  refine ⟨?_, ?_⟩
  · ext ⟨i, ⟨k, hk⟩⟩
    induction k with
    | zero =>
      change compRaw hn h hv_eq (i, ⟨0, hk⟩) = P.1 (i, ⟨0, hk⟩)
      unfold compRaw h expandPrim
      simp
    | succ k ih =>
      have ih0 := ih (by omega)
      have hs := compRaw_horiz_succ hn h hv_eq i k hk
      rw [hstep_eq ⟨k, by omega⟩ i] at hs
      linarith
  · ext t
    unfold compLen
    have e1 := congr_arg Fin.val (hemb_eq ⟨t.val + 1, by omega⟩)
    have e0 := congr_arg Fin.val (hemb_eq ⟨t.val, by omega⟩)
    dsimp [f] at e1 e0
    have hp := posOf_succ ℓ.1 t.isLt
    simp only [Fin.eta] at hp
    change (((occCols h).orderEmbOfFin hv_eq) ⟨t.val + 1, by omega⟩).val -
      (((occCols h).orderEmbOfFin hv_eq) ⟨t.val, by omega⟩).val - 1 = ℓ.1 t
    omega

/-! ### Exact Decomposition Formula `normHeightCount_eq_sum_prim` -/

private noncomputable def primLayerCard (d m v c : ℕ) : ℕ :=
  Nat.card {P : PrimHeight m v d // (uniformGapFinset P.1).card = c}

private def expCard (v c n : ℕ) : ℕ :=
  if n < v then 0
  else if c = 0 then (if n = v then 1 else 0)
  else (n - v + c - 1).choose (c - 1)

lemma card_expVec_eq_expCard {m v d n : ℕ} (P : PrimHeight m v d) :
    Nat.card (ExpVec P n) = expCard v (uniformGapFinset P.1).card n := by
  unfold expCard
  split_ifs with hlt hc0 hnv
  · exact card_expVec_of_lt P hlt
  · subst hnv
    have : Unique (ExpVec P n) :=
      { default := ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
        uniq := fun ⟨ℓ, _, hsum⟩ => by
          ext t
          dsimp
          have h0 : ∑ s : Fin (n - 1), ℓ s = 0 := by omega
          have hle : ℓ t ≤ ∑ s : Fin (n - 1), ℓ s :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
          omega }
    exact Nat.card_unique
  · exact card_expVec_of_zero_gaps P hc0 (by omega)
  · exact card_expVec_of_pos_gaps P (by omega) (by omega)

lemma expandPrim_occCols_card {m v d n : ℕ} (hm : 2 ≤ m) (hv : 2 ≤ v)
    (P : PrimHeight m v d) (ℓ : ExpVec P n) :
    (occCols (expandPrim hv P ℓ)).card = v := by
  have hocc := (expandPrim_occCols_and_count hm hv P ℓ).1
  let f : Fin v → Fin n := fun k => ⟨posOf ℓ.1 k.val, posOf_lt_n hv ℓ.1 ℓ.2.2 k⟩
  have hf_mono : StrictMono f := fun k1 k2 hlt => posOf_mono_lt ℓ.1 hlt (by omega)
  rw [hocc, Finset.card_image_of_injective _ hf_mono.injective, Finset.card_fin]

lemma normHeightV_card_eq {d m n v : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hv : 2 ≤ v) :
    Nat.card {h : Fin m × Fin n → ℤ //
      IsNormHeight h ∧ heightExtremumCount h = d ∧ (occCols h).card = v} =
    ∑ c ∈ Finset.range v, primLayerCard d m v c * expCard v c n := by
  classical
  have hbij : {h : Fin m × Fin n → ℤ //
      IsNormHeight h ∧ heightExtremumCount h = d ∧ (occCols h).card = v} ≃
      Σ P : PrimHeight m v d, ExpVec P n :=
    { toFun := fun ⟨h, hh, hd, hv_eq⟩ =>
        ⟨⟨compRaw hn h hv_eq, compRaw_isPrimHeight hm hn hh hd hv_eq⟩,
         ⟨compLen h hv_eq, compLen_isExpVec hm hn hh hd hv_eq⟩⟩
      invFun := fun ⟨P, ℓ⟩ =>
        ⟨expandPrim hv P ℓ, expandPrim_isNormHeight hm hv P ℓ,
         (expandPrim_occCols_and_count hm hv P ℓ).2,
         expandPrim_occCols_card hm hv P ℓ⟩
      left_inv := fun ⟨h, hh, hd, hv_eq⟩ =>
        Subtype.ext (expand_comp_eq hm hn hh hd hv_eq)
      right_inv := fun ⟨P, ℓ⟩ => by
        have hce := comp_expand_eq hm hn hv P ℓ (expandPrim_occCols_card hm hv P ℓ)
        have hP_eq : (⟨compRaw hn (expandPrim hv P ℓ) (expandPrim_occCols_card hm hv P ℓ),
            compRaw_isPrimHeight hm hn (expandPrim_isNormHeight hm hv P ℓ)
              (expandPrim_occCols_and_count hm hv P ℓ).2
              (expandPrim_occCols_card hm hv P ℓ)⟩ : PrimHeight m v d) = P :=
          Subtype.ext hce.1
        have hmk : ∀ (Q : PrimHeight m v d) (ℓQ : ExpVec Q n),
            Q = P → (∀ t, ℓQ.1 t = ℓ.1 t) → (⟨Q, ℓQ⟩ : Σ P0 : PrimHeight m v d, ExpVec P0 n) = ⟨P, ℓ⟩ := by
          intro Q ℓQ hQ hℓQ
          subst hQ
          congr 1
          ext t
          exact hℓQ t
        exact hmk _ _ hP_eq (fun t => congr_fun hce.2 t) }
  rw [Nat.card_congr hbij]
  have : Fintype (PrimHeight m v d) :=
    @Fintype.ofFinite (PrimHeight m v d) (finite_primHeight (by omega) (by omega) d)
  have : ∀ P : PrimHeight m v d, Fintype (ExpVec P n) :=
    fun P => @Fintype.ofFinite (ExpVec P n) (finite_expVec P n)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ P : PrimHeight m v d, Fintype.card (ExpVec P n) =
      expCard v (uniformGapFinset P.1).card n := by
    intro P
    rw [← Nat.card_eq_fintype_card, card_expVec_eq_expCard P]
  simp_rw [hterm]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (PrimHeight m v d)),
      (uniformGapFinset P.1).card ∈ Finset.range v := by
    intro P _
    rw [Finset.mem_range]
    have hle : (uniformGapFinset P.1).card ≤ Fintype.card (Fin (v - 1)) :=
      Finset.card_le_univ _
    rw [Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun P : PrimHeight m v d => (uniformGapFinset P.1).card = c),
      expCard v (uniformGapFinset x.1).card n =
      (Finset.univ.filter (fun P : PrimHeight m v d => (uniformGapFinset P.1).card = c)).card *
        expCard v c n := by
    calc ∑ x ∈ Finset.univ.filter (fun P : PrimHeight m v d => (uniformGapFinset P.1).card = c),
          expCard v (uniformGapFinset x.1).card n
        = ∑ _x ∈ Finset.univ.filter (fun P : PrimHeight m v d => (uniformGapFinset P.1).card = c),
            expCard v c n := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [(Finset.mem_filter.mp hx).2]
      _ = (Finset.univ.filter (fun P : PrimHeight m v d => (uniformGapFinset P.1).card = c)).card *
            expCard v c n := by simp
  rw [hconst]
  congr 1
  unfold primLayerCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma normHeightCount_eq_sum_prim {d m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    normHeightCount d m n =
      ∑ v ∈ Finset.Icc 2 d, ∑ c ∈ Finset.range v, primLayerCard d m v c * expCard v c n := by
  classical
  unfold normHeightCount
  let S := {h : Fin m × Fin n → ℤ // IsNormHeight h ∧ heightExtremumCount h = d}
  have hfin : Finite S := finite_normHeight_subtype (by omega) (by omega) (fun h => heightExtremumCount h = d)
  have : Fintype S := @Fintype.ofFinite S hfin
  rw [Nat.card_eq_fintype_card]
  have hmaps : ∀ x ∈ (Finset.univ : Finset S), (occCols x.1).card ∈ Finset.Icc 2 d := by
    intro x _
    rw [Finset.mem_Icc]
    have hb := occCols_card_bounds hm hn x.2.1
    exact ⟨hb.1, hb.2.trans_eq x.2.2⟩
  change (Finset.univ : Finset S).card = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun v hv_mem => ?_
  have hv : 2 ≤ v := (Finset.mem_Icc.mp hv_mem).1
  rw [← normHeightV_card_eq hm hn hv]
  have hequiv : {x : S // (occCols x.1).card = v} ≃
      {h : Fin m × Fin n → ℤ // IsNormHeight h ∧ heightExtremumCount h = d ∧ (occCols h).card = v} :=
    { toFun := fun ⟨⟨h, hh, hd⟩, hv_eq⟩ => ⟨h, hh, hd, hv_eq⟩
      invFun := fun ⟨h, hh, hd, hv_eq⟩ => ⟨⟨h, hh, hd⟩, hv_eq⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ## Boundary Uniform-Gap Forcing (`v = d` and `v = d - 1`) -/

lemma prim_v_eq_d_col_card_one {m d : ℕ} (P : PrimHeight m d d) (j : Fin d) :
    (colExtSet P.1 j).card = 1 := by
  have hsum : ∑ j0 : Fin d, (colExtSet P.1 j0).card = d :=
    (heightExtremumCount_eq_sum_cols P.1).symm.trans P.2.2.2
  have hpos : ∀ j0 : Fin d, 1 ≤ (colExtSet P.1 j0).card := P.2.2.1
  have hj_pos := hpos j
  by_contra hne
  have hj2 : 2 ≤ (colExtSet P.1 j).card := by omega
  have herase : ∑ j0 ∈ (Finset.univ : Finset (Fin d)).erase j, 1 ≤
      ∑ j0 ∈ (Finset.univ : Finset (Fin d)).erase j, (colExtSet P.1 j0).card :=
    Finset.sum_le_sum fun j0 _ => hpos j0
  have hcard_er : ((Finset.univ : Finset (Fin d)).erase j).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_er] at herase
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
    (fun j0 => (colExtSet P.1 j0).card) (Finset.mem_univ j)
  have hd_pos : 1 ≤ d := by have := j.isLt; omega
  omega

lemma prim_v_eq_d_two_le_uniform {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d)
    (P : PrimHeight m d d) :
    2 ≤ (uniformGapFinset P.1).card := by
  have hc0 : (colExtSet P.1 ⟨0, by omega⟩).card ≤ 1 :=
    (prim_v_eq_d_col_card_one P ⟨0, by omega⟩).le
  have hcd : (colExtSet P.1 ⟨d - 1, by omega⟩).card ≤ 1 :=
    (prim_v_eq_d_col_card_one P ⟨d - 1, by omega⟩).le
  have hL := (left_boundary_occ_and_uniform hm (by omega) P.2.1).2 hc0
  have hR := (right_boundary_occ_and_uniform hm (by omega) P.2.1).2 hcd
  let tL : Fin (d - 1) := ⟨0, by omega⟩
  let tR : Fin (d - 1) := ⟨d - 2, by omega⟩
  have htL : tL ∈ uniformGapFinset P.1 := by
    simp only [uniformGapFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i1 i2 => ?_⟩
    dsimp [tL]
    exact (hL i1).trans (hL i2).symm
  have htR : tR ∈ uniformGapFinset P.1 := by
    simp only [uniformGapFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i1 i2 => ?_⟩
    have heq1 : (⟨tR.val + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
      Fin.ext (show d - 2 + 1 = d - 1 by omega)
    have heq0 : (⟨tR.val, by omega⟩ : Fin d) = ⟨d - 2, by omega⟩ := rfl
    rw [heq1, heq0]
    exact (hR i1).trans (hR i2).symm
  have hne : tL ≠ tR := by
    intro heq
    have := Fin.ext_iff.mp heq
    dsimp [tL, tR] at this
    omega
  exact Finset.one_lt_card.mpr ⟨tL, htL, tR, htR, hne⟩

lemma primLayerCard_d_zero {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d) :
    primLayerCard d m d 0 = 0 := by
  unfold primLayerCard
  have hemp : IsEmpty {P : PrimHeight m d d // (uniformGapFinset P.1).card = 0} :=
    ⟨fun ⟨P, hc⟩ => by have := prim_v_eq_d_two_le_uniform hm hd P; omega⟩
  exact @Nat.card_of_isEmpty _ hemp

lemma primLayerCard_d_one {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d) :
    primLayerCard d m d 1 = 0 := by
  unfold primLayerCard
  have hemp : IsEmpty {P : PrimHeight m d d // (uniformGapFinset P.1).card = 1} :=
    ⟨fun ⟨P, hc⟩ => by have := prim_v_eq_d_two_le_uniform hm hd P; omega⟩
  exact @Nat.card_of_isEmpty _ hemp

lemma prim_v_eq_pred_one_le_uniform {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d)
    (P : PrimHeight m (d - 1) d) :
    1 ≤ (uniformGapFinset P.1).card := by
  let v := d - 1
  have hv : 2 ≤ v := by omega
  have hsum : ∑ j0 : Fin v, (colExtSet P.1 j0).card = d :=
    (heightExtremumCount_eq_sum_cols P.1).symm.trans P.2.2.2
  have hpos : ∀ j0 : Fin v, 1 ≤ (colExtSet P.1 j0).card := P.2.2.1
  have hbd_le : (colExtSet P.1 ⟨0, by omega⟩).card ≤ 1 ∨
      (colExtSet P.1 ⟨v - 1, by omega⟩).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    let j0 : Fin v := ⟨0, by omega⟩
    let j1 : Fin v := ⟨v - 1, by omega⟩
    have hj_ne : j0 ≠ j1 := by
      intro heq; have := Fin.ext_iff.mp heq; dsimp [j0, j1] at this; omega
    let R := ((Finset.univ : Finset (Fin v)).erase j0).erase j1
    have hR_card : R.card = v - 2 := by
      have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin v)).erase j0 :=
        Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j1⟩
      rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ j0),
          Finset.card_fin]
      omega
    have hR_sum : v - 2 ≤ ∑ j ∈ R, (colExtSet P.1 j).card := by
      calc v - 2 = ∑ _j ∈ R, 1 := by simp [hR_card]
        _ ≤ ∑ j ∈ R, (colExtSet P.1 j).card := Finset.sum_le_sum fun j _ => hpos j
    have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin v))
      (fun j => (colExtSet P.1 j).card) (Finset.mem_univ j0)
    have hs2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin v)).erase j0)
      (fun j => (colExtSet P.1 j).card)
      (Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ j1⟩)
    change (colExtSet P.1 j1).card + ∑ j ∈ R, (colExtSet P.1 j).card = _ at hs2
    have hc0 : 2 ≤ (colExtSet P.1 j0).card := hboth.1
    have hc1 : 2 ≤ (colExtSet P.1 j1).card := hboth.2
    omega
  rcases hbd_le with hc0 | hcv
  · have hL := (left_boundary_occ_and_uniform hm hv P.2.1).2 hc0
    refine Finset.card_pos.mpr ⟨⟨0, by omega⟩, ?_⟩
    simp only [uniformGapFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun i1 i2 => (hL i1).trans (hL i2).symm⟩
  · have hR := (right_boundary_occ_and_uniform hm hv P.2.1).2 hcv
    refine Finset.card_pos.mpr ⟨⟨v - 2, by omega⟩, ?_⟩
    simp only [uniformGapFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i1 i2 => ?_⟩
    have heq1 : (⟨(⟨v - 2, by omega⟩ : Fin (v - 1)).val + 1, by omega⟩ : Fin v) =
        ⟨v - 1, by omega⟩ := Fin.ext (show v - 2 + 1 = v - 1 by omega)
    have heq0 : (⟨(⟨v - 2, by omega⟩ : Fin (v - 1)).val, by omega⟩ : Fin v) =
        ⟨v - 2, by omega⟩ := rfl
    rw [heq1, heq0]
    exact (hR i1).trans (hR i2).symm

lemma primLayerCard_pred_zero {m d : ℕ} (hm : 2 ≤ m) (hd : 3 ≤ d) :
    primLayerCard d m (d - 1) 0 = 0 := by
  unfold primLayerCard
  have hemp : IsEmpty {P : PrimHeight m (d - 1) d // (uniformGapFinset P.1).card = 0} :=
    ⟨fun ⟨P, hc⟩ => by have := prim_v_eq_pred_one_le_uniform hm hd P; omega⟩
  exact @Nat.card_of_isEmpty _ hemp

/-! ## Top-Layer Primitive Classification (`primLayerCard d m d (d - 1) = 4`) -/

private def zigHeight (m d : ℕ) (p : Bool × Bool) (u : Fin m × Fin d) : ℤ :=
  (if p.1 then 1 else -1) * (u.1.val : ℤ) +
    (if u.2.val % 2 = 0 then 0 else (if p.2 then 1 else -1))

lemma zigHeight_isNormHeight {m d : ℕ} (p : Bool × Bool) :
    IsNormHeight (zigHeight m d p) := by
  rcases p with ⟨b1, b2⟩
  refine ⟨fun u hu => ?_, fun u v huv => ?_⟩
  · have h1 : u.1.val = 0 := by omega
    have h2 : u.2.val = 0 := by omega
    simp [zigHeight, h1, h2]
  · rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    rcases v with ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩
    unfold adj1 at huv; dsimp at huv
    unfold zigHeight; dsimp
    have hcases : (i = i' ∧ (j + 1 = j' ∨ j' + 1 = j)) ∨
        (j = j' ∧ (i + 1 = i' ∨ i' + 1 = i)) := by omega
    rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · cases b1 <;> cases b2 <;> simp <;> split_ifs <;> omega
    · cases b1 <;> cases b2 <;> simp <;> split_ifs <;> omega
    · cases b1 <;> cases b2 <;> simp
    · cases b1 <;> cases b2 <;> simp

lemma zigHeight_uniformGap_card {m d : ℕ} (hd : 1 ≤ d) (p : Bool × Bool) :
    (uniformGapFinset (zigHeight m d p)).card = d - 1 := by
  let _ := hd
  have huniv : uniformGapFinset (zigHeight m d p) = Finset.univ := by
    ext t
    simp only [uniformGapFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i1 i2
    unfold zigHeight
    dsimp
    ring
  rw [huniv, Finset.card_fin]

lemma zigHeight_colExtSet_singleton {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (p : Bool × Bool) (j : Fin d) :
    (colExtSet (zigHeight m d p) j).card = 1 := by
  rcases p with ⟨b1, b2⟩
  let useZero : Bool := if j.val % 2 = 0 then (b1 == b2) else !(b1 == b2)
  let i0 : Fin m := ⟨if useZero then 0 else m - 1, by split_ifs <;> omega⟩
  suffices hset : colExtSet (zigHeight m d (b1, b2)) j = {i0} by
    rw [hset, Finset.card_singleton]
  ext ⟨i, hi⟩
  simp only [colExtSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  dsimp [i0, useZero]
  constructor
  · intro hext
    have h_no_int : ¬ (0 < i ∧ i + 1 < m) := by
      rintro ⟨hi0, hi1⟩
      have hadj_up : adj1 (⟨i, hi⟩, j) (⟨i - 1, by omega⟩, j) := by unfold adj1; dsimp; omega
      have hadj_dn : adj1 (⟨i, hi⟩, j) (⟨i + 1, hi1⟩, j) := by unfold adj1; dsimp; omega
      rcases hext with hp | hn'
      · have e1 := hp _ hadj_up; have e2 := hp _ hadj_dn
        unfold zigHeight at e1 e2; dsimp at e1 e2
        cases b1 <;> cases b2 <;> simp at e1 e2 <;> split_ifs at e1 e2 <;> omega
      · have e1 := hn' _ hadj_up; have e2 := hn' _ hadj_dn
        unfold zigHeight at e1 e2; dsimp at e1 e2
        cases b1 <;> cases b2 <;> simp at e1 e2 <;> split_ifs at e1 e2 <;> omega
    let iv : Fin m := ⟨if i = 0 then 1 else m - 2, by split_ifs <;> omega⟩
    let jv : Fin d := ⟨if j.val = 0 then 1 else j.val - 1, by split_ifs <;> omega⟩
    have hadj_v : adj1 (⟨i, hi⟩, j) (iv, j) := by unfold adj1; dsimp [iv]; split_ifs <;> omega
    have hadj_h : adj1 (⟨i, hi⟩, j) (⟨i, hi⟩, jv) := by unfold adj1; dsimp [jv]; split_ifs <;> omega
    have hjv_par : (if j.val = 0 then 1 else j.val - 1) % 2 = 1 - j.val % 2 := by split_ifs <;> omega
    rcases hext with hp | hn'
    · have ev := hp _ hadj_v; have eh := hp _ hadj_h
      unfold zigHeight at ev eh; dsimp [iv, jv] at ev eh
      rw [hjv_par] at eh
      by_cases hj_even : j.val % 2 = 0
      · cases b1 <;> cases b2 <;> simp [hj_even] at ev eh ⊢ <;> split_ifs at ev <;> omega
      · have hj_odd : j.val % 2 = 1 := by omega
        cases b1 <;> cases b2 <;> simp [hj_odd] at ev eh ⊢ <;> split_ifs at ev <;> omega
    · have ev := hn' _ hadj_v; have eh := hn' _ hadj_h
      unfold zigHeight at ev eh; dsimp [iv, jv] at ev eh
      rw [hjv_par] at eh
      by_cases hj_even : j.val % 2 = 0
      · cases b1 <;> cases b2 <;> simp [hj_even] at ev eh ⊢ <;> split_ifs at ev <;> omega
      · have hj_odd : j.val % 2 = 1 := by omega
        cases b1 <;> cases b2 <;> simp [hj_odd] at ev eh ⊢ <;> split_ifs at ev <;> omega
  · intro hi_eq
    by_cases hj_even : j.val % 2 = 0
    · by_cases hb2 : b2 = true
      · left
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold zigHeight; dsimp
        have hcases : (i = vi ∧ (j.val + 1 = vj ∨ vj + 1 = j.val)) ∨
            (j.val = vj ∧ (i + 1 = vi ∨ vi + 1 = i)) := by omega
        rcases hcases with ⟨rfl, rfl | hvj_step⟩ | ⟨hvj_eq, hv_step⟩
        · have hvj_odd : (j.val + 1) % 2 = 1 := by omega
          cases b1 <;> simp [hb2, hj_even, hvj_odd]
        · have hvj_odd : vj % 2 = 1 := by omega
          cases b1 <;> simp [hb2, hj_even, hvj_odd]
        · have hvj_par : vj % 2 = 0 := by omega
          cases b1 <;> simp [hb2, hj_even, hvj_par] at hi_eq ⊢ <;> omega
      · right
        have hb2f : b2 = false := by cases b2 <;> simp_all
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold zigHeight; dsimp
        have hcases : (i = vi ∧ (j.val + 1 = vj ∨ vj + 1 = j.val)) ∨
            (j.val = vj ∧ (i + 1 = vi ∨ vi + 1 = i)) := by omega
        rcases hcases with ⟨rfl, rfl | hvj_step⟩ | ⟨hvj_eq, hv_step⟩
        · have hvj_odd : (j.val + 1) % 2 = 1 := by omega
          cases b1 <;> simp [hb2f, hj_even, hvj_odd] at hi_eq ⊢ <;> omega
        · have hvj_odd : vj % 2 = 1 := by omega
          cases b1 <;> simp [hb2f, hj_even, hvj_odd] at hi_eq ⊢ <;> omega
        · have hvj_par : vj % 2 = 0 := by omega
          cases b1 <;> simp [hb2f, hj_even, hvj_par] at hi_eq ⊢ <;> omega
    · have hj_odd : j.val % 2 = 1 := by omega
      by_cases hb2 : b2 = true
      · right
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold zigHeight; dsimp
        have hcases : (i = vi ∧ (j.val + 1 = vj ∨ vj + 1 = j.val)) ∨
            (j.val = vj ∧ (i + 1 = vi ∨ vi + 1 = i)) := by omega
        rcases hcases with ⟨rfl, rfl | hvj_step⟩ | ⟨hvj_eq, hv_step⟩
        · have hvj_ev : (j.val + 1) % 2 = 0 := by omega
          cases b1 <;> simp [hb2, hj_odd, hvj_ev]
        · have hvj_ev : vj % 2 = 0 := by omega
          cases b1 <;> simp [hb2, hj_odd, hvj_ev]
        · have hvj_par : vj % 2 = 1 := by omega
          cases b1 <;> simp [hb2, hj_odd, hvj_par] at hi_eq ⊢ <;> omega
      · left
        have hb2f : b2 = false := by cases b2 <;> simp_all
        intro ⟨⟨vi, hvi⟩, ⟨vj, hvj⟩⟩ hv
        unfold adj1 at hv; dsimp at hv
        unfold zigHeight; dsimp
        have hcases : (i = vi ∧ (j.val + 1 = vj ∨ vj + 1 = j.val)) ∨
            (j.val = vj ∧ (i + 1 = vi ∨ vi + 1 = i)) := by omega
        rcases hcases with ⟨rfl, rfl | hvj_step⟩ | ⟨hvj_eq, hv_step⟩
        · have hvj_ev : (j.val + 1) % 2 = 0 := by omega
          cases b1 <;> simp [hb2f, hj_odd, hvj_ev]
        · have hvj_ev : vj % 2 = 0 := by omega
          cases b1 <;> simp [hb2f, hj_odd, hvj_ev]
        · have hvj_par : vj % 2 = 1 := by omega
          cases b1 <;> simp [hb2f, hj_odd, hvj_par] at hi_eq ⊢ <;> omega

lemma zigHeight_isPrimHeight {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (p : Bool × Bool) :
    IsPrimHeight d (zigHeight m d p) := by
  refine ⟨zigHeight_isNormHeight p, fun j => ?_, ?_⟩
  · rw [zigHeight_colExtSet_singleton hm hd p j]; omega
  · rw [heightExtremumCount_eq_sum_cols]
    calc ∑ j : Fin d, (colExtSet (zigHeight m d p) j).card
        = ∑ _j : Fin d, 1 := Finset.sum_congr rfl fun j _ =>
            zigHeight_colExtSet_singleton hm hd p j
      _ = d := by simp

lemma primLayerCard_top_eq_four {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) :
    primLayerCard d m d (d - 1) = 4 := by
  have hcard4 : Nat.card (Bool × Bool) = 4 := by simp [Nat.card_eq_fintype_card]
  rw [← hcard4]
  unfold primLayerCard
  refine Nat.card_congr
    { toFun := fun ⟨P, _hc⟩ =>
        (decide (P.1 (⟨1, by omega⟩, ⟨0, by omega⟩) = 1),
         decide (P.1 (⟨0, by omega⟩, ⟨1, by omega⟩) = 1))
      invFun := fun p =>
        ⟨⟨zigHeight m d p, zigHeight_isPrimHeight hm hd p⟩,
         zigHeight_uniformGap_card (by omega) p⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨P, hc⟩
    apply Subtype.ext; apply Subtype.ext
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have huniv : uniformGapFinset P.1 = Finset.univ :=
      Finset.eq_univ_of_card _ (hc.trans (Finset.card_fin (d - 1)).symm)
    -- Every column gap is uniform, so P.1 (i, j) = P.1 (i, 0) + P.1 (0, j)!
    have hsep : ∀ q (hq : q < d) (r0 : Fin m),
        P.1 (r0, ⟨q, hq⟩) = P.1 (r0, ⟨0, by omega⟩) + P.1 (⟨0, by omega⟩, ⟨q, hq⟩) := by
      intro q
      induction q with
      | zero =>
        intro hq r0
        have h00 : P.1 (⟨0, by omega⟩, ⟨0, hq⟩) = 0 := P.2.1.1 _ rfl
        have heq0 : (⟨0, hq⟩ : Fin d) = ⟨0, by omega⟩ := rfl
        rw [h00, add_zero]
      | succ q ih =>
        intro hq r0
        have ih0 := ih (by omega) r0
        have ht_mem : (⟨q, by omega⟩ : Fin (d - 1)) ∈ uniformGapFinset P.1 := by
          rw [huniv]; exact Finset.mem_univ _
        simp only [uniformGapFinset, Finset.mem_filter] at ht_mem
        have hun := ht_mem.2 r0 ⟨0, by omega⟩
        dsimp at hun
        linarith
    let V : Fin m → ℤ := fun r0 => P.1 (r0, ⟨0, by omega⟩)
    let H : Fin d → ℤ := fun c0 => P.1 (⟨0, by omega⟩, c0)
    have hV0 : V ⟨0, by omega⟩ = 0 := P.2.1.1 _ rfl
    have hH0 : H ⟨0, by omega⟩ = 0 := P.2.1.1 _ rfl
    let s1 : ℤ := V ⟨1, by omega⟩
    let s2 : ℤ := H ⟨1, by omega⟩
    have hs1_u : s1 = 1 ∨ s1 = -1 := by
      have h00 : P.1 (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := P.2.1.1 _ rfl
      have := P.2.1.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩)
        (by unfold adj1; dsimp)
      rw [h00] at this
      dsimp [s1, V]; omega
    have hs2_u : s2 = 1 ∨ s2 = -1 := by
      have h00 : P.1 (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 := P.2.1.1 _ rfl
      have := P.2.1.2 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨1, by omega⟩)
        (by unfold adj1; dsimp)
      rw [h00] at this
      dsimp [s2, H]; omega
    -- At every interior column 0 < q < d - 1, colExtSet P.1 q is nonempty, forcing H(q + 1) = H(q - 1)!
    have hH_step2 : ∀ q : ℕ, (hq : q + 2 < d) →
        H ⟨q + 2, hq⟩ = H ⟨q, by omega⟩ := by
      intro q hq
      obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (P.2.2.1 ⟨q + 1, by omega⟩)
      simp only [colExtSet, Finset.mem_filter] at hr0
      have hadjL : adj1 (r0, (⟨q + 1, by omega⟩ : Fin d)) (r0, (⟨q, by omega⟩ : Fin d)) := by
        unfold adj1; dsimp; omega
      have hadjR : adj1 (r0, ⟨q + 1, by omega⟩) (r0, ⟨q + 2, hq⟩) := by unfold adj1; dsimp; omega
      have hsL := hsep q (by omega) r0
      have hsR := hsep (q + 2) hq r0
      rcases hr0.2 with hp | hn'
      · have eL := hp _ hadjL; have eR := hp _ hadjR
        change H ⟨q + 2, hq⟩ = H ⟨q, by omega⟩
        dsimp [H]; linarith
      · have eL := hn' _ hadjL; have eR := hn' _ hadjR
        change H ⟨q + 2, hq⟩ = H ⟨q, by omega⟩
        dsimp [H]; linarith
    have hH_val : ∀ q : ℕ, (hq : q < d) →
        H ⟨q, hq⟩ = if q % 2 = 0 then 0 else s2 := by
      intro q
      induction q using Nat.strongRecOn with
      | ind q ih =>
        intro hq
        match q with
        | 0 => simp [hH0]
        | 1 => simp [s2]
        | q + 2 =>
          rw [hH_step2 q hq, ih q (by omega) (by omega)]
          have hmod : (q + 2) % 2 = q % 2 := by omega
          rw [hmod]
    -- Every 1D extremum of V belongs to colExtSet P.1 0 ∪ colExtSet P.1 1!
    have h1D_in_cols : ∀ r0 : Fin m, ∀ sign : ℤ, (sign = 1 ∨ sign = -1) →
        (∀ r' : Fin m, ((r0.val : ℤ) - r'.val).natAbs = 1 → V r' = V r0 + sign) →
        r0 ∈ colExtSet P.1 ⟨0, by omega⟩ ∪ colExtSet P.1 ⟨1, by omega⟩ := by
      intro r0 sign hsign hallV
      rw [Finset.mem_union]
      by_cases h_eq : sign = s2
      · left
        simp only [colExtSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hall0 : ∀ w : Fin m × Fin d, adj1 (r0, ⟨0, by omega⟩) w →
            P.1 w = P.1 (r0, ⟨0, by omega⟩) + s2 := by
          intro ⟨wr, ⟨wc, hwc⟩⟩ hw
          unfold adj1 at hw; dsimp at hw
          have hp_w := hsep wc hwc wr
          have hp_0 := hsep 0 (by omega) r0
          have hc_cases : (r0 = wr ∧ wc = 1) ∨ (wc = 0 ∧ ((r0.val : ℤ) - wr.val).natAbs = 1) := by
            simp only [Fin.ext_iff]; omega
          rcases hc_cases with ⟨rfl, rfl⟩ | ⟨rfl, hv_adj⟩
          · dsimp [s2, H]; linarith
          · have hv_eq := hallV wr hv_adj
            rw [h_eq] at hv_eq
            dsimp [V, H] at hv_eq hH0; linarith
        rcases hs2_u with h1 | hm1
        · exact Or.inl fun w hw => by rw [hall0 w hw, h1]
        · exact Or.inr fun w hw => by rw [hall0 w hw, hm1]; ring
      · right
        have h_neg : sign = -s2 := by rcases hsign with rfl | rfl <;> rcases hs2_u with h1 | h1 <;> omega
        simp only [colExtSet, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hall1 : ∀ w : Fin m × Fin d, adj1 (r0, ⟨1, by omega⟩) w →
            P.1 w = P.1 (r0, ⟨1, by omega⟩) - s2 := by
          intro ⟨wr, ⟨wc, hwc⟩⟩ hw
          unfold adj1 at hw; dsimp at hw
          have hp_w := hsep wc hwc wr
          have hp_1 := hsep 1 (by omega) r0
          have hc_cases : (r0 = wr ∧ (wc = 0 ∨ wc = 2)) ∨
              (wc = 1 ∧ ((r0.val : ℤ) - wr.val).natAbs = 1) := by
            simp only [Fin.ext_iff]; omega
          rcases hc_cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, hv_adj⟩
          · dsimp [s2, H] at hH0 ⊢; linarith
          · have hh2 := hH_val 2 hwc
            simp at hh2
            dsimp [s2, H] at hh2 ⊢; linarith
          · have hv_eq := hallV wr hv_adj
            rw [h_neg] at hv_eq
            dsimp [V, H] at hv_eq; linarith
        rcases hs2_u with h1 | hm1
        · exact Or.inr fun w hw => by rw [hall1 w hw, h1]
        · exact Or.inl fun w hw => by rw [hall1 w hw, hm1]; ring
    let U := colExtSet P.1 ⟨0, by omega⟩ ∪ colExtSet P.1 ⟨1, by omega⟩
    have hU_card : U.card ≤ 2 := by
      calc U.card ≤ (colExtSet P.1 ⟨0, by omega⟩).card + (colExtSet P.1 ⟨1, by omega⟩).card :=
            Finset.card_union_le _ _
        _ = 1 + 1 := by
            rw [prim_v_eq_d_col_card_one P ⟨0, by omega⟩,
                prim_v_eq_d_col_card_one P ⟨1, by omega⟩]
        _ = 2 := rfl
    have h0_in_U : (⟨0, by omega⟩ : Fin m) ∈ U := by
      refine h1D_in_cols ⟨0, by omega⟩ s1 hs1_u fun ⟨r', hr'⟩ hadj => ?_
      have hr1 : r' = 1 := by dsimp at hadj; omega
      subst hr1; dsimp [s1]; linarith [hV0]
    have hm1_in_U : (⟨m - 1, by omega⟩ : Fin m) ∈ U := by
      let sm : ℤ := V ⟨m - 2, by omega⟩ - V ⟨m - 1, by omega⟩
      have hsm_u : sm = 1 ∨ sm = -1 := by
        have := P.2.1.2 (⟨m - 2, by omega⟩, ⟨0, by omega⟩) (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
          (by unfold adj1; dsimp; omega)
        dsimp [sm, V] at this ⊢; omega
      refine h1D_in_cols ⟨m - 1, by omega⟩ sm hsm_u fun ⟨r', hr'⟩ hadj => ?_
      have hrm : r' = m - 2 := by dsimp at hadj; omega
      subst hrm; dsimp [sm]; ring
    -- Therefore NO interior row 0 < p < m - 1 can be a 1D extremum of V!
    have hV_step : ∀ p : ℕ, (hp : p + 1 < m) →
        V ⟨p + 1, hp⟩ - V ⟨p, by omega⟩ = s1 := by
      intro p
      induction p with
      | zero => intro hp; dsimp [s1]; linarith [hV0]
      | succ p ih =>
        intro hp
        have hp0 : p + 1 < m := by omega
        have ih0 := ih hp0
        have dL : (V ⟨p, by omega⟩ - V ⟨p + 1, hp0⟩).natAbs = 1 :=
          P.2.1.2 (⟨p, by omega⟩, ⟨0, by omega⟩) (⟨p + 1, hp0⟩, ⟨0, by omega⟩)
            (by unfold adj1; dsimp; omega)
        have dR : (V ⟨p + 1 + 1, hp⟩ - V ⟨p + 1, hp0⟩).natAbs = 1 :=
          P.2.1.2 (⟨p + 1 + 1, hp⟩, ⟨0, by omega⟩) (⟨p + 1, hp0⟩, ⟨0, by omega⟩)
            (by unfold adj1; dsimp; omega)
        by_contra hne_step
        have heq_ext : V ⟨p + 1 + 1, hp⟩ - V ⟨p + 1, hp0⟩ = V ⟨p, by omega⟩ - V ⟨p + 1, hp0⟩ := by
          omega
        let sp := V ⟨p, by omega⟩ - V ⟨p + 1, hp0⟩
        have hsp_u : sp = 1 ∨ sp = -1 := by dsimp [sp]; omega
        have hp_in_U : (⟨p + 1, hp0⟩ : Fin m) ∈ U := by
          refine h1D_in_cols ⟨p + 1, hp0⟩ sp hsp_u fun ⟨r', hr'⟩ hadj => ?_
          dsimp at hadj
          have hrc : r' = p ∨ r' = p + 1 + 1 := by omega
          rcases hrc with rfl | rfl
          · dsimp [sp]; ring
          · dsimp [sp]; linarith
        have h3_sub : ({⟨0, by omega⟩, ⟨p + 1, hp0⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) ⊆ U := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h0_in_U
          · exact hp_in_U
          · exact hm1_in_U
        have h3_card : ({⟨0, by omega⟩, ⟨p + 1, hp0⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
              Finset.card_pair (by simp [Fin.ext_iff]; omega)]
        have hle := Finset.card_le_card h3_sub
        omega
    have hV_val : ∀ p : ℕ, (hp : p < m) → V ⟨p, hp⟩ = s1 * (p : ℤ) := by
      intro p
      induction p with
      | zero => intro _; simp [hV0]
      | succ p ih =>
        intro hp
        have hs := hV_step p hp
        have ih0 := ih (by omega)
        push_cast; linarith
    have hp_ij := hsep j hj ⟨i, hi⟩
    change zigHeight m d _ (⟨i, hi⟩, ⟨j, hj⟩) = P.1 (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hp_ij]
    change zigHeight m d (decide (s1 = 1), decide (s2 = 1)) (⟨i, hi⟩, ⟨j, hj⟩) =
      V ⟨i, hi⟩ + H ⟨j, hj⟩
    rw [hV_val i hi, hH_val j hj]
    unfold zigHeight; dsimp
    rcases hs1_u with h1 | h1 <;> rcases hs2_u with h2 | h2 <;> simp [h1, h2]
  · rintro ⟨b1, b2⟩
    ext <;> dsimp [zigHeight] <;> cases b1 <;> cases b2 <;> simp

/-! ## Single-Side Separable Lower Bound (`Proposition 3.1`) -/

lemma single_side_lower_bound {d m n : ℕ} (hd : 3 ≤ d) (hm : d ≤ m) (hn : d ≤ n) :
    4 * ((m - 2).choose (d - 2) + (n - 2).choose (d - 2)) ≤ normHeightCount d m n := by
  classical
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  have hd2 : 2 ≤ d := by omega
  --Column-separable count comes from the v = d fiber:
  have hcol_lb : 4 * (n - 2).choose (d - 2) ≤
      ∑ c ∈ Finset.range d, primLayerCard d m d c * expCard d c n := by
    have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    calc 4 * (n - 2).choose (d - 2)
        = primLayerCard d m d (d - 1) * expCard d (d - 1) n := by
            rw [primLayerCard_top_eq_four hm2 hd2]
            unfold expCard
            have hnot_lt : ¬ n < d := by omega
            have hne0 : d - 1 ≠ 0 := by omega
            rw [if_neg hnot_lt, if_neg hne0]
            have heq1 : n - d + (d - 1) - 1 = n - 2 := by omega
            have heq2 : d - 1 - 1 = d - 2 := by omega
            rw [heq1, heq2]
      _ ≤ ∑ c ∈ Finset.range d, primLayerCard d m d c * expCard d c n :=
            Finset.single_le_sum (f := fun c => primLayerCard d m d c * expCard d c n)
              (fun _ _ => Nat.zero_le _) hmem
  -- Row-separable count injects via transposeHeight into the v = 2 fiber!
  have hrow_lb : 4 * (m - 2).choose (d - 2) ≤
      ∑ c ∈ Finset.range 2, primLayerCard d m 2 c * expCard 2 c n := by
    rw [← normHeightV_card_eq hm2 hn2 (le_refl 2)]
    let ZigExp := (Bool × Bool) × {ℓ : Fin (d - 1) → ℕ // (∑ t : Fin (d - 1), ℓ t) + d = m}
    have hZ_card : Nat.card ZigExp = 4 * (m - 2).choose (d - 2) := by
      rw [Nat.card_prod]
      have hc4 : Nat.card (Bool × Bool) = 4 := by simp [Nat.card_eq_fintype_card]
      have hcm : Nat.card {ℓ : Fin (d - 1) → ℕ // (∑ t : Fin (d - 1), ℓ t) + d = m} =
          (m - 2).choose (d - 2) := by
        have heq_m : m - d + (d - 2) = m - 2 := by omega
        rw [← heq_m, ← compCard (d - 2) (m - d)]
        have hd_sub : d - 2 + 1 = d - 1 := by omega
        let ec : Fin (d - 2 + 1) ≃ Fin (d - 1) :=
          { toFun := Fin.cast hd_sub
            invFun := Fin.cast hd_sub.symm
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine Nat.card_congr
          { toFun := fun ⟨ℓ, hsum⟩ =>
              ⟨ℓ ∘ Fin.cast hd_sub, by
                have hcast : ∑ i : Fin (d - 2 + 1), ℓ (Fin.cast hd_sub i) =
                    ∑ t : Fin (d - 1), ℓ t :=
                  Fintype.sum_equiv ec _ _ (fun _ => rfl)
                dsimp [Function.comp]
                omega⟩
            invFun := fun ⟨f, hsum⟩ =>
              ⟨f ∘ Fin.cast hd_sub.symm, by
                have hcast : ∑ t : Fin (d - 1), f (Fin.cast hd_sub.symm t) =
                    ∑ i : Fin (d - 2 + 1), f i :=
                  Fintype.sum_equiv ec.symm _ _ (fun _ => rfl)
                dsimp [Function.comp]
                omega⟩
            left_inv := fun ⟨ℓ, _⟩ => by ext t; simp
            right_inv := fun ⟨f, _⟩ => by ext i; simp }
      rw [hc4, hcm]
    rw [← hZ_card]
    let Target := {h : Fin m × Fin n → ℤ //
      IsNormHeight h ∧ heightExtremumCount h = d ∧ (occCols h).card = 2}
    have : Finite Target :=
      finite_normHeight_subtype (by omega) (by omega)
        (fun h => heightExtremumCount h = d ∧ (occCols h).card = 2)
    let mkPz (z : ZigExp) : PrimHeight n d d :=
      ⟨zigHeight n d z.1, zigHeight_isPrimHeight hn2 hd2 z.1⟩
    let mkℓz (z : ZigExp) : ExpVec (mkPz z) m :=
      ⟨z.2.1, ⟨fun t hnot => by
        exfalso; apply hnot
        have huniv : uniformGapFinset (mkPz z).1 = Finset.univ :=
          Finset.eq_univ_of_card _ ((zigHeight_uniformGap_card (by omega) z.1).trans
            (Finset.card_fin (d - 1)).symm)
        rw [huniv]; exact Finset.mem_univ t, z.2.2⟩⟩
    let mkTarget : ZigExp → Target := fun z =>
      let g := expandPrim hd2 (mkPz z) (mkℓz z)
      let h := transposeHeight g
      have hg_norm : IsNormHeight g := expandPrim_isNormHeight hn2 hd2 (mkPz z) (mkℓz z)
      have hh_norm : IsNormHeight h := isNormHeight_transpose hg_norm
      have hh_cnt : heightExtremumCount h = d :=
        (heightExtremumCount_transpose g).trans
          (expandPrim_occCols_and_count hn2 hd2 (mkPz z) (mkℓz z)).2
      have hh_occ2 : (occCols h).card = 2 := by
        have hL := (left_boundary_occ_and_uniform hm2 hn2 hh_norm).1
        have hR := (right_boundary_occ_and_uniform hm2 hn2 hh_norm).1
        have hsub : occCols h = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext ⟨q, hq⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          constructor
          · intro hmem
            by_contra hmid
            push Not at hmid
            have hq0 : 0 < q := by omega
            have hq1 : q + 1 < n := by omega
            simp only [occCols, Finset.mem_filter] at hmem
            obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hmem.2
            simp only [colExtSet, Finset.mem_filter] at hi_mem
            obtain ⟨kL, hkL⟩ := expandPrim_vert_diff hn2 hd2 (mkPz z) (mkℓz z) (q - 1) (by omega) i
            obtain ⟨kR, hkR⟩ := expandPrim_vert_diff hn2 hd2 (mkPz z) (mkℓz z) q hq1 i
            have heq_q : (⟨q - 1 + 1, by omega⟩ : Fin n) = ⟨q, hq⟩ :=
              Fin.ext (show q - 1 + 1 = q by omega)
            rw [heq_q] at hkL
            have hzL : (mkPz z).1 (⟨q, hq⟩, kL) - (mkPz z).1 (⟨q - 1, by omega⟩, kL) =
                if z.1.1 then 1 else -1 := by
              dsimp [mkPz, zigHeight]; cases z.1.1 <;> simp <;> omega
            have hzR : (mkPz z).1 (⟨q + 1, hq1⟩, kR) - (mkPz z).1 (⟨q, hq⟩, kR) =
                if z.1.1 then 1 else -1 := by
              dsimp [mkPz, zigHeight]; cases z.1.1 <;> simp
            have hadjL : adj1 (i, ⟨q, hq⟩) (i, ⟨q - 1, by omega⟩) := by unfold adj1; dsimp; omega
            have hadjR : adj1 (i, ⟨q, hq⟩) (i, ⟨q + 1, hq1⟩) := by unfold adj1; dsimp; omega
            rcases hi_mem.2 with hp | hn'
            · have eL := hp _ hadjL; have eR := hp _ hadjR
              dsimp [h, transposeHeight] at eL eR
              by_cases hzb : z.1.1 = true <;> simp [hzb] at hzL hzR <;> linarith
            · have eL := hn' _ hadjL; have eR := hn' _ hadjR
              dsimp [h, transposeHeight] at eL eR
              by_cases hzb : z.1.1 = true <;> simp [hzb] at hzL hzR <;> linarith
          · rintro (rfl | rfl)
            · exact hL
            · exact hR
        rw [hsub, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      ⟨h, hh_norm, hh_cnt, hh_occ2⟩
    refine Nat.card_le_card_of_injective mkTarget ?_
    intro z1 z2 heq
    have hh_eq : (mkTarget z1).1 = (mkTarget z2).1 := congr_arg Subtype.val heq
    have hg_eq : expandPrim hd2 (mkPz z1) (mkℓz z1) = expandPrim hd2 (mkPz z2) (mkℓz z2) := by
      ext ⟨r0, c0⟩
      exact congr_fun hh_eq (c0, r0)
    have hce1 := comp_expand_eq hn2 hm2 hd2 (mkPz z1) (mkℓz z1)
      (expandPrim_occCols_card hn2 hd2 (mkPz z1) (mkℓz z1))
    have hce2 := comp_expand_eq hn2 hm2 hd2 (mkPz z2) (mkℓz z2)
      (expandPrim_occCols_card hn2 hd2 (mkPz z2) (mkℓz z2))
    have hraw_eq : compRaw hm2 (expandPrim hd2 (mkPz z1) (mkℓz z1))
          (expandPrim_occCols_card hn2 hd2 (mkPz z1) (mkℓz z1)) =
        compRaw hm2 (expandPrim hd2 (mkPz z2) (mkℓz z2))
          (expandPrim_occCols_card hn2 hd2 (mkPz z2) (mkℓz z2)) := by
      generalize expandPrim_occCols_card hn2 hd2 (mkPz z1) (mkℓz z1) = hv1
      generalize expandPrim_occCols_card hn2 hd2 (mkPz z2) (mkℓz z2) = hv2
      revert hv1 hv2
      rw [hg_eq]
      intro hv1 hv2
      rfl
    have hlen_eq : compLen (expandPrim hd2 (mkPz z1) (mkℓz z1))
          (expandPrim_occCols_card hn2 hd2 (mkPz z1) (mkℓz z1)) =
        compLen (expandPrim hd2 (mkPz z2) (mkℓz z2))
          (expandPrim_occCols_card hn2 hd2 (mkPz z2) (mkℓz z2)) := by
      generalize expandPrim_occCols_card hn2 hd2 (mkPz z1) (mkℓz z1) = hv1
      generalize expandPrim_occCols_card hn2 hd2 (mkPz z2) (mkℓz z2) = hv2
      revert hv1 hv2
      rw [hg_eq]
      intro hv1 hv2
      rfl
    have hP12 : zigHeight n d z1.1 = zigHeight n d z2.1 :=
      hce1.1.symm.trans (hraw_eq.trans hce2.1)
    have hℓ12 : z1.2.1 = z2.2.1 := hce1.2.symm.trans (hlen_eq.trans hce2.2)
    have hz12_fst : z1.1 = z2.1 := by
      rcases z1 with ⟨⟨b11, b12⟩, _⟩
      rcases z2 with ⟨⟨b21, b22⟩, _⟩
      have e10 := congr_fun hP12 (⟨1, by omega⟩, ⟨0, by omega⟩)
      have e01 := congr_fun hP12 (⟨0, by omega⟩, ⟨1, by omega⟩)
      dsimp [zigHeight] at e10 e01 ⊢
      cases b11 <;> cases b12 <;> cases b21 <;> cases b22 <;> simp at e10 e01 ⊢
    exact Prod.ext hz12_fst (Subtype.ext hℓ12)
  rw [normHeightCount_eq_sum_prim hm2 hn2]
  have hsub_pair : ({2, d} : Finset ℕ) ⊆ Finset.Icc 2 d := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [Finset.mem_Icc]
    omega
  have hpair_le := Finset.sum_le_sum_of_subset
    (f := fun v => ∑ c ∈ Finset.range v, primLayerCard d m v c * expCard v c n) hsub_pair
  rw [Finset.sum_pair (by omega)] at hpair_le
  omega

/-! ## Row Polynomial `rowPoly`, Bivariate `highPoly`, `corrPoly` Cap, and Main Reduction -/

private noncomputable def rowPoly (d m : ℕ) : Polynomial ℚ :=
  ∑ v ∈ Finset.Icc 2 d, ∑ c ∈ Finset.range v,
    Polynomial.C (primLayerCard d m v c : ℚ) * primColPoly v c

lemma rowPoly_eval_ge {d m n : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) (hn : d - 1 ≤ n) :
    (rowPoly d m).eval (n : ℚ) = (normHeightCount d m n : ℚ) := by
  have hn2 : 2 ≤ n := by omega
  rw [normHeightCount_eq_sum_prim hm hn2]
  unfold rowPoly
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.mem_Icc] at hv
  rw [Polynomial.eval_finsetSum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_mul]
  by_cases hvd : v = d
  · subst v
    by_cases hc0 : c = 0
    · subst hc0; rw [primLayerCard_d_zero hm hd]; simp
    · by_cases hc1 : c = 1
      · subst hc1; rw [primLayerCard_d_one hm hd]; simp
      · have hc2 : 2 ≤ c := by omega
        by_cases hnd : n = d - 1
        · subst hnd
          rw [primColPoly_eval_pred_self (by omega) hc2]
          unfold expCard
          rw [if_pos (by omega : d - 1 < d)]
          simp
        · have hdn : d ≤ n := by omega
          rw [primColPoly_eval_ge (by omega) hdn]
          unfold expCard
          rw [if_neg (by omega : ¬ n < d), if_neg hc0]
          have heq : n - d + c - 1 = n - d + (c - 1) := by omega
          rw [heq]
  · by_cases hvp : v = d - 1
    · subst hvp
      by_cases hc0 : c = 0
      · subst hc0; rw [primLayerCard_pred_zero hm hd]; simp
      · rw [primColPoly_eval_ge (by omega) hn]
        unfold expCard
        rw [if_neg (by omega : ¬ n < d - 1), if_neg hc0]
        have heq : n - (d - 1) + c - 1 = n - (d - 1) + (c - 1) := by omega
        rw [heq]
    · have hv_lt : v < n := by omega
      by_cases hc0 : c = 0
      · subst hc0
        unfold primColPoly expCard
        rw [if_pos rfl, if_neg (by omega : ¬ n < v), if_pos rfl, if_neg (by omega : n ≠ v)]
        simp
      · rw [primColPoly_eval_ge (by omega) (by omega)]
        unfold expCard
        rw [if_neg (by omega : ¬ n < v), if_neg hc0]
        have heq : n - v + c - 1 = n - v + (c - 1) := by omega
        rw [heq]

lemma rowPoly_natDegree_le (d m : ℕ) :
    (rowPoly d m).natDegree ≤ d - 2 := by
  unfold rowPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun v hv => ?_⟩
  rw [Finset.mem_Icc] at hv
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun c hc => ?_⟩
  rw [Finset.mem_range] at hc
  calc (Polynomial.C (primLayerCard d m v c : ℚ) * primColPoly v c).natDegree
      ≤ (Polynomial.C (primLayerCard d m v c : ℚ)).natDegree +
          (primColPoly v c).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (c - 1) := add_le_add (Polynomial.natDegree_C _).le primColPoly_natDegree_le
    _ ≤ d - 2 := by omega

lemma rowPoly_coeff_top {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (rowPoly d m).coeff (d - 2) = 4 * (((d - 2).factorial : ℕ) : ℚ)⁻¹ := by
  unfold rowPoly
  rw [coeff_finset_sum]
  have hd_mem : d ∈ Finset.Icc 2 d := Finset.mem_Icc.mpr ⟨by omega, le_refl d⟩
  rw [Finset.sum_eq_single d]
  · rw [coeff_finset_sum]
    have hc_mem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (d - 1)]
    · rw [Polynomial.coeff_C_mul, primLayerCard_top_eq_four hm (by omega)]
      have htop := primColPoly_coeff_top (v := d) (c := d - 1) (by omega)
      have heq : d - 1 - 1 = d - 2 := by omega
      rw [heq] at htop
      rw [htop]
      norm_num
    · intro c hc hne
      rw [Finset.mem_range] at hc
      rw [Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (primColPoly_natDegree_le.trans_lt (by omega)),
          mul_zero]
    · intro hnot; exact False.elim (hnot hc_mem)
  · intro v hv hne
    rw [Finset.mem_Icc] at hv
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt (primColPoly_natDegree_le.trans_lt (by omega)),
        mul_zero]
  · intro hnot; exact False.elim (hnot hd_mem)

lemma rowPoly_natDegree_eq {d m : ℕ} (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (rowPoly d m).natDegree = d - 2 := by
  refine le_antisymm (rowPoly_natDegree_le d m) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [rowPoly_coeff_top hd hm]
  have hfac : (((d - 2).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero (by norm_num) (inv_ne_zero hfac)

/-! ### Bivariate High-Region Polynomial `highPoly` (`Main Theorem 3.7`) -/

private noncomputable def highPoly (d : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ a ∈ interpNodes d, (lagBasis d a).map Polynomial.C * Polynomial.C (rowPoly d a)

lemma highPoly_eval_C (d : ℕ) (x : ℚ) :
    (highPoly d).eval (Polynomial.C x) =
      ∑ a ∈ interpNodes d, Polynomial.C ((lagBasis d a).eval x) * rowPoly d a := by
  unfold highPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.eval_mul, eval_map_C, Polynomial.eval_C]

lemma highPoly_eval_C_natDegree_le (d : ℕ) (x : ℚ) :
    ((highPoly d).eval (Polynomial.C x)).natDegree ≤ d - 2 := by
  rw [highPoly_eval_C]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun a _ => ?_⟩
  calc (Polynomial.C ((lagBasis d a).eval x) * rowPoly d a).natDegree
      ≤ (Polynomial.C ((lagBasis d a).eval x)).natDegree +
          (rowPoly d a).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + (d - 2) := add_le_add (Polynomial.natDegree_C _).le (rowPoly_natDegree_le d a)
    _ = d - 2 := zero_add _

private def StmtIsHighPolynomial (d : ℕ) (p : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ m n : ℕ, d - 1 ≤ m → d - 1 ≤ n →
    (p.eval (Polynomial.C (m : ℚ))).eval (n : ℚ) = (stmtDegreeCount d m n : ℚ)

lemma highPoly_isHighPolynomial {d : ℕ} (hd : 3 ≤ d) :
    StmtIsHighPolynomial d (highPoly d) := by
  intro m n hm hn
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  -- Fix n ≥ d - 1 and view ((highPoly d).eval (C x)).eval n as a univariate polynomial fn in x:
  let fn : Polynomial ℚ :=
    ∑ a ∈ interpNodes d, Polynomial.C ((rowPoly d a).eval (n : ℚ)) * lagBasis d a
  have hfn_eval : ∀ x : ℚ, ((highPoly d).eval (Polynomial.C x)).eval (n : ℚ) = fn.eval x := by
    intro x
    rw [highPoly_eval_C, Polynomial.eval_finsetSum]
    dsimp [fn]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have hfn_deg : fn.natDegree ≤ d - 2 := by
    dsimp [fn]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    calc (Polynomial.C ((rowPoly d a).eval (n : ℚ)) * lagBasis d a).natDegree
        ≤ (Polynomial.C ((rowPoly d a).eval (n : ℚ))).natDegree +
            (lagBasis d a).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + (d - 2) := add_le_add (Polynomial.natDegree_C _).le (lagBasis_natDegree_le hd ha)
      _ = d - 2 := zero_add _
  have hfn_eq_row : fn = rowPoly d n := by
    refine poly_eq_of_agree_on_interpNodes hd hfn_deg (rowPoly_natDegree_le d n) fun b hb => ?_
    have hb_ge : d - 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hb2 : 2 ≤ b := by omega
    dsimp [fn]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single b]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_self, mul_one,
          rowPoly_eval_ge hd hb2 hn, rowPoly_eval_ge hd hn2 hb_ge,
          normHeightCount_comm d b n]
    · intro a _ hne
      rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_other hb hne.symm, mul_zero]
    · intro hnot; exact False.elim (hnot hb)
  rw [hfn_eval (m : ℚ), hfn_eq_row, rowPoly_eval_ge hd hn2 hm,
      normHeightCount_comm d n m,
      ← stmtDegreeCount_eq_normHeightCount d hm2 hn2]

lemma highPoly_eval_C_eq_rowPoly {d m : ℕ} (hd : 3 ≤ d) (hm : d - 1 ≤ m) :
    (highPoly d).eval (Polynomial.C (m : ℚ)) = rowPoly d m := by
  have hm2 : 2 ≤ m := by omega
  refine poly_eq_of_agree_on_interpNodes hd
    (highPoly_eval_C_natDegree_le d (m : ℚ)) (rowPoly_natDegree_le d m) fun n hn => ?_
  have hn_ge : d - 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn2 : 2 ≤ n := by omega
  rw [highPoly_isHighPolynomial hd m n hm hn_ge, rowPoly_eval_ge hd hm2 hn_ge,
      stmtDegreeCount_eq_normHeightCount d hm2 hn2]

lemma highPoly_symm {d : ℕ} (hd : 3 ≤ d) (x y : ℚ) :
    ((highPoly d).eval (Polynomial.C x)).eval y =
      ((highPoly d).eval (Polynomial.C y)).eval x := by
  let gx : Polynomial ℚ :=
    ∑ a ∈ interpNodes d, Polynomial.C (((highPoly d).eval (Polynomial.C (a : ℚ))).eval y) * lagBasis d a
  have hgx_lhs : ∀ z : ℚ, ((highPoly d).eval (Polynomial.C z)).eval y = gx.eval z := by
    intro z
    rw [highPoly_eval_C, Polynomial.eval_finsetSum]
    dsimp [gx]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_ge : d - 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [highPoly_eval_C_eq_rowPoly hd ha_ge, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  have hgx_deg : gx.natDegree ≤ d - 2 := by
    dsimp [gx]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    calc (Polynomial.C (((highPoly d).eval (Polynomial.C (a : ℚ))).eval y) * lagBasis d a).natDegree
        ≤ 0 + (d - 2) :=
            Polynomial.natDegree_mul_le.trans
              (add_le_add (Polynomial.natDegree_C _).le (lagBasis_natDegree_le hd ha))
      _ = d - 2 := zero_add _
  have hgx_eq : gx = (highPoly d).eval (Polynomial.C y) := by
    refine poly_eq_of_agree_on_interpNodes hd hgx_deg (highPoly_eval_C_natDegree_le d y) fun a ha => ?_
    have ha_ge : d - 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [← hgx_lhs (a : ℚ)]
    -- Now prove symmetry when one argument is a ∈ interpNodes d!
    let fa : Polynomial ℚ :=
      ∑ b ∈ interpNodes d, Polynomial.C ((rowPoly d b).eval (a : ℚ)) * lagBasis d b
    have hfa_rhs : ∀ z : ℚ, ((highPoly d).eval (Polynomial.C z)).eval (a : ℚ) = fa.eval z := by
      intro z
      rw [highPoly_eval_C, Polynomial.eval_finsetSum]
      dsimp [fa]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
    have hfa_deg : fa.natDegree ≤ d - 2 := by
      dsimp [fa]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun b hb => ?_⟩
      calc (Polynomial.C ((rowPoly d b).eval (a : ℚ)) * lagBasis d b).natDegree
          ≤ 0 + (d - 2) :=
              Polynomial.natDegree_mul_le.trans
                (add_le_add (Polynomial.natDegree_C _).le (lagBasis_natDegree_le hd hb))
        _ = d - 2 := zero_add _
    have hfa_eq : fa = (highPoly d).eval (Polynomial.C (a : ℚ)) := by
      refine poly_eq_of_agree_on_interpNodes hd hfa_deg
        (highPoly_eval_C_natDegree_le d (a : ℚ)) fun b hb => ?_
      have hb_ge : d - 1 ≤ b := (Finset.mem_Icc.mp hb).1
      rw [← hfa_rhs (b : ℚ), highPoly_isHighPolynomial hd b a hb_ge ha_ge,
          highPoly_isHighPolynomial hd a b ha_ge hb_ge,
          stmtDegreeCount_comm d (by omega) (by omega)]
    rw [hfa_rhs y, hfa_eq]
  rw [hgx_lhs x, hgx_eq]

lemma highPoly_unique {d : ℕ} (hd : 3 ≤ d) {p : Polynomial (Polynomial ℚ)}
    (hp : StmtIsHighPolynomial d p) :
    p = highPoly d := by
  classical
  have hrow_eq : ∀ m : ℕ, d - 1 ≤ m →
      p.eval (Polynomial.C (m : ℚ)) = (highPoly d).eval (Polynomial.C (m : ℚ)) := by
    intro m hm
    let D := max (p.eval (Polynomial.C (m : ℚ))).natDegree (d - 2) + d + 3
    refine poly_eq_of_agree_on_interpNodes (d := D) (by omega) (by omega)
      ((highPoly_eval_C_natDegree_le d (m : ℚ)).trans (by omega)) fun n hn => ?_
    have hn_ge : d - 1 ≤ n := by
      have := (Finset.mem_Icc.mp hn).1
      omega
    rw [hp m n hm hn_ge, highPoly_isHighPolynomial hd m n hm hn_ge]
  by_contra hne
  have hsub_ne : p - highPoly d ≠ 0 := sub_ne_zero.mpr hne
  let k := (p - highPoly d).natDegree
  let N : Finset ℕ := Finset.Icc (d - 1) (d + k)
  have hN_card : N.card = k + 2 := by
    rw [Nat.card_Icc]; omega
  have hinj : Function.Injective (fun m : ℕ => Polynomial.C (m : ℚ)) :=
    fun m1 m2 h => by simpa using congr_arg (fun f => f.coeff 0) h
  let S : Finset (Polynomial ℚ) := N.image (fun m : ℕ => Polynomial.C (m : ℚ))
  have hS_card : S.card = k + 2 := by
    rw [Finset.card_image_of_injective _ hinj, hN_card]
  have hS_sub : S ⊆ (p - highPoly d).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    have hm_ge : d - 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hrow_eq m hm_ge, sub_self]
  have hle : S.card ≤ k := by
    calc S.card ≤ (p - highPoly d).roots.toFinset.card := Finset.card_le_card hS_sub
      _ ≤ (p - highPoly d).roots.card := Multiset.toFinset_card_le _
      _ ≤ (p - highPoly d).natDegree := Polynomial.card_roots' _
  omega

/-! ### Correction Polynomial `corrPoly`, Unconditional `≤ d - 3` Cap, and `H1 → H2 → H3 → main` -/

private noncomputable def corrPoly (d s : ℕ) : Polynomial ℚ :=
  rowPoly d s - (highPoly d).eval (Polynomial.C (s : ℚ))

lemma corrPoly_eval_ge {d s n : ℕ} (hd : 3 ≤ d) (hs : 2 ≤ s) (hn : d - 1 ≤ n) :
    (corrPoly d s).eval (n : ℚ) =
      (stmtDegreeCount d s n : ℚ) - ((highPoly d).eval (Polynomial.C (s : ℚ))).eval (n : ℚ) := by
  have hn2 : 2 ≤ n := by omega
  unfold corrPoly
  rw [Polynomial.eval_sub, rowPoly_eval_ge hd hs hn,
      stmtDegreeCount_eq_normHeightCount d hs hn2]

lemma corrPoly_natDegree_le_sub_three {d s : ℕ} (hd : 4 ≤ d) (hs : 2 ≤ s) :
    (corrPoly d s).natDegree ≤ d - 3 := by
  have hd3 : 3 ≤ d := by omega
  have hdeg_le : (corrPoly d s).natDegree ≤ d - 2 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (rowPoly_natDegree_le d s) (highPoly_eval_C_natDegree_le d (s : ℚ)))
  have htop_zero : (corrPoly d s).coeff (d - 2) = 0 := by
    unfold corrPoly
    rw [Polynomial.coeff_sub, rowPoly_coeff_top hd3 hs, highPoly_eval_C, coeff_finset_sum]
    have hsum_top : (∑ a ∈ interpNodes d,
        (Polynomial.C ((lagBasis d a).eval (s : ℚ)) * rowPoly d a).coeff (d - 2)) =
        4 * (((d - 2).factorial : ℕ) : ℚ)⁻¹ := by
      have hterm : ∀ a ∈ interpNodes d,
          (Polynomial.C ((lagBasis d a).eval (s : ℚ)) * rowPoly d a).coeff (d - 2) =
            (lagBasis d a).eval (s : ℚ) * (4 * (((d - 2).factorial : ℕ) : ℚ)⁻¹) := by
        intro a ha
        have ha_ge : d - 1 ≤ a := (Finset.mem_Icc.mp ha).1
        rw [Polynomial.coeff_C_mul, rowPoly_coeff_top hd3 (by omega)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Polynomial.eval_finsetSum,
          sum_lagBasis_eq_one hd3, Polynomial.eval_one, one_mul]
    rw [hsum_top, sub_self]
  by_contra hgt
  have hdeg_eq : (corrPoly d s).natDegree = d - 2 := by omega
  have hc_ne : corrPoly d s ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_eq; omega
  have hlead_ne : (corrPoly d s).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc_ne
  unfold Polynomial.leadingCoeff at hlead_ne
  rw [hdeg_eq] at hlead_ne
  exact hlead_ne htop_zero

lemma normHeightCount_eq_raw (d m n : ℕ)
    (inst : ∀ h : Fin m × Fin n → ℤ, DecidablePred fun u : Fin m × Fin n =>
      (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
      (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1)) :
    normHeightCount d m n =
      Nat.card {h : Fin m × Fin n → ℤ //
        (∀ u, u.1.val + u.2.val = 0 → h u = 0) ∧
        (∀ u v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 →
          (h u - h v).natAbs = 1) ∧
        (@Finset.filter (Fin m × Fin n)
          (fun u =>
            (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
            (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1))
          (inst h) Finset.univ).card = d} := by
  unfold normHeightCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
  have hfilt : heightExtremumCount h =
      (@Finset.filter (Fin m × Fin n)
        (fun u =>
          (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u + 1) ∨
          (∀ v, ((u.1 : ℤ) - v.1).natAbs + ((u.2 : ℤ) - v.2).natAbs = 1 → h v = h u - 1))
        (inst h) Finset.univ).card := by
    unfold heightExtremumCount heightExtremumFinset
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  unfold IsNormHeight adj1
  rw [hfilt, and_assoc]

lemma corrPoly_natDegree_le_sharp (h1 : H1) (h2 : H2) (h3 : H3)
    {d s : ℕ} (hd : 4 ≤ d) (hs2 : 2 ≤ s) (hsd : s ≤ d - 2) :
    (corrPoly d s).natDegree ≤ d - s - 1 := by
  have hd3 : 3 ≤ d := by omega
  have hcap := corrPoly_natDegree_le_sub_three hd hs2
  by_cases hs_eq : s = 2
  · subst hs_eq
    have heq : d - 2 - 1 = d - 3 := by omega
    rwa [heq]
  · have hs3 : 3 ≤ s := by omega
    have hd5 : 5 ≤ d := by omega
    by_contra hgt
    let k := (corrPoly d s).natDegree
    have hk_lo : d - s ≤ k := by omega
    have hk_hi : k ≤ d - 3 := hcap
    have hc_ne : corrPoly d s ≠ 0 := by
      intro h0; dsimp [k] at hk_lo; rw [h0, Polynomial.natDegree_zero] at hk_lo; omega
    have hk_coeff_ne : (corrPoly d s).coeff k ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hc_ne
    let r := d - 2 - k
    have hr1 : 1 ≤ r := by omega
    have hrs : r + 2 ≤ s := by omega
    have hrd : r ≤ d - 4 := by omega
    have hkr : d - 2 - r = k := by omega
    obtain ⟨g, hg_deg, hg_high⟩ := h1 d hd5 r hr1 hrd
    -- High-region evaluation at s gives g.eval s!
    have hhigh_coeff : ((highPoly d).eval (Polynomial.C (s : ℚ))).coeff (d - 2 - r) =
        g.eval (s : ℚ) := by
      rw [highPoly_eval_C, coeff_finset_sum]
      let G : Polynomial ℚ :=
        ∑ a ∈ interpNodes d, Polynomial.C (g.eval (a : ℚ)) * lagBasis d a
      have hsum_eq : (∑ a ∈ interpNodes d,
          (Polynomial.C ((lagBasis d a).eval (s : ℚ)) * rowPoly d a).coeff (d - 2 - r)) =
          G.eval (s : ℚ) := by
        dsimp [G]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_ge : d - 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have ha2 : 2 ≤ a := by omega
        have hrow_a : (rowPoly d a).coeff (d - 2 - r) = g.eval (a : ℚ) :=
          hg_high a ha_ge (rowPoly d a) (rowPoly_natDegree_le d a)
            (fun n hn => (rowPoly_eval_ge hd3 ha2 hn).trans (by rw [normHeightCount_eq_raw]))
        rw [Polynomial.coeff_C_mul, hrow_a, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      have hG_deg : G.natDegree ≤ d - 2 := by
        dsimp [G]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun a ha => ?_⟩
        calc (Polynomial.C (g.eval (a : ℚ)) * lagBasis d a).natDegree
            ≤ 0 + (d - 2) :=
                Polynomial.natDegree_mul_le.trans
                  (add_le_add (Polynomial.natDegree_C _).le (lagBasis_natDegree_le hd3 ha))
          _ = d - 2 := zero_add _
      have hG_eq_g : G = g := by
        refine poly_eq_of_agree_on_interpNodes hd3 hG_deg (hg_deg.trans (by omega)) fun b hb => ?_
        dsimp [G]
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single b]
        · rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_self, mul_one]
        · intro a _ hne
          rw [Polynomial.eval_mul, Polynomial.eval_C, lagBasis_eval_other hb hne.symm, mul_zero]
        · intro hnot; exact False.elim (hnot hb)
      rw [hsum_eq, hG_eq_g]
    -- Short-side evaluation at s ALSO gives g.eval s by H2 or H3!
    have hrow_s : (rowPoly d s).coeff (d - 2 - r) = g.eval (s : ℚ) := by
      by_cases hbd : r ≤ 2 ∨ d - 4 ≤ s
      · exact h2 d hd5 r hr1 hrd g hg_deg hg_high s hrs hsd hbd
          (rowPoly d s) (rowPoly_natDegree_le d s)
          (fun n hn => (rowPoly_eval_ge hd3 hs2 hn).trans (by rw [normHeightCount_eq_raw]))
      · have hr3 : 3 ≤ r := by omega
        have hs5 : s ≤ d - 5 := by omega
        have hr7 : r ≤ d - 7 := by omega
        have hd10 : 10 ≤ d := by omega
        exact h3 d hd10 r hr3 hr7 g hg_deg hg_high s hrs hs5
          (rowPoly d s) (rowPoly_natDegree_le d s)
          (fun n hn => (rowPoly_eval_ge hd3 hs2 hn).trans (by rw [normHeightCount_eq_raw]))
    have hzero : (corrPoly d s).coeff k = 0 := by
      rw [← hkr]
      unfold corrPoly
      rw [Polynomial.coeff_sub, hrow_s, hhigh_coeff, sub_self]
    exact hk_coeff_ne hzero

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2606_22614.main := by
  intro h1 h2 h3 d hd
  refine ⟨highPoly d, highPoly_isHighPolynomial (by omega), fun s hs2 hsd => ?_⟩
  exact ⟨corrPoly d s, corrPoly_natDegree_le_sharp h1 h2 h3 hd hs2 hsd,
    fun n hn => corrPoly_eval_ge (by omega) hs2 hn⟩

end OMA.R_arxiv_2606_22614_R1
