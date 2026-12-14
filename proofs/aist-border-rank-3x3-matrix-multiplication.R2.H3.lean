import OMAReductions.R_aist_border_rank_3x3_matrix_multiplication_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-border-rank-3x3-matrix-multiplication.lean (author @jbasdekis7)
-- The declarations below are copied verbatim from that merged proof (its first section, Smirnov's upper-bound degeneration, lines 3-240), followed by this step's proof.

/-
A. V. Smirnov, The bilinear complexity and practical algorithms for matrix
multiplication (2013), Table 6, gives the twenty-term degeneration used for
the upper bound. J. M. Landsberg and N. Ryder discuss this degeneration in
section 10 of arXiv:1509.08323. The coefficients below follow Smirnov's table.

For the lower bound, the proof follows the border apolarity method of
W. Buczyńska and J. Buczyński, Apolarity, border rank and multigraded
Hilbert scheme (arXiv:1910.01944), and the matrix multiplication argument of
A. Conner, A. Harper and J. M. Landsberg, New lower bounds for matrix
multiplication and det_3, arXiv:1911.07981, Forum of Mathematics, Pi 11 (2023), e17.
The cyclic slice spaces, the two tests on each pair of factors, and the test
on all three factors come from that argument. The Lean proof implements the
coordinate calculations and limiting arguments over the complex numbers.
-/

section

/- A. V. Smirnov, The bilinear complexity and practical algorithms for matrix
   multiplication (2013), Table 6, supplies these twenty Laurent triples.
   J. M. Landsberg and N. Ryder discuss them in arXiv:1509.08323, section 10.
   The entries here come from Smirnov's original table and use transposed
   output coordinates. Each factor has been multiplied by t^2. -/

namespace OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

open Filter Topology

private abbrev P := List ℤ
private abbrev I := Fin 3 × Fin 3

private def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: plus p q

private def scale (a : ℤ) (p : P) : P := p.map (a * ·)

private def times : P → P → P
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => plus (scale a (b :: q)) (0 :: times p (b :: q))

private def total (f : ℕ → P) : ℕ → P
  | 0 => []
  | k + 1 => plus (total f k) (f k)

private def ev (t : ℂ) : P → ℂ
  | [] => 0
  | a :: p => (a : ℂ) + t * ev t p

private theorem ev_plus (t : ℂ) (p q : P) : ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [plus, ev]
  | cons a p ih =>
    cases q <;> simp [plus, ev, ih]
    ring

private theorem ev_scale (t : ℂ) (a : ℤ) (p : P) : ev t (scale a p) = a * ev t p := by
  induction p with
  | nil => simp [scale, ev]
  | cons b p ih =>
    change ev t (a * b :: scale a p) = _
    rw [ev, ev, Int.cast_mul, ih]
    ring

private theorem ev_times (t : ℂ) (p q : P) : ev t (times p q) = ev t p * ev t q := by
  induction p generalizing q with
  | nil => simp [times, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [times, ev]
    | cons b q =>
      simp only [times, ev_plus, ev_scale, ev, Int.cast_zero, zero_add, ih]
      ring

private theorem ev_total (t : ℂ) (f : ℕ → P) (n : ℕ) :
    ev t (total f n) = ∑ i : Fin n, ev t (f i.val) := by
  induction n with
  | zero => simp [total, ev]
  | succ n ih =>
    rw [total, ev_plus, ih, Fin.sum_univ_castSucc]
    rfl

private def vanish : ℕ → P → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, a :: p => a == 0 && vanish k p

private theorem ev_drop (t : ℂ) (k : ℕ) (p : P) (h : vanish k p = true) :
    ev t p = t ^ k * ev t (p.drop k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      have ha : a = 0 ∧ vanish k p = true := by simpa [vanish] using h
      rw [List.drop_succ_cons, ev, ha.1, Int.cast_zero, zero_add, ih p ha.2, pow_succ]
      ring

private theorem ev_at_zero (p : P) : ev 0 p = (p.headD 0 : ℂ) := by
  cases p <;> simp [ev, List.headD]

private theorem ev_continuous (p : P) : Continuous (fun t : ℂ => ev t p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.mul ih)

-- BEGIN TABLE
private def aTable : List (List P) := [
  [[0,0,0,1],[],[0,0,0,0,0,-1],[],[],[],[0,1],[],[1]],
  [[],[],[0,0,0,0,0,1],[1],[0,-1],[],[],[],[0,0,0,-1]],
  [[],[],[],[0,-1],[0,0,1],[],[],[-1],[]],
  [[0,0,-1],[0,0,0,1],[],[],[],[],[-1],[0,1],[]],
  [[],[],[0,0,0,0,0,-1],[1],[],[],[],[],[1]],
  [[],[],[],[],[],[],[1],[0,-1],[]],
  [[0,0,0,1],[0,0,0,0,-2],[],[],[],[],[1],[0,-1],[]],
  [[0,0,0,1],[],[0,0,0,0,0,-1],[-1],[],[0,0,1],[0,1],[],[]],
  [[],[],[],[-1],[0,1],[],[],[],[]],
  [[],[],[],[],[],[],[],[1],[]],
  [[],[],[],[1],[],[0,0,-1],[],[],[]],
  [[],[0,0,0,0,1],[],[-1],[],[0,0,1],[],[0,0,1],[]],
  [[],[],[],[0,0,-1],[0,0,0,1],[],[1],[0,-1],[]],
  [[0,0,-1],[0,0,0,1],[0,0,0,0,1],[],[],[],[-1],[0,1],[]],
  [[],[],[],[],[],[],[],[],[1]],
  [[],[0,0,0,0,-1],[],[1],[],[],[],[0,0,-1],[]],
  [[],[],[],[],[],[],[0,1],[],[]],
  [[],[],[],[0,-1],[0,0,1],[0,0,0,1],[],[],[]],
  [[],[],[],[0,0,-1],[],[0,0,0,0,1],[],[],[1]],
  [[],[],[],[1],[],[],[],[],[]]]

private def bTable : List (List P) := [
  [[0,0,1],[0,0,0,1],[],[0,1],[],[],[1],[],[0,0,0,0,0,2]],
  [[],[],[],[],[],[0,0,0,0,0,1],[],[],[0,1]],
  [[],[],[],[0,1],[0,0,1],[0,0,0,0,-1],[],[],[]],
  [[0,0,0,1],[],[],[0,0,1],[],[],[0,1],[],[]],
  [[0,0,1],[0,0,0,1],[],[0,1],[],[],[1],[0,1],[0,0,0,0,0,1]],
  [[],[],[0,0,0,0,1],[1],[],[],[],[],[]],
  [[0,0,0,1],[],[0,0,0,0,0,1],[0,1],[],[],[],[],[]],
  [[],[],[0,0,0,1],[],[],[],[1],[],[]],
  [[],[],[],[],[0,0,0,1],[],[],[],[0,1]],
  [[],[],[0,0,0,0,0,1],[0,1],[0,0,1],[],[],[],[]],
  [[],[],[0,0,0,1],[],[],[0,0,1],[],[0,0,1],[]],
  [[],[],[],[],[],[0,0,-1],[1],[],[]],
  [[],[],[],[1],[],[],[],[],[]],
  [[],[],[],[],[],[],[0,1],[],[]],
  [[],[],[],[],[],[],[],[1],[0,0,0,0,-1]],
  [[0,0,1],[],[],[0,1],[0,0,-1],[],[1],[],[]],
  [[],[0,0,0,-1],[0,0,0,0,0,1],[0,1],[],[],[],[],[0,0,0,0,0,-2]],
  [[],[],[],[],[],[0,0,1],[],[],[0,1]],
  [[],[],[],[],[],[],[],[1],[]],
  [[],[0,0,0,1],[],[],[0,0,1],[],[],[0,1],[0,0,0,0,0,1]]]

private def cTable : List (List P) := [
  [[],[0,0,0,0,-1],[0,0,0,0,0,0,1],[1],[],[],[],[],[]],
  [[0,0,0,-1],[0,0,0,-1],[],[],[0,0,1],[],[1],[0,0,0,1],[0,0,-1]],
  [[0,0,0,1],[0,0,0,1,0,0,-1],[],[],[],[],[-1],[],[0,0,1]],
  [[0,-1],[],[0,0,0,0,0,0,1],[1],[],[],[],[],[]],
  [[],[0,0,0,0,1],[],[-1],[],[],[],[],[]],
  [[0,0,1],[],[0,0,0,0,-1,-1],[0,0,-1],[],[0,0,0,0,1],[-1],[],[0,0,1]],
  [[0,-1],[],[0,0,0,1],[],[],[],[],[],[]],
  [[],[0,0,0,-1,1],[],[],[],[],[1],[],[]],
  [[0,0,0,-1],[0,0,0,-1],[],[],[0,0,1,0,0,-1],[],[1],[],[0,0,-1]],
  [[0,0,0,1],[0,0,0,1],[],[0,0,-1],[],[0,0,0,0,1],[-1],[],[0,0,1]],
  [[],[0,0,0,-1],[],[],[],[],[1],[0,0,0,1],[]],
  [[],[0,0,0,1],[],[],[],[],[-1],[],[]],
  [[0,0,0,-1],[0,0,0,0,0,0,1],[],[],[],[],[1],[],[0,0,-1]],
  [[0,1],[0,0,0,-1],[],[],[],[],[1],[],[]],
  [[],[0,0,0,0,0,-1],[],[0,1],[0,0,-1],[0,0,0,0,0,0,1],[-1],[0,0,0,-1],[]],
  [[],[],[],[1],[],[],[],[],[]],
  [[],[],[0,0,0,1],[1],[],[0,0,-1],[],[],[]],
  [[],[],[],[],[0,0,0,0,1],[],[],[0,0,1],[]],
  [[],[],[],[],[0,0,1],[],[1],[0,0,0,1],[]],
  [[],[],[],[1],[0,0,0,1],[],[],[],[]]]
-- END TABLE

private def entry (table : List (List P)) (r : ℕ) (i : I) : P :=
  (table.getD r []).getD (3 * i.1.val + i.2.val) []

private def polynomial (p q s : I) : P :=
  total (fun r => times (times (entry aTable r p) (entry bTable r q)) (entry cTable r s)) 20

private def expected (p q s : I) : ℤ :=
  if p.2 = q.1 ∧ q.2 = s.1 ∧ s.2 = p.1 then 1 else 0

private def test (p q s : I) : Bool :=
  let v := polynomial p q s
  vanish 6 v && (v.drop 6).headD 0 == expected p q s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ a b c d e f : Fin 3, test (a,b) (c,d) (e,f) = true := by
  decide +kernel

private theorem coefficients (p q s : I) :
    vanish 6 (polynomial p q s) = true ∧
      ((polynomial p q s).drop 6).headD 0 = expected p q s := by
  simpa only [test, Bool.and_eq_true, beq_iff_eq] using checked p.1 p.2 q.1 q.2 s.1 s.2

private def curve (t : ℂ) : Tensor := fun p q s => ev t ((polynomial p q s).drop 6)

private theorem curve_zero : curve 0 = matMul := by
  funext p q s
  change ev 0 _ = _
  rw [ev_at_zero, (coefficients p q s).2]
  simp only [matMul, expected]
  split <;> norm_num

private theorem curve_rank (t : ℂ) (ht : t ≠ 0) : curve t ∈ RankLE 20 := by
  refine ⟨fun r p => ev t (entry aTable r.val p) / t ^ 6,
    fun r q => ev t (entry bTable r.val q), fun r s => ev t (entry cTable r.val s), ?_⟩
  intro p q s
  calc
    curve t p q s = ev t (polynomial p q s) / t ^ 6 := by
      apply (eq_div_iff (pow_ne_zero _ ht)).2
      rw [ev_drop t 6 _ (coefficients p q s).1]
      exact mul_comm _ _
    _ = _ := by
      rw [polynomial, ev_total, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      rw [ev_times, ev_times]
      ring

theorem upper : HasBorderRankLE 20 := by
  have hc : Continuous curve := continuous_pi fun p => continuous_pi fun q =>
    continuous_pi fun s => ev_continuous ((polynomial p q s).drop 6)
  have hl : Tendsto curve (𝓝[≠] (0 : ℂ)) (𝓝 (curve 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [HasBorderRankLE, ← curve_zero]
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact curve_rank t ht

end OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

end

-- Step proof (proverF2r for @YevhenDiachenko0): Smirnov's table above, read as polynomials in X,
-- gives the degeneration. The copied check `coefficients` says the triple-product sum has its
-- first six coefficients zero and the seventh equal to the matrix-multiplication entry.
namespace OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

/-- An integer coefficient list read as a complex polynomial. -/
noncomputable def F2rPoly : P → Polynomial ℂ
  | [] => 0
  | a :: p => Polynomial.C (a : ℂ) + Polynomial.X * F2rPoly p

theorem F2r_eval_poly (t : ℂ) (p : P) : (F2rPoly p).eval t = ev t p := by
  induction p with
  | nil => simp [F2rPoly, ev]
  | cons a p ih => simp [F2rPoly, ev, ih]

theorem F2r_ev_head (t : ℂ) (p : P) : ev t p = (p.headD 0 : ℂ) + t * ev t p.tail := by
  cases p <;> simp [ev, List.headD]

theorem F2r_tail_drop (p : P) : (p.drop 6).tail = p.drop 7 := by
  rw [List.tail_drop]

theorem F2r_degeneration : OMA.R_aist_border_rank_3x3_matrix_multiplication_R2.H3 := by
  refine ⟨6, fun r p => F2rPoly (entry aTable r.val p), fun r q => F2rPoly (entry bTable r.val q),
    fun r s => F2rPoly (entry cTable r.val s), fun p q s => F2rPoly ((polynomial p q s).drop 7), ?_⟩
  intro p q s
  apply Polynomial.funext
  intro t
  have hsum : ev t (polynomial p q s) = ∑ l : Fin 20,
      ev t (entry aTable l.val p) * ev t (entry bTable l.val q) * ev t (entry cTable l.val s) := by
    rw [polynomial, ev_total]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ev_times, ev_times]
  have hdrop := ev_drop t 6 _ (coefficients p q s).1
  have hhead := F2r_ev_head t ((polynomial p q s).drop 6)
  rw [(coefficients p q s).2, F2r_tail_drop] at hhead
  have hexp : ((expected p q s : ℤ) : ℂ) = matMul p q s := by
    simp only [expected, matMul]
    split <;> simp
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_C, F2r_eval_poly]
  rw [← hsum, hdrop, hhead, hexp]

end OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov

theorem OMA.solution : OMA.R_aist_border_rank_3x3_matrix_multiplication_R2.H3 :=
  OMA.S_aist_border_rank_3x3_matrix_multiplication.Smirnov.F2r_degeneration
