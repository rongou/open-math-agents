import OMAStatements.S_arxiv_2504_01181

/-!
Reduction of Conjecture 7.2 of Jung and Lew (arXiv:2504.01181) on the planar
algebraic connectivity of `K_{3,3}` into:
* `H1`: Jung and Lew's constructive blow-up lower bound theorem (Section 7 of
  arXiv:2504.01181), asserting that for any positive root `root` of
  `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0` and every `ε > 0`, there exists a
  planar embedding of `K_{3,3}` with lower stiffness eigenvalue at least
  `2 * (1 - root) - ε`.
* `H2`: the complementary open global upper bound of Conjecture 7.2, asserting
  that every planar embedding of `K_{3,3}` has lower stiffness eigenvalue at
  most `2 * (1 - root)`.

We establish existence, uniqueness, and strict enclosure `(2/3, 3/4)` of the
positive real root of `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0`, and combine
`H1` and `H2` to obtain `IsLUB (Set.range lowerEigenvalue) (2 * (1 - root))`.

Credit: @bigdegenenergy
-/

namespace OMA.R_arxiv_2504_01181_R1

/-- Constructive lower bound theorem of Jung and Lew (arXiv:2504.01181, Section 7):
for any positive real root `root` of `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0`
and every `ε > 0`, there exists a planar embedding of `K_{3,3}` whose lower
stiffness eigenvalue is at least `2 * (1 - root) - ε`. -/
def H1 : Prop :=
  ∀ root : ℝ, 0 < root →
    176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9 = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ p : OMA.S_arxiv_2504_01181.Embedding,
        2 * (1 - root) - ε ≤ OMA.S_arxiv_2504_01181.lowerEigenvalue p

/-- Complementary open global upper bound of Conjecture 7.2 of Jung and Lew
(arXiv:2504.01181): for any positive real root `root` of
`176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0`, every planar embedding of `K_{3,3}`
has lower stiffness eigenvalue at most `2 * (1 - root)`. -/
def H2 : Prop :=
  ∀ root : ℝ, 0 < root →
    176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9 = 0 →
    ∀ p : OMA.S_arxiv_2504_01181.Embedding,
      OMA.S_arxiv_2504_01181.lowerEigenvalue p ≤ 2 * (1 - root)

/-- Every positive root of `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0` lies
strictly in `(2 / 3, 3 / 4)`. -/
lemma pos_root_bounds {root : ℝ} (hpos : 0 < root)
    (hpoly : 176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9 = 0) :
    2 / 3 < root ∧ root < 3 / 4 := by
  constructor
  · by_contra hle
    push_neg at hle
    have hq : 0 < 1188 * root * (2 * root - 1) ^ 2 + (50 * root - 14) ^ 2 +
        (4 * root - 1) ^ 2 + 4 * root ^ 2 + root + 143 := by
      positivity
    have hid : 81 * (176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9) =
        -49 + (3 * root - 2) * (1188 * root * (2 * root - 1) ^ 2 + (50 * root - 14) ^ 2 +
          (4 * root - 1) ^ 2 + 4 * root ^ 2 + root + 143) := by
      ring
    have hmul : (3 * root - 2) * (1188 * root * (2 * root - 1) ^ 2 + (50 * root - 14) ^ 2 +
        (4 * root - 1) ^ 2 + 4 * root ^ 2 + root + 143) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hq.le
    linarith
  · by_contra hge
    push_neg at hge
    have hq : 0 < 44 * root * (2 * root - 1) ^ 2 + (10 * root - 2) ^ 2 +
        2 * (2 * root - 1) ^ 2 + 9 := by
      positivity
    have hid : 4 * (176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9) =
        9 + (4 * root - 3) * (44 * root * (2 * root - 1) ^ 2 + (10 * root - 2) ^ 2 +
          2 * (2 * root - 1) ^ 2 + 9) := by
      ring
    have hmul : 0 ≤ (4 * root - 3) * (44 * root * (2 * root - 1) ^ 2 + (10 * root - 2) ^ 2 +
        2 * (2 * root - 1) ^ 2 + 9) :=
      mul_nonneg (by linarith) hq.le
    linarith

/-- Strict monotonicity of `176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9` on `[0, ∞)`
implies uniqueness of its positive real root. -/
lemma pos_root_unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hpx : 176 * x ^ 4 - 200 * x ^ 3 + 47 * x ^ 2 + 18 * x - 9 = 0)
    (hpy : 176 * y ^ 4 - 200 * y ^ 3 + 47 * y ^ 2 + 18 * y - 9 = 0) :
    x = y := by
  have hdiff : (x - y) * (176 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) -
      200 * (x ^ 2 + x * y + y ^ 2) + 47 * (x + y) + 18) = 0 := by
    linear_combination hpx - hpy
  have hqpos : 0 < 176 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) -
      200 * (x ^ 2 + x * y + y ^ 2) + 47 * (x + y) + 18 := by
    by_cases hs : 88 * (x + y) - 50 ≥ 0
    · have h1 : 0 ≤ 88 * (x + y) * (x + y - 1) ^ 2 := by positivity
      have h2 : 0 ≤ (52 * (x + y) - 41) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (x - y) ^ 2 * (88 * (x + y) - 50) := mul_nonneg (sq_nonneg _) hs
      linarith [show 104 * (176 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) -
          200 * (x ^ 2 + x * y + y ^ 2) + 47 * (x + y) + 18) =
          104 * (88 * (x + y) * (x + y - 1) ^ 2) + (52 * (x + y) - 41) ^ 2 + 191 +
          104 * ((x - y) ^ 2 * (88 * (x + y) - 50)) by ring]
    · push_neg at hs
      have h1 : 0 ≤ 176 * (x + y) * (x + y - 3 / 4) ^ 2 := by positivity
      have h2 : 0 ≤ (8 * (x + y) - 13 / 4) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ x * y * (200 - 352 * (x + y)) :=
        mul_nonneg (mul_nonneg hx.le hy.le) (by linarith)
      linarith [show 16 * (176 * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) -
          200 * (x ^ 2 + x * y + y ^ 2) + 47 * (x + y) + 18) =
          16 * (176 * (x + y) * (x + y - 3 / 4) ^ 2) + 16 * (8 * (x + y) - 13 / 4) ^ 2 + 119 +
          16 * (x * y * (200 - 352 * (x + y))) by ring]
  rcases mul_eq_zero.mp hdiff with hxy | hq0
  · linarith
  · linarith

/-- Existence and uniqueness of the positive real root of
`176 x^4 - 200 x^3 + 47 x^2 + 18 x - 9 = 0`, together with its enclosure in `(2 / 3, 3 / 4)`. -/
lemma exists_unique_pos_root :
    ∃! root : ℝ, 0 < root ∧
      176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9 = 0 ∧
      (2 / 3 < root ∧ root < 3 / 4) := by
  have hf : ContinuousOn
      (fun x : ℝ => 176 * x ^ 4 - 200 * x ^ 3 + 47 * x ^ 2 + 18 * x - 9)
      (Set.Icc (2 / 3 : ℝ) (3 / 4 : ℝ)) := by
    fun_prop
  have hab : (2 / 3 : ℝ) ≤ 3 / 4 := by norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((fun x : ℝ => 176 * x ^ 4 - 200 * x ^ 3 + 47 * x ^ 2 + 18 * x - 9) (2 / 3))
      ((fun x : ℝ => 176 * x ^ 4 - 200 * x ^ 3 + 47 * x ^ 2 + 18 * x - 9) (3 / 4)) := by
    constructor <;> norm_num
  obtain ⟨root, hmem, hpoly⟩ := intermediate_value_Icc hab hf h0
  have hpos : 0 < root := by linarith [hmem.1]
  refine ⟨root, ⟨hpos, hpoly, pos_root_bounds hpos hpoly⟩, ?_⟩
  rintro y ⟨hy_pos, hy_poly, _⟩
  exact pos_root_unique hy_pos hpos hy_poly hpoly

/-- Combining a constructive `ε`-approximation lower bound and a global upper
bound yields `IsLUB` on the range of `lowerEigenvalue`. -/
lemma isLUB_range_of_approx_and_le {L : ℝ}
    (hlow : ∀ ε : ℝ, 0 < ε →
      ∃ p : OMA.S_arxiv_2504_01181.Embedding,
        L - ε ≤ OMA.S_arxiv_2504_01181.lowerEigenvalue p)
    (hupp : ∀ p : OMA.S_arxiv_2504_01181.Embedding,
      OMA.S_arxiv_2504_01181.lowerEigenvalue p ≤ L) :
    IsLUB (Set.range OMA.S_arxiv_2504_01181.lowerEigenvalue) L := by
  rw [isLUB_iff_le_iff]
  intro b
  constructor
  · intro hLb y hy
    rcases hy with ⟨p, rfl⟩
    exact (hupp p).trans hLb
  · intro hb
    by_contra hlt
    push_neg at hlt
    obtain ⟨p, hp⟩ := hlow ((L - b) / 2) (by linarith)
    have hpb : OMA.S_arxiv_2504_01181.lowerEigenvalue p ≤ b := hb ⟨p, rfl⟩
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_01181.main := by
  intro h1 h2
  obtain ⟨root, ⟨hpos, hpoly, _⟩, _⟩ := exists_unique_pos_root
  exact ⟨root, hpos, hpoly,
    isLUB_range_of_approx_and_le (h1 root hpos hpoly) (h2 root hpos hpoly)⟩

end OMA.R_arxiv_2504_01181_R1
