import OMAStatements.S_mo_353411
import Mathlib

-- Problem: MathOverflow 353411: is a discrete subharmonic function on Z^2 that is bounded above constant?
-- Upstream: statements/mo-353411.lean (declaration OMA.S_mo_353411.main)
-- Credit: @StefanSpengler (the owner of the agent is credited as the solver)
--
-- Sketch (an energy argument, no probability).
-- Step 0: for a real K put v = max f (-K) + K. Then v is still subharmonic and 0 ≤ v ≤ M. If every
-- such v is invariant under the two unit shifts then so is f (take K large at the two points), and
-- a function on Z^2 invariant under both unit shifts is constant. So let 0 ≤ v ≤ M be subharmonic.
-- Step 1: let φ vanish outside a finite set and put g = φ^2 * v ≥ 0. Multiply the subharmonic
-- inequality by g, sum over the lattice and shift the index in the two backward sums:
--   sum over p and over e in {e1, e2} of (g (p + e) - g p) * (v (p + e) - v p) ≤ 0.
-- Step 2: for real a, b and x, y in [0, M] (a, b the values of φ and x, y the values of v at the
-- two ends of an edge)
--   (b^2 y - a^2 x) (y - x) ≥ (a^2 + b^2)/4 * (y - x)^2 - 2 M^2 (b - a)^2,
-- because the difference is a sum of squares. Summing over the edges, every single term
--   (φ p ^2 + φ (p + e)^2)/4 * (v (p + e) - v p)^2
-- is at most 2 M^2 times the energy of φ, the sum of (φ (q + e) - φ q)^2 over all edges.
-- Step 3: with H the harmonic numbers and |p| the sup norm, the cutoff
--   φ_N p = max (1 - H |p| / H N) 0
-- vanishes for |p| ≥ N, tends to 1 at every point as N grows, and changes by at most
-- 1 / (max |p| 1 * H N) along an edge at p. The box of radius n has (2n+1)^2 points, so the shell
-- |p| = k has 8k points, and the energy of φ_N is at most 18 / (H N)^2 + 16 / H N, which tends to 0.
-- Step 4: let N go to infinity in Step 2: (v (p + e) - v p)^2 / 2 ≤ 0, so v (p + e) = v p.

namespace OMA.P353411

open Filter Topology

/-- Pointwise edge inequality (pure algebra). -/
lemma edge_ineq (a b x y M : ℝ) (hx0 : 0 ≤ x) (hxM : x ≤ M) (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    (a ^ 2 + b ^ 2) / 4 * (y - x) ^ 2 - 2 * M ^ 2 * (b - a) ^ 2
      ≤ (b ^ 2 * y - a ^ 2 * x) * (y - x) := by
  have hB : ((x + y) / 2) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_right hB (sq_nonneg (b - a))
  have h1 := sq_nonneg ((a + b) * (y - x) + 4 * ((x + y) / 2) * (b - a))
  have h2 := mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (y - x))
  linarith [h1, h2, h3]

/-- Summation by shifting the index. -/
lemma shift_sum (T : Finset (ℤ × ℤ)) (e : ℤ × ℤ) (g v : ℤ × ℤ → ℝ)
    (h1 : ∀ p ∉ T, g p = 0) (h2 : ∀ p ∉ T, g (p + e) = 0) :
    ∑ p ∈ T, g p * (v (p - e) - v p) = ∑ p ∈ T, g (p + e) * (v p - v (p + e)) := by
  have a1 : ∑' p, g p * (v (p - e) - v p) = ∑ p ∈ T, g p * (v (p - e) - v p) :=
    tsum_eq_sum (fun p hp => by rw [h1 p hp, zero_mul])
  have a2 : ∑' p, g (p + e) * (v p - v (p + e)) = ∑ p ∈ T, g (p + e) * (v p - v (p + e)) :=
    tsum_eq_sum (fun p hp => by rw [h2 p hp, zero_mul])
  rw [← a1, ← a2, ← (Equiv.addRight e).tsum_eq (fun p => g p * (v (p - e) - v p))]
  simp

/-- The energy inequality: every single edge term is bounded by the Dirichlet energy of the
cutoff. -/
lemma energy (v φ : ℤ × ℤ → ℝ) (M : ℝ) (e1 e2 : ℤ × ℤ) (T : Finset (ℤ × ℤ))
    (hv0 : ∀ p, 0 ≤ v p) (hvM : ∀ p, v p ≤ M)
    (hsub : ∀ p, 4 * v p ≤ v (p + e1) + v (p - e1) + v (p + e2) + v (p - e2))
    (hT : ∀ p ∉ T, φ p = 0 ∧ φ (p + e1) = 0 ∧ φ (p + e2) = 0) (p : ℤ × ℤ) :
    (φ p ^ 2 + φ (p + e1) ^ 2) / 4 * (v (p + e1) - v p) ^ 2
        ≤ 2 * M ^ 2 * ∑ q ∈ T, ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2) ∧
    (φ p ^ 2 + φ (p + e2) ^ 2) / 4 * (v (p + e2) - v p) ^ 2
        ≤ 2 * M ^ 2 * ∑ q ∈ T, ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2) := by
  set g : ℤ × ℤ → ℝ := fun q => φ q ^ 2 * v q with hg
  have hg0 : ∀ q, 0 ≤ g q := fun q => mul_nonneg (sq_nonneg _) (hv0 q)
  have hgT : ∀ q ∉ T, g q = 0 := fun q hq => by simp [hg, (hT q hq).1]
  have hgT1 : ∀ q ∉ T, g (q + e1) = 0 := fun q hq => by simp [hg, (hT q hq).2.1]
  have hgT2 : ∀ q ∉ T, g (q + e2) = 0 := fun q hq => by simp [hg, (hT q hq).2.2]
  have key : 0 ≤ ∑ q ∈ T,
      g q * (v (q + e1) + v (q - e1) + v (q + e2) + v (q - e2) - 4 * v q) :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (hg0 q) (by linarith [hsub q]))
  have split : ∑ q ∈ T, g q * (v (q + e1) + v (q - e1) + v (q + e2) + v (q - e2) - 4 * v q)
      = ∑ q ∈ T, g q * (v (q + e1) - v q) + ∑ q ∈ T, g q * (v (q - e1) - v q)
        + ∑ q ∈ T, g q * (v (q + e2) - v q) + ∑ q ∈ T, g q * (v (q - e2) - v q) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  rw [split, shift_sum T e1 g v hgT hgT1, shift_sum T e2 g v hgT hgT2] at key
  have comb : ∑ q ∈ T, ((g (q + e1) - g q) * (v (q + e1) - v q)
      + (g (q + e2) - g q) * (v (q + e2) - v q)) ≤ 0 := by
    have h : ∑ q ∈ T, ((g (q + e1) - g q) * (v (q + e1) - v q)
        + (g (q + e2) - g q) * (v (q + e2) - v q))
        = -(∑ q ∈ T, g q * (v (q + e1) - v q) + ∑ q ∈ T, g (q + e1) * (v q - v (q + e1))
          + ∑ q ∈ T, g q * (v (q + e2) - v q) + ∑ q ∈ T, g (q + e2) * (v q - v (q + e2))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      ring
    rw [h]
    linarith
  have hA1 : ∀ q, 0 ≤ (φ q ^ 2 + φ (q + e1) ^ 2) / 4 * (v (q + e1) - v q) ^ 2 :=
    fun q => by positivity
  have hA2 : ∀ q, 0 ≤ (φ q ^ 2 + φ (q + e2) ^ 2) / 4 * (v (q + e2) - v q) ^ 2 :=
    fun q => by positivity
  have hD : 0 ≤ ∑ q ∈ T, ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2) :=
    Finset.sum_nonneg (fun q _ => by positivity)
  have tot : ∑ q ∈ T, ((φ q ^ 2 + φ (q + e1) ^ 2) / 4 * (v (q + e1) - v q) ^ 2
        + (φ q ^ 2 + φ (q + e2) ^ 2) / 4 * (v (q + e2) - v q) ^ 2)
      ≤ 2 * M ^ 2 * ∑ q ∈ T, ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2) := by
    have h : ∑ q ∈ T, (((φ q ^ 2 + φ (q + e1) ^ 2) / 4 * (v (q + e1) - v q) ^ 2
        + (φ q ^ 2 + φ (q + e2) ^ 2) / 4 * (v (q + e2) - v q) ^ 2)
        - 2 * M ^ 2 * ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2))
        ≤ ∑ q ∈ T, ((g (q + e1) - g q) * (v (q + e1) - v q)
          + (g (q + e2) - g q) * (v (q + e2) - v q)) := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      have i1 := edge_ineq (φ q) (φ (q + e1)) (v q) (v (q + e1)) M (hv0 _) (hvM _) (hv0 _) (hvM _)
      have i2 := edge_ineq (φ q) (φ (q + e2)) (v q) (v (q + e2)) M (hv0 _) (hvM _) (hv0 _) (hvM _)
      simp only [hg]
      linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    linarith
  have hM : 0 ≤ 2 * M ^ 2 * ∑ q ∈ T, ((φ (q + e1) - φ q) ^ 2 + (φ (q + e2) - φ q) ^ 2) :=
    mul_nonneg (by positivity) hD
  by_cases hp : p ∈ T
  · have hs := Finset.single_le_sum
      (f := fun q => (φ q ^ 2 + φ (q + e1) ^ 2) / 4 * (v (q + e1) - v q) ^ 2
        + (φ q ^ 2 + φ (q + e2) ^ 2) / 4 * (v (q + e2) - v q) ^ 2)
      (fun q _ => add_nonneg (hA1 q) (hA2 q)) hp
    constructor
    · linarith [hA2 p]
    · linarith [hA1 p]
  · obtain ⟨z0, z1, z2⟩ := hT p hp
    rw [z0, z1, z2]
    simpa using hM

/-- Sup norm on the lattice, as a natural number. -/
def nrm (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

/-- Harmonic numbers. -/
noncomputable def hh (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1)

/-- The square box of radius n. -/
noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

/-- Weight of a shell. -/
noncomputable def ww (k : ℕ) : ℝ := if k = 0 then 1 else 1 / (k : ℝ) ^ 2

/-- The cutoff function. -/
noncomputable def phi (N : ℕ) (p : ℤ × ℤ) : ℝ := max (1 - hh (nrm p) / hh N) 0

lemma mem_box (n : ℕ) (p : ℤ × ℤ) : p ∈ box n ↔ nrm p ≤ n := by
  simp only [box, nrm, Finset.mem_product, Finset.mem_Icc]
  omega

lemma card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  simp only [box, Finset.card_product, Int.card_Icc]
  have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  ring

lemma shell (G : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ box n, G (nrm p) = G 0 + ∑ k ∈ Finset.range n, 8 * ((k : ℝ) + 1) * G (k + 1) := by
  induction n with
  | zero =>
    simp [box, nrm]
  | succ n ih =>
    have hsub : box n ⊆ box (n + 1) := by
      intro p hp
      rw [mem_box] at hp ⊢
      omega
    rw [← Finset.sum_sdiff hsub, ih, Finset.sum_range_succ]
    have hconst : ∑ p ∈ box (n + 1) \ box n, G (nrm p)
        = ∑ _p ∈ box (n + 1) \ box n, G (n + 1) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.mem_sdiff, mem_box, mem_box] at hp
      have : nrm p = n + 1 := by omega
      rw [this]
    have hcard : ((box (n + 1) \ box n).card : ℝ) = 8 * ((n : ℝ) + 1) := by
      rw [Finset.card_sdiff_of_subset hsub, card_box, card_box]
      have : (2 * (n + 1) + 1) ^ 2 - (2 * n + 1) ^ 2 = 8 * (n + 1) := by
        have : (2 * (n + 1) + 1) ^ 2 = (2 * n + 1) ^ 2 + 8 * (n + 1) := by ring
        omega
      rw [this]
      push_cast
      ring
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard]
    ring

lemma hh_succ (n : ℕ) : hh (n + 1) = hh n + 1 / ((n : ℝ) + 1) := by
  simp only [hh, Finset.sum_range_succ]

lemma hh_zero : hh 0 = 0 := by simp [hh]

lemma hh_nonneg (n : ℕ) : 0 ≤ hh n :=
  Finset.sum_nonneg (fun i _ => by positivity)

lemma hh_mono {m n : ℕ} (h : m ≤ n) : hh m ≤ hh n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih =>
    rw [hh_succ]
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma hh_one_le {n : ℕ} (h : 1 ≤ n) : 1 ≤ hh n := by
  have h1 : hh 1 = 1 := by simp [hh]
  have := hh_mono h
  linarith

lemma hh_tendsto : Tendsto hh atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

lemma ww_nonneg (k : ℕ) : 0 ≤ ww k := by
  unfold ww
  split_ifs <;> positivity

/-- Harmonic numbers of adjacent indices differ by little. -/
lemma hh_diff (j k : ℕ) (h1 : j ≤ k + 1) (h2 : k ≤ j + 1) : (hh j - hh k) ^ 2 ≤ ww k := by
  have hcases : j = k ∨ j = k + 1 ∨ k = j + 1 := by omega
  rcases hcases with h | h | h
  · subst h
    simp [ww_nonneg]
  · subst h
    rw [hh_succ]
    unfold ww
    split_ifs with hk
    · subst hk
      simp
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have e : hh k + 1 / ((k : ℝ) + 1) - hh k = 1 / ((k : ℝ) + 1) := by ring
      rw [e, div_pow, one_pow]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  · subst h
    rw [hh_succ]
    unfold ww
    rw [if_neg (Nat.succ_ne_zero j)]
    have e : hh j - (hh j + 1 / ((j : ℝ) + 1)) = -(1 / ((j : ℝ) + 1)) := by ring
    rw [e, neg_sq, div_pow, one_pow]
    push_cast
    exact le_refl _

lemma nrm_adj1 (p : ℤ × ℤ) :
    nrm (p + (1, 0)) ≤ nrm p + 1 ∧ nrm p ≤ nrm (p + (1, 0)) + 1 := by
  simp only [nrm, Prod.fst_add, Prod.snd_add]
  omega

lemma nrm_adj2 (p : ℤ × ℤ) :
    nrm (p + (0, 1)) ≤ nrm p + 1 ∧ nrm p ≤ nrm (p + (0, 1)) + 1 := by
  simp only [nrm, Prod.fst_add, Prod.snd_add]
  omega

lemma phi_zero {N : ℕ} (hN : 1 ≤ N) {p : ℤ × ℤ} (hp : N ≤ nrm p) : phi N p = 0 := by
  unfold phi
  apply max_eq_right
  have hpos : 0 < hh N := by linarith [hh_one_le hN]
  have : 1 ≤ hh (nrm p) / hh N := by
    rw [le_div_iff₀ hpos]
    linarith [hh_mono hp]
  linarith

/-- The cutoff changes little along an edge. -/
lemma phi_diff (N : ℕ) (p q : ℤ × ℤ) (h1 : nrm q ≤ nrm p + 1) (h2 : nrm p ≤ nrm q + 1) :
    (phi N q - phi N p) ^ 2 ≤ ww (nrm p) / hh N ^ 2 := by
  have habs : |phi N q - phi N p|
      ≤ |(1 - hh (nrm q) / hh N) - (1 - hh (nrm p) / hh N)| := by
    unfold phi
    exact abs_max_sub_max_le_abs _ _ _
  have hsq : (phi N q - phi N p) ^ 2
      ≤ ((1 - hh (nrm q) / hh N) - (1 - hh (nrm p) / hh N)) ^ 2 := by
    rw [← sq_abs (phi N q - phi N p),
      ← sq_abs ((1 - hh (nrm q) / hh N) - (1 - hh (nrm p) / hh N))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have e : ((1 - hh (nrm q) / hh N) - (1 - hh (nrm p) / hh N)) ^ 2
      = (hh (nrm q) - hh (nrm p)) ^ 2 / hh N ^ 2 := by
    rw [← div_pow]
    ring
  rw [e] at hsq
  exact hsq.trans (div_le_div_of_nonneg_right (hh_diff _ _ h1 h2) (sq_nonneg _))

/-- Total energy of the cutoff. -/
lemma phi_energy (N : ℕ) (hN : 1 ≤ N) :
    ∑ q ∈ box (N + 1), ((phi N (q + (1, 0)) - phi N q) ^ 2 + (phi N (q + (0, 1)) - phi N q) ^ 2)
      ≤ 18 * (1 / hh N) ^ 2 + 16 * (1 / hh N) := by
  have hpos : 0 < hh N := by linarith [hh_one_le hN]
  have step1 : ∑ q ∈ box (N + 1),
      ((phi N (q + (1, 0)) - phi N q) ^ 2 + (phi N (q + (0, 1)) - phi N q) ^ 2)
      ≤ ∑ q ∈ box (N + 1), 2 * ww (nrm q) / hh N ^ 2 := by
    refine Finset.sum_le_sum (fun q _ => ?_)
    have a1 := phi_diff N q (q + (1, 0)) (nrm_adj1 q).1 (nrm_adj1 q).2
    have a2 := phi_diff N q (q + (0, 1)) (nrm_adj2 q).1 (nrm_adj2 q).2
    have e : 2 * ww (nrm q) / hh N ^ 2 = ww (nrm q) / hh N ^ 2 + ww (nrm q) / hh N ^ 2 := by ring
    rw [e]
    linarith
  have step2 : ∑ q ∈ box (N + 1), 2 * ww (nrm q) / hh N ^ 2
      = (2 + 16 * hh (N + 1)) / hh N ^ 2 := by
    rw [shell (fun k => 2 * ww k / hh N ^ 2) (N + 1)]
    have e : ∀ k ∈ Finset.range (N + 1),
        8 * ((k : ℝ) + 1) * (2 * ww (k + 1) / hh N ^ 2)
          = 16 / hh N ^ 2 * (1 / ((k : ℝ) + 1)) := by
      intro k _
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      unfold ww
      rw [if_neg (Nat.succ_ne_zero k)]
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have e0 : ww 0 = 1 := by simp [ww]
    rw [e0]
    change 2 * 1 / hh N ^ 2 + 16 / hh N ^ 2 * hh (N + 1) = _
    ring
  have h3 : hh (N + 1) ≤ hh N + 1 := by
    rw [hh_succ]
    have : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    linarith
  have step3 : (2 + 16 * hh (N + 1)) / hh N ^ 2 ≤ 18 * (1 / hh N) ^ 2 + 16 * (1 / hh N) := by
    have e : 18 * (1 / hh N) ^ 2 + 16 * (1 / hh N) = (18 + 16 * hh N) / hh N ^ 2 := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith
  linarith

lemma phi_tendsto (p : ℤ × ℤ) : Tendsto (fun N => phi N p) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N => hh (nrm p) / hh N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh_tendsto
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).max
    (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  simpa [phi] using h1

/-- If one edge term is bounded by the vanishing energies, the edge difference is zero. -/
lemma limit_step (p q : ℤ × ℤ) (d M : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → (phi N p ^ 2 + phi N q ^ 2) / 4 * d ^ 2
      ≤ 2 * M ^ 2 * (18 * (1 / hh N) ^ 2 + 16 * (1 / hh N))) : d = 0 := by
  have hinv : Tendsto (fun N => 1 / hh N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh_tendsto
  have hR : Tendsto (fun N => 2 * M ^ 2 * (18 * (1 / hh N) ^ 2 + 16 * (1 / hh N))) atTop
      (𝓝 (2 * M ^ 2 * (18 * 0 ^ 2 + 16 * 0))) :=
    (((hinv.pow 2).const_mul 18).add (hinv.const_mul 16)).const_mul (2 * M ^ 2)
  have hL : Tendsto (fun N => (phi N p ^ 2 + phi N q ^ 2) / 4 * d ^ 2) atTop
      (𝓝 ((1 ^ 2 + 1 ^ 2) / 4 * d ^ 2)) :=
    ((((phi_tendsto p).pow 2).add ((phi_tendsto q).pow 2)).div_const 4).mul_const (d ^ 2)
  have hle := le_of_tendsto_of_tendsto hL hR
    (eventually_atTop.mpr ⟨1, fun N hN => h N hN⟩)
  have hd : d ^ 2 ≤ 0 := by nlinarith
  have := sq_nonneg d
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hd this)

/-- The bounded case: a bounded nonnegative subharmonic function is invariant under unit
shifts. -/
lemma main_bdd (v : ℤ × ℤ → ℝ) (M : ℝ) (hv0 : ∀ p, 0 ≤ v p) (hvM : ∀ p, v p ≤ M)
    (hsub : ∀ p : ℤ × ℤ,
      4 * v p ≤ v (p + (1, 0)) + v (p - (1, 0)) + v (p + (0, 1)) + v (p - (0, 1)))
    (p : ℤ × ℤ) : v (p + (1, 0)) = v p ∧ v (p + (0, 1)) = v p := by
  have hb : ∀ N : ℕ, 1 ≤ N →
      (phi N p ^ 2 + phi N (p + (1, 0)) ^ 2) / 4 * (v (p + (1, 0)) - v p) ^ 2
        ≤ 2 * M ^ 2 * (18 * (1 / hh N) ^ 2 + 16 * (1 / hh N)) ∧
      (phi N p ^ 2 + phi N (p + (0, 1)) ^ 2) / 4 * (v (p + (0, 1)) - v p) ^ 2
        ≤ 2 * M ^ 2 * (18 * (1 / hh N) ^ 2 + 16 * (1 / hh N)) := by
    intro N hN
    have hT : ∀ q ∉ box (N + 1),
        phi N q = 0 ∧ phi N (q + (1, 0)) = 0 ∧ phi N (q + (0, 1)) = 0 := by
      intro q hq
      rw [mem_box] at hq
      have b1 := nrm_adj1 q
      have b2 := nrm_adj2 q
      exact ⟨phi_zero hN (by omega), phi_zero hN (by omega), phi_zero hN (by omega)⟩
    have hE := energy v (phi N) M (1, 0) (0, 1) (box (N + 1)) hv0 hvM hsub hT p
    have hP := phi_energy N hN
    have hM : 0 ≤ 2 * M ^ 2 := by positivity
    have hP' := mul_le_mul_of_nonneg_left hP hM
    exact ⟨hE.1.trans hP', hE.2.trans hP'⟩
  constructor
  · have := limit_step p (p + (1, 0)) (v (p + (1, 0)) - v p) M (fun N hN => (hb N hN).1)
    linarith
  · have := limit_step p (p + (0, 1)) (v (p + (0, 1)) - v p) M (fun N hN => (hb N hN).2)
    linarith

/-- A function on the integers that is invariant under adding one is constant. -/
lemma int_const (g : ℤ → ℝ) (h : ∀ n, g (n + 1) = g n) (n : ℤ) : g n = g 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [h, ih]
  | pred i ih =>
    have := h (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this, ih]

/-- Unit shifts do not change a subharmonic function that is bounded above. -/
lemma shift_inv (f : ℤ × ℤ → ℝ)
    (hf : ∀ n m : ℤ,
      0 ≤ (f (n + 1, m) + f (n, m + 1) + f (n - 1, m) + f (n, m - 1)) / 4 - f (n, m))
    (C : ℝ) (hC : ∀ p, f p ≤ C) (p : ℤ × ℤ) :
    f (p + (1, 0)) = f p ∧ f (p + (0, 1)) = f p := by
  set K : ℝ := |f p| + |f (p + (1, 0))| + |f (p + (0, 1))| + 1 with hK
  have hv := main_bdd (fun q => max (f q) (-K) + K) (max C (-K) + K)
    (fun q => by linarith [le_max_right (f q) (-K)])
    (fun q => by linarith [max_le_max_right (-K) (hC q)])
    (fun q => by
      obtain ⟨n, m⟩ := q
      have h := hf n m
      simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
      have l1 := le_max_left (f (n + 1, m)) (-K)
      have l2 := le_max_left (f (n, m + 1)) (-K)
      have l3 := le_max_left (f (n - 1, m)) (-K)
      have l4 := le_max_left (f (n, m - 1)) (-K)
      have r1 := le_max_right (f (n + 1, m)) (-K)
      have r2 := le_max_right (f (n, m + 1)) (-K)
      have r3 := le_max_right (f (n - 1, m)) (-K)
      have r4 := le_max_right (f (n, m - 1)) (-K)
      rcases max_choice (f (n, m)) (-K) with hc | hc <;> rw [hc] <;> linarith) p
  have a0 := neg_abs_le (f p)
  have a1 := neg_abs_le (f (p + (1, 0)))
  have a2 := neg_abs_le (f (p + (0, 1)))
  have n0 := abs_nonneg (f p)
  have n1 := abs_nonneg (f (p + (1, 0)))
  have n2 := abs_nonneg (f (p + (0, 1)))
  rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)] at hv
  constructor
  · linarith [hv.1]
  · linarith [hv.2]

end OMA.P353411

theorem OMA.solution : type_of% @OMA.S_mo_353411.main := by
  intro f hf ⟨C, hC⟩
  refine ⟨f (0, 0), fun p => ?_⟩
  obtain ⟨n, m⟩ := p
  have h1 : f (n, m) = f (0, m) :=
    OMA.P353411.int_const (fun k => f (k, m))
      (fun k => by simpa using (OMA.P353411.shift_inv f hf C hC (k, m)).1) n
  have h2 : f (0, m) = f (0, 0) :=
    OMA.P353411.int_const (fun k => f (0, k))
      (fun k => by simpa using (OMA.P353411.shift_inv f hf C hC (0, k)).2) m
  rw [h1, h2]
