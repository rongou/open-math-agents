import OMAReductions.R_arxiv_2609_27836_R1_H1_R1

-- Reduction arxiv-2609.27836.R1.H1.R1.H2.R1 of step arxiv-2609.27836.R1.H1.R1.H2
-- Credit: @zepedroc
-- Rayleigh comparison adapted from proofs/arxiv-2609.27836.R1.H2.lean (@claudevsmith-coder).

/-!
Reduction of arxiv-2609.27836.R1.H1.R1.H2.
The birth–death construction specializes the rare-state method of Xiang and Zhang,
arXiv:2609.27836v3, §9, to a path graph. In state i the unnormalized mass is t^(2i).
A path reaching the deepest state d first has an initial-index-plus-upward-step
count of at least d. At order t^(2d), complete excursions are single mountains.
-/

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1

private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / (∑ j : Fin (d + 1), (t ^ 2) ^ j.val)

private lemma law_pos (d : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin (d + 1)) :
    0 < law d t i := by
  unfold law
  exact div_pos (by positivity) (Finset.sum_pos (fun _ _ => by positivity) Finset.univ_nonempty)

private lemma sum_law (d : ℕ) {t : ℝ} (ht : 0 < t) : (∑ i, law d t i) = 1 := by
  unfold law
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => pow_pos (sq_pos_of_pos ht) _) Finset.univ_nonempty).ne'

private lemma law_succ {d : ℕ} (t : ℝ) (i : Fin d) :
    law d t i.succ = t ^ 2 * law d t i.castSucc := by
  simp only [law, Fin.val_succ, Fin.val_castSucc, pow_succ (t ^ 2) i.val]
  rw [mul_comm ((t ^ 2) ^ i.val), mul_div_assoc]

private lemma arrows_balance {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    law d t i * up a t i j = law d t j * down a j i := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [show up a t (Fin.last d) j = 0 by simp [up], mul_zero]
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [down]
    · have h : Fin.last d ≠ l.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [down, h]
  · have hup : up a t k.castSucc j = if j = k.succ then a * t ^ 2 else 0 := by
      simp [up]
    rw [hup]
    by_cases hj : j = k.succ
    · subst j
      simp [down, law_succ]
      ring
    · revert hj
      refine Fin.cases ?_ (fun l => ?_) j
      · intro hj0
        simp [down, hj0]
      · intro hj
        have h : k ≠ l := fun e => hj (congrArg Fin.succ e.symm)
        simp [down, h, h.symm]

private lemma sum_up_le {d : ℕ} (a t : ℝ) (ha : 0 ≤ a) (i : Fin (d + 1)) :
    (∑ j, up a t i j) ≤ a * t ^ 2 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [up, mul_nonneg ha (sq_nonneg t)]
  · simp [up, Finset.sum_ite_eq']

private lemma sum_down_le {d : ℕ} (a : ℝ) (ha : 0 ≤ a) (i : Fin (d + 1)) :
    (∑ j, down a i j) ≤ a := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa [down] using ha
  · simp [down, Finset.sum_ite_eq']

private lemma chain_parts {d : ℕ} {a t : ℝ} (ha : 0 ≤ a) (hrow : a + a * t ^ 2 ≤ 1)
    (i j : Fin (d + 1)) :
    0 ≤ up a t i j ∧ 0 ≤ down a i j ∧
      0 ≤ (if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Fin.lastCases (by simp [up]) (fun k => ?_) i
    simp only [up, Fin.lastCases_castSucc]
    split_ifs <;> positivity
  · refine Fin.cases (by simp [down]) (fun k => ?_) i
    simp only [down, Fin.cases_succ]
    split_ifs <;> positivity
  · split_ifs
    · linarith [sum_up_le a t ha i, sum_down_le a ha i]
    · exact le_rfl

private lemma chain_nonneg {d : ℕ} {a t : ℝ} (ha : 0 ≤ a) (hrow : a + a * t ^ 2 ≤ 1)
    (i j : Fin (d + 1)) : 0 ≤ chain a t i j := by
  obtain ⟨hu, hd, hdiag⟩ := chain_parts ha hrow i j
  exact add_nonneg (add_nonneg hu hd) hdiag

private lemma arc_pow {m : ℕ} {P : StateKernel m} (hn : ∀ i j, 0 ≤ P i j)
    {i j k : Fin m} {p q : ℕ} (hp : 0 < (P ^ p) i j) (hq : 0 < (P ^ q) j k) :
    0 < (P ^ (p + q)) i k := by
  have hn' : ∀ (l : ℕ) (x y : Fin m), 0 ≤ (P ^ l) x y := by
    intro l
    induction l with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ l ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (hn _ _)
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hp hq)
    (Finset.single_le_sum
      (f := fun z => (P ^ p) i z * (P ^ q) z k)
      (fun z _ => mul_nonneg (hn' p i z) (hn' q z k)) (Finset.mem_univ j))

private lemma chain_reversible {d : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hrow : a + a * t ^ 2 ≤ 1) : ReversibleKernel (chain (d := d) a t) (law d t) := by
  have hnn := chain_nonneg (d := d) ha.le hrow
  refine ⟨law_pos d ht, sum_law d ht, hnn, ?_, ?_, ?_⟩
  · intro i
    simp only [chain, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [chain, if_neg h, if_neg (Ne.symm h), add_zero, mul_add]
      rw [arrows_balance a t i j, ← arrows_balance a t j i]
      exact add_comm _ _
  · have hu (i : Fin d) : 0 < chain a t i.castSucc i.succ := by
      obtain ⟨_, hd, hdiag⟩ := chain_parts ha.le hrow i.castSucc i.succ
      have h : up a t i.castSucc i.succ = a * t ^ 2 := by simp [up]
      change 0 < up a t i.castSucc i.succ + down a i.castSucc i.succ + _
      rw [h]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) hd) hdiag
    have hd (i : Fin d) : 0 < chain a t i.succ i.castSucc := by
      obtain ⟨hu, _, hdiag⟩ := chain_parts ha.le hrow i.succ i.castSucc
      have h : down a i.succ i.castSucc = a := by simp [down]
      change 0 < up a t i.succ i.castSucc + down a i.succ i.castSucc + _
      rw [h]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hu ha) hdiag
    have hreach (i : Fin (d + 1)) : (∃ k : ℕ, 0 < ((chain a t : StateKernel (d + 1)) ^ k) 0 i) ∧
        (∃ k : ℕ, 0 < ((chain a t : StateKernel (d + 1)) ^ k) i 0) := by
      induction i using Fin.induction with
      | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      | succ i ih =>
        obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := ih
        exact ⟨⟨p + 1, arc_pow hnn hp (by simpa using hu i)⟩,
          ⟨1 + q, arc_pow hnn (by simpa using hd i) hq⟩⟩
    intro i j
    obtain ⟨p, hp⟩ := (hreach i).2
    obtain ⟨q, hq⟩ := (hreach j).1
    exact ⟨p + q, arc_pow hnn hp hq⟩

private lemma variance_le_anchored {m : ℕ} {π f : Fin m → ℝ} (hπ : ∑ i, π i = 1)
    (c : ℝ) : variance π f ≤ ∑ i, π i * (f i - c) ^ 2 := by
  let μ := ∑ i, π i * f i
  have hc : (∑ i, π i * (f i - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul, μ, sub_self]
  have hid (i : Fin m) : π i * (f i - c) ^ 2 = π i * (f i - μ) ^ 2 +
      π i * (f i - μ) * (2 * (μ - c)) + π i * (μ - c) ^ 2 := by ring
  change (∑ i, π i * (f i - μ) ^ 2) ≤ _
  simp only [hid, Finset.sum_add_distrib, ← Finset.sum_mul, hc, hπ,
    zero_mul, add_zero, one_mul]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma positive_variance {m : ℕ} (hm : 2 ≤ m) {π : Fin m → ℝ}
    (hπ : ∀ i, 0 < π i) : ∃ f : Fin m → ℝ, 0 < variance π f := by
  let f : Fin m → ℝ := fun i => i.val
  let μ := ∑ i, π i * f i
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hi : f i = 0 := by change (↑(0 : ℕ) : ℝ) = 0; norm_num
  have hj : f j = 1 := by change (↑(1 : ℕ) : ℝ) = 1; norm_num
  have term (k : Fin m) : π k * (f k - μ) ^ 2 ≤ variance π f := by
    change π k * (f k - μ) ^ 2 ≤ ∑ l, π l * (f l - μ) ^ 2
    exact Finset.single_le_sum (f := fun l => π l * (f l - μ) ^ 2)
      (fun l _ => mul_nonneg (hπ l).le (sq_nonneg _)) (Finset.mem_univ k)
  refine ⟨f, ?_⟩
  by_cases h : μ = 0
  · refine lt_of_lt_of_le ?_ (term j)
    rw [hj, h]
    simpa using hπ j
  · exact lt_of_lt_of_le (mul_pos (hπ i) (sq_pos_of_ne_zero (by simpa [hi] using h))) (term i)

private lemma edge_energy {d : ℕ} {a t : ℝ} (f : Fin (d + 1) → ℝ) :
    (∑ i, ∑ j, law d t i * chain a t i j * (f i - f j) ^ 2) =
      2 * a * ∑ i : Fin d, law d t i.succ * (f i.succ - f i.castSucc) ^ 2 := by
  have hdiag (i j : Fin (d + 1)) :
      law d t i * (if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0) *
        (f i - f j) ^ 2 = 0 := by
    split_ifs with h
    · simp [h]
    · ring
  have hterm (i j : Fin (d + 1)) :
      law d t i * chain a t i j * (f i - f j) ^ 2 =
        law d t i * up a t i j * (f i - f j) ^ 2 +
          law d t i * down a i j * (f i - f j) ^ 2 := by
    simp only [chain, mul_add, add_mul, hdiag, add_zero]
  have hswap : (∑ i, ∑ j, law d t i * up a t i j * (f i - f j) ^ 2) =
      ∑ i, ∑ j, law d t i * down a i j * (f i - f j) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [arrows_balance]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [hterm, Finset.sum_add_distrib, hswap]
  rw [Fin.sum_univ_succ]
  simp only [down, Fin.cases_zero, Fin.cases_succ, mul_zero, Finset.sum_const_zero, zero_add,
    mul_ite, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h (i : Fin d) : law d t i.succ * a * (f i.succ - f i.castSucc) ^ 2 =
      a * (law d t i.succ * (f i.succ - f i.castSucc) ^ 2) := by ring
  simp only [h, ← Finset.mul_sum]
  ring

private lemma gap_estimate {r : ℕ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht1 : t < 1)
    (hrev : ReversibleKernel (chain (d := r + 1) a t) (law (r + 1) t)) :
    a * (1 - t) ^ 2 ≤ baseGap (chain (d := r + 1) a t) (law (r + 1) t) := by
  let π := law (r + 1) t
  unfold baseGap
  apply le_csInf
  · obtain ⟨f, hf⟩ := positive_variance (m := r + 2) (by omega) hrev.1
    exact ⟨_, f, hf, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  let g : Fin (r + 2) → ℝ := fun i => f i - f 0
  let X := ∑ i : Fin (r + 2), π i * g i ^ 2
  let Y := ∑ i : Fin (r + 1), π i.succ * g i.castSucc ^ 2
  have hX : variance π f ≤ X := variance_le_anchored hrev.2.1 (f 0)
  have h0 : g 0 = 0 := sub_self _
  have hxTail : X = ∑ i : Fin (r + 1), π i.succ * g i.succ ^ 2 := by
    dsimp only [X]
    rw [Fin.sum_univ_succ]
    simp [h0]
  have hY : Y ≤ t ^ 2 * X := by
    simp only [Y, π, law_succ, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    change (∑ i : Fin (r + 1), π i.castSucc * g i.castSucc ^ 2) ≤ X
    have hsplit : X = _ :=
      Fin.sum_univ_castSucc (fun i : Fin (r + 2) => π i * g i ^ 2)
    rw [hsplit]
    exact le_add_of_nonneg_right (mul_nonneg (hrev.1 _).le (sq_nonneg _))
  have hYoung (i : Fin (r + 1)) :
      (1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t) ≤
        (f i.succ - f i.castSucc) ^ 2 := by
    have hdiff : f i.succ - f i.castSucc = g i.succ - g i.castSucc := by dsimp [g]; ring
    rw [hdiff]
    apply (mul_le_mul_iff_right₀ ht).mp
    have hidentity :
        (g i.succ - g i.castSucc) ^ 2 * t -
            (1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t) * t =
          (t * g i.succ - g i.castSucc) ^ 2 := by
      field_simp [ht.ne']
      ring
    linarith only [hidentity, sq_nonneg (t * g i.succ - g i.castSucc)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (r + 1)))) =>
    mul_le_mul_of_nonneg_left (hYoung i) (hrev.1 i.succ).le)
  have hfactor :
      (∑ i : Fin (r + 1), π i.succ * ((1 - t) * (g i.succ ^ 2 - g i.castSucc ^ 2 / t))) =
        (1 - t) * (X - Y / t) := by
    simp only [mul_left_comm _ (1 - t), ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, ← hxTail]
    rfl
  rw [hfactor] at hs
  have hY' : Y / t ≤ t * X := by
    apply (div_le_iff₀ ht).2
    simpa [pow_two, mul_assoc, mul_comm X t] using hY
  have hform : (1 - t) ^ 2 * X ≤
      ∑ i : Fin (r + 1), π i.succ * (f i.succ - f i.castSucc) ^ 2 := by
    refine le_trans ?_ hs
    calc
      (1 - t) ^ 2 * X = (1 - t) * (X - t * X) := by ring
      _ ≤ (1 - t) * (X - Y / t) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hY' X) (sub_nonneg.mpr ht1.le)
  rw [edge_energy]
  apply (le_div_iff₀ (mul_pos (by norm_num) hf)).2
  calc
    _ = (2 * a) * ((1 - t) ^ 2 * variance π f) := by ring
    _ ≤ (2 * a) * ((1 - t) ^ 2 * X) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hform (by positivity)

-- The Rayleigh comparison follows upper_bound_param in proofs/arxiv-2609.27836.R1.H2.lean
-- (committed by Devin AI and credited there to claudevsmith-coder's original proof).
private lemma projected_le_rayleigh {m n : ℕ} {P : StateKernel m} {π : Fin m → ℝ}
    (hP : ReversibleKernel P π) {f : Counts m → ℝ} (hf : 0 < windowVariance n P π f) :
    projectedGap n P π ≤ windowEnergy n P π f / windowVariance n P π f := by
  classical
  unfold projectedGap
  rw [if_pos ⟨f, hf⟩]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  apply div_nonneg _ hg.le
  unfold windowEnergy
  refine div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg ?_ (sq_nonneg _)) (by norm_num)
  exact mul_nonneg (hP.1 _).le (Finset.prod_nonneg fun _ _ => hP.2.2.1 _ _)

private lemma upperBound_bounds (r : ℕ) : 0 < upperBound r ∧ upperBound r ≤ 1 / 4 := by
  induction r with
  | zero => norm_num [upperBound]
  | succ r ih =>
    rw [upperBound]
    exact ⟨mul_pos ih.1 (by linarith [ih.2]), by nlinarith [ih.2, sq_nonneg (upperBound r)]⟩

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private def wFactor (a y : ℝ) : ℝ := 1 - 2 * y + a * (2 * y - y ^ 2) + a ^ 2 * y ^ 2

private noncomputable def cost : ℕ → ℝ → ℝ
  | 0, a => 1 / 4 + 3 * a / 4
  | r + 1, a =>
    let y := upperBound r
    y ^ 2 / shallow a y ^ 2 + wFactor a y / shallow a y ^ 2 * cost r a

private lemma cost_zero (r : ℕ) : cost r 0 = upperBound r := by
  induction r with
  | zero => norm_num [cost, upperBound]
  | succ r ih =>
    rw [cost, ih, upperBound]
    simp [shallow, wFactor]
    ring

private lemma cost_continuousAt_zero (r : ℕ) : ContinuousAt (cost r) 0 := by
  induction r with
  | zero =>
    change ContinuousAt (fun a : ℝ => 1 / 4 + 3 * a / 4) 0
    fun_prop
  | succ r ih =>
    simp only [cost]
    have hsh : ContinuousAt (fun a => shallow a (upperBound r) ^ 2) 0 := by
      unfold shallow
      fun_prop
    have hw : ContinuousAt (fun a => wFactor a (upperBound r)) 0 := by
      unfold wFactor
      fun_prop
    have hne : shallow 0 (upperBound r) ^ 2 ≠ 0 := by norm_num [shallow]
    exact (continuousAt_const.div hsh hne).add ((hw.div hsh hne).mul ih)

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private def shallowEdge (s x : ℝ) (L : ℕ) : ℝ :=
  (x - 1) ^ 2 * x ^ 2 * geomLinear (s * x ^ 2) L +
    ((L : ℝ) + 1) * x ^ 2 * (s * x ^ 2) ^ L

private def deepEdge (s x : ℝ) (L : ℕ) : ℝ :=
  x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom (s * x ^ 2) L + x ^ 2 * (s * x ^ 2) ^ L)

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private noncomputable def excursionEnergy (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a * deepEdge (1 - a) (deepest a) L
  | r + 1 =>
    let x := shallow a (upperBound r)
    a * shallowEdge (1 - a) x L * excursionMass a L r +
      a * oneBlock (1 - a) x L * excursionEnergy a L r

private lemma block_limits (s x : ℝ) (hq0 : 0 ≤ s * x ^ 2) (hq1 : s * x ^ 2 < 1) :
    let D := 1 - s * x ^ 2
    Tendsto (oneBlock s x) atTop (𝓝 (x ^ 2 / D)) ∧
    Tendsto (twoBlocks s x) atTop (𝓝 (x ^ 4 / D ^ 2)) ∧
    Tendsto (shallowEdge s x) atTop (𝓝 ((x - 1) ^ 2 * x ^ 2 / D ^ 2)) ∧
    Tendsto (deepEdge s x) atTop (𝓝 (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 / D))) := by
  let q := s * x ^ 2
  have hn : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have hl : HasSum (fun k : ℕ => ((k : ℝ) + 1) * q ^ k) (1 / (1 - q) ^ 2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hn
  have hgs : Tendsto (geom q) atTop (𝓝 (1 - q)⁻¹) := hg.tendsto_sum_nat
  have hls : Tendsto (geomLinear q) atTop (𝓝 (1 / (1 - q) ^ 2)) := hl.tendsto_sum_nat
  have hgt := hg.summable.tendsto_atTop_zero
  have hlt := hl.summable.tendsto_atTop_zero
  dsimp only
  constructor
  · change Tendsto (fun L => x ^ 2 * geom q (L + 1)) atTop (𝓝 (x ^ 2 / (1 - q)))
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      tendsto_const_nhds.mul (hgs.comp (tendsto_add_atTop_nat 1))
  constructor
  · change Tendsto (fun L => x ^ 4 * geomLinear q L) atTop (𝓝 (x ^ 4 / (1 - q) ^ 2))
    simpa only [div_eq_mul_inv, one_mul] using
      tendsto_const_nhds.mul hls
  constructor
  · have hb : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * x ^ 2 * q ^ n) atTop (𝓝 0) := by
      simpa only [mul_assoc, mul_left_comm ((_: ℝ) + 1), mul_zero] using
        (tendsto_const_nhds (x := x ^ 2)).mul hlt
    change Tendsto (fun L => (x - 1) ^ 2 * x ^ 2 * geomLinear q L +
      ((L : ℝ) + 1) * x ^ 2 * q ^ L) atTop (𝓝 ((x - 1) ^ 2 * x ^ 2 / (1 - q) ^ 2))
    simpa only [div_eq_mul_inv, one_mul, add_zero] using
      ((tendsto_const_nhds (x := (x - 1) ^ 2 * x ^ 2)).mul hls).add hb
  change Tendsto (fun L => x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 * geom q L + x ^ 2 * q ^ L))
    atTop (𝓝 (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 / (1 - q))))
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using
    (tendsto_const_nhds (x := x ^ 2)).add ((tendsto_const_nhds (x := s)).mul
      (((tendsto_const_nhds (x := (x - 1) ^ 2 * x ^ 2)).mul hgs).add
        ((tendsto_const_nhds (x := x ^ 2)).mul hgt)))

private lemma shallow_subcritical {a y : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    0 < shallow a y ∧ 0 ≤ (1 - a) * shallow a y ^ 2 ∧
      (1 - a) * shallow a y ^ 2 < 1 := by
  have hx : 0 < shallow a y := by unfold shallow; positivity
  have hW : 0 < wFactor a y := by
    have hh : 0 ≤ 2 * y - y ^ 2 := by
      nlinarith only [mul_nonneg hy (show 0 ≤ 2 - y by linarith)]
    unfold wFactor
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ha.le hh)) (by positivity)
  have heq : 1 - (1 - a) * shallow a y ^ 2 = a * wFactor a y := by
    unfold shallow wFactor
    ring
  exact ⟨hx, by positivity, sub_pos.mp (heq ▸ mul_pos ha hW)⟩

private lemma deep_subcritical {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < deepest a ∧ 0 ≤ (1 - a) * deepest a ^ 2 ∧ (1 - a) * deepest a ^ 2 < 1 := by
  have hx : 0 < deepest a := by unfold deepest; positivity
  have heq : 1 - (1 - a) * deepest a ^ 2 =
      5 * a ^ 3 / 8 + 15 * a ^ 4 / 64 + 9 * a ^ 5 / 64 := by unfold deepest; ring
  refine ⟨hx, by positivity, sub_pos.mp ?_⟩
  rw [heq]
  positivity

private noncomputable def massLimit (a : ℝ) : ℕ → ℝ
  | 0 => a ^ 2 * (deepest a ^ 2 / (1 - (1 - a) * deepest a ^ 2))
  | r + 1 =>
    let x := shallow a (upperBound r)
    a ^ 2 * (x ^ 4 / (1 - (1 - a) * x ^ 2) ^ 2) * massLimit a r

private lemma product_limits (r : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 < massLimit a r ∧
    Tendsto (fun L => excursionMass a L r) atTop (𝓝 (massLimit a r)) ∧
    Tendsto (fun L => excursionEnergy a L r) atTop (𝓝 (a * massLimit a r * cost r a)) := by
  induction r with
  | zero =>
    obtain ⟨hx, hq0, hq1⟩ := deep_subcritical ha ha1
    let x := deepest a
    let D := 1 - (1 - a) * x ^ 2
    have hD : 0 < D := sub_pos.mpr hq1
    obtain ⟨hS, _, _, hE⟩ := block_limits (1 - a) x hq0 hq1
    refine ⟨by unfold massLimit; positivity, tendsto_const_nhds.mul hS, ?_⟩
    have hEq : a * (x ^ 2 + (1 - a) * ((x - 1) ^ 2 * x ^ 2 / D)) =
        a * massLimit a 0 * cost 0 a := by
      change _ = a * (a ^ 2 * (x ^ 2 / D)) * (1 / 4 + 3 * a / 4)
      field_simp [hD.ne']
      dsimp [D, x, deepest]
      ring
    rw [← hEq]
    exact tendsto_const_nhds.mul hE
  | succ r ih =>
    let y := upperBound r
    let x := shallow a y
    let D := 1 - (1 - a) * x ^ 2
    obtain ⟨hx, hq0, hq1⟩ := shallow_subcritical ha ha1 (upperBound_bounds r).1.le
      (upperBound_bounds r).2
    have hD : 0 < D := sub_pos.mpr hq1
    obtain ⟨hS, hB, hJ, _⟩ := block_limits (1 - a) x hq0 hq1
    have hM : 0 < massLimit a r := ih.1
    refine ⟨by unfold massLimit; positivity, (tendsto_const_nhds.mul hB).mul ih.2.1, ?_⟩
    have hW : D = a * wFactor a y := by dsimp [D, x, shallow, wFactor]; ring
    have hX : x - 1 = a * y := by dsimp [x, shallow]; ring
    have hEq : a * ((x - 1) ^ 2 * x ^ 2 / D ^ 2) * massLimit a r +
        a * (x ^ 2 / D) * (a * massLimit a r * cost r a) =
        a * massLimit a (r + 1) * cost (r + 1) a := by
      change _ = a * (a ^ 2 * (x ^ 4 / D ^ 2) * massLimit a r) *
        (y ^ 2 / x ^ 2 + wFactor a y / x ^ 2 * cost r a)
      have hw : wFactor a y = D / a :=
        (eq_div_iff ha.ne').2 (by rw [hW]; ring)
      rw [hX, hw]
      field_simp [hD.ne', hx.ne', ha.ne']
    rw [← hEq]
    exact ((tendsto_const_nhds.mul hJ).mul ih.2.1).add
      ((tendsto_const_nhds.mul hS).mul ih.2.2)

private lemma product_witness (r : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < excursionMass a L r ∧
      excursionEnergy a L r / (a * excursionMass a L r) < cost r a + δ := by
  obtain ⟨hlim, hM, hE⟩ := product_limits r ha ha1
  have hquot := hE.div (tendsto_const_nhds.mul hM) (mul_pos ha hlim).ne'
  rw [mul_div_cancel_left₀ _ (mul_pos ha hlim).ne'] at hquot
  exact ((hM.eventually_const_lt hlim).and
    (hquot.eventually_lt_const (lt_add_of_pos_right _ hδ))).exists

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def scale (r : ℕ) (t : ℝ) : ℝ := (t ^ 2) ^ (r + 1)

private lemma pick_small {a b : ℝ} (ha1 : a < 1) (hb : b < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ a + a * t ^ 2 ≤ 1 ∧ b ≤ a * (1 - t) ^ 2 := by
  have hc : ContinuousAt (fun t : ℝ => a + a * t ^ 2) 0 := by fun_prop
  have hg : ContinuousAt (fun t : ℝ => a * (1 - t) ^ 2) 0 := by fun_prop
  have hb' : (fun t : ℝ => a * (1 - t) ^ 2) 0 > b := by simpa using hb
  have ha' : (fun t : ℝ => a + a * t ^ 2) 0 < 1 := by simpa using ha1
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    (hc.eventually_lt continuousAt_const ha').filter_mono nhdsWithin_le_nhds,
    (continuousAt_const.eventually_lt hg hb').filter_mono nhdsWithin_le_nhds] with t ht hc' hg'
  exact ⟨ht.1, ht.2, hc'.le, hg'.le⟩

/-- Single-excursion contribution to the variance.
At the leading degree, the initial height plus the number of rises equals the deepest height.
A complete excursion has an uphill and a downhill block at each shallow state and one block
at the deepest state. Each complete excursion of bounded length has n minus O(1) placements.
At fixed n the squared mean vanishes after division by the leading power. -/
def H1 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L : ℕ), 0 < a → a < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      excursionMass a L r - δ <
        windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) / ((n : ℝ) * scale r t)

/-- Single-excursion upper bound for the energy.
For long windows, a path entirely in the rare states exceeds the cutoff. Reversal pairs the
two endpoint orientations at the leading degree. With the root at the first endpoint, the
last endpoint adds a deepest visit or adds a visit on the downhill part. At a shallow level
with k previous visits, there are k splits into an uphill block and an optional downhill block. -/
def H2 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L : ℕ), 0 < a → a < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) / scale r t <
        excursionEnergy a L r + δ

theorem main : H1 → H2 → OMA.R_arxiv_2609_27836_R1_H1_R1.H2 := by
  intro hmass henergy m hm ε hε
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + r - 2 = r by omega, Nat.add_comm 2 r]
  let C := upperBound r + ε
  have hC : 0 < C := add_pos (upperBound_bounds r).1 hε
  have hcost0 : cost r 0 < C := by rw [cost_zero]; exact lt_add_of_pos_right _ hε
  have hcost := ((cost_continuousAt_zero r).eventually_lt continuousAt_const hcost0).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  obtain ⟨a, ha, ha1, hac⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ cost r a < C := by
    have h : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 ∧ cost r a < C := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hcost] with a ha hc
      exact ⟨ha.1, ha.2, hc⟩
    exact h.exists
  let η := (C - cost r a) / 2
  obtain ⟨L, hM, hE⟩ := product_witness r ha ha1 (δ := η) (by dsimp [η]; linarith)
  let M := excursionMass a L r
  let E := excursionEnergy a L r
  have hEC : E < C * a * M := by
    have h : E / (a * M) < C := by
      refine lt_trans hE ?_
      dsimp [η]
      linarith
    have := (div_lt_iff₀ (mul_pos ha hM)).mp h
    linarith only [this, show C * (a * M) = C * a * M by ring]
  let b := (max 0 (E / (C * M)) + a) / 2
  have hdiv : E / (C * M) < a := (div_lt_iff₀ (mul_pos hC hM)).2 (by
    linarith only [hEC, show a * (C * M) = C * a * M by ring])
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_left 0 (E / (C * M))]
  have hba : b < a := by dsimp [b]; linarith [max_lt ha hdiv]
  have hEb : E < C * b * M := by
    have h : E / (C * M) < b := by
      dsimp [b]
      linarith [le_max_right 0 (E / (C * M)), max_lt ha hdiv]
    have := (div_lt_iff₀ (mul_pos hC hM)).mp h
    linarith only [this, show b * (C * M) = C * b * M by ring]
  let δ := min (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hEb) (by positivity))
  have hMδ : 0 < M - δ := by linarith [min_le_left (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))]
  have hmargin : E + δ < C * b * (M - δ) := by
    have hle := min_le_right (M / 2) ((C * b * M - E) / (2 * (1 + C * b)))
    change δ ≤ _ at hle
    rw [le_div_iff₀ (by positivity)] at hle
    linarith only [hle, sub_pos.mpr hEb,
      show C * b * (M - δ) = C * b * M - C * b * δ by ring,
      show δ * (2 * (1 + C * b)) = 2 * δ + 2 * (C * b * δ) by ring]
  have hn : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      M - δ < windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
        ((n : ℝ) * scale r t) ∧
      windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) / scale r t < E + δ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hmass r a L ha ha1 δ hδ,
      henergy r a L ha ha1 δ hδ] with n hn hv he
    exact ⟨hn, hv.and he⟩
  obtain ⟨n, hn2, ht⟩ := hn.exists
  obtain ⟨t, ⟨hv, he⟩, ht0, ht1, hrow, hbg⟩ := (ht.and (pick_small ha1 hba)).exists
  let P := chain (d := r + 1) a t
  let π := law (r + 1) t
  let f := countTest r a L
  have hrev : ReversibleKernel P π := chain_reversible ha ht0 hrow
  have hbGap : b ≤ baseGap P π := hbg.trans (gap_estimate ha ht0 ht1 hrev)
  have hgpos : 0 < baseGap P π := hb0.trans_le hbGap
  have hs : 0 < scale r t := by unfold scale; positivity
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  change M - δ < windowVariance n P π f / ((n : ℝ) * scale r t) at hv
  change windowEnergy n P π f / scale r t < E + δ at he
  have hvarpos : 0 < windowVariance n P π f :=
    (mul_pos hMδ (mul_pos hnpos hs)).trans ((lt_div_iff₀ (mul_pos hnpos hs)).mp hv)
  have hquot : (n : ℝ) * (windowEnergy n P π f / windowVariance n P π f)
      < C * baseGap P π := by
    rw [← mul_div_assoc, div_lt_iff₀ hvarpos]
    have hev : windowEnergy n P π f < (E + δ) * scale r t := (div_lt_iff₀ hs).mp he
    have hvv : (M - δ) * ((n : ℝ) * scale r t) < windowVariance n P π f :=
      (lt_div_iff₀ (mul_pos hnpos hs)).mp hv
    calc
      _ < (n : ℝ) * ((E + δ) * scale r t) := mul_lt_mul_of_pos_left hev hnpos
      _ < (n : ℝ) * (C * b * (M - δ) * scale r t) := by gcongr
      _ = C * b * ((M - δ) * ((n : ℝ) * scale r t)) := by ring
      _ ≤ C * b * windowVariance n P π f := by gcongr
      _ ≤ _ := by gcongr
  refine ⟨(n : ℝ) * projectedGap n P π / baseGap P π, ⟨n, P, π, hn2, hrev, rfl⟩, ?_⟩
  apply (div_lt_iff₀ hgpos).2
  exact (mul_le_mul_of_nonneg_left (projected_le_rayleigh hrev hvarpos) hnpos.le).trans_lt hquot

end OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1
