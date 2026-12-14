import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1

-- Reduction arxiv-2609.27836.R1.H1.R1.H2.R1.H2.R1 of step arxiv-2609.27836.R1.H1.R1.H2.R1.H2
-- Credit: @zepedroc

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1

-- Restated kernel, count test and excursion formulas from the parent reduction.
private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private def normalizer (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (t ^ 2) ^ j.val

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / normalizer d t

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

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

private def rise {d : ℕ} (i j : Fin (d + 1)) : ℕ := if i < j then 1 else 0

private def degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ k : Fin n, rise (w k.castSucc) (w k.succ)

private def admissible {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Prop :=
  ∀ k : Fin n, (w k.succ).val ≤ (w k.castSucc).val + 1 ∧
    (w k.castSucc).val ≤ (w k.succ).val + 1

private def residual {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  if j.val = i.val + 1 ∨ i.val = j.val + 1 then a
  else if i = j then 1 - (if i.val < d then a * t ^ 2 else 0) -
    (if 0 < i.val then a else 0) else 0

private lemma up_eq {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    up a t i j = if j.val = i.val + 1 then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h : j.val ≠ d + 1 := Nat.ne_of_lt j.isLt
    simp [up, h]
  · simp [up, Fin.ext_iff]

private lemma down_eq {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    down a i j = if i.val = j.val + 1 then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [down]
  · simp [down, Fin.ext_iff, eq_comm]

private lemma sum_up {d : ℕ} (a t : ℝ) (i : Fin (d + 1)) :
    (∑ j, up a t i j) = if i.val < d then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [up]
  · simp [up, k.isLt, Finset.sum_ite_eq']

private lemma sum_down {d : ℕ} (a : ℝ) (i : Fin (d + 1)) :
    (∑ j, down a i j) = if 0 < i.val then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [down, Finset.sum_ite_eq']

private lemma chain_factor {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    chain a t i j = (t ^ 2) ^ rise i j * residual a t i j := by
  rw [chain, up_eq, down_eq, sum_up, sum_down]
  by_cases hu : j.val = i.val + 1
  · have hd : i.val ≠ j.val + 1 := by omega
    have hlt : i < j := by change i.val < j.val; omega
    simp only [if_pos hu, if_neg hd, if_neg hlt.ne, add_zero, residual, rise,
      if_pos (Or.inl hu), if_pos hlt, pow_one, mul_comm]
  by_cases hd : i.val = j.val + 1
  · have hlt : j < i := by change j.val < i.val; omega
    simp only [if_neg hu, if_pos hd, if_neg hlt.ne.symm, zero_add, add_zero, residual,
      rise, if_pos (Or.inr hd), if_neg hlt.not_gt, pow_zero, one_mul]
  by_cases he : i = j
  · subst j
    simp [residual, rise]
  · simp [residual, rise, hu, hd, he]

-- The initial state and each rise contribute powers of t².
private lemma path_factor {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    pathWeight (chain a t) (law d t) w =
      (t ^ 2) ^ degree w * ((∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) /
        normalizer d t) := by
  simp only [pathWeight, law, chain_factor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    degree, pow_add]
  ring

private lemma residual_continuous {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    Continuous (fun t => residual a t i j) := by
  unfold residual
  split_ifs <;> fun_prop

private lemma normalizer_zero (d : ℕ) : normalizer d 0 = 1 := by
  unfold normalizer
  rw [Fin.sum_univ_succ]
  simp

private lemma normalizer_continuous (d : ℕ) : Continuous (normalizer d) := by
  unfold normalizer
  fun_prop

private def extendPath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : ℕ) : Fin (d + 1) :=
  w ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

private lemma extendPath_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    extendPath w k.val = w k := by
  unfold extendPath
  apply congrArg w
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ k.isLt)

private def risingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w k) (extendPath w (k + 1))

private def fallingTo {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, rise (extendPath w (k + 1)) (extendPath w k)

private lemma rising_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (risingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma falling_mono {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Monotone (fallingTo w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private lemma walk_balance {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val + fallingTo w j.val = (w 0).val + risingTo w j.val := by
  have aux (m : ℕ) (hm : m ≤ n) :
      (extendPath w m).val + fallingTo w m = (w 0).val + risingTo w m := by
    induction m with
    | zero => simp [extendPath, fallingTo, risingTo]
    | succ m ih =>
      let k : Fin n := ⟨m, by omega⟩
      have h₀ : extendPath w m = w k.castSucc := extendPath_eq w k.castSucc
      have h₁ : extendPath w (m + 1) = w k.succ := extendPath_eq w k.succ
      simp only [fallingTo, risingTo, Finset.sum_range_succ]
      change (extendPath w (m + 1)).val +
          (fallingTo w m + rise (extendPath w (m + 1)) (extendPath w m)) =
        (w 0).val + (risingTo w m + rise (extendPath w m) (extendPath w (m + 1)))
      have hstep : (extendPath w (m + 1)).val +
          rise (extendPath w (m + 1)) (extendPath w m) =
          (extendPath w m).val + rise (extendPath w m) (extendPath w (m + 1)) := by
        rw [h₀, h₁]
        obtain ⟨hu, hd⟩ := hw k
        unfold rise
        change (w k.succ).val + (if (w k.succ).val < (w k.castSucc).val then 1 else 0) =
          (w k.castSucc).val + (if (w k.castSucc).val < (w k.succ).val then 1 else 0)
        split_ifs <;> omega
      have hind := ih (by omega)
      omega
  simpa only [extendPath_eq] using aux j.val (Nat.le_of_lt_succ j.isLt)

private lemma edge_sum_range {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (g : Fin (d + 1) → Fin (d + 1) → ℕ) :
    (∑ k : Fin n, g (w k.castSucc) (w k.succ)) =
      ∑ k ∈ Finset.range n, g (extendPath w k) (extendPath w (k + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => g (extendPath w k) (extendPath w (k + 1)))]
  exact Finset.sum_congr rfl fun k _ => congrArg₂ g
    (extendPath_eq w k.castSucc).symm (extendPath_eq w k.succ).symm

private lemma degree_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    degree w = (w 0).val + risingTo w n := by
  rw [degree, edge_sum_range]
  rfl

private lemma reach_le_degree {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w)
    (j : Fin (n + 1)) : (w j).val ≤ degree w := by
  have h := walk_balance w hw j
  have hm := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq]
  omega

-- Reaching the top exhausts the rise budget. Every fall follows the peak.
private lemma leading_mountain {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : admissible w) (hdeg : degree w = d) {j : Fin (n + 1)}
    (hj : w j = Fin.last d) :
    MonotoneOn w (Set.Iic j) ∧ AntitoneOn w (Set.Ici j) := by
  have htop : (w j).val = d := congrArg Fin.val hj
  have heq := walk_balance w hw j
  have hbound := rising_mono w (Nat.le_of_lt_succ j.isLt)
  rw [degree_eq] at hdeg
  have hf : fallingTo w j.val = 0 := by omega
  have hr : risingTo w j.val = risingTo w n := by omega
  constructor
  · intro i hi k hk hik
    have hfi := falling_mono w (show i.val ≤ j.val from hi)
    have hfk := falling_mono w (show k.val ≤ j.val from hk)
    have hu := rising_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w i).val ≤ (w k).val
    omega
  · intro i hi k hk hik
    have hRi := rising_mono w (show j.val ≤ i.val from hi)
    have hRk := rising_mono w (show j.val ≤ k.val from hk)
    have hRi' := rising_mono w (Nat.le_of_lt_succ i.isLt)
    have hRk' := rising_mono w (Nat.le_of_lt_succ k.isLt)
    have hfall := falling_mono w (show i.val ≤ k.val from hik)
    have hi' := walk_balance w hw i
    have hk' := walk_balance w hw k
    change (w k).val ≤ (w i).val
    omega

private def leftCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.castSucc)

private def rightCounts {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : Counts (d + 1) :=
  occupation (fun i : Fin n => w i.succ)

private noncomputable def testDiff (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (leftCounts w) - countTest r a L (rightCounts w)

private lemma top_of_nonzeroTest {r L : ℕ} {a : ℝ} {k : Counts (r + 2)}
    (h : countTest r a L k ≠ 0) : k (Fin.last (r + 1)) ≠ 0 := by
  intro hk
  exact h (if_pos (Or.inl hk))

private lemma occupation_visit {m n : ℕ} {v : Fin n → Fin m} {i : Fin m}
    (h : occupation v i ≠ 0) : ∃ k, v k = i := by
  rw [occupation, ← Nat.pos_iff_ne_zero, Finset.card_pos] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma top_of_nonzeroDiff {r L n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (h : testDiff r a L w ≠ 0) : ∃ j, w j = Fin.last (r + 1) := by
  by_cases hp : countTest r a L (leftCounts w) = 0
  · have hs : countTest r a L (rightCounts w) ≠ 0 := by
      intro hs
      exact h (by simp [testDiff, hp, hs])
    obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hs)
    exact ⟨j.succ, hj⟩
  · obtain ⟨j, hj⟩ := occupation_visit (top_of_nonzeroTest hp)
    exact ⟨j.castSucc, hj⟩

private lemma residual_prod_eq_zero {d n : ℕ} {a : ℝ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (hw : ¬ admissible w) (t : ℝ) :
    (∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) = 0 := by
  classical
  unfold admissible at hw
  simp only [not_forall, not_and_or, not_le] at hw
  obtain ⟨k, hk⟩ := hw
  have hup : (w k.succ).val ≠ (w k.castSucc).val + 1 := by omega
  have hdown : (w k.castSucc).val ≠ (w k.succ).val + 1 := by omega
  have heq : w k.castSucc ≠ w k.succ := by
    intro e
    have ev := congrArg Fin.val e
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [residual, hup, hdown, heq])

private noncomputable def coefficient (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if degree w = r + 1 then
    (∏ k : Fin n, residual a 0 (w k.castSucc) (w k.succ)) * testDiff r a L w ^ 2
  else 0

private lemma term_limit (r : ℕ) (a : ℝ) (L n : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
    Tendsto (fun t : ℝ => pathWeight (chain a t) (law (r + 1) t) w *
      testDiff r a L w ^ 2 / (t ^ 2) ^ (r + 1)) (𝓝[>] 0) (𝓝 (coefficient r a L w)) := by
  by_cases hw : admissible w
  swap
  · simp [coefficient, path_factor, residual_prod_eq_zero w hw]
  by_cases hdiff : testDiff r a L w = 0
  · simp [coefficient, hdiff]
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w hdiff
  have hdeg := reach_le_degree w hw j
  rw [hj, Fin.val_last] at hdeg
  let F : ℝ → ℝ := fun t => (t ^ 2) ^ (degree w - (r + 1)) *
    ((∏ k : Fin n, residual a t (w k.castSucc) (w k.succ)) / normalizer (r + 1) t) *
    testDiff r a L w ^ 2
  have hcont : ContinuousAt F 0 := by
    dsimp only [F]
    have hprod : Continuous (fun t : ℝ => ∏ k : Fin n,
        residual a t (w k.castSucc) (w k.succ)) :=
      continuous_finsetProd _ fun k _ => residual_continuous a (w k.castSucc) (w k.succ)
    exact ((by fun_prop : ContinuousAt (fun t : ℝ => (t ^ 2) ^ (degree w - (r + 1))) 0).mul
      (hprod.continuousAt.div (normalizer_continuous _).continuousAt
        (by rw [normalizer_zero]; exact one_ne_zero))).mul continuousAt_const
  have hval : F 0 = coefficient r a L w := by
    by_cases h : degree w = r + 1
    · simp [F, coefficient, h, normalizer_zero]
    · have hpos : degree w - (r + 1) ≠ 0 := by omega
      simp [F, coefficient, h, hpos]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  simp only [F, path_factor]
  conv_rhs =>
    rw [show degree w = (degree w - (r + 1)) + (r + 1) by omega, pow_add]
  field_simp [ht0]

private noncomputable def leadingEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  (∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, coefficient r a L w) / 2

private lemma energy_limit (r : ℕ) (a : ℝ) (L n : ℕ) :
    Tendsto (fun t : ℝ => windowEnergy n (chain a t) (law (r + 1) t) (countTest r a L) /
      (t ^ 2) ^ (r + 1)) (𝓝[>] 0) (𝓝 (leadingEnergy r a L n)) := by
  have hs := tendsto_finsetSum Finset.univ fun w _ => term_limit r a L n w
  change Tendsto _ _ (𝓝 ((∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, coefficient r a L w) / 2))
  convert hs.div_const 2 using 1
  ext t
  unfold windowEnergy
  simp only [testDiff, leftCounts, rightCounts, ← Finset.sum_div]
  rw [div_div, div_div, mul_comm 2]

private def reversePath {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : OMA.S_arxiv_2609_27836.Path (d + 1) n :=
  fun i => w i.rev

private def reverseEquiv (d n : ℕ) : OMA.S_arxiv_2609_27836.Path (d + 1) n ≃ OMA.S_arxiv_2609_27836.Path (d + 1) n where
  toFun := reversePath
  invFun := reversePath
  left_inv w := by funext i; simp [reversePath]
  right_inv w := by funext i; simp [reversePath]

private lemma admissible_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    admissible (reversePath w) ↔ admissible w := by
  constructor
  · intro h k
    simpa [reversePath, Fin.rev_castSucc, Fin.rev_succ, and_comm] using h k.rev
  · intro h k
    simpa [reversePath, Fin.rev_castSucc, Fin.rev_succ, and_comm] using h k.rev

private lemma degree_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (hw : admissible w) :
    degree (reversePath w) = degree w := by
  have hb := walk_balance w hw (Fin.last n)
  simp only [Fin.val_last] at hb
  unfold degree reversePath
  simp only [Fin.rev_zero, Fin.rev_castSucc, Fin.rev_succ]
  have hs : (∑ k : Fin n, rise (w k.rev.succ) (w k.rev.castSucc)) =
      ∑ k : Fin n, rise (w k.succ) (w k.castSucc) :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin n => rise (w k.succ) (w k.castSucc))
  rw [hs, edge_sum_range w (fun x y => rise y x), edge_sum_range w rise]
  exact hb

private lemma residual_symm {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    residual a t i j = residual a t j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp [residual, h, Ne.symm h, or_comm]

private lemma residual_prod_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (a t : ℝ) :
    (∏ k : Fin n, residual a t (reversePath w k.castSucc) (reversePath w k.succ)) =
      ∏ k : Fin n, residual a t (w k.castSucc) (w k.succ) := by
  simp only [reversePath, Fin.rev_castSucc, Fin.rev_succ,
    residual_symm a t (w (Fin.succ (Fin.rev _))) (w (Fin.castSucc (Fin.rev _)))]
  exact Equiv.prod_comp Fin.revPerm (fun k : Fin n => residual a t (w k.castSucc) (w k.succ))

private lemma occupation_eq_sum {m n : ℕ} (v : Fin n → Fin m) (i : Fin m) :
    occupation v i = ∑ k : Fin n, if v k = i then 1 else 0 := by
  rw [occupation, ← Finset.sum_filter, Finset.card_eq_sum_ones]

private lemma leftCounts_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    leftCounts (reversePath w) = rightCounts w := by
  funext i
  simp only [leftCounts, rightCounts, occupation_eq_sum, reversePath, Fin.rev_castSucc]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin n => if w k.succ = i then 1 else 0)

private lemma rightCounts_reverse {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    rightCounts (reversePath w) = leftCounts w := by
  funext i
  simp only [leftCounts, rightCounts, occupation_eq_sum, reversePath, Fin.rev_succ]
  exact Equiv.sum_comp Fin.revPerm (fun k : Fin n => if w k.castSucc = i then 1 else 0)

private lemma coefficient_reverse (r : ℕ) (a : ℝ) (L n : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
    coefficient r a L (reversePath w) = coefficient r a L w := by
  by_cases hw : admissible w
  · rw [coefficient, coefficient, degree_reverse w hw, residual_prod_reverse]
    simp only [testDiff, leftCounts_reverse, rightCounts_reverse]
    split_ifs <;> ring
  · have hrev : ¬ admissible (reversePath w) := fun h => hw ((admissible_reverse w).mp h)
    simp [coefficient, residual_prod_eq_zero w hw, residual_prod_eq_zero (reversePath w) hrev]

private lemma occupation_sum {m n : ℕ} (v : Fin n → Fin m) : ∑ i, occupation v i = n := by
  unfold occupation
  simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ v

private lemma countTest_allRare {r L n : ℕ} {a : ℝ} (v : Fin n → Fin (r + 2))
    (hv : ∀ k, v k ≠ 0) (hn : (r + 1) * (L + 1) < n) :
    countTest r a L (occupation v) = 0 := by
  have hzero : occupation v 0 = 0 := by
    simp [occupation_eq_sum, hv]
  have hs := occupation_sum v
  rw [Fin.sum_univ_succ, hzero, zero_add] at hs
  have hb : ∃ i : Fin (r + 1), L + 1 < occupation v i.succ := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hle : (∑ i : Fin (r + 1), occupation v i.succ) ≤
        ∑ _i : Fin (r + 1), (L + 1) :=
      Finset.sum_le_sum fun i _ => h i
    rw [hs] at hle
    exact (not_le_of_gt hn) (by simpa using hle)
  exact if_pos (Or.inr hb)

private lemma counts_eq_of_endpoints_eq {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n)
    (h : w 0 = w (Fin.last n)) : leftCounts w = rightCounts w := by
  funext i
  have hc := Fin.sum_univ_castSucc (fun j : Fin (n + 1) => if w j = i then (1 : ℕ) else 0)
  rw [Fin.sum_univ_succ] at hc
  simp only [leftCounts, rightCounts, occupation_eq_sum]
  rw [h] at hc
  omega

private lemma coefficient_eq_zero_of_equal_endpoints {r L n : ℕ} {a : ℝ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (h : w 0 = w (Fin.last n)) :
    coefficient r a L w = 0 := by
  simp [coefficient, testDiff, counts_eq_of_endpoints_eq w h]

private lemma coefficient_eq_zero_of_rare_endpoints {r L n : ℕ} {a : ℝ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) (hn : (r + 1) * (L + 1) < n)
    (hleft : w 0 ≠ 0) (hright : w (Fin.last n) ≠ 0) : coefficient r a L w = 0 := by
  by_cases hw : admissible w
  swap
  · simp [coefficient, residual_prod_eq_zero w hw]
  by_cases hd : degree w = r + 1
  swap
  · simp [coefficient, hd]
  by_cases he : testDiff r a L w = 0
  · simp [coefficient, he]
  exfalso
  obtain ⟨j, hj⟩ := top_of_nonzeroDiff w he
  obtain ⟨hu, hf⟩ := leading_mountain w hw hd hj
  have hp (k : Fin (n + 1)) : w k ≠ 0 := by
    intro hk
    rcases le_total k j with hkj | hjk
    · have h := hu (Set.mem_Iic.mpr (Fin.zero_le j)) (Set.mem_Iic.mpr hkj) (Fin.zero_le k)
      rw [hk] at h
      exact hleft (le_antisymm h (Fin.zero_le _))
    · have hlast : k ≤ Fin.last n := Fin.le_last k
      have h := hf (Set.mem_Ici.mpr hjk) (Set.mem_Ici.mpr (hjk.trans hlast)) hlast
      rw [hk] at h
      exact hright (le_antisymm h (Fin.zero_le _))
  apply he
  unfold testDiff leftCounts rightCounts
  rw [countTest_allRare _ (fun k => hp k.castSucc) hn,
    countTest_allRare _ (fun k => hp k.succ) hn, sub_self]

private noncomputable def rootedTerm (r : ℕ) (a : ℝ) (L : ℕ) {n : ℕ}
    (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  if w 0 = 0 ∧ w (Fin.last n) ≠ 0 then coefficient r a L w else 0

private noncomputable def rootedEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w

-- Reversal exchanges the two possible placements of the zero endpoint.
private lemma leadingEnergy_eq_rooted (r : ℕ) (a : ℝ) (L n : ℕ)
    (hn : (r + 1) * (L + 1) < n) :
    leadingEnergy r a L n = rootedEnergy r a L n := by
  have h (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
      coefficient r a L w = rootedTerm r a L w + rootedTerm r a L (reversePath w) := by
    unfold rootedTerm
    simp only [reversePath, Fin.rev_zero, Fin.rev_last]
    rw [coefficient_reverse]
    by_cases h₀ : w 0 = 0 <;> by_cases h₁ : w (Fin.last n) = 0
    · simp [h₀, h₁, coefficient_eq_zero_of_equal_endpoints w (h₀.trans h₁.symm)]
    · simp [h₀, h₁]
    · simp [h₀, h₁]
    · simp [h₀, h₁, coefficient_eq_zero_of_rare_endpoints w hn h₀ h₁]
  unfold leadingEnergy rootedEnergy
  simp_rw [h, Finset.sum_add_distrib]
  have hreindex :
      (∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L (reversePath w)) =
        ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, rootedTerm r a L w :=
    (reverseEquiv (r + 1) n).sum_comp (rootedTerm r a L)
  rw [hreindex]
  ring

private def terminalOnes {n : ℕ} (i : Fin n) : OMA.S_arxiv_2609_27836.Path 2 n :=
  fun j => if i.val < j.val then 1 else 0

private lemma terminalOnes_injective (n : ℕ) :
    Function.Injective (terminalOnes (n := n)) := by
  intro i j h
  have hi := congrFun h i.succ
  have hj := congrFun h j.succ
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have hnot : ¬ j.val < i.val + 1 := by exact Nat.not_lt_of_ge hij
    simp [terminalOnes, hnot] at hi
  · have hnot : ¬ i.val < j.val + 1 := by exact Nat.not_lt_of_ge hji
    simp [terminalOnes, hnot] at hj

private lemma twoStates (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> decide

private lemma terminalOnes_exists {n : ℕ} (w : OMA.S_arxiv_2609_27836.Path 2 n)
    (h₀ : w 0 = 0) (h₁ : w (Fin.last n) = 1) (hm : Monotone w) :
    ∃ i : Fin n, terminalOnes i = w := by
  have hlast : extendPath w n = 1 := (extendPath_eq w (Fin.last n)).trans h₁
  have hex : ∃ k : ℕ, extendPath w k = 1 := ⟨n, hlast⟩
  let k := Nat.find hex
  have hk : extendPath w k = 1 := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex hlast
  have hkpos : 0 < k := by
    by_contra hn
    have he : extendPath w 0 = w 0 := extendPath_eq w 0
    rw [show k = 0 by omega, he, h₀] at hk
    exact (by decide : (0 : Fin 2) ≠ 1) hk
  let i : Fin n := ⟨k - 1, by omega⟩
  refine ⟨i, ?_⟩
  funext j
  have hi : i.val = k - 1 := rfl
  by_cases hj : i.val < j.val
  · have hl : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1)) ≤ j := by
      change k ≤ j.val
      omega
    have h := hm hl
    have he := extendPath_eq w (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1))
    rw [← he, hk] at h
    have hval : w j = 1 := le_antisymm (Fin.le_last (w j)) h
    simp [terminalOnes, hj, hval]
  · have hval : w j = 0 := by
      obtain hval | hval := twoStates (w j)
      · exact hval
      · have hb := Nat.find_min' hex ((extendPath_eq w j).trans hval)
        change k ≤ j.val at hb
        omega
    simp [terminalOnes, hj, hval]

private lemma rooted_two_support {a : ℝ} {L n : ℕ} (w : OMA.S_arxiv_2609_27836.Path 2 n)
    (h : rootedTerm 0 a L w ≠ 0) : ∃ i : Fin n, terminalOnes i = w := by
  have hend : w 0 = 0 ∧ w (Fin.last n) ≠ 0 := by
    by_contra hn
    exact h (if_neg hn)
  have hc : coefficient 0 a L w ≠ 0 := by simpa [rootedTerm, hend] using h
  have hd : degree w = 1 := by
    by_contra hn
    exact hc (if_neg hn)
  have h₁ : w (Fin.last n) = 1 := (twoStates _).resolve_left hend.2
  have hw : admissible w := by
    intro k
    have hleft := (w k.castSucc).isLt
    have hright := (w k.succ).isLt
    omega
  have hm := (leading_mountain w hw hd (j := Fin.last n) h₁).1
  exact terminalOnes_exists w hend.1 h₁
    (fun i j hle => hm (Fin.le_last i) (Fin.le_last j) hle)

private lemma terminalOnes_sum (a : ℝ) (L n : ℕ) :
    rootedEnergy 0 a L n = ∑ i : Fin n, rootedTerm 0 a L (terminalOnes i) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).image terminalOnes
  unfold rootedEnergy
  calc
    _ = ∑ w ∈ S, rootedTerm 0 a L w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro w _ hw
      by_contra hn
      obtain ⟨i, hi⟩ := rooted_two_support w hn
      exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    _ = _ := Finset.sum_image (terminalOnes_injective n).injOn

private noncomputable def clippedPower (x : ℝ) (L k : ℕ) : ℝ :=
  if k = 0 ∨ L + 1 < k then 0 else x ^ k

private lemma countTest_two (a : ℝ) (L : ℕ) (k : Counts 2) :
    countTest 0 a L k = clippedPower (deepest a) L (k 1) := by
  have he : (∃ i : Fin 1, L + 1 < k i.succ) ↔ L + 1 < k 1 := by
    constructor
    · rintro ⟨i, hi⟩
      have h : i = 0 := Subsingleton.elim _ _
      simpa only [h, show (0 : Fin 1).succ = (1 : Fin 2) by decide] using hi
    · exact fun h => ⟨0, by rwa [show (0 : Fin 1).succ = (1 : Fin 2) by decide]⟩
  simp [countTest, clippedPower, he, show Fin.last 1 = (1 : Fin 2) from rfl]

private lemma terminalOnes_counts {n : ℕ} (i : Fin n) :
    leftCounts (terminalOnes i) 1 = i.rev.val ∧
      rightCounts (terminalOnes i) 1 = i.rev.val + 1 := by
  have hl : (Finset.univ.filter fun k : Fin n => terminalOnes i k.castSucc = 1) =
      Finset.Ioi i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
    change (if i.val < k.val then (1 : Fin 2) else 0) = 1 ↔ i.val < k.val
    split_ifs <;> simp_all
  have hr : (Finset.univ.filter fun k : Fin n => terminalOnes i k.succ = 1) =
      Finset.Ici i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    change (if i.val < k.val + 1 then (1 : Fin 2) else 0) = 1 ↔ i.val ≤ k.val
    split_ifs with h
    · simp [Nat.lt_succ_iff.mp h]
    · have hnot : ¬ i.val ≤ k.val := fun hle => h (Nat.lt_succ_iff.mpr hle)
      simp [hnot]
  simp only [leftCounts, rightCounts, occupation, hl, hr,
    Fin.card_Ioi, Fin.card_Ici, Fin.val_rev]
  omega

private lemma terminalOnes_edge {n : ℕ} (a : ℝ) (i k : Fin n) :
    rise (terminalOnes i k.castSucc) (terminalOnes i k.succ) = (if k = i then 1 else 0) ∧
    residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ) =
      (if k = i then a else 1) * (if i < k then 1 - a else 1) := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hval : k.val < i.val := hki
    have h₀ : ¬ i.val < k.val := by omega
    have h₁ : ¬ i.val < k.val + 1 := by omega
    simp [terminalOnes, h₀, h₁, rise, residual, hki.ne, hki.not_gt]
  · simp [terminalOnes, rise, residual]
  · have hval : i.val < k.val := hik
    have h₁ : i.val < k.val + 1 := by omega
    simp [terminalOnes, hval, h₁, rise, residual, hik.ne.symm, hik]

private noncomputable def twoStateTerm (a : ℝ) (L k : ℕ) : ℝ :=
  a * (1 - a) ^ k * (clippedPower (deepest a) L k - clippedPower (deepest a) L (k + 1)) ^ 2

private lemma terminalOnes_term {n : ℕ} (a : ℝ) (L : ℕ) (i : Fin n) :
    rootedTerm 0 a L (terminalOnes i) = twoStateTerm a L i.rev.val := by
  have hleft : terminalOnes i 0 = 0 := by simp [terminalOnes]
  have hright : terminalOnes i (Fin.last n) = 1 := by simp [terminalOnes, i.isLt]
  have hd : degree (terminalOnes i) = 1 := by
    simp [degree, hleft, fun k : Fin n => (terminalOnes_edge a i k).1]
  have hr (k : Fin n) := (terminalOnes_edge a i k).2
  have hp : (∏ k : Fin n, residual a 0 (terminalOnes i k.castSucc) (terminalOnes i k.succ)) =
      a * (1 - a) ^ i.rev.val := by
    simp_rw [hr, Finset.prod_mul_distrib]
    have hf : (Finset.univ.filter fun k : Fin n => i < k) = Finset.Ioi i := by
      ext k
      simp
    have hstay : (∏ k : Fin n, if i < k then 1 - a else 1) = (1 - a) ^ i.rev.val := by
      rw [← Finset.prod_filter, hf, Finset.prod_const, Fin.card_Ioi, Fin.val_rev, Nat.sub_sub]
      rw [Nat.add_comm 1]
    simp [hstay]
  obtain ⟨hc₀, hc₁⟩ := terminalOnes_counts i
  simp [rootedTerm, hleft, hright, coefficient, hd, hp, testDiff,
    countTest_two, hc₀, hc₁, twoStateTerm]

private lemma twoStateTerm_sum (a : ℝ) (L n : ℕ) (hn : L + 1 < n) :
    (∑ k ∈ Finset.range n, twoStateTerm a L k) = a * deepEdge (1 - a) (deepest a) L := by
  let s := 1 - a
  let x := deepest a
  have h₀ : twoStateTerm a L 0 = a * x ^ 2 := by
    simp [twoStateTerm, clippedPower, x]
  have hlast : twoStateTerm a L (L + 1) = a * s * x ^ 2 * (s * x ^ 2) ^ L := by
    simp only [twoStateTerm, clippedPower, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      lt_self_iff_false, or_self, if_false, Nat.lt_succ_self, or_true, if_true, sub_zero]
    change a * s ^ (L + 1) * (x ^ (L + 1)) ^ 2 = _
    rw [pow_succ s, pow_succ x, mul_pow]
    ring
  have hm (k : ℕ) (hk : k ∈ Finset.range L) :
      twoStateTerm a L (k + 1) = (a * s * ((x - 1) ^ 2 * x ^ 2)) * (s * x ^ 2) ^ k := by
    have h₁ : ¬ L + 1 < k + 1 := by have := Finset.mem_range.mp hk; omega
    have h₂ : ¬ L + 1 < k + 1 + 1 := by have := Finset.mem_range.mp hk; omega
    simp only [twoStateTerm, clippedPower, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      false_or, h₁, h₂, if_false]
    change a * s ^ (k + 1) * (x ^ (k + 1) - x ^ (k + 1 + 1)) ^ 2 = _
    rw [pow_succ s, pow_succ x (k + 1), pow_succ x k, mul_pow]
    ring
  calc
    _ = ∑ k ∈ Finset.range (L + 2), twoStateTerm a L k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro k _ hk
      have h₁ : L + 1 < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      have h₂ : L + 1 < k + 1 := by omega
      simp [twoStateTerm, clippedPower, h₁, h₂]
    _ = _ := by
      rw [Finset.sum_range_succ _ (L + 1), Finset.sum_range_succ', h₀, hlast,
        Finset.sum_congr rfl hm, ← Finset.mul_sum]
      unfold deepEdge geom
      change _ = a * (x ^ 2 + s * ((x - 1) ^ 2 * x ^ 2 *
        (∑ k ∈ Finset.range L, (s * x ^ 2) ^ k) + x ^ 2 * (s * x ^ 2) ^ L))
      ring

-- The cutoff leaves the entrance, the changes inside the block, and the final cutoff term.
private lemma rootedEnergy_base (a : ℝ) (L n : ℕ) (hn : L + 1 < n) :
    rootedEnergy 0 a L n = a * deepEdge (1 - a) (deepest a) L := by
  rw [terminalOnes_sum]
  simp_rw [terminalOnes_term]
  have h : (∑ i : Fin n, twoStateTerm a L i.rev.val) = ∑ i : Fin n, twoStateTerm a L i.val :=
    Equiv.sum_comp Fin.revPerm (fun k : Fin n => twoStateTerm a L k.val)
  rw [h, Fin.sum_univ_eq_sum_range]
  exact twoStateTerm_sum a L n hn

private noncomputable def lowEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then rootedTerm (r + 1) a L w else 0

private noncomputable def highEndEnergy (r : ℕ) (a : ℝ) (L n : ℕ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 3) n, if w (Fin.last n) = 1 then 0 else rootedTerm (r + 1) a L w

private lemma rootedEnergy_split (r : ℕ) (a : ℝ) (L n : ℕ) :
    rootedEnergy (r + 1) a L n = lowEndEnergy r a L n + highEndEnergy r a L n := by
  unfold rootedEnergy lowEndEnergy highEndEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

/-- Count paths ending in state one. The blocks above state one form a complete excursion,
and the visits to state one split between the rise and the fall. -/
def H1 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L n : ℕ), 0 < a → a < 1 → (r + 2) * (L + 1) < n →
    lowEndEnergy r a L n =
      a * shallowEdge (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

/-- Count paths ending above state one. The single block in state one multiplies the
energy of the shorter excursion after shifting heights by one and padding with zeros. -/
def H2 : Prop :=
  ∀ (r : ℕ) (a : ℝ) (L n : ℕ), 0 < a → a < 1 → (r + 2) * (L + 1) < n →
    highEndEnergy r a L n =
      a * oneBlock (1 - a) (shallow a (upperBound r)) L * rootedEnergy r a L n

theorem main : H1 → H2 → OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H2 := by
  intro hlow hhigh
  have hcount (r : ℕ) (a : ℝ) (L n : ℕ) (ha : 0 < a) (ha₁ : a < 1)
      (hn : (r + 1) * (L + 1) < n) : rootedEnergy r a L n = excursionEnergy a L r := by
    induction r with
    | zero => exact rootedEnergy_base a L n (by simpa using hn)
    | succ r ih =>
      have hsmall : (r + 1) * (L + 1) < n :=
        (Nat.mul_le_mul_right _ (by omega)).trans_lt hn
      rw [rootedEnergy_split, hlow r a L n ha ha₁ hn, hhigh r a L n ha ha₁ hn, ih hsmall]
      rfl
  unfold OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H2
  intro r a L ha ha₁ δ hδ
  filter_upwards [eventually_gt_atTop ((r + 1) * (L + 1))] with n hn
  have hlim := energy_limit r a L n
  rw [leadingEnergy_eq_rooted r a L n hn, hcount r a L n ha ha₁ hn] at hlim
  have he := hlim.eventually_lt_const (lt_add_of_pos_right _ hδ)
  convert he using 6 <;> try rfl
  clear * - a L r
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [excursionEnergy, ← ih]
    change a * shallowEdge (1 - a) (shallow a (upperBound r)) L * _ +
      a * oneBlock (1 - a) (shallow a (upperBound r)) L * _ = _
    congr 2
    clear * - a L r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [excursionMass, ← ih]
      rfl

end OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1_H2_R1
