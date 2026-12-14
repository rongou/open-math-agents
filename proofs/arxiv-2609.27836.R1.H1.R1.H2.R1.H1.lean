import OMAReductions.R_arxiv_2609_27836_R1_H1_R1_H2_R1

-- Step arxiv-2609.27836.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2609.27836.R1.H1.R1.H2.R1
-- Credit: @zepedroc

/-!
# Complete-excursion lower bound for the window variance

Factor out the leading power of the rare-state parameter from each selected path.
Sum the limiting weights over the excursion shapes and their placements in the window.
-/

open scoped BigOperators Topology
open Filter OMA.S_arxiv_2609_27836

namespace OMA.KUpH1

-- These definitions reproduce the model in .oma/scratch/KUpRed.lean by @zepedroc.
private def up {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.lastCases 0 (fun k => if j = k.succ then a * t ^ 2 else 0) i

private def down {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) : ℝ :=
  Fin.cases 0 (fun k => if j = k.castSucc then a else 0) i

private def chain {d : ℕ} (a t : ℝ) : StateKernel (d + 1) :=
  fun i j => up a t i j + down a i j +
    if i = j then 1 - (∑ k, up a t i k) - ∑ k, down a i k else 0

private noncomputable def law (d : ℕ) (t : ℝ) (i : Fin (d + 1)) : ℝ :=
  (t ^ 2) ^ i.val / (∑ j : Fin (d + 1), (t ^ 2) ^ j.val)

private def shallow (a y : ℝ) : ℝ := 1 + a * y

private noncomputable def deepest (a : ℝ) : ℝ := 1 + a / 2 + 3 * a ^ 2 / 8

private def geom (q : ℝ) (L : ℕ) : ℝ := ∑ k ∈ Finset.range L, q ^ k

private def geomLinear (q : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k : ℝ) + 1) * q ^ k

private def oneBlock (s x : ℝ) (L : ℕ) : ℝ := x ^ 2 * geom (s * x ^ 2) (L + 1)

private def twoBlocks (s x : ℝ) (L : ℕ) : ℝ := x ^ 4 * geomLinear (s * x ^ 2) L

private noncomputable def excursionMass (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a ^ 2 * oneBlock (1 - a) (deepest a) L
  | r + 1 => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * excursionMass a L r

private noncomputable def countTest (r : ℕ) (a : ℝ) (L : ℕ) (k : Counts (r + 2)) : ℝ :=
  if k (Fin.last (r + 1)) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < k i.succ then 0
  else deepest a ^ k (Fin.last (r + 1)) *
    ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ k i.succ.castSucc

private def scale (r : ℕ) (t : ℝ) : ℝ := (t ^ 2) ^ (r + 1)

private def edge (d : ℕ) (a t : ℝ) (i j : ℕ) : ℝ :=
  if j = i + 1 then a
  else if i = j + 1 then a
  else if i = j then 1 - (if i = d then 0 else a * t ^ 2) - (if i = 0 then 0 else a)
  else 0

private lemma up_formula {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    up a t i j = if j.val = i.val + 1 then a * t ^ 2 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have h : j.val ≠ d + 1 := Nat.ne_of_lt j.isLt
    simp [up, h]
  · have h : (j = k.succ) ↔ j.val = k.val + 1 := Fin.ext_iff
    simp [up, h]

private lemma down_formula {d : ℕ} (a : ℝ) (i j : Fin (d + 1)) :
    down a i j = if i.val = j.val + 1 then a else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [down]
  · have h : (j = k.castSucc) ↔ k.val + 1 = j.val + 1 := by
      simp [Fin.ext_iff, eq_comm]
    simp only [down, Fin.cases_succ, Fin.val_succ, h]

private lemma chain_formula {d : ℕ} (a t : ℝ) (i j : Fin (d + 1)) :
    chain a t i j = (t ^ 2) ^ (j.val - i.val) * edge d a t i.val j.val := by
  have hu : (∑ k, up a t i k) = if i.val = d then 0 else a * t ^ 2 := by
    refine Fin.lastCases (by simp [up]) (fun k => ?_) i
    have hk : k.val ≠ d := Nat.ne_of_lt k.isLt
    simp [up, hk, Finset.sum_ite_eq']
  have hd : (∑ k, down a i k) = if i.val = 0 then 0 else a := by
    refine Fin.cases (by simp [down]) (fun k => ?_) i
    simp [down, Finset.sum_ite_eq']
  rw [chain, hu, hd, up_formula, down_formula]
  simp only [Fin.ext_iff, edge]
  by_cases h : j.val = i.val + 1
  · rw [if_pos h, if_pos h, if_neg (by omega : i.val ≠ j.val + 1),
      if_neg (by omega : i.val ≠ j.val), show j.val - i.val = 1 by omega, pow_one]
    ring
  by_cases h' : i.val = j.val + 1
  · rw [if_neg h, if_pos h', if_neg (by omega : i.val ≠ j.val), if_neg h, if_pos h']
    simp [show j.val - i.val = 0 by omega]
  by_cases h'' : i.val = j.val
  · simp [h'']
  · simp [h, h', h'']

private def grade {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℕ :=
  (w 0).val + ∑ i : Fin n, ((w i.succ).val - (w i.castSucc).val)

private lemma height_le_grade {d n : ℕ} (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) (k : Fin (n + 1)) :
    (w k).val ≤ grade w := by
  induction n with
  | zero =>
    have : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst k
    simp [grade]
  | succ n ih =>
    let v : OMA.S_arxiv_2609_27836.Path (d + 1) n := fun i => w i.castSucc
    have hsplit : grade w = grade v + ((w (Fin.last (n + 1))).val -
        (w (Fin.last n).castSucc).val) := by
      unfold grade
      simp only [Fin.sum_univ_castSucc, Nat.add_assoc, Fin.succ_last, Fin.succ_castSucc, v]
      rfl
    rw [hsplit]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · have h := ih v (Fin.last n)
      change (w (Fin.last n).castSucc).val ≤ grade v at h
      omega
    · exact (ih v i).trans (Nat.le_add_right _ _)

private def Z (d : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin (d + 1), (t ^ 2) ^ j.val

private lemma Z_zero (d : ℕ) : Z d 0 = 1 := by
  rw [Z, Fin.sum_univ_succ]
  simp

private lemma Z_cont (d : ℕ) : Continuous (Z d) := by
  unfold Z
  fun_prop

private noncomputable def coeff {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : ℝ :=
  (∏ i : Fin n, edge d a t (w i.castSucc).val (w i.succ).val) / Z d t

private lemma path_factor {d n : ℕ} (a t : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    pathWeight (chain a t) (law d t) w = (t ^ 2) ^ grade w * coeff a t w := by
  simp only [pathWeight, chain_formula, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    law, grade, coeff, Z, pow_add]
  ring

private lemma edge_cont (d : ℕ) (a : ℝ) (i j : ℕ) :
    Continuous (fun t => edge d a t i j) := by
  unfold edge
  split_ifs <;> fun_prop

private lemma coeff_cont {d n : ℕ} (a : ℝ) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) :
    ContinuousAt (fun t => coeff a t w) 0 := by
  apply ContinuousAt.div
  · exact (continuous_finsetProd _ fun i _ => edge_cont d a _ _).continuousAt
  · exact (Z_cont d).continuousAt
  · simp [Z_zero]

private lemma coeff_nonneg {d n : ℕ} {a t : ℝ} (ha : 0 ≤ a)
    (ht : a + a * t ^ 2 ≤ 1) (w : OMA.S_arxiv_2609_27836.Path (d + 1) n) : 0 ≤ coeff a t w := by
  apply div_nonneg
  · apply Finset.prod_nonneg
    intro i _
    unfold edge
    split_ifs <;> linarith [mul_nonneg ha (sq_nonneg t)]
  · exact Finset.sum_nonneg fun _ _ => by positivity

private noncomputable def test {r n : ℕ} (a : ℝ) (L : ℕ) (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) : ℝ :=
  countTest r a L (occupation (fun i : Fin n => w i.castSucc))

private noncomputable def mean {r n : ℕ} (a : ℝ) (L : ℕ) (t : ℝ) : ℝ :=
  ∑ w : OMA.S_arxiv_2609_27836.Path (r + 2) n, pathWeight (chain a t) (law (r + 1) t) w * test a L w

private lemma grade_of_test {r n : ℕ} {a : ℝ} {L : ℕ} {w : OMA.S_arxiv_2609_27836.Path (r + 2) n}
    (h : test a L w ≠ 0) : r + 1 ≤ grade w := by
  have hcount : occupation (fun i : Fin n => w i.castSucc) (Fin.last (r + 1)) ≠ 0 := by
    intro he
    exact h (if_pos (Or.inl he))
  unfold occupation at hcount
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcount)
  have he := (Finset.mem_filter.mp hi).2
  simpa only [he, Fin.val_last] using height_le_grade w i.castSucc

private lemma mean_tendsto (r n : ℕ) (a : ℝ) (L : ℕ) :
    Tendsto (mean (r := r) (n := n) a L) (𝓝[>] 0) (𝓝 0) := by
  have hterm (w : OMA.S_arxiv_2609_27836.Path (r + 2) n) :
      Tendsto (fun t : ℝ => pathWeight (chain a t) (law (r + 1) t) w * test a L w)
        (𝓝[>] 0) (𝓝 0) := by
    by_cases h : test a L w = 0
    · simp [h]
    · have hg : grade w ≠ 0 := by have := grade_of_test h; omega
      have hc : ContinuousAt (fun t : ℝ => (t ^ 2) ^ grade w * coeff a t w * test a L w) 0 :=
        (((continuous_id.pow 2).pow (grade w)).continuousAt.mul (coeff_cont a w)).mul
          continuousAt_const
      simpa only [path_factor, zero_pow (show 2 ≠ 0 by decide), zero_pow hg, zero_mul] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
  unfold mean
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun w _ => hterm w)

private lemma row_eventually {a : ℝ} (ha : a < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ a + a * t ^ 2 ≤ 1 := by
  have hc : ContinuousAt (fun t : ℝ => a + a * t ^ 2) 0 := by fun_prop
  have hl : (fun t : ℝ => a + a * t ^ 2) 0 < 1 := by simpa using ha
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
    (hc.eventually_lt continuousAt_const hl).filter_mono nhdsWithin_le_nhds] with t hp ht
  exact ⟨hp, ht.le⟩

private lemma selected_lower {ι : Type} [Fintype ι] {r n L : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hn : 0 < n)
    (w : ι ↪ OMA.S_arxiv_2609_27836.Path (r + 2) n)
    (hg : ∀ i, grade (w i) = r + 1)
    (hb : b < (∑ i, coeff a 0 (w i) * test a L (w i) ^ 2) / (n : ℝ)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b <
      windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
        ((n : ℝ) * scale r t) := by
  let term (i : ι) (t : ℝ) := coeff a t (w i) * (test a L (w i) - mean (r := r) (n := n) a L t) ^ 2
  have htend (i : ι) :
      Tendsto (term i) (𝓝[>] 0) (𝓝 (coeff a 0 (w i) * test a L (w i) ^ 2)) := by
    simpa only [term, sub_zero] using
      ((coeff_cont a (w i)).tendsto.mono_left nhdsWithin_le_nhds).mul
        ((tendsto_const_nhds.sub (mean_tendsto r n a L)).pow 2)
  have hlim : Tendsto (fun t => (∑ i, term i t) / (n : ℝ)) (𝓝[>] 0)
      (𝓝 ((∑ i, coeff a 0 (w i) * test a L (w i) ^ 2) / (n : ℝ))) :=
    (tendsto_finsetSum _ (fun i _ => htend i)).div_const _
  filter_upwards [hlim.eventually_const_lt hb, row_eventually ha1] with t ht htrow
  have hs : 0 < scale r t := pow_pos (sq_pos_of_pos htrow.1) _
  have hnn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ht.trans_le ?_
  let f (v : OMA.S_arxiv_2609_27836.Path (r + 2) n) :=
    pathWeight (chain a t) (law (r + 1) t) v * (test a L v - mean (r := r) (n := n) a L t) ^ 2
  have hf (v : OMA.S_arxiv_2609_27836.Path (r + 2) n) : 0 ≤ f v := by
    unfold f
    rw [path_factor]
    exact mul_nonneg (mul_nonneg (by positivity) (coeff_nonneg ha.le htrow.2 v)) (sq_nonneg _)
  have heq (i : ι) : f (w i) = scale r t * term i t := by
    simp only [f, term, path_factor, hg, scale, mul_assoc]
  have hsub : (∑ i, f (w i)) ≤ ∑ v, f v := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hf v)
  simp only [heq, ← Finset.mul_sum] at hsub
  change _ ≤ (∑ v, f v) / _
  apply (le_div_iff₀ (mul_pos hnn hs)).2
  calc
    _ = scale r t * ∑ i, term i t := by field_simp [hnn.ne']
    _ ≤ _ := hsub

-- The shallow parameter records the total number of holds and how they split
-- between the uphill and downhill blocks.
private abbrev Split (L : ℕ) := Σ k : Fin L, Fin (k.val + 1)

private def Shape (L : ℕ) : ℕ → Type
  | 0 => Fin (L + 1)
  | r + 1 => Split L × Shape L r

private instance shapeFintype (L r : ℕ) : Fintype (Shape L r) := by
  induction r with
  | zero => change Fintype (Fin (L + 1)); infer_instance
  | succ r ih => change Fintype (Split L × Shape L r); infer_instance

private def ascent {L : ℕ} (u : Split L) : ℕ := u.2.val + 1

private def descent {L : ℕ} (u : Split L) : ℕ := u.1.val - u.2.val + 1

private lemma split_length {L : ℕ} (u : Split L) :
    ascent u + descent u = u.1.val + 2 := by
  have := u.2.isLt
  unfold ascent descent
  omega

private def ridge {L : ℕ} : (r h : ℕ) → Shape L r → List ℕ
  | 0, h, k => List.replicate (k.val + 1) (h + 1)
  | r + 1, h, c =>
    List.replicate (ascent c.1) (h + 1) ++ ridge r (h + 1) c.2 ++
      List.replicate (descent c.1) (h + 1)

private def visits {L : ℕ} : (r : ℕ) → Shape L r → Fin (r + 1) → ℕ
  | 0, k, _ => k.val + 1
  | r + 1, c, i => Fin.cases (c.1.1.val + 2) (visits r c.2) i

private lemma visits_bounds {L r : ℕ} (c : Shape L r) (i : Fin (r + 1)) :
    0 < visits r c i ∧ visits r c i ≤ L + 1 := by
  induction r with
  | zero =>
    change 0 < (c : Fin (L + 1)).val + 1 ∧ (c : Fin (L + 1)).val + 1 ≤ L + 1
    have := (c : Fin (L + 1)).isLt
    constructor <;> omega
  | succ r ih =>
    change Split L × Shape L r at c
    refine Fin.cases ?_ (fun j => ih c.2 j) i
    change 0 < c.1.1.val + 2 ∧ c.1.1.val + 2 ≤ L + 1
    have := c.1.1.isLt
    omega

private lemma ridge_length_le {L r : ℕ} (h : ℕ) (c : Shape L r) :
    (ridge r h c).length ≤ (r + 1) * (L + 1) := by
  induction r generalizing h with
  | zero =>
    change (List.replicate ((c : Fin (L + 1)).val + 1) (h + 1)).length ≤ _
    simpa using Nat.succ_le_of_lt (c : Fin (L + 1)).isLt
  | succ r ih =>
    change Split L × Shape L r at c
    have hc := (visits_bounds (r := r + 1) c 0).2
    change c.1.1.val + 2 ≤ L + 1 at hc
    simp only [ridge, List.length_append, List.length_replicate]
    rw [Nat.add_mul, one_mul]
    have := ih (h + 1) c.2
    have := split_length c.1
    omega

private lemma ridge_mem {L r h : ℕ} (c : Shape L r) {i : ℕ} (hi : i ∈ ridge r h c) :
    h < i ∧ i ≤ h + (r + 1) := by
  induction r generalizing h with
  | zero =>
    have hv := (List.mem_replicate.mp hi).2
    subst i
    omega
  | succ r ih =>
    change Split L × Shape L r at c
    simp only [ridge, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · have := (List.mem_replicate.mp hi).2
      omega
    · have := ih c.2 hi
      omega
    · have := (List.mem_replicate.mp hi).2
      omega

private lemma ridge_ne_nil {L r h : ℕ} (c : Shape L r) : ridge r h c ≠ [] := by
  cases r with
  | zero =>
    simp [ridge]
  | succ r =>
    simp [ridge, ascent]

private lemma ridge_count {L r h : ℕ} (c : Shape L r) (i : Fin (r + 1)) :
    (ridge r h c).count (h + 1 + i.val) = visits r c i := by
  induction r generalizing h with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simp [hi, ridge, visits]
  | succ r ih =>
    change Split L × Shape L r at c
    refine Fin.cases ?_ (fun j => ?_) i
    · have hz : (ridge r (h + 1) c.2).count (h + 1) = 0 :=
        List.count_eq_zero.mpr (fun hm => (Nat.lt_irrefl _ (ridge_mem c.2 hm).1))
      simpa [ridge, visits, List.count_append, List.count_replicate, hz] using split_length c.1
    · have hne : h + 1 ≠ h + 1 + j.succ.val := by simp
      simp only [ridge, visits, Fin.cases_succ, List.count_append, List.count_replicate,
        beq_iff_eq, if_neg hne, zero_add, add_zero]
      convert ih c.2 j using 2
      simp only [Fin.val_succ]
      omega

private noncomputable def blockTerm (a x : ℝ) (visits holds : ℕ) : ℝ :=
  a ^ 2 * (1 - a) ^ holds * (x ^ visits) ^ 2

private noncomputable def mountainTerm {L : ℕ} (a : ℝ) : (r : ℕ) → Shape L r → ℝ
  | 0, k => blockTerm a (deepest a) (k.val + 1) k.val
  | r + 1, c =>
    blockTerm a (shallow a (upperBound r)) (c.1.1.val + 2) c.1.1.val * mountainTerm a r c.2

private lemma blockTerm_factor (a x : ℝ) (v k : ℕ) :
    blockTerm a x (k + v) k = a ^ 2 * (x ^ 2) ^ v * ((1 - a) * x ^ 2) ^ k := by
  simp only [blockTerm, pow_add, mul_pow, ← pow_mul, Nat.mul_comm k 2, Nat.mul_comm v 2]
  ring

private lemma mountain_sum (r L : ℕ) (a : ℝ) :
    (∑ c : Shape L r, mountainTerm a r c) = excursionMass a L r := by
  induction r with
  | zero =>
    change (∑ k : Fin (L + 1), blockTerm a (deepest a) (k.val + 1) k.val) = _
    simp only [blockTerm_factor, pow_one, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      excursionMass, oneBlock, geom, mul_assoc]
  | succ r ih =>
    let x := shallow a (upperBound r)
    change (∑ c : Split L × Shape L r,
      blockTerm a x (c.1.1.val + 2) c.1.1.val * mountainTerm a r c.2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_sigma]
    simp only [blockTerm_factor, ← pow_mul, show 2 * 2 = 4 by decide, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change _ = a ^ 2 * twoBlocks (1 - a) x L
    rw [twoBlocks]
    simp only [geomLinear, x, mul_assoc, mul_left_comm ((_: ℝ) + 1), ← Finset.mul_sum]
    exact congrArg (fun z : ℝ => a ^ 2 * (x ^ 4 * z))
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) * ((1 - a) * x ^ 2) ^ k) L)

private lemma placement_limit (B : ℕ) (M : ℝ) :
    Tendsto (fun n : ℕ => ((n - B : ℕ) : ℝ) * M / (n : ℝ)) atTop (𝓝 M) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (1 - (B : ℝ) * (n : ℝ)⁻¹) * M) atTop (𝓝 M) := by
    simpa only [mul_zero, sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (B : ℝ))).mul hi)).mul_const M
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 B)] with n hn
  have hle : B ≤ n := (le_max_right 1 B).trans hn
  have hn0 : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (le_max_left 1 B).trans hn; omega)
  rw [Nat.cast_sub hle]
  field_simp [hn0]

private lemma leading_replicate (b u v : ℕ) {l : List ℕ}
    (hne : l ≠ []) (hl : b ∉ l) :
    (List.replicate u b ++ l ++ List.replicate v b).takeWhile (· == b) = List.replicate u b := by
  have ht : l.takeWhile (· == b) = [] :=
    List.takeWhile_eq_nil_iff.mpr (fun _ he => hl (beq_iff_eq.mp he ▸ List.getElem_mem _))
  rw [List.append_assoc, List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  have hz : 0 ≠ l.length := fun he => hne (List.length_eq_zero_iff.mp he.symm)
  simp only [List.takeWhile_append, ht, List.length_nil, if_neg hz, List.append_nil]

private lemma padding_inj {b u u' v v' : ℕ} {l l' : List ℕ}
    (hn : l ≠ []) (hn' : l' ≠ []) (hl : b ∉ l) (hl' : b ∉ l')
    (he : List.replicate u b ++ l ++ List.replicate v b =
        List.replicate u' b ++ l' ++ List.replicate v' b) :
    u = u' ∧ v = v' ∧ l = l' := by
  have hp := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) he
  simp only [leading_replicate b _ _ hn hl, leading_replicate b _ _ hn' hl',
    List.length_replicate] at hp
  have hr := congrArg List.reverse he
  simp only [List.reverse_append, List.reverse_replicate, ← List.append_assoc] at hr
  have hnr : l.reverse ≠ [] := by simpa using hn
  have hnr' : l'.reverse ≠ [] := by simpa using hn'
  have hlr : b ∉ l.reverse := by simpa using hl
  have hlr' : b ∉ l'.reverse := by simpa using hl'
  have hq := congrArg (fun w : List ℕ => (w.takeWhile (· == b)).length) hr
  simp only [leading_replicate b _ _ hnr hlr, leading_replicate b _ _ hnr' hlr',
    List.length_replicate] at hq
  subst u'
  subst v'
  exact ⟨rfl, rfl, List.append_cancel_left (List.append_cancel_right he)⟩

private lemma ridge_inj {L r h : ℕ} :
    Function.Injective (ridge (L := L) r h) := by
  induction r generalizing h with
  | zero =>
    intro c c' hc
    apply Fin.ext
    have := congrArg List.length hc
    simp only [ridge, List.length_replicate] at this
    omega
  | succ r ih =>
    intro c c' hc
    change Split L × Shape L r at c c'
    obtain ⟨hu, hv, hl⟩ := padding_inj (ridge_ne_nil c.2) (ridge_ne_nil c'.2)
      (fun hm => Nat.lt_irrefl _ (ridge_mem c.2 hm).1)
      (fun hm => Nat.lt_irrefl _ (ridge_mem c'.2 hm).1) hc
    have hsplit : c.1 = c'.1 := by
      have hk : c.1.1 = c'.1.1 := by
        apply Fin.ext
        have h₁ := split_length c.1
        have h₂ := split_length c'.1
        omega
      obtain ⟨⟨k, j⟩, _⟩ := c
      obtain ⟨⟨k', j'⟩, _⟩ := c'
      dsimp at hk hu ⊢
      subst k'
      congr 1
      apply Fin.ext
      change j.val + 1 = j'.val + 1 at hu
      omega
    exact Prod.ext hsplit (ih hl)

private def padding {L r n : ℕ} (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) : ℕ :=
  n - (p.val + 1 + (ridge r 0 c).length)

private def windowWord {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) : List ℕ :=
  List.replicate (p.val + 1) 0 ++ ridge r 0 c ++ List.replicate (padding p c) 0

private lemma windowWord_length {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (windowWord p c).length = n := by
  have hp := p.isLt
  have hl := ridge_length_le 0 c
  simp only [windowWord, List.length_append, List.length_replicate, padding]
  omega

private lemma word_bound {L r n : ℕ} (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r)
    {i : ℕ} (hi : i ∈ windowWord p c ++ [0]) : i < r + 2 := by
  simp only [windowWord, List.mem_append, List.mem_singleton] at hi
  rcases hi with ((hi | hi) | hi) | hi
  · have := (List.mem_replicate.mp hi).2
    omega
  · have := (ridge_mem c hi).2
    omega
  · have := (List.mem_replicate.mp hi).2
    omega
  · omega

private def mountainPath {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    OMA.S_arxiv_2609_27836.Path (r + 2) n := fun i =>
  have h : i.val < (windowWord p c ++ [0]).length := by simpa [windowWord_length] using i.isLt
  ⟨(windowWord p c ++ [0])[i.val], word_bound p c (List.getElem_mem h)⟩

private lemma mountainPath_word {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    List.ofFn (fun i => (mountainPath p c i).val) = windowWord p c ++ [0] := by
  apply List.ext_getElem
  · simp [windowWord_length]
  · intro i hi _
    rw [List.getElem_ofFn]
    rfl

private lemma mountainPath_window {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    List.ofFn (fun i : Fin n => (mountainPath p c i.castSucc).val) = windowWord p c := by
  apply List.ext_getElem (by simp [windowWord_length])
  intro i hi hj
  rw [List.getElem_ofFn]
  exact List.getElem_append_left hj

private def mountainEmbed (L r n : ℕ) :
    (Fin (n - (r + 1) * (L + 1)) × Shape L r) ↪ OMA.S_arxiv_2609_27836.Path (r + 2) n where
  toFun x := mountainPath x.1 x.2
  inj' := by
    intro x y he
    have hw := congrArg (fun v : OMA.S_arxiv_2609_27836.Path (r + 2) n =>
      List.ofFn (fun i : Fin n => (v i.castSucc).val)) he
    simp only [mountainPath_window, windowWord] at hw
    obtain ⟨hp, _, hr⟩ := padding_inj (ridge_ne_nil x.2) (ridge_ne_nil y.2)
      (fun hm => Nat.lt_irrefl _ (ridge_mem x.2 hm).1)
      (fun hm => Nat.lt_irrefl _ (ridge_mem y.2 hm).1) hw
    exact Prod.ext (Fin.ext (by omega)) (ridge_inj hr)

-- Evaluate consecutive edges with values in any commutative monoid.
private def edgeRun {M : Type} [Monoid M] (f : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | i, j :: l => f i j * edgeRun f j l

private lemma edgeRun_append_at {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (i j : ℕ) (l t : List ℕ) :
    edgeRun f i (l ++ j :: t) = edgeRun f i (l ++ [j]) * edgeRun f j t := by
  induction l generalizing i with
  | nil => simp [edgeRun]
  | cons k l ih => simp [edgeRun, ih, mul_assoc]

private lemma edgeRun_repeat {M : Type} [Monoid M] (f : ℕ → ℕ → M)
    (j : ℕ) (k : ℕ) (l : List ℕ) :
    edgeRun f j (List.replicate k j ++ l) = f j j ^ k * edgeRun f j l := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, edgeRun, ih, pow_succ', mul_assoc]

private lemma edgeRun_ofFn {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    {n : ℕ} (v : Fin (n + 1) → ℕ) :
    edgeRun f (v 0) (List.ofFn fun i : Fin n => v i.succ) =
      ∏ i : Fin n, f (v i.castSucc) (v i.succ) := by
  induction n with
  | zero => simp [edgeRun]
  | succ n ih =>
    rw [List.ofFn_succ, edgeRun, Fin.prod_univ_succ]
    rw [ih (fun i => v i.succ)]
    simp only [Fin.succ_castSucc]
    rfl

private def holds {L : ℕ} : (r : ℕ) → Shape L r → ℕ
  | 0, k => k.val
  | r + 1, c => c.1.1.val + holds r c.2

private lemma edgeRun_ridge {M : Type} [CommMonoid M] (f : ℕ → ℕ → M) (U D S : M)
    (hu : ∀ i, f i (i + 1) = U) (hd : ∀ i, f (i + 1) i = D)
    (hs : ∀ i, f (i + 1) (i + 1) = S) {L r h : ℕ} (c : Shape L r) :
    edgeRun f h (ridge r h c ++ [h]) = (U * D) ^ (r + 1) * S ^ holds r c := by
  induction r generalizing h with
  | zero =>
    simp [ridge, holds, List.replicate_succ, edgeRun, edgeRun_repeat, hu, hd, hs,
      mul_comm, mul_assoc]
  | succ r ih =>
    change Split L × Shape L r at c
    let j := h + 1
    let u := c.1.2.val
    let v := c.1.1.val - c.1.2.val
    have huv : u + v = c.1.1.val := Nat.add_sub_of_le (Nat.le_of_lt_succ c.1.2.isLt)
    change edgeRun f h ((List.replicate (u + 1) j ++ ridge r j c.2 ++
      List.replicate (v + 1) j) ++ [h]) = _
    simp only [List.replicate_succ, List.cons_append, List.append_assoc]
    rw [edgeRun, edgeRun_repeat, edgeRun_append_at, ih, edgeRun_repeat]
    simp only [j, hu, hd, hs, edgeRun, mul_one, holds, pow_succ (U * D), ← huv, pow_add]
    ac_rfl

private lemma mountainPath_cons {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (mountainPath p c 0).val = 0 ∧
    List.ofFn (fun i : Fin n => (mountainPath p c i.succ).val) =
      List.replicate p.val 0 ++ (ridge r 0 c ++ 0 :: List.replicate (padding p c) 0) := by
  apply List.cons.inj
  rw [← List.ofFn_succ (f := fun i : Fin (n + 1) => (mountainPath p c i).val),
    mountainPath_word]
  have hp : List.replicate (padding p c) 0 ++ [0] = 0 :: List.replicate (padding p c) 0 := by
    change List.replicate (padding p c) 0 ++ List.replicate 1 0 = _
    rw [← List.replicate_add, List.replicate_succ]
  simp only [windowWord, List.replicate_succ (n := p.val), List.cons_append, List.append_assoc, hp]

private lemma mountainPath_edges {M : Type} [CommMonoid M] (f : ℕ → ℕ → M)
    (hzero : f 0 0 = 1) {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    (∏ i : Fin n, f (mountainPath p c i.castSucc).val (mountainPath p c i.succ).val) =
      edgeRun f 0 (ridge r 0 c ++ [0]) := by
  obtain ⟨hhead, htail⟩ := mountainPath_cons p c
  rw [← edgeRun_ofFn f (fun i => (mountainPath p c i).val)]
  rw [hhead, htail, edgeRun_repeat, edgeRun_append_at]
  have hz : edgeRun f 0 (List.replicate (padding p c) 0) = 1 := by
    calc
      _ = edgeRun f 0 (List.replicate (padding p c) 0 ++ []) := by rw [List.append_nil]
      _ = _ := by rw [edgeRun_repeat, hzero, one_pow, one_mul, edgeRun]
  simp [hzero, hz]

private lemma grade_mountain {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    grade (mountainPath p c) = r + 1 := by
  let f (i j : ℕ) : Multiplicative ℕ := Multiplicative.ofAdd (j - i)
  have he := (mountainPath_edges f rfl p c).trans
    (edgeRun_ridge f (Multiplicative.ofAdd 1) 1 1
      (by intro i; exact congrArg Multiplicative.ofAdd (by omega : i + 1 - i = 1))
      (by intro i; exact congrArg Multiplicative.ofAdd (by omega : i - (i + 1) = 0))
      (by intro i; exact congrArg Multiplicative.ofAdd (Nat.sub_self (i + 1))) c)
  have hsum (s : Finset (Fin n)) :
      (∏ i ∈ s, f (mountainPath p c i.castSucc).val (mountainPath p c i.succ).val) =
        Multiplicative.ofAdd (∑ i ∈ s,
          ((mountainPath p c i.succ).val - (mountainPath p c i.castSucc).val)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]; rfl
  rw [hsum] at he
  rw [grade, (mountainPath_cons p c).1, zero_add]
  simpa using congrArg Multiplicative.toAdd he

private lemma coeff_mountain {L r n : ℕ} (a : ℝ)
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    coeff a 0 (mountainPath p c) = (a * a) ^ (r + 1) * (1 - a) ^ holds r c := by
  have h := (mountainPath_edges (edge (r + 1) a 0) (by simp [edge]) p c).trans
    (edgeRun_ridge (edge (r + 1) a 0) a a (1 - a)
      (by intro i; simp [edge])
      (by intro i; simp [edge, show i ≠ i + 1 + 1 by omega])
      (by intro i; simp [edge]) c)
  simpa only [coeff, Z_zero, div_one] using h

private lemma count_ofFn_nat {n : ℕ} (f : Fin n → ℕ) (j : ℕ) :
    (List.ofFn f).count j = ∑ i, if f i = j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [beq_iff_eq, add_comm]

private lemma occupation_mountain {L r n : ℕ}
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) (i : Fin (r + 1)) :
    occupation (fun j : Fin n => mountainPath p c j.castSucc) i.succ = visits r c i := by
  rw [occupation, Finset.card_filter]
  simp only [Fin.ext_iff]
  rw [← count_ofFn_nat, mountainPath_window]
  have hi : 0 ≠ i.val + 1 := by omega
  simpa only [windowWord, List.count_append, List.count_replicate,
    beq_iff_eq, if_neg hi, zero_add, add_zero, Fin.val_succ, zero_add, Nat.add_comm 1 i.val]
    using ridge_count (h := 0) c i

private noncomputable def shapeTest {L : ℕ} (a : ℝ) : (r : ℕ) → Shape L r → ℝ
  | 0, k => deepest a ^ (k.val + 1)
  | r + 1, c => shallow a (upperBound r) ^ (c.1.1.val + 2) * shapeTest a r c.2

private lemma shapeTest_product {L r : ℕ} (a : ℝ) (c : Shape L r) :
    deepest a ^ visits r c (Fin.last r) *
      ∏ i : Fin r, shallow a (upperBound (r - 1 - i.val)) ^ visits r c i.castSucc =
      shapeTest a r c := by
  induction r with
  | zero => simp [visits, shapeTest]
  | succ r ih =>
    change Split L × Shape L r at c
    have hlast : visits (r + 1) c (Fin.last (r + 1)) = visits r c.2 (Fin.last r) := by
      rw [← Fin.succ_last]
      rfl
    have hzero : visits (r + 1) c (0 : Fin (r + 1)).castSucc = c.1.1.val + 2 := rfl
    have hsucc (i : Fin r) : visits (r + 1) c i.succ.castSucc = visits r c.2 i.castSucc := by
      rw [← Fin.succ_castSucc]
      rfl
    rw [hlast, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, hzero, Fin.val_succ, hsucc, shapeTest]
    have hidx (i : Fin r) : r - (i.val + 1) = r - 1 - i.val := by omega
    simp_rw [hidx]
    rw [← ih]
    ring

private lemma test_mountain {L r n : ℕ} (a : ℝ)
    (p : Fin (n - (r + 1) * (L + 1))) (c : Shape L r) :
    test a L (mountainPath p c) = shapeTest a r c := by
  unfold test countTest
  simp only [← Fin.succ_last r, occupation_mountain]
  have hno : ¬ (visits r c (Fin.last r) = 0 ∨ ∃ i : Fin (r + 1), L + 1 < visits r c i) := by
    rintro (hz | ⟨i, hi⟩)
    · exact (visits_bounds c (Fin.last r)).1.ne' hz
    · exact ((visits_bounds c i).2.not_gt hi)
  simp only [if_neg hno, ← Fin.succ_castSucc, occupation_mountain]
  exact shapeTest_product a c

private lemma mountainTerm_eq {L r : ℕ} (a : ℝ) (c : Shape L r) :
    (a * a) ^ (r + 1) * (1 - a) ^ holds r c * shapeTest a r c ^ 2 = mountainTerm a r c := by
  induction r with
  | zero => simp [mountainTerm, blockTerm, shapeTest, holds, pow_two]
  | succ r ih =>
    change Split L × Shape L r at c
    change _ = blockTerm a (shallow a (upperBound r)) (c.1.1.val + 2) c.1.1.val *
      mountainTerm a r c.2
    rw [← ih]
    simp only [shapeTest, holds, blockTerm, pow_add, pow_one, mul_pow]
    ring

private lemma window_lower (r : ℕ) (a : ℝ) (L : ℕ) (ha : 0 < a) (ha1 : a < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ t : ℝ in 𝓝[>] 0,
      excursionMass a L r - δ <
        windowVariance n (chain a t) (law (r + 1) t) (countTest r a L) /
          ((n : ℝ) * scale r t) := by
  have he := (placement_limit ((r + 1) * (L + 1)) (excursionMass a L r)).eventually_const_lt
    (sub_lt_self _ hδ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), he] with n hn hmass
  apply selected_lower ha ha1 hn (mountainEmbed L r n)
  · intro i
    exact grade_mountain i.1 i.2
  · change excursionMass a L r - δ <
      (∑ i : Fin (n - (r + 1) * (L + 1)) × Shape L r,
        coeff a 0 (mountainPath i.1 i.2) * test a L (mountainPath i.1 i.2) ^ 2) / (n : ℝ)
    simpa only [Fintype.sum_prod_type, coeff_mountain, test_mountain, mountainTerm_eq,
      mountain_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using hmass

/-- Complete mountains placed strictly before the endpoint supply the required variance. -/
theorem target : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H1 := by
  intro r a L ha ha1 δ hδ
  filter_upwards [window_lower r a L ha ha1 δ hδ] with n hn
  filter_upwards [hn] with t ht
  convert ht using 2 <;> try rfl
  -- Both recursive mass definitions have the same base case and recurrence.
  clear ht hn
  induction r with
  | zero => rfl
  | succ r ih =>
    exact congrArg (fun m => a ^ 2 * twoBlocks (1 - a) (shallow a (upperBound r)) L * m) ih

end OMA.KUpH1

theorem OMA.solution : OMA.R_arxiv_2609_27836_R1_H1_R1_H2_R1.H1 := OMA.KUpH1.target
