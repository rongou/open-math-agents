import OMAStatements.S_mo_462864
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_462864 Filter Topology

namespace OMA.P_mo_462864

variable {X Y W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem weakMap (R : X →L[ℝ] Y) {x : ℕ → X} (h : IsWeaklyNull x) :
    IsWeaklyNull (fun k => R (x k)) := fun f => h (f.comp R)

theorem hierarchy (C : (ℕ → Y) → Prop) (T : X →L[ℝ] Y) :
    (HasTreeProp C T → HasArrayProp C T) ∧ (HasArrayProp C T → HasSeqProp C T) := by
  constructor
  · intro h x hx
    let t : List ℕ → X := fun l => x (l.length - 1) (l.getLastD 0)
    have ht : IsWeaklyNullTree t := by
      intro l hl f
      simpa [t, Nat.add_comm, Function.comp_def] using (hx l.length f).comp (tendsto_add_atTop_nat (nextBound l))
    obtain ⟨n, hn, hc⟩ := h t ht
    have hp : ∀ k, (prefixSeq n k).length = k + 1 ∧ (prefixSeq n k).getLastD 0 = n k := by
      intro k
      induction k with
      | zero => simp [prefixSeq]
      | succ k ih => simp [prefixSeq, ih.1]
    exact ⟨n, hn, by simpa only [ArrayDiagonal, TreeBranch, t, (hp _).1, Nat.add_sub_cancel, (hp _).2] using hc⟩
  · intro h x hx
    exact h (fun _ => x) (fun _ => hx)

theorem ideal (R : W →L[ℝ] X) (T : X →L[ℝ] Y) (S : Y →L[ℝ] Z)
    (CY : (ℕ → Y) → Prop) (CZ : (ℕ → Z) → Prop)
    (h : ∀ y, CY y → CZ (fun k => S (y k))) :
    (HasSeqProp CY T → HasSeqProp CZ ((S.comp T).comp R)) ∧
    (HasArrayProp CY T → HasArrayProp CZ ((S.comp T).comp R)) ∧
    (HasTreeProp CY T → HasTreeProp CZ ((S.comp T).comp R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H x hx
    obtain ⟨n, hn, hc⟩ := H _ (weakMap R hx)
    exact ⟨n, hn, h _ hc⟩
  · intro H x hx
    obtain ⟨n, hn, hc⟩ := H (fun i j => R (x i j)) (fun i => weakMap R (hx i))
    exact ⟨n, hn, h _ hc⟩
  · intro H x hx
    obtain ⟨n, hn, hc⟩ := H (fun l => R (x l)) (fun l hl => weakMap R (hx l hl))
    exact ⟨n, hn, h _ hc⟩

theorem badSub (T : X →L[ℝ] Y) (h : ¬ IsCompletelyContinuous T) :
    ∃ x : ℕ → X, IsWeaklyNull x ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ ‖T (x k)‖ := by
  classical
  unfold IsCompletelyContinuous at h
  push_neg at h
  obtain ⟨x, hx, ht⟩ := h
  unfold IsNormNull at ht
  rw [tendsto_order] at ht
  push_neg at ht
  have hlow : ∀ b < (0 : ℝ), ∀ᶠ k : ℕ in atTop, b < ‖T (x k)‖ :=
    fun b hb => Eventually.of_forall fun k => hb.trans_le (norm_nonneg _)
  obtain ⟨ε, he, hε⟩ := ht hlow
  obtain ⟨n, hn, hn'⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.1 hε)
  exact ⟨fun k => x (n k), fun f => (hx f).comp hn.tendsto_atTop, ε, he, hn'⟩

theorem seqCC (T : X →L[ℝ] Y) (h : HasSeqProp IsNormNull T) :
    IsCompletelyContinuous T := by
  by_contra H
  obtain ⟨x, hx, ε, he, hb⟩ := badSub T H
  obtain ⟨n, _, hn⟩ := h x hx
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hn).2 ε he).exists
  exact (not_lt_of_ge (hb (n k))) hk

theorem lastBound (l : List ℕ) (hl : l.Pairwise (· < ·)) (a : ℕ) (ha : a ∈ l) :
    a < nextBound l := by
  have hl' : l.Pairwise (· ≤ ·) := hl.imp Nat.le_of_lt
  have hle := hl'.rel_getLast ha
  simp [nextBound, List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_mem ha)]
  omega

theorem treeCC (T : X →L[ℝ] Y) (h : IsCompletelyContinuous T) :
    HasTreeProp IsNormNull T := by
  classical
  intro x hx
  let ε : ℕ → ℝ := fun k => (1/2)^k
  have he (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hex (l : List ℕ) (k : ℕ) :
      ∃ j : ℕ, l.Pairwise (· < ·) → ‖T (x (l ++ [nextBound l + j]))‖ < ε k := by
    by_cases hl : l.Pairwise (· < ·)
    · obtain ⟨j, hj⟩ := ((tendsto_order.1 (h _ (hx l hl))).2 _ (he k)).exists
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun H => False.elim (hl H)⟩
  choose v hv using hex
  let p : ℕ → List ℕ := fun k => Nat.rec [] (fun i l => l ++ [nextBound l + v l i]) k
  let n : ℕ → ℕ := fun k => nextBound (p k) + v (p k) k
  have ps (k : ℕ) : p (k+1) = p k ++ [n k] := rfl
  have pw : ∀ k, (p k).Pairwise (· < ·) := by
    intro k
    induction k with
    | zero => simp [p]
    | succ k ih =>
      rw [ps, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst b
      exact (lastBound _ ih _ ha).trans_le (Nat.le_add_right _ _)
  have pref : ∀ k, prefixSeq n k = p (k+1) := by
    intro k
    induction k with
    | zero => rw [prefixSeq, ps]; rfl
    | succ k ih => rw [prefixSeq, ih, ps]
  refine ⟨n, strictMono_nat_of_lt_succ (fun k => ?_), ?_⟩
  · have hb : n k ∈ p (k+1) := by simp [ps]
    exact (lastBound (p (k+1)) (pw (k+1)) _ hb).trans_le (show nextBound (p (k+1)) ≤ n (k+1) from Nat.le_add_right _ _)
  · apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) : Tendsto ε atTop (nhds 0))
    intro k
    rw [TreeBranch, pref, ps]
    exact (hv (p k) k (pw k)).le

theorem nullBound {y : ℕ → Y} (h : IsNormNull y) : IsNormBounded y := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ h).exists_norm_le
  exact ⟨M, fun k => by simpa using hM _ (Set.mem_range_self k)⟩

theorem seqBound (T : X →L[ℝ] Y) : HasSeqProp IsNormBounded T := by
  intro x hx
  have hy := weakMap T hx
  let g := fun k => NormedSpace.inclusionInDoubleDual ℝ Y (T (x k))
  obtain ⟨M, hM⟩ := banach_steinhaus (g := g) (fun f => by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hy f)).exists_norm_le
    exact ⟨B, fun k => hB _ (Set.mem_range_self k)⟩)
  exact ⟨id, strictMono_id, M, fun k => by
    change ‖T (x k)‖ ≤ M
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map (T (x k))]
    exact hM k⟩

theorem arrayBoundCC (T : X →L[ℝ] Y) (h : HasArrayProp IsNormBounded T) :
    IsCompletelyContinuous T := by
  by_contra H
  obtain ⟨x, hx, ε, he, hb⟩ := badSub T H
  let a : ℕ → ℕ → X := fun i j => ((i : ℝ) / ε) • x j
  have ha : IsWeaklyNullArray a := by
    intro i f
    simpa [a, map_smul, smul_eq_mul] using (hx f).const_mul ((i : ℝ) / ε)
  obtain ⟨n, hn, M, hM⟩ := h a ha
  obtain ⟨i, hi⟩ := exists_nat_gt M
  have hh := hM i
  simp only [ArrayDiagonal, a, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) he.le)] at hh
  have hl := mul_le_mul_of_nonneg_left (hb (n i)) (div_nonneg (Nat.cast_nonneg i) he.le)
  rw [div_mul_cancel₀ _ he.ne'] at hl
  exact (not_le_of_gt hi) (hl.trans hh)

theorem l2not : ¬ IsCompletelyContinuous (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ => ℝ) 2)) := by
  let x : ℕ → lp (fun _ : ℕ => ℝ) 2 := fun k => lp.single 2 k 1
  have hx : IsWeaklyNull x := by
    intro f
    let v := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ => ℝ) 2)).symm f
    have hs := (lp.summable_inner (𝕜 := ℝ) v v).tendsto_atTop_zero
    have ht : Tendsto (fun k => v k) atTop (nhds 0) := by
      apply Metric.tendsto_nhds.2
      intro ε he
      filter_upwards [(tendsto_order.1 hs).2 (ε^2) (by positivity)] with k hk
      simp [RCLike.inner_apply, pow_two] at hk
      rw [Real.dist_eq, sub_zero]
      exact abs_lt_of_sq_lt_sq (by simpa only [pow_two] using hk) he.le
    convert ht using 1
    ext k
    rw [← InnerProductSpace.toDual_symm_apply, show x k = lp.single 2 k 1 from rfl, lp.inner_single_right]
    simp [v, RCLike.inner_apply]
  intro h
  obtain ⟨k, hk⟩ := ((tendsto_order.1 (h x hx)).2 1 (by norm_num)).exists
  norm_num [x, lp.norm_single (by norm_num : (0 : ENNReal) < 2)] at hk

end OMA.P_mo_462864

open OMA.P_mo_462864

theorem OMA.solution : type_of% @OMA.S_mo_462864.main := by
  refine ⟨fun X Y _ _ _ _ C T => hierarchy C T, fun W X Y Z _ _ _ _ _ _ _ _ R T S CY CZ => ideal R T S CY CZ, ?_, ?_, ?_⟩
  · intro X Y _ _ _ _ T
    have hh := hierarchy IsNormNull T
    have hs (h : IsCompletelyContinuous T) : HasSeqProp IsNormNull T := hh.2 (hh.1 (treeCC T h))
    exact ⟨⟨hs, seqCC T⟩, ⟨fun h => hh.1 (treeCC T (seqCC T h)), hh.2⟩,
      ⟨fun h => treeCC T (seqCC T (hh.2 h)), hh.1⟩⟩
  · intro X Y _ _ _ _ _ T
    have hh := hierarchy IsNormBounded T
    have ht (h : IsCompletelyContinuous T) : HasTreeProp IsNormBounded T := by
      intro x hx
      obtain ⟨n, hn, h'⟩ := treeCC T h x hx
      exact ⟨n, hn, nullBound h'⟩
    exact ⟨seqBound T, ⟨arrayBoundCC T, fun h => hh.1 (ht h)⟩,
      ⟨fun h => arrayBoundCC T (hh.1 h), ht⟩⟩
  · exact ⟨seqBound _, fun h => l2not (arrayBoundCC _ h), l2not⟩
