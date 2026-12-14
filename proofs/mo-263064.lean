import OMAStatements.S_mo_263064

namespace OMA_mo_263064_proof

open OMA.S_mo_263064

private lemma cast_transition {R : Type} [Ring R] (T : ModuleTower R)
    {m m' : ℕ} (hm : m = m') (x : T.obj (m + 1)) :
    cast (congrArg T.obj hm) (T.transition m x) =
      T.transition m' (cast (congrArg T.obj (congrArg (· + 1) hm)) x) := by
  subst hm
  rfl

private lemma transition_iterMap {R : Type} [Ring R] (T : ModuleTower R) (n : ℕ) :
    ∀ (k : ℕ) (x : T.obj (n + 1 + k)),
      T.transition n (iterMap T (n + 1) k x) =
        iterMap T n (k + 1) (cast (congrArg T.obj (by omega)) x)
  | 0, x => rfl
  | k + 1, x => by
    change T.transition n (iterMap T (n + 1) k (T.transition (n + 1 + k) x)) =
      iterMap T n (k + 1) (T.transition (n + (k + 1)) (cast (congrArg T.obj (by omega)) x))
    rw [transition_iterMap T n k (T.transition (n + 1 + k) x)]
    congr 1
    exact cast_transition T (by omega : n + 1 + k = n + (k + 1)) x

private lemma cast_apply_fn {R : Type} [Ring R] (T : ModuleTower R)
    (y : ∀ n, T.obj n) {m m' : ℕ} (hm : m = m') :
    cast (congrArg T.obj hm) (y m) = y m' := by
  subst hm
  rfl

end OMA_mo_263064_proof

theorem OMA.solution : type_of% @OMA.S_mo_263064.main := by
  intro R _ T
  open OMA.S_mo_263064 in
  open OMA_mo_263064_proof in
  refine ⟨?_, ?_⟩
  · intro x
    simp only [LinearMap.mem_ker, telescopeDiff, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h n
      have hn : x n - T.transition n (x (n + 1)) = 0 := congrFun h n
      exact (sub_eq_zero.mp hn).symm
    · intro h
      funext n
      exact sub_eq_zero.mpr (h n).symm
  · intro hML y
    open Classical in
    let N0 : ℕ → ℕ := fun n => Classical.choose (hML n)
    have hN0 : ∀ n k, N0 n ≤ k →
        LinearMap.range (iterMap T n k) = LinearMap.range (iterMap T n (N0 n)) :=
      fun n => Classical.choose_spec (hML n)
    let M : ℕ → ℕ := Nat.rec (max 1 (N0 0)) (fun n prev => max (prev + 1) (n + 2 + N0 (n + 1)))
    have hM_gt : ∀ n, n < M n := by
      intro n
      induction n with
      | zero => exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (N0 0))
      | succ n _ =>
        change n + 1 < max (M n + 1) (n + 2 + N0 (n + 1))
        exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    have hM_mono : ∀ n, M n ≤ M (n + 1) := by
      intro n
      change M n ≤ max (M n + 1) (n + 2 + N0 (n + 1))
      exact le_trans (Nat.le_succ _) (le_max_left _ _)
    have hM_ge_N0 : ∀ n, N0 n ≤ M n - n := by
      intro n
      cases n with
      | zero =>
        change N0 0 ≤ max 1 (N0 0) - 0
        omega
      | succ n =>
        change N0 (n + 1) ≤ max (M n + 1) (n + 2 + N0 (n + 1)) - (n + 1)
        have h : n + 2 + N0 (n + 1) ≤ max (M n + 1) (n + 2 + N0 (n + 1)) := le_max_right _ _
        omega
    let B : ∀ n, Submodule R (T.obj n) := fun n => LinearMap.range (iterMap T n (M n - n))
    have hB_eq : ∀ n k, M n - n ≤ k → LinearMap.range (iterMap T n k) = B n := by
      intro n k hk
      have h1 := hN0 n k (le_trans (hM_ge_N0 n) hk)
      have h2 := hN0 n (M n - n) (hM_ge_N0 n)
      exact h1.trans h2.symm
    have hB_surj : ∀ n (b : T.obj n), b ∈ B n →
        ∃ b' : T.obj (n + 1), b' ∈ B (n + 1) ∧ T.transition n b' = b := by
      intro n b hb
      have hk : M n - n ≤ (M (n + 1) - (n + 1)) + 1 := by
        have h1 := hM_gt n
        have h2 := hM_gt (n + 1)
        have h3 := hM_mono n
        omega
      rw [← hB_eq n ((M (n + 1) - (n + 1)) + 1) hk] at hb
      obtain ⟨z, rfl⟩ := hb
      let z' : T.obj (n + 1 + (M (n + 1) - (n + 1))) :=
        cast (congrArg T.obj (by omega)) z
      refine ⟨iterMap T (n + 1) (M (n + 1) - (n + 1)) z', ⟨z', rfl⟩, ?_⟩
      rw [transition_iterMap]
      congr 1
      exact cast_cast (congrArg T.obj (by omega)) (congrArg T.obj (by omega)) z
    let w : ∀ n, T.obj n := fun n =>
      ∑ j ∈ Finset.range (M n - n), iterMap T n j (y (n + j))
    let y' : ∀ n, T.obj n := fun n =>
      y n - (w n - T.transition n (w (n + 1)))
    have hy'_mem : ∀ n, y' n ∈ B n := by
      intro n
      have hgt : n < M n := hM_gt n
      have hgt1 : n + 1 < M (n + 1) := hM_gt (n + 1)
      have hmo : M n ≤ M (n + 1) := hM_mono n
      have hwn : w n = y n + ∑ j ∈ Finset.range (M n - (n + 1)),
          iterMap T n (j + 1) (y (n + (j + 1))) := by
        change ∑ j ∈ Finset.range (M n - n), iterMap T n j (y (n + j)) = _
        have hsub : M n - n = (M n - (n + 1)) + 1 := by omega
        rw [hsub, Finset.sum_range_succ', add_comm]
        rfl
      have htw : T.transition n (w (n + 1)) =
          ∑ j ∈ Finset.range (M (n + 1) - (n + 1)),
            iterMap T n (j + 1) (y (n + (j + 1))) := by
        change T.transition n (∑ j ∈ Finset.range (M (n + 1) - (n + 1)),
          iterMap T (n + 1) j (y (n + 1 + j))) = _
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [transition_iterMap, cast_apply_fn T y (by omega : n + 1 + j = n + (j + 1))]
      have hle : M n - (n + 1) ≤ M (n + 1) - (n + 1) := by omega
      have hsplit : ∑ j ∈ Finset.range (M (n + 1) - (n + 1)),
            iterMap T n (j + 1) (y (n + (j + 1))) =
          (∑ j ∈ Finset.range (M n - (n + 1)),
            iterMap T n (j + 1) (y (n + (j + 1)))) +
          (∑ j ∈ Finset.Ico (M n - (n + 1)) (M (n + 1) - (n + 1)),
            iterMap T n (j + 1) (y (n + (j + 1)))) := by
        rw [← Finset.sum_range_add_sum_Ico _ hle]
      have hy'_eq : y' n = ∑ j ∈ Finset.Ico (M n - (n + 1)) (M (n + 1) - (n + 1)),
          iterMap T n (j + 1) (y (n + (j + 1))) := by
        change y n - (w n - T.transition n (w (n + 1))) = _
        rw [hwn, htw, hsplit]
        abel
      rw [hy'_eq]
      refine Submodule.sum_mem (B n) ?_
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj' : M n - n ≤ j + 1 := by omega
      rw [← hB_eq n (j + 1) hj']
      exact ⟨y (n + (j + 1)), rfl⟩
    let u : ∀ n, { b : T.obj n // b ∈ B n } :=
      Nat.rec ⟨0, (B 0).zero_mem⟩ (fun n prev =>
        let hmem : prev.1 - y' n ∈ B n := (B n).sub_mem prev.2 (hy'_mem n)
        let hEx := hB_surj n (prev.1 - y' n) hmem
        ⟨Classical.choose hEx, (Classical.choose_spec hEx).1⟩)
    have hu_eq : ∀ n, T.transition n (u (n + 1)).1 = (u n).1 - y' n := by
      intro n
      exact (Classical.choose_spec (hB_surj n ((u n).1 - y' n) ((B n).sub_mem (u n).2 (hy'_mem n)))).2
    refine ⟨fun n => w n + (u n).1, ?_⟩
    funext n
    change (w n + (u n).1) - T.transition n (w (n + 1) + (u (n + 1)).1) = y n
    rw [map_add, hu_eq n]
    change (w n + (u n).1) - (T.transition n (w (n + 1)) + ((u n).1 - (y n - (w n - T.transition n (w (n + 1)))))) = y n
    abel
