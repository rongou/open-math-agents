import OMAStatements.S_mo_363869

namespace OMA.PartitionSensing

open Finset
open OMA.S_mo_363869

private noncomputable def supportSet (x : Fin 4 → ℝ) : Finset (Fin 4) := by
  classical
  exact univ.filter (fun i => x i ≠ 0)

private lemma mem_supportSet {x : Fin 4 → ℝ} {i : Fin 4} :
    i ∈ supportSet x ↔ x i ≠ 0 := by
  classical
  simp [supportSet]

private lemma sparse_iff (x : Fin 4 → ℝ) : ExactlySparse 2 x ↔ (supportSet x).card = 2 := by
  have he : (supportSet x : Set (Fin 4)) = Function.support x := by
    ext i
    exact mem_supportSet
  rw [ExactlySparse, ← he, Set.ncard_coe_finset]

private lemma color_pair :
    ∀ P : Finset (Fin 4), P.card = 2 →
      ∃ c : Fin 4 → Fin 2, ∀ Q : Finset (Fin 4), Q.card = 2 →
        (Q = P ∨ P ∪ Q = univ) → ∀ a : Fin 2, (Q.filter (fun i => c i = a)).card = 1 := by
  decide

private def measurement : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j => if i.val = j.val then 1 else if j.val = 3 then -1 else 0

private lemma constant_difference {x z : Fin 4 → ℝ}
    (h : measurement.mulVec x = measurement.mulVec z) (i : Fin 4) :
    x i - z i = x 3 - z 3 := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  norm_num [measurement, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h₀ h₁ h₂
  fin_cases i
  · change x 0 - z 0 = x 3 - z 3
    linarith
  · change x 1 - z 1 = x 3 - z 3
    linarith
  · change x 2 - z 2 = x 3 - z 3
    linarith
  · rfl

private lemma full_or_equal {x z : Fin 4 → ℝ}
    (h : measurement.mulVec x = measurement.mulVec z) :
    supportSet x = supportSet z ∨ supportSet z ∪ supportSet x = univ := by
  by_cases he : x = z
  · exact Or.inl (congrArg supportSet he)
  · right
    apply eq_univ_iff_forall.mpr
    intro i
    rw [mem_union, mem_supportSet, mem_supportSet]
    by_contra! hs
    have hi : x 3 - z 3 = 0 := by
      simpa [hs.1, hs.2] using (constant_difference h i).symm
    apply he
    funext j
    exact sub_eq_zero.mp ((constant_difference h j).trans hi)

private lemma pointwise_decoder :
    ∀ y : Fin 3 → ℝ, ∃ c : Fin 4 → Fin 2, ∀ x : Fin 4 → ℝ,
      ExactlySparse 2 x → measurement.mulVec x = y →
      ∀ a : Fin 2, ∃! i : Fin 4, x i ≠ 0 ∧ c i = a := by
  classical
  intro y
  by_cases h : ∃ z : Fin 4 → ℝ, ExactlySparse 2 z ∧ measurement.mulVec z = y
  · obtain ⟨z, hz, he⟩ := h
    obtain ⟨c, hc⟩ := color_pair (supportSet z) ((sparse_iff z).mp hz)
    refine ⟨c, fun x hx hd a => ?_⟩
    obtain ⟨i, hi⟩ := card_eq_one.mp
      (hc (supportSet x) ((sparse_iff x).mp hx) (full_or_equal (hd.trans he.symm)) a)
    have him : i ∈ (supportSet x).filter (fun j => c j = a) := by
      rw [hi]
      exact mem_singleton_self _
    have hit := mem_filter.mp him
    refine ⟨i, ⟨mem_supportSet.mp hit.1, hit.2⟩, ?_⟩
    intro j hj
    have hjm : j ∈ (supportSet x).filter (fun k => c k = a) :=
      mem_filter.mpr ⟨mem_supportSet.mpr hj.1, hj.2⟩
    rw [hi] at hjm
    exact mem_singleton.mp hjm
  · exact ⟨fun _ => 0, fun x hx he _ => (h ⟨x, hx, he⟩).elim⟩

private lemma partition_possible : AllowsPartition 2 measurement := by
  classical
  choose c hc using pointwise_decoder
  exact ⟨c, fun x hx => hc (measurement.mulVec x) x hx rfl⟩

private lemma split_support :
    ∀ B : Finset (Fin 4),
      ∃ X Y : Finset (Fin 4), X.card = 2 ∧ Y.card = 2 ∧
        ∀ i : Fin 4, ((i ∈ X ∧ i ∉ Y) → i ∈ B) ∧
          ((i ∈ Y ∧ i ∉ X) → i ∈ B) ∧ (i ∈ B → i ∈ X ∨ i ∈ Y) := by
  decide

private lemma add_sparse (v : Fin 4 → ℝ) :
    ∃ q : Fin 4 → ℝ, ExactlySparse 2 q ∧ ExactlySparse 2 (v + q) := by
  classical
  obtain ⟨X, Y, hX, hY, h⟩ := split_support (supportSet v)
  let q := fun i : Fin 4 => if i ∈ Y then
    if i ∈ X then |v i| + 1 else -v i else 0
  have q_support : supportSet q = Y := by
    ext i
    rw [mem_supportSet]
    by_cases hiY : i ∈ Y
    · by_cases hiX : i ∈ X
      · have hp : 0 < |v i| + 1 := by positivity
        simp [q, hiY, hiX, ne_of_gt hp]
      · have hv := mem_supportSet.mp ((h i).2.1 ⟨hiY, hiX⟩)
        simp [q, hiY, hiX, hv]
    · simp [q, hiY]
  have sum_support : supportSet (v + q) = X := by
    ext i
    rw [mem_supportSet]
    by_cases hiX : i ∈ X <;> by_cases hiY : i ∈ Y
    · have hp : 0 < v i + (|v i| + 1) := by linarith [neg_abs_le (v i)]
      simp [q, hiX, hiY, ne_of_gt hp]
    · have hv := mem_supportSet.mp ((h i).1 ⟨hiX, hiY⟩)
      simp [q, hiX, hiY, hv]
    · simp [q, hiX, hiY]
    · have hz : v i = 0 := by
        by_contra hv
        exact ((h i).2.2 (mem_supportSet.mpr hv)).elim hiX hiY
      simp [q, hiX, hiY, hz]
  exact ⟨q, (sparse_iff q).mpr (q_support.symm ▸ hY),
    (sparse_iff (v + q)).mpr (sum_support.symm ▸ hX)⟩

private lemma recovery_impossible (r : ℕ) (hr : r ≤ 3)
    (A : Matrix (Fin r) (Fin 4) ℝ) : ¬ AllowsRecovery 2 A := by
  intro h
  let f := Matrix.mulVecLin A
  have hdim : Module.finrank ℝ (Fin r → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨v, hv, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim)
  have hv' : f v = 0 := hv
  obtain ⟨q, hq, hp⟩ := add_sparse v
  have he : A.mulVec (v + q) = A.mulVec q := by
    change f (v + q) = f q
    rw [map_add, hv', zero_add]
  have hzero : v + q = (0 : Fin 4 → ℝ) + q := by
    simpa only [zero_add] using h hp hq he
  exact hnz (add_right_cancel hzero)

end OMA.PartitionSensing

theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  exact ⟨2, 4, 3, by decide, by decide, by decide,
    ⟨OMA.PartitionSensing.measurement, OMA.PartitionSensing.partition_possible⟩,
    OMA.PartitionSensing.recovery_impossible⟩
