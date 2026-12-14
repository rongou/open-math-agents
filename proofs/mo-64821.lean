import OMAStatements.S_mo_64821
import Mathlib

open OMA.S_mo_64821

namespace OMA.P_mo_64821


theorem sgn_succ (a : ZMod 2) : (-1:ℝ) ^ ((a + 1).val) = -(-1:ℝ) ^ a.val := by
  fin_cases a
  · show (-1:ℝ) ^ 1 = -(-1:ℝ) ^ 0; norm_num
  · show (-1:ℝ) ^ 0 = -(-1:ℝ) ^ 1; norm_num

theorem cancel {n k : ℕ} (y : Fin k → Fin n → ZMod 2) (x : Fin n → ZMod 2)
    (hy : ∀ S : Finset (Fin k), S.Nonempty → ∑ i ∈ S, y i ≠ 0) :
    ∑ f : (Fin n → ZMod 2) → ZMod 2, (-1:ℝ) ^ (iterDeriv f y x).val = 0 := by
  classical
  set δ : (Fin n → ZMod 2) → ZMod 2 := Pi.single x 1
  have key : ∀ f, iterDeriv (f + δ) y x = iterDeriv f y x + 1 := by
    intro f
    unfold iterDeriv
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ∅]
    · simp [δ]
    · intro S _ hS
      simp only [δ, Pi.single_apply]
      rw [if_neg]
      intro h
      exact hy S (Finset.nonempty_iff_ne_empty.2 hS) (by simpa using h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := (Equiv.sum_comp (Equiv.addRight δ) (fun f => (-1:ℝ) ^ (iterDeriv f y x).val))
  simp only [Equiv.coe_addRight, key, sgn_succ, Finset.sum_neg_distrib] at h1
  linarith

theorem card_zero_sum {n k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty) :
    (Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 => ∑ i ∈ S, y i = 0)).card ≤
      (2 ^ n) ^ (k - 1) := by
  classical
  obtain ⟨i, hi⟩ := hS
  let g : (Fin k → Fin n → ZMod 2) → ({j : Fin k // j ≠ i} → Fin n → ZMod 2) :=
    fun y j => y j.1
  have hinj : Set.InjOn g (Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 => ∑ i ∈ S, y i = 0)) := by
    intro y hy y' hy' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy hy'
    have hoff : ∀ j, j ≠ i → y j = y' j := fun j hj => congrFun h ⟨j, hj⟩
    have hsum : ∑ j ∈ S.erase i, y j = ∑ j ∈ S.erase i, y' j :=
      Finset.sum_congr rfl fun j hj => hoff j (Finset.ne_of_mem_erase hj)
    rw [← Finset.add_sum_erase S _ hi] at hy hy'
    funext j
    by_cases hj : j = i
    · subst hj
      have : y j = -(∑ l ∈ S.erase j, y l) := eq_neg_of_add_eq_zero_left hy
      have h' : y' j = -(∑ l ∈ S.erase j, y' l) := eq_neg_of_add_eq_zero_left hy'
      rw [this, h', hsum]
    · exact hoff j hj
  calc _ ≤ Fintype.card ({j : Fin k // j ≠ i} → Fin n → ZMod 2) :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = (2 ^ n) ^ (k - 1) := by
        simp [Fintype.card_fun, Fintype.card_subtype_compl, ZMod.card]

theorem card_bad {n k : ℕ} :
    (Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 =>
      ∃ S : Finset (Fin k), S.Nonempty ∧ ∑ i ∈ S, y i = 0)).card ≤ 2 ^ k * (2 ^ n) ^ (k - 1) := by
  classical
  calc _ ≤ (Finset.univ.biUnion fun S : Finset (Fin k) =>
        if S.Nonempty then Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 => ∑ i ∈ S, y i = 0)
        else ∅).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨S, hS, h0⟩ := (Finset.mem_filter.1 hy).2
        exact Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, by simp [hS, h0]⟩
    _ ≤ ∑ S : Finset (Fin k), (if S.Nonempty then
          (Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 => ∑ i ∈ S, y i = 0)).card else 0) := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun S _ => ?_)
        split_ifs <;> simp
    _ ≤ ∑ _S : Finset (Fin k), (2 ^ n) ^ (k - 1) := by
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs with h
        · exact card_zero_sum S h
        · exact Nat.zero_le _
    _ = 2 ^ k * (2 ^ n) ^ (k - 1) := by simp [Finset.card_univ, Fintype.card_finset]

theorem sum_pow_le {n k : ℕ} (hk : 1 ≤ k) :
    ∑ f : (Fin n → ZMod 2) → ZMod 2, gowersPow n k f ≤
      (2:ℝ) ^ (2 ^ n) * ((2:ℝ) ^ k / (2:ℝ) ^ n) := by
  classical
  set C : ℝ := (2:ℝ) ^ (2 ^ n)
  set bad : Finset (Fin k → Fin n → ZMod 2) := Finset.univ.filter (fun y : Fin k → Fin n → ZMod 2 =>
      ∃ S : Finset (Fin k), S.Nonempty ∧ ∑ i ∈ S, y i = 0)
  have hC : (Fintype.card ((Fin n → ZMod 2) → ZMod 2) : ℝ) = C := by
    simp [C, Fintype.card_fun, ZMod.card]
  have hterm : ∀ x (y : Fin k → Fin n → ZMod 2),
      ∑ f : (Fin n → ZMod 2) → ZMod 2, (-1:ℝ) ^ (iterDeriv f y x).val ≤ if y ∈ bad then C else 0 := by
    intro x y
    split_ifs with hy
    · calc _ ≤ ∑ _f : (Fin n → ZMod 2) → ZMod 2, (1:ℝ) :=
            Finset.sum_le_sum fun f _ => by
              rcases neg_one_pow_eq_or ℝ (iterDeriv f y x).val with h | h <;> rw [h] <;> norm_num
        _ = C := by rw [Finset.sum_const, Finset.card_univ, nsmul_one, hC]
    · refine le_of_eq (cancel y x fun S hS h0 => hy ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, S, hS, h0⟩
  have hD : (0:ℝ) < 2 ^ (n * (k + 1)) := by positivity
  unfold gowersPow
  rw [← Finset.sum_div, div_le_iff₀ hD, Finset.sum_comm]
  calc ∑ x, ∑ f : (Fin n → ZMod 2) → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, (-1:ℝ) ^ (iterDeriv f y x).val
      = ∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, ∑ f : (Fin n → ZMod 2) → ZMod 2,
          (-1:ℝ) ^ (iterDeriv f y x).val := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ _x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, (if y ∈ bad then C else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
    _ = (2:ℝ) ^ n * (bad.card * C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 1
        simp [ZMod.card]
    _ ≤ (2:ℝ) ^ n * (((2 ^ k * (2 ^ n) ^ (k - 1) : ℕ) : ℝ) * C) := by
        gcongr
        exact_mod_cast card_bad
    _ = C * ((2:ℝ) ^ k / (2:ℝ) ^ n) * 2 ^ (n * (k + 1)) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        push_cast
        field_simp
        ring

theorem sgn_add (a b : ZMod 2) : (-1:ℝ) ^ ((a + b).val) = (-1:ℝ) ^ a.val * (-1:ℝ) ^ b.val := by
  fin_cases a <;> fin_cases b
  · show (-1:ℝ) ^ 0 = (-1:ℝ) ^ 0 * (-1:ℝ) ^ 0; norm_num
  · show (-1:ℝ) ^ 1 = (-1:ℝ) ^ 0 * (-1:ℝ) ^ 1; norm_num
  · show (-1:ℝ) ^ 1 = (-1:ℝ) ^ 1 * (-1:ℝ) ^ 0; norm_num
  · show (-1:ℝ) ^ 0 = (-1:ℝ) ^ 1 * (-1:ℝ) ^ 1; norm_num

theorem sum_powerset_map {α β M : Type*} [DecidableEq β] [AddCommMonoid M] (e : α ↪ β)
    (s : Finset α) (g : Finset β → M) :
    ∑ t ∈ (s.map e).powerset, g t = ∑ u ∈ s.powerset, g (u.map e) := by
  classical
  symm
  refine Finset.sum_nbij' (fun u => u.map e) (fun t => t.preimage e e.injective.injOn) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_powerset] at hu ⊢
    exact (Finset.map_subset_map (f := e)).2 hu
  · intro t ht
    simp only [Finset.mem_powerset] at ht ⊢
    intro a ha
    have := ht (Finset.mem_preimage.1 ha)
    simpa using this
  · intro u _; ext a; simp
  · intro t ht
    simp only [Finset.mem_powerset] at ht
    ext b; constructor
    · intro hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb; exact Finset.mem_preimage.1 ha
    · intro hb
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (ht hb)
      exact Finset.mem_map.2 ⟨a, Finset.mem_preimage.2 hb, rfl⟩
  · intro u _; rfl

theorem iterDeriv_cons {n j : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (t : Fin n → ZMod 2)
    (y : Fin j → Fin n → ZMod 2) (x : Fin n → ZMod 2) :
    iterDeriv f (Fin.cons t y) x = iterDeriv f y x + iterDeriv f y (x + t) := by
  classical
  unfold iterDeriv
  have hu : (Finset.univ : Finset (Finset (Fin (j + 1)))) =
      (insert 0 (Finset.univ.map (Fin.succEmb j))).powerset := by
    ext S; simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]
    intro i _
    refine Fin.cases (by simp) (fun i => by simp) i
  have h0 : (0 : Fin (j + 1)) ∉ Finset.univ.map (Fin.succEmb j) := by simp
  rw [hu, Finset.sum_powerset_insert h0, sum_powerset_map, sum_powerset_map, Finset.powerset_univ]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.sum_map]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_insert (by simp)]
    simp [Finset.sum_map, add_assoc, add_comm, add_left_comm]

theorem gowersPow_nonneg {n k : ℕ} (hk : 1 ≤ k) (f : (Fin n → ZMod 2) → ZMod 2) :
    0 ≤ gowersPow n k f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold gowersPow
  apply div_nonneg _ (by positivity)
  rw [Finset.sum_comm, ← (Fin.consEquiv (fun _ => Fin n → ZMod 2)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_nonneg
  intro y _
  set s : (Fin n → ZMod 2) → ℝ := fun x => (-1:ℝ) ^ ((iterDeriv f y x).val) with hs
  have h : ∑ t : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2,
      (-1:ℝ) ^ (iterDeriv f ((Fin.consEquiv (fun _ => Fin n → ZMod 2)) (t, y)) x).val =
      (∑ x, s x) ^ 2 := by
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, iterDeriv_cons, sgn_add]
    rw [Finset.sum_comm, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun t => rfl)
  rw [h]; positivity





theorem bound {n k : ℕ} (hk : 1 ≤ k) :
    0 ≤ expectedGowers n k ∧
      expectedGowers n k ≤ ((2:ℝ) ^ k / (2:ℝ) ^ n) ^ ((1:ℝ) / 2 ^ k) := by
  classical
  set C : ℝ := (2:ℝ) ^ (2 ^ n)
  have hC : 0 < C := by positivity
  have hcard : (Finset.univ : Finset ((Fin n → ZMod 2) → ZMod 2)).card = C := by
    simp [C, Finset.card_univ, Fintype.card_fun, ZMod.card]
  have hm : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : (1:ℝ) / 2 ^ k = (((2 ^ k : ℕ) : ℝ))⁻¹ := by push_cast; ring
  have hU0 : ∀ f, 0 ≤ gowers n k f := fun f =>
    Real.rpow_nonneg (gowersPow_nonneg hk f) _
  have hE0 : 0 ≤ expectedGowers n k :=
    div_nonneg (Finset.sum_nonneg fun f _ => hU0 f) hC.le
  refine ⟨hE0, ?_⟩
  -- power mean
  have hpm := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
    (fun _ => 1 / C) (fun f => gowers n k f) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp) (fun f _ => hU0 f) (2 ^ k)
  have hEeq : ∑ f, 1 / C * gowers n k f = expectedGowers n k := by
    unfold expectedGowers; rw [← Finset.mul_sum]; ring
  have hpow : ∀ f, gowers n k f ^ (2 ^ k) = gowersPow n k f := by
    intro f; unfold gowers; rw [hexp]
    exact_mod_cast Real.rpow_inv_natCast_pow (gowersPow_nonneg hk f) (by positivity)
  rw [hEeq] at hpm
  simp only [hpow] at hpm
  have hP : ∑ f, 1 / C * gowersPow n k f ≤ (2:ℝ) ^ k / (2:ℝ) ^ n := by
    rw [← Finset.mul_sum]
    have := sum_pow_le (n := n) hk
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hC]; linarith
  have h2 := hpm.trans hP
  calc expectedGowers n k = (expectedGowers n k ^ (2 ^ k)) ^ ((1:ℝ) / 2 ^ k) := by
        rw [hexp]; exact_mod_cast (Real.pow_rpow_inv_natCast hE0 (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h2 (by positivity)

end OMA.P_mo_64821

open OMA.P_mo_64821 in
theorem OMA.solution : type_of% @OMA.S_mo_64821.main := by
  intro k hk _
  have hlim : Filter.Tendsto (fun n : ℕ => ((2:ℝ) ^ k / (2:ℝ) ^ n) ^ ((1:ℝ) / 2 ^ k))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (2:ℝ) ^ k / (2:ℝ) ^ n) Filter.atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul ((2:ℝ) ^ k)
      simpa [div_eq_mul_inv, one_div, inv_pow] using this
    have := h1.rpow_const (p := (1:ℝ) / 2 ^ k) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (bound hk).1) (fun n => (bound hk).2)
