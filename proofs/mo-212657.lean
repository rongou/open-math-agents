import OMAStatements.S_mo_212657

open Matrix

namespace OMA.S_mo_212657

lemma lap_inl {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) (i : Fin n1) :
    (lap S *ᵥ x) (Sum.inl i) = ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) := by
  rw [lap, fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    mulVec, dotProduct, transpose_apply, neg_apply, mul_sub, Finset.sum_sub_distrib,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul,
    neg_mul, Finset.sum_neg_distrib]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, mul_comm]
  ring

lemma lap_inr {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) (j : Fin n2) :
    (lap S *ᵥ x) (Sum.inr j) = ∑ i, S i j * (x (Sum.inr j) - x (Sum.inl i)) := by
  rw [lap, fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    mulVec, dotProduct, transpose_apply, neg_apply, mul_sub, Finset.sum_sub_distrib,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul,
    neg_mul, Finset.sum_neg_distrib]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, mul_comm]
  ring

lemma J_mulVec {n1 n2 : ℕ} (c : ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) (u : Fin n1 ⊕ Fin n2) :
    ((c • J n1 n2) *ᵥ x) u = c * ∑ w, x w := by
  simp [J, mulVec, dotProduct, Finset.mul_sum, mul_add]

lemma sum_lap {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, (lap S *ᵥ x) u = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_inl, lap_inr]
  rw [Finset.sum_comm (f := fun j i => S i j * _), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro j _
  ring

lemma quad_lap {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n1 ⊕ Fin n2 → ℝ) :
    ∑ u, x u * (lap S *ᵥ x) u = ∑ i, ∑ j, S i j * (x (Sum.inl i) - x (Sum.inr j)) ^ 2 := by
  rw [Fintype.sum_sum_type]
  simp only [lap_inl, lap_inr, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => x (Sum.inr j) * _), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma det_unit {n1 n2 : ℕ} (S : Matrix (Fin n1) (Fin n2) ℝ) (hS : ∀ i j, 0 < S i j)
    (h1 : 0 < n1) (h2 : 0 < n2) :
    IsUnit (lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hn : (0 : ℝ) < n1 + n2 := by positivity
  have hcomp : ∀ u, (lap S *ᵥ v) u + (1 / (n1 + n2 : ℝ)) * ∑ w, v w = 0 := by
    intro u
    have := congrFun hv u
    rw [add_mulVec, Pi.add_apply, J_mulVec] at this
    simpa using this
  have hsum : ∑ w, v w = 0 := by
    have := Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => hcomp u)
    rw [Finset.sum_add_distrib, sum_lap, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Finset.sum_const_zero] at this
    push_cast at this
    field_simp at this
    linarith
  have hlap : ∀ u, (lap S *ᵥ v) u = 0 := by
    intro u; have := hcomp u; rw [hsum, mul_zero, add_zero] at this; exact this
  have hq : ∑ i, ∑ j, S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by
    rw [← quad_lap]; simp [hlap]
  have hz : ∀ i j, v (Sum.inl i) = v (Sum.inr j) := by
    intro i j
    have hnn : ∀ i j, 0 ≤ S i j * (v (Sum.inl i) - v (Sum.inr j)) ^ 2 := fun i j =>
      mul_nonneg (hS i j).le (sq_nonneg _)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hnn i j))).1 hq i (Finset.mem_univ _)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 hi j (Finset.mem_univ _)
    have hs := hS i j
    have : (v (Sum.inl i) - v (Sum.inr j)) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hij with h | h
      · linarith
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  set i0 : Fin n1 := ⟨0, h1⟩
  set j0 : Fin n2 := ⟨0, h2⟩
  have hall : ∀ u, v u = v (Sum.inl i0) := by
    intro u
    rcases u with i | j
    · rw [hz i j0, hz i0 j0]
    · rw [hz i0 j]
  have : ∑ w, v w = (n1 + n2 : ℝ) * v (Sum.inl i0) := by
    rw [Finset.sum_congr rfl (fun u _ => hall u), Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsum] at this
  have h0 : v (Sum.inl i0) = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · linarith
    · exact h
  apply hv0
  funext u
  rw [hall u, h0]
  rfl

lemma det_from_r {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℝ) (hX : ∀ u, ∑ v, X u v = 1)
    (hY : ∀ u, ∑ v, Y u v = 1)
    (h : ∀ u v, X u u + X v v - 2 * X u v = Y u u + Y v v - 2 * Y u v)
    (hcard : (Fintype.card ι : ℝ) ≠ 0) : X = Y := by
  have h1 : ∀ u, (Fintype.card ι : ℝ) * (X u u - Y u u) + ∑ v, (X v v - Y v v) = 0 := by
    intro u
    have e : ∀ v, 2 * (X u v - Y u v) = (X u u - Y u u) + (X v v - Y v v) := by
      intro v; linarith [h u v]
    have s := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => e v)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hX, hY, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
    linarith
  have hT : ∑ v, (X v v - Y v v) = 0 := by
    have := Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => h1 u)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_const_zero] at this
    have : (Fintype.card ι : ℝ) * ∑ v, (X v v - Y v v) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcard
    · exact h
  have hd : ∀ u, X u u = Y u u := by
    intro u
    have := h1 u
    rw [hT, add_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hcard
    · linarith
  ext u v
  linarith [h u v, hd u, hd v]

end OMA.S_mo_212657

theorem OMA.solution : type_of% @OMA.S_mo_212657.main := by
  intro n1 n2 S S' hS hS' hr
  open OMA.S_mo_212657 in
  rcases Nat.eq_zero_or_pos n1 with h1 | h1
  · subst h1; ext i j; exact i.elim0
  rcases Nat.eq_zero_or_pos n2 with h2 | h2
  · subst h2; ext i j; exact j.elim0
  have hn : (0 : ℝ) < n1 + n2 := by positivity
  have key : ∀ T : Matrix (Fin n1) (Fin n2) ℝ,
      (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2) *ᵥ (fun _ => 1) = fun _ => 1 := by
    intro T
    funext u
    rw [add_mulVec, Pi.add_apply, J_mulVec]
    rcases u with i | j
    · rw [lap_inl]; simp; field_simp
    · rw [lap_inr]; simp; field_simp
  have rowsum : ∀ T : Matrix (Fin n1) (Fin n2) ℝ, (∀ i j, 0 < T i j) → ∀ u,
      ∑ v, (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u v = 1 := by
    intro T hT u
    have hu := det_unit T hT h1 h2
    have := congrArg (fun w => ((lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ *ᵥ w) u) (key T)
    simp only [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec] at this
    rw [show ∑ v, (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u v
        = ((lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ *ᵥ fun _ => (1 : ℝ)) u by
      simp [mulVec, dotProduct]]
    linarith
  have hres : ∀ T : Matrix (Fin n1) (Fin n2) ℝ, ∀ u v, resist T u v =
      (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u u + (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ v v
      - 2 * (lap T + (1 / (n1 + n2 : ℝ)) • J n1 n2)⁻¹ u v := by
    intro T u v
    have hJ : ∀ a b, J n1 n2 a b = 1 := fun _ _ => rfl
    simp only [resist, Ldag, Matrix.sub_apply, Matrix.smul_apply, hJ, smul_eq_mul]
    ring
  have hX := det_from_r _ _ (rowsum S hS) (rowsum S' hS')
    (fun u v => by rw [← hres, ← hres, hr]) (by simp; positivity)
  have hM : lap S + (1 / (n1 + n2 : ℝ)) • J n1 n2 = lap S' + (1 / (n1 + n2 : ℝ)) • J n1 n2 := by
    rw [← nonsing_inv_nonsing_inv _ (det_unit S hS h1 h2),
      ← nonsing_inv_nonsing_inv _ (det_unit S' hS' h1 h2), hX]
  have hL := add_right_cancel hM
  ext i j
  have := congrFun (congrFun hL (Sum.inl i)) (Sum.inr j)
  simpa [lap] using this
