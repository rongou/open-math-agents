import OMAReductions.R_mo_381291_R1

namespace OMA.R_mo_381291_R1_H3

open OMA.S_mo_381291 Matrix

theorem entry_eq_dot {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ) (i k : Fin 2) :
    (A * A.transpose) i k = A i ⬝ᵥ A k := by
  rw [Matrix.mul_apply']
  rfl

theorem Q_two {n : ℕ} {A : Matrix (Fin 2) (Fin n) ℝ} (hA : A ∈ Q 2 n) :
    A 0 ⬝ᵥ A 1 = 0 ∧ A 1 ⬝ᵥ A 1 = A 0 ⬝ᵥ A 0 := by
  obtain ⟨c, hc⟩ := hA
  have h01 := congrFun (congrFun hc 0) 1
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  rw [entry_eq_dot] at h01 h00 h11
  simp at h01 h00 h11
  exact ⟨h01, h11.trans h00.symm⟩

theorem eq_zero_of_row {n : ℕ} {A : Matrix (Fin 2) (Fin n) ℝ} (hA : A ∈ Q 2 n)
    (h : A 0 = 0 ∨ A 1 = 0) : A = 0 := by
  obtain ⟨_, h11⟩ := Q_two hA
  have h0 : A 0 = 0 := by
    rcases h with h | h
    · exact h
    · exact dotProduct_self_eq_zero.mp (by rw [← h11, h, zero_dotProduct])
  have h1 : A 1 = 0 := dotProduct_self_eq_zero.mp (by rw [h11, h0, zero_dotProduct])
  ext i j
  fin_cases i
  · simpa using congrFun h0 j
  · simpa using congrFun h1 j

theorem finrank_le {n : ℕ} (W : Submodule ℝ (Matrix (Fin 2) (Fin n) ℝ))
    (hW : (W : Set (Matrix (Fin 2) (Fin n) ℝ)) ⊆ Q 2 n) : Module.finrank ℝ W ≤ 2 * (n / 2) := by
  let r : Fin 2 → (W →ₗ[ℝ] (Fin n → ℝ)) := fun i =>
    { toFun := fun A => A.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : ∀ i : Fin 2, Function.Injective (r i) := by
    intro i
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro A hA
    rw [LinearMap.mem_ker] at hA
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply eq_zero_of_row (hW A.2)
    fin_cases i
    · exact Or.inl hA
    · exact Or.inr hA
  have hle : Module.finrank ℝ W ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective (hr 0)
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨t, rfl⟩ := he
    omega
  · have hne : Module.finrank ℝ W ≠ n := by
      intro heq
      have hsurj : Function.Surjective (r 0) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using heq)).mp (hr 0)
      let e := LinearEquiv.ofBijective (r 0) ⟨hr 0, hsurj⟩
      let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := r 1 ∘ₗ e.symm.toLinearMap
      have hT : ∀ x, x ⬝ᵥ T x = 0 := by
        intro x
        have hx : (e.symm x).1 0 = x := e.apply_symm_apply x
        have h := (Q_two (hW (e.symm x).2)).1
        rw [hx] at h
        exact h
      have hTinj : Function.Injective T := (hr 1).comp e.symm.injective
      have hq : ∀ x, x ⬝ᵥ (LinearMap.toMatrix' T *ᵥ x) = 0 := fun x => by
        rw [LinearMap.toMatrix'_mulVec]
        exact hT x
      have hskew : (LinearMap.toMatrix' T)ᵀ = -LinearMap.toMatrix' T := by
        ext i j
        have h := hq (Pi.single i 1 + Pi.single j 1)
        simp only [mulVec_add, add_dotProduct, dotProduct_add, hq] at h
        simp at h
        simp
        linarith
      have hdet : (LinearMap.toMatrix' T).det = 0 := by
        have h := congrArg Matrix.det hskew
        rw [det_transpose, det_neg, Fintype.card_fin, ho.neg_one_pow] at h
        linarith
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      apply hv0
      apply hTinj
      rw [← LinearMap.toMatrix'_mulVec, hv, map_zero]
    omega

noncomputable def padMap (N n : ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y j := if hj : j.val < N then y ⟨j, hj⟩ else 0
  map_add' y z := by
    ext j
    by_cases hj : j.val < N <;> simp [hj]
  map_smul' c y := by
    ext j
    by_cases hj : j.val < N <;> simp [hj]

theorem pad_dot {N n : ℕ} (hN : N ≤ n) (y z : Fin N → ℝ) :
    padMap N n y ⬝ᵥ padMap N n z = y ⬝ᵥ z := by
  let F : ℕ → ℝ := fun j => if hj : j < N then y ⟨j, hj⟩ * z ⟨j, hj⟩ else 0
  have h1 : padMap N n y ⬝ᵥ padMap N n z = ∑ j : Fin n, F j := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [padMap, LinearMap.coe_mk, AddHom.coe_mk, F]
    split_ifs <;> simp
  have h2 : y ⬝ᵥ z = ∑ j : Fin N, F j := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [F, j.isLt]
  rw [h1, h2, Fin.sum_univ_eq_sum_range F n, Fin.sum_univ_eq_sum_range F N,
    ← Finset.sum_range_add_sum_Ico F hN]
  have h3 : ∑ k ∈ Finset.Ico N n, F k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_Ico] at hk
    simp [F, show ¬ k < N by omega]
  rw [h3, add_zero]

noncomputable def sgnF (h : ℕ) (i : Fin (2 * h)) : ℝ := if i.val < h then 1 else -1

theorem sgn_mul_self (h : ℕ) (i : Fin (2 * h)) : sgnF h i * sgnF h i = 1 := by
  unfold sgnF
  split_ifs <;> norm_num

theorem sgn_rev (h : ℕ) (i : Fin (2 * h)) : sgnF h i.rev = -sgnF h i := by
  unfold sgnF
  have hr := Fin.val_rev i
  have hi := i.isLt
  split_ifs with h1 h2 h2
  · omega
  · norm_num
  · norm_num
  · omega

noncomputable def jmap (h : ℕ) : (Fin (2 * h) → ℝ) →ₗ[ℝ] (Fin (2 * h) → ℝ) where
  toFun x i := sgnF h i * x i.rev
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem jmap_apply (h : ℕ) (x : Fin (2 * h) → ℝ) (i : Fin (2 * h)) :
    jmap h x i = sgnF h i * x i.rev :=
  rfl

theorem jmap_dot_jmap (h : ℕ) (x : Fin (2 * h) → ℝ) : jmap h x ⬝ᵥ jmap h x = x ⬝ᵥ x := by
  unfold dotProduct
  calc ∑ i, jmap h x i * jmap h x i = ∑ i, x (Fin.revPerm i) * x (Fin.revPerm i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [jmap_apply, Fin.revPerm_apply]
        calc sgnF h i * x i.rev * (sgnF h i * x i.rev)
            = (sgnF h i * sgnF h i) * (x i.rev * x i.rev) := by ring
          _ = x i.rev * x i.rev := by rw [sgn_mul_self, one_mul]
    _ = ∑ i, x i * x i := Equiv.sum_comp Fin.revPerm (fun i => x i * x i)

theorem dot_jmap (h : ℕ) (x : Fin (2 * h) → ℝ) : x ⬝ᵥ jmap h x = 0 := by
  unfold dotProduct
  have h2 : ∑ i, x i * jmap h x i = -∑ i, x i * jmap h x i := by
    calc ∑ i, x i * jmap h x i = ∑ i, x (Fin.revPerm i) * jmap h x (Fin.revPerm i) :=
          (Equiv.sum_comp Fin.revPerm (fun i => x i * jmap h x i)).symm
      _ = ∑ i, -(x i * jmap h x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.revPerm_apply, jmap_apply, jmap_apply, Fin.rev_rev, sgn_rev]
          ring
      _ = -∑ i, x i * jmap h x i := Finset.sum_neg_distrib _
  linarith

noncomputable def lmap (h n : ℕ) : (Fin (2 * h) → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin n) ℝ where
  toFun x := Matrix.of ![padMap (2 * h) n x, padMap (2 * h) n (jmap h x)]
  map_add' x y := by
    ext i j
    fin_cases i <;> simp
  map_smul' c x := by
    ext i j
    fin_cases i <;> simp

theorem lmap_row0 (h n : ℕ) (x : Fin (2 * h) → ℝ) : lmap h n x 0 = padMap (2 * h) n x := rfl

theorem lmap_row1 (h n : ℕ) (x : Fin (2 * h) → ℝ) :
    lmap h n x 1 = padMap (2 * h) n (jmap h x) := rfl

theorem lmap_mem_Q {h n : ℕ} (hn : 2 * h ≤ n) (x : Fin (2 * h) → ℝ) : lmap h n x ∈ Q 2 n := by
  refine ⟨x ⬝ᵥ x, ?_⟩
  ext i k
  rw [entry_eq_dot]
  fin_cases i <;> fin_cases k
  · simp [lmap_row0, pad_dot hn]
  · simp [lmap_row0, lmap_row1, pad_dot hn, dot_jmap]
  · simp [lmap_row0, lmap_row1, pad_dot hn, dotProduct_comm, dot_jmap]
  · simp [lmap_row1, pad_dot hn, jmap_dot_jmap]

theorem lmap_injective {h n : ℕ} (hn : 2 * h ≤ n) : Function.Injective (lmap h n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  have h0 : padMap (2 * h) n x = 0 := by
    rw [← lmap_row0, hx]
    rfl
  exact dotProduct_self_eq_zero.mp (by rw [← pad_dot hn, h0, zero_dotProduct])

theorem rho_two : ∀ n : ℕ, rho 2 n = 2 * (n / 2) := by
  intro n
  have hn : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  apply IsGreatest.csSup_eq
  refine ⟨⟨LinearMap.range (lmap (n / 2) n), ?_, ?_⟩, ?_⟩
  · rintro A ⟨x, rfl⟩
    exact lmap_mem_Q hn x
  · rw [LinearMap.finrank_range_of_inj (lmap_injective hn)]
    simp
  · rintro d ⟨W, hW, rfl⟩
    exact finrank_le W hW

end OMA.R_mo_381291_R1_H3

theorem OMA.solution : OMA.R_mo_381291_R1.H3 :=
  OMA.R_mo_381291_R1_H3.rho_two
