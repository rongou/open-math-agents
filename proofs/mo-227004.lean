import OMAStatements.S_mo_227004

namespace OMA.S_mo_227004_Helper

open OMA.S_mo_227004

private theorem kar_part1 {R : Type*} [Ring R] {n m : ℕ}
    (e₁ : Matrix (Fin n) (Fin n) R) (e₂ : Matrix (Fin m) (Fin m) R)
    (h₁ : e₁ * e₁ = e₁) (h₂ : e₂ * e₂ = e₂) :
    karDirectSum e₁ e₂ * karDirectSum e₁ e₂ = karDirectSum e₁ e₂ ∧
    karCompl e₁ * karCompl e₁ = karCompl e₁ ∧
    e₁ * karCompl e₁ = 0 ∧ karCompl e₁ * e₁ = 0 ∧ e₁ + karCompl e₁ = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [karDirectSum, Matrix.fromBlocks_multiply, h₁, h₂]
  · simp [karCompl, sub_mul, mul_sub, h₁]
  · simp [karCompl, mul_sub, h₁]
  · simp [karCompl, sub_mul, h₁]
  · simp [karCompl]

private theorem kar_part2 {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B)
    (htf : IsTorsionFreeGroup B) (hre : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x : A, s (j x) = x) : Function.Bijective j := by
  refine ⟨hre.1, fun y => ?_⟩
  rcases hre.2 y with ⟨k, hk, x, hxy⟩
  refine ⟨s y, ?_⟩
  have h1 : k • s y = x := by
    rw [← map_nsmul, hxy, hs]
  have h2 : k • (j (s y) - y) = 0 := by
    rw [smul_sub, ← map_nsmul, h1, ← hxy, sub_self]
  exact sub_eq_zero.mp (htf k (j (s y) - y) hk h2)

private theorem kar_part3 {R M N : ℕ → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    (actM : ∀ i j, R i → M j → M (i + j))
    (actN : ∀ i j, R i → N j → N (i + j))
    (hactM0 : ∀ i j (r : R i), actM i j r 0 = 0)
    (hactN_add : ∀ i j (r : R i) (y₁ y₂ : N j), actN i j r (y₁ + y₂) = actN i j r y₁ + actN i j r y₂)
    (f : ∀ i, M i →+ N i)
    (h_equiv : ∀ i j (r : R i) (x : M j), f (i + j) (actM i j r x) = actN i j r (f j x))
    (hf_bij : ∀ i : ℕ, 1 ≤ i → Function.Bijective (f i)) :
    (∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
      ∀ i : ℕ, 1 ≤ i → ∀ y : N i, f i (s i y) = y) ∧
    (IsTorsionFreeGroup (N 0) → IsRationalEquiv (f 0) →
      ∀ s : ∀ i, N i →+ M i, (∀ i x, s i (f i x) = x) →
        ∀ i : ℕ, Function.Bijective (f i)) ∧
    (∀ s₀ : N 0 →+ M 0,
      (∀ x : M 0, s₀ (f 0 x) = x) →
      (∀ (r : R 0) (y : N 0), s₀ (actN 0 0 r y) = actM 0 0 r (s₀ y)) →
      ((∃ s : ∀ i, N i →+ M i,
          s 0 = s₀ ∧
          (∀ i x, s i (f i x) = x) ∧
          (∀ i j (r : R i) (y : N j), s (i + j) (actN i j r y) = actM i j r (s j y))) ↔
      (∀ i : ℕ, 1 ≤ i → ∀ (r : R i) (y : N 0), s₀ y = 0 → actN i 0 r y = 0))) := by
  have rightInv (s : ∀ i, N i →+ M i) (hs : ∀ i x, s i (f i x) = x)
      (i : ℕ) (hi : 1 ≤ i) (y : N i) : f i (s i y) = y := by
    rcases (hf_bij i hi).2 y with ⟨x, rfl⟩
    rw [hs]
  refine ⟨rightInv, fun htf hre s hs i => ?_, fun s₀ hs₀_ret hs₀_eq => ?_⟩
  · rcases i with _ | i
    · exact kar_part2 (f 0) htf hre (s 0) (hs 0)
    · exact hf_bij (i + 1) (Nat.succ_pos i)
  · constructor
    · rintro ⟨s, rfl, hs_ret, hs_eq⟩ i hi r y hy
      have h_zero : s (i + 0) (actN i 0 r y) = 0 := by
        rw [hs_eq i 0 r y, hy, hactM0]
      rw [← rightInv s hs_ret (i + 0) hi (actN i 0 r y), h_zero, map_zero]
    · intro h_ann
      let s : ∀ i, N i →+ M i := fun i => match i with
        | 0 => s₀
        | k + 1 => (AddEquiv.ofBijective (f (k + 1)) (hf_bij (k + 1) (Nat.succ_pos k))).symm.toAddMonoidHom
      have hs (i : ℕ) (x : M i) : s i (f i x) = x := by
        cases i with
        | zero => exact hs₀_ret x
        | succ k =>
          exact (AddEquiv.ofBijective (f (k + 1)) (hf_bij (k + 1) (Nat.succ_pos k))).symm_apply_apply x
      refine ⟨s, rfl, hs, fun i j r y => ?_⟩
      rcases j with _ | j
      · rcases i with _ | i
        · exact hs₀_eq r y
        · have hy_ker : s₀ (y - f 0 (s₀ y)) = 0 := by
            rw [map_sub, hs₀_ret, sub_self]
          have h_act_ker := h_ann (i + 1) (Nat.succ_pos i) r (y - f 0 (s₀ y)) hy_ker
          have h_eq : actN (i + 1) 0 r y = f (i + 1 + 0) (actM (i + 1) 0 r (s₀ y)) := by
            calc
              actN (i + 1) 0 r y =
                  actN (i + 1) 0 r ((y - f 0 (s₀ y)) + f 0 (s₀ y)) := by rw [sub_add_cancel]
              _ = actN (i + 1) 0 r (y - f 0 (s₀ y)) + actN (i + 1) 0 r (f 0 (s₀ y)) :=
                hactN_add _ _ _ _ _
              _ = f (i + 1 + 0) (actM (i + 1) 0 r (s₀ y)) := by
                rw [h_act_ker, zero_add, h_equiv]
          rw [h_eq]
          exact hs (i + 1 + 0) (actM (i + 1) 0 r (s₀ y))
      · have h_eq : actN i (j + 1) r y = f (i + (j + 1)) (actM i (j + 1) r (s (j + 1) y)) := by
          rw [h_equiv, rightInv s hs (j + 1) (Nat.succ_pos j) y]
        rw [h_eq]
        exact hs (i + (j + 1)) (actM i (j + 1) r (s (j + 1) y))

end OMA.S_mo_227004_Helper

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨fun e₁ e₂ h₁ h₂ => OMA.S_mo_227004_Helper.kar_part1 e₁ e₂ h₁ h₂, ?_, ?_⟩
  · exact fun j htf hre s hs => OMA.S_mo_227004_Helper.kar_part2 j htf hre s hs
  · exact fun actM actN hactM0 hactN_add f h_equiv _ hf_bij =>
      OMA.S_mo_227004_Helper.kar_part3 actM actN hactM0 hactN_add f h_equiv hf_bij
