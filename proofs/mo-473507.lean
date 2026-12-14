import OMAStatements.S_mo_473507

open OMA.S_mo_473507

private theorem four_lemma_inj
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [Group A₁] [Group A₂] [Group A₃] [Group A₄]
    [Group B₁] [Group B₂] [Group B₃] [Group B₄]
    (f₁ : A₁ →* A₂) (f₂ : A₂ →* A₃) (f₃ : A₃ →* A₄)
    (g₁ : B₁ →* B₂) (g₂ : B₂ →* B₃) (g₃ : B₃ →* B₄)
    (h₁ : A₁ →* B₁) (h₂ : A₂ →* B₂) (h₃ : A₃ →* B₃) (h₄ : A₄ →* B₄)
    (hf1 : Exact f₁ f₂) (hf2 : Exact f₂ f₃) (hg1 : Exact g₁ g₂)
    (hc1 : ∀ x, h₂ (f₁ x) = g₁ (h₁ x))
    (hc2 : ∀ x, h₃ (f₂ x) = g₂ (h₂ x))
    (hc3 : ∀ x, h₄ (f₃ x) = g₃ (h₃ x))
    (hs1 : Function.Surjective h₁)
    (hi2 : Function.Injective h₂)
    (hi4 : Function.Injective h₄) :
    Function.Injective h₃ := by
  intro x y hxy
  suffices h1 : x * y⁻¹ = 1 by
    calc x = x * (y⁻¹ * y) := by rw [inv_mul_cancel, mul_one]
      _ = (x * y⁻¹) * y := by rw [mul_assoc]
      _ = y := by rw [h1, one_mul]
  let z : A₃ := x * y⁻¹
  have hz : h₃ z = 1 := by
    simp only [z, map_mul, map_inv, hxy, mul_inv_cancel]
  have hf3z : f₃ z = 1 := by
    apply hi4
    rw [hc3, hz, map_one, map_one]
  rcases (hf2 z).mp hf3z with ⟨a₂, ha₂⟩
  have hg2 : g₂ (h₂ a₂) = 1 := by
    rw [← hc2, ha₂, hz]
  rcases (hg1 (h₂ a₂)).mp hg2 with ⟨b₁, hb₁⟩
  rcases hs1 b₁ with ⟨a₁, ha₁⟩
  have ha2_eq : a₂ = f₁ a₁ := by
    apply hi2
    rw [hc1, ha₁, hb₁]
  have hf2f1 : f₂ (f₁ a₁) = 1 := (hf1 (f₁ a₁)).mpr ⟨a₁, rfl⟩
  change z = 1
  rw [← ha₂, ha2_eq, hf2f1]

private theorem four_lemma_surj
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [Group A₁] [Group A₂] [Group A₃] [Group A₄]
    [Group B₁] [Group B₂] [Group B₃] [Group B₄]
    (f₁ : A₁ →* A₂) (f₂ : A₂ →* A₃) (f₃ : A₃ →* A₄)
    (g₁ : B₁ →* B₂) (g₂ : B₂ →* B₃) (g₃ : B₃ →* B₄)
    (h₁ : A₁ →* B₁) (h₂ : A₂ →* B₂) (h₃ : A₃ →* B₃) (h₄ : A₄ →* B₄)
    (hf3 : Exact f₂ f₃) (hg2 : Exact g₁ g₂) (hg3 : Exact g₂ g₃)
    (hc1 : ∀ x, h₂ (f₁ x) = g₁ (h₁ x))
    (hc2 : ∀ x, h₃ (f₂ x) = g₂ (h₂ x))
    (hc3 : ∀ x, h₄ (f₃ x) = g₃ (h₃ x))
    (hs1 : Function.Surjective h₁)
    (hs3 : Function.Surjective h₃)
    (hi4 : Function.Injective h₄) :
    Function.Surjective h₂ := by
  intro b₂
  rcases hs3 (g₂ b₂) with ⟨a₃, ha₃⟩
  have hf3a : f₃ a₃ = 1 := by
    apply hi4
    rw [hc3, ha₃, map_one]
    exact (hg3 (g₂ b₂)).mpr ⟨b₂, rfl⟩
  rcases (hf3 a₃).mp hf3a with ⟨a₂, ha₂⟩
  have hdiff : g₂ (b₂ * (h₂ a₂)⁻¹) = 1 := by
    rw [map_mul, map_inv, ← hc2, ha₂, ha₃, mul_inv_cancel]
  rcases (hg2 _).mp hdiff with ⟨b₁, hb₁⟩
  rcases hs1 b₁ with ⟨a₁, ha₁⟩
  refine ⟨f₁ a₁ * a₂, ?_⟩
  rw [map_mul, hc1, ha₁, hb₁, mul_assoc, inv_mul_cancel, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_473507.main := by
  intro M M' C C' P P' _ _ _ _ _ _ u v w u' v' w' m c p
    hex_uv hex_vw hex_wu hex_uv' hex_vw' hex_wu' hcu hcv hcw n hm_bij hm_surj hc_bij hc_surj
  have hp_surj : ∀ k : ℕ, k ≤ n → Function.Surjective (p k) := by
    intro k hk
    have hc_s : Function.Surjective (c (k + 1)) := by
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hc_bij (k + 1) hlt).2
      · exact hc_surj
    have hm_s : Function.Surjective (m k) := by
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (hm_bij k hlt).2
      · exact hm_surj
    exact four_lemma_surj (v k) (w k) (u k) (v' k) (w' k) (u' k)
      (c (k + 1)) (p k) (m k) (c k)
      (hex_wu k) (hex_vw' k) (hex_wu' k)
      (hcv k) (hcw k) (hcu k)
      hc_s hm_s (hc_bij k hk).1
  refine ⟨?_, hp_surj n (Nat.le_refl n)⟩
  intro k hk
  have hm_s1 : Function.Surjective (m (k + 1)) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
    · exact (hm_bij (k + 1) hlt).2
    · cases heq; exact hm_surj
  have hp_inj : Function.Injective (p k) :=
    four_lemma_inj (u (k + 1)) (v k) (w k) (u' (k + 1)) (v' k) (w' k)
      (m (k + 1)) (c (k + 1)) (p k) (m k)
      (hex_uv k) (hex_vw k) (hex_uv' k)
      (hcu (k + 1)) (hcv k) (hcw k)
      hm_s1 (hc_bij (k + 1) hk).1 (hm_bij k hk).1
  exact ⟨hp_inj, hp_surj k (Nat.le_of_lt hk)⟩
