import OMAStatements.S_mo_204232

open OMA.S_mo_204232

namespace OMA.P_mo_204232

open TensorProduct

variable {K X Y X' Y' : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup X'] [Module K X'] [AddCommGroup Y'] [Module K Y']

lemma flat_apply (x : X ⊗[K] Y) (β : Module.Dual K Y) :
    flat x β = TensorProduct.rid K X (TensorProduct.map LinearMap.id β x) := rfl

lemma sharp_apply (x : X ⊗[K] Y) (α : Module.Dual K X) :
    sharp x α = TensorProduct.lid K Y (TensorProduct.map α LinearMap.id x) := rfl

lemma pair (x : X ⊗[K] Y) (α : Module.Dual K X) (β : Module.Dual K Y) :
    α (flat x β) = β (sharp x α) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [flat_apply, sharp_apply]
  | tmul m n => simp [flat_apply, sharp_apply, mul_comm]
  | add y z hy hz =>
    simp only [flat_apply, sharp_apply, map_add] at hy hz ⊢
    rw [hy, hz]

lemma flat_map (f : X →ₗ[K] X') (g : Y →ₗ[K] Y') (x : X ⊗[K] Y) (γ : Module.Dual K Y') :
    flat (TensorProduct.map f g x) γ = f (flat x (γ ∘ₗ g)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [flat_apply]
  | tmul m n => simp [flat_apply]
  | add y z hy hz =>
    simp only [flat_apply, map_add] at hy hz ⊢
    rw [hy, hz]

lemma sharp_map (f : X →ₗ[K] X') (g : Y →ₗ[K] Y') (x : X ⊗[K] Y) (δ : Module.Dual K X') :
    sharp (TensorProduct.map f g x) δ = g (sharp x (δ ∘ₗ f)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp [sharp_apply]
  | tmul m n => simp [sharp_apply]
  | add y z hy hz =>
    simp only [sharp_apply, map_add] at hy hz ⊢
    rw [hy, hz]

lemma sep (x y : X ⊗[K] Y) (h : ∀ β, flat x β = flat y β) : x = y := by
  classical
  let b1 := Module.Basis.ofVectorSpace K X
  let b2 := Module.Basis.ofVectorSpace K Y
  have key : ∀ (z : X ⊗[K] Y) i j,
      (b1.tensorProduct b2).repr z (i, j) = b1.coord i (flat z (b2.coord j)) := by
    intro z i j
    induction z using TensorProduct.induction_on with
    | zero => simp [flat_apply]
    | tmul m n => simp [flat_apply, Module.Basis.tensorProduct_repr_tmul_apply]
    | add y z hy hz =>
      simp only [flat_apply, map_add, Finsupp.add_apply] at hy hz ⊢
      rw [hy, hz]
  apply (b1.tensorProduct b2).repr.injective
  ext ⟨i, j⟩
  rw [key, key, h]

end OMA.P_mo_204232

open OMA.P_mo_204232 in
theorem OMA.solution : type_of% @OMA.S_mo_204232.main := by
  intro K V W _ _ _ _ _ c
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range (flat c)).subtype (Submodule.ker_subtype _)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range (sharp c)).subtype (Submodule.ker_subtype _)
  have hp' : ∀ a : LinearMap.range (flat c), p a.1 = a := fun a => LinearMap.congr_fun hp a
  have hr' : ∀ b : LinearMap.range (sharp c), r b.1 = b := fun b => LinearMap.congr_fun hr b
  have F : ∀ β : Module.Dual K W,
      flat c ((β ∘ₗ (LinearMap.range (sharp c)).subtype) ∘ₗ r) = flat c β := by
    intro β
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro α
    rw [map_sub, sub_eq_zero, pair, pair]
    have h : r (sharp c α) = ⟨sharp c α, LinearMap.mem_range_self _ _⟩ :=
      hr' ⟨sharp c α, LinearMap.mem_range_self _ _⟩
    simp [h]
  have F' : ∀ α : Module.Dual K V,
      sharp c ((α ∘ₗ (LinearMap.range (flat c)).subtype) ∘ₗ p) = sharp c α := by
    intro α
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro β
    rw [map_sub, sub_eq_zero, ← pair, ← pair]
    have h : p (flat c β) = ⟨flat c β, LinearMap.mem_range_self _ _⟩ :=
      hp' ⟨flat c β, LinearMap.mem_range_self _ _⟩
    simp [h]
  let c' := TensorProduct.map p r c
  have h1 : TensorProduct.map (LinearMap.range (flat c)).subtype
      (LinearMap.range (sharp c)).subtype c' = c := by
    apply sep
    intro β
    rw [flat_map, flat_map, F]
    have h : p (flat c β) = ⟨flat c β, LinearMap.mem_range_self _ _⟩ :=
      hp' ⟨flat c β, LinearMap.mem_range_self _ _⟩
    rw [h]
    rfl
  have s1 : Function.Surjective (flat c') := by
    rintro ⟨a, β, rfl⟩
    refine ⟨β ∘ₗ (LinearMap.range (sharp c)).subtype, ?_⟩
    rw [flat_map, F]
    exact hp' ⟨flat c β, LinearMap.mem_range_self _ _⟩
  have s2 : Function.Surjective (sharp c') := by
    rintro ⟨b, α, rfl⟩
    refine ⟨α ∘ₗ (LinearMap.range (flat c)).subtype, ?_⟩
    rw [sharp_map, F']
    exact hr' ⟨sharp c α, LinearMap.mem_range_self _ _⟩
  obtain ⟨s, hs⟩ := (flat c').exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s1)
  have hs' : ∀ a, flat c' (s a) = a := fun a => LinearMap.congr_fun hs a
  have K1 : ∀ a (α : Module.Dual K (LinearMap.range (flat c))), s a (sharp c' α) = α a := by
    intro a α
    rw [← pair, hs']
  have K2 : ∀ γ : Module.Dual K (LinearMap.range (sharp c)), s (flat c' γ) = γ := by
    intro γ
    ext b
    obtain ⟨α, rfl⟩ := s2 b
    rw [K1, pair]
  have E : ∀ α : Module.Dual K (LinearMap.range (flat c)), s.flip (sharp c' α) = α := by
    intro α
    ext a
    rw [LinearMap.flip_apply, K1]
  have Z2 : ∀ b, sharp c' (s.flip b) = b := by
    intro b
    obtain ⟨α, rfl⟩ := s2 b
    rw [E α]
  refine ⟨c', s.flip, h1, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [LinearMap.flip_flip]
    exact hs' a
  · intro b
    exact Z2 b
  · refine ⟨fun b1 b2 h => ?_, fun α => ⟨sharp c' α, E α⟩⟩
    rw [← Z2 b1, ← Z2 b2, h]
  · rw [LinearMap.flip_flip]
    refine ⟨fun a1 a2 h => ?_, fun γ => ⟨flat c' γ, K2 γ⟩⟩
    rw [← hs' a1, ← hs' a2, h]
