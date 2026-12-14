import Mathlib

/-!
# Do copairings provide dualities in derived categories?

Source: https://mathoverflow.net/questions/204232
Credit: @bry789123-star

The post starts from an elementary fact about vector spaces V, W over a field K:
for an element c of V ⊗ W, with c♯ : V* → W, α ↦ (α ⊗ id)(c) and
c♭ : W* → V, β ↦ (id ⊗ β)(c), the images im(c♭) ⊆ V and im(c♯) ⊆ W are in
duality, meaning that c factors through im(c♭) ⊗ im(c♯) and is the copairing of
a duality: there is a pairing im(c♯) ⊗ im(c♭) → K (the two zigzag identities
hold), so in particular im(c♭) ≅ im(c♯)* and im(c♯) ≅ im(c♭)* (via the pairing).
That fact is stated here; the post's actual question, about stable
∞-categories and chain complexes, is not what is stated.
-/

namespace OMA.S_mo_204232

open TensorProduct

/-- `c♯ : V* → W`, `α ↦ (α ⊗ id_W)(c)`, identifying `K ⊗ W` with `W`. -/
noncomputable def sharp {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) : Module.Dual K V →ₗ[K] W where
  toFun α := TensorProduct.lid K W (TensorProduct.map α LinearMap.id c)
  map_add' α β := by simp [TensorProduct.map_add_left]
  map_smul' r α := by simp [TensorProduct.map_smul_left]

/-- `c♭ : W* → V`, `β ↦ (id_V ⊗ β)(c)`, identifying `V ⊗ K` with `V`. -/
noncomputable def flat {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W) : Module.Dual K W →ₗ[K] V where
  toFun β := TensorProduct.rid K V (TensorProduct.map LinearMap.id β c)
  map_add' α β := by simp [TensorProduct.map_add_right]
  map_smul' r α := by simp [TensorProduct.map_smul_right]

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (c : V ⊗[K] W),
    ∃ (c' : LinearMap.range (flat c) ⊗[K] LinearMap.range (sharp c))
      (ε : LinearMap.range (sharp c) →ₗ[K] LinearMap.range (flat c) →ₗ[K] K),
      TensorProduct.map (LinearMap.range (flat c)).subtype
          (LinearMap.range (sharp c)).subtype c' = c ∧
      (∀ a, TensorProduct.rid K _ (TensorProduct.map LinearMap.id (ε.flip a) c') = a) ∧
      (∀ b, TensorProduct.lid K _ (TensorProduct.map (ε b) LinearMap.id c') = b) ∧
      Function.Bijective ε ∧ Function.Bijective ε.flip := by
  sorry

end OMA.S_mo_204232
