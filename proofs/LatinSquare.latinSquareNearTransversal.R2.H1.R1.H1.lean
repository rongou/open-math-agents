import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
import Mathlib

/-! Proof of the odd-order group-based near-transversal existence lemma via
the squaring bijection on finite odd-order groups. -/

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1.H1 := by
  intro n T hn_odd hn2 ⟨G, instG, f, g, h, hmat⟩
  let _instG' : Group G := instG
  let _instFG : Fintype G := Fintype.ofEquiv (Fin n) f
  have hcard : Fintype.card G = n := by
    rw [Fintype.card_congr f.symm, Fintype.card_fin]
  have hsq : Function.Injective (fun x : G => x * x) := by
    intro x y hxy
    change x * x = y * y at hxy
    let k : ℕ := (n + 1) / 2
    have hk : 2 * k = n + 1 := by
      rcases hn_odd with ⟨m, rfl⟩
      dsimp [k]
      omega
    have hpow (z : G) : (z * z) ^ k = z := by
      calc (z * z) ^ k
          = (z ^ 2) ^ k := by rw [sq]
        _ = z ^ (2 * k) := by rw [← pow_mul]
        _ = z ^ (n + 1) := by rw [hk]
        _ = z ^ n * z := pow_succ z n
        _ = 1 * z := by rw [← hcard, pow_card_eq_one]
        _ = z := one_mul z
    calc x = (x * x) ^ k := (hpow x).symm
      _ = (y * y) ^ k := by rw [hxy]
      _ = y := hpow y
  let σ : Fin n → Fin n := fun i => g.symm (f i)
  have hσ : Function.Injective σ := g.symm.injective.comp f.injective
  let i₀ : Fin n := ⟨0, by omega⟩
  let U : Finset (Fin n) := Finset.univ.erase i₀
  let emb : Fin n ↪ Fin n × Fin n := ⟨fun i => (i, σ i), fun i j hij => congrArg Prod.fst hij⟩
  refine ⟨U.map emb, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hi : i₁ = i₂ := by simpa [← hi₁eq, ← hi₂eq] using hx
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hσi : σ i₁ = σ i₂ := by simpa [← hi₁eq, ← hi₂eq] using hx
    have hi : i₁ = i₂ := hσ hσi
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
  · intro x₁ x₂ hx
    rcases Finset.mem_map.mp x₁.property with ⟨i₁, _, hi₁eq⟩
    rcases Finset.mem_map.mp x₂.property with ⟨i₂, _, hi₂eq⟩
    change (i₁, σ i₁) = x₁.val at hi₁eq
    change (i₂, σ i₂) = x₂.val at hi₂eq
    have hx' : T.mat i₁ (σ i₁) = T.mat i₂ (σ i₂) := by
      simpa [← hi₁eq, ← hi₂eq] using hx
    have hm : h (T.mat i₁ (σ i₁)) = h (T.mat i₂ (σ i₂)) := congrArg h hx'
    simp only [hmat, σ, Equiv.apply_symm_apply] at hm
    have hi : i₁ = i₂ := f.injective (hsq hm)
    exact Subtype.ext (hi₁eq.symm.trans ((congrArg emb hi).trans hi₂eq))
