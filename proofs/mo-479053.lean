import OMAStatements.S_mo_479053
open OMA.S_mo_479053
-- Key step: if F x = N • m with p not dividing N, Bezout gives a b with a p + b N = 1 and theta = p • (a • theta + b • k • x) via linear_combination over the module.
theorem OMA.solution : type_of% @OMA.S_mo_479053.main := fun p d n hp _ _ ⟨k, hk⟩ F L θ m hL hθ hm =>
  have core : ∀ x (N : ℕ), F x = N • m → p ∣ N := fun x N hx => by
    by_contra h
    obtain ⟨a, b, hab⟩ := (hp.1.coprime_iff_not_dvd.2 h).isCoprime
    refine hθ ⟨a • θ + b • k • x, Subtype.val_injective.comp_left (L.injective ((hL _).trans (.trans (congrArg incl ?_) (hL _).symm)))⟩
    simp only [map_add, map_nsmul, map_zsmul, hx, hm, hk]
    linear_combination (norm := module) -(hab • (p * k : ℤ) • m)
  ⟨fun h => let ⟨x, hx⟩ := h m; hp.1.not_dvd_one (core x 1 (by simp [hx])),
    fun G _ act c N _ hC => core ((d-2).factorial • act c m) N (by rw [map_nsmul]; exact funext fun i => PadicInt.ext (by simpa [incl, hL] using congrFun (hC m) i))⟩
