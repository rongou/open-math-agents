import OMAStatements.S_mo_441431

open OMA.S_mo_441431

theorem OMA.solution : type_of% @OMA.S_mo_441431.main := by
  intro K G H D V _ _ _ _ _ _ _ _ _ dual i j coords hi hj coG coH _ _ mixed
  letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  letI : LieAlgebra K (Module.End K V) := LieAlgebra.ofAssociativeAlgebra
  intro ρ τ
  have decomp (d : D) : i (coords d).1 + j (coords d).2 = d := by
    apply coords.injective
    rw [map_add, hi, hj]
    simp
  constructor
  · intro compat
    let L : D →ₗ[K] Module.End K V :=
      ρ.toLinearMap.comp ((LinearMap.fst K G H).comp coords.toLinearMap) +
      τ.toLinearMap.comp ((LinearMap.snd K G H).comp coords.toLinearMap)
    have hL (d : D) : L d = ρ (coords d).1 + τ (coords d).2 := rfl
    have hLi (x : G) : L (i x) = ρ x := by
      rw [hL, hi]
      simp
    have hLj (a : H) : L (j a) = τ a := by
      rw [hL, hj]
      simp
    have hGG (x y : G) : L ⁅i x, i y⁆ = ⁅L (i x), L (i y)⁆ := by
      rw [← i.map_lie, hLi, hLi, hLi, ρ.map_lie]
    have hHH (a b : H) : L ⁅j a, j b⁆ = ⁅L (j a), L (j b)⁆ := by
      rw [← j.map_lie, hLj, hLj, hLj, τ.map_lie]
    have hGH (x : G) (a : H) : L ⁅i x, j a⁆ = ⁅L (i x), L (j a)⁆ := by
      rw [mixed, map_sub, hLj, hLi, hLi, hLj, compat]
    have hHG (a : H) (x : G) : L ⁅j a, i x⁆ = ⁅L (j a), L (i x)⁆ := by
      rw [← lie_skew (j a) (i x), map_neg, hGH, lie_skew]
    let π : D →ₗ⁅K⁆ Module.End K V :=
      ⟨L, by
        intro d e
        change L ⁅d, e⁆ = ⁅L d, L e⁆
        rw [← decomp d, ← decomp e]
        simp only [lie_add, add_lie, map_add, hGG, hGH, hHG, hHH]⟩
    refine ⟨π, ⟨?_, ?_⟩, ?_⟩
    · exact LieHom.ext hLi
    · exact LieHom.ext hLj
    · intro σ hσ
      apply DFunLike.ext
      intro d
      have hσi (x : G) : σ (i x) = ρ x := DFunLike.congr_fun hσ.1 x
      have hσj (a : H) : σ (j a) = τ a := DFunLike.congr_fun hσ.2 a
      change σ d = L d
      exact (congrArg σ (decomp d).symm).trans (by rw [map_add, hσi, hσj, hL])
  · rintro ⟨π, hπ, _⟩ x a
    have hπi (y : G) : π (i y) = ρ y := DFunLike.congr_fun hπ.1 y
    have hπj (b : H) : π (j b) = τ b := DFunLike.congr_fun hπ.2 b
    rw [← hπi x, ← hπj a, ← π.map_lie (i x) (j a), mixed, map_sub, hπj, hπi]
