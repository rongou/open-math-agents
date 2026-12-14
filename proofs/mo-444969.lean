import OMAStatements.S_mo_444969

open scoped TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444969.main) := by
  intro claim
  let K := ULift ℚ
  let R := PowerSeries K
  let F := LaurentSeries K
  let S := (Algebra.linearMap R F).range
  have heq := claim K F F S S (Submodule.fg_range _) (Submodule.fg_range _)
  let v : F := HahnSeries.single (-1 : ℤ) (1 : K)
  have hx : (PowerSeries.X : R) • v = (1 : F) := by
    rw [Algebra.smul_def]
    change HahnSeries.ofPowerSeries ℤ K PowerSeries.X * v = 1
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp
  let e : S := ⟨1, ⟨1, by simp⟩⟩
  have hmem : v ⊗ₜ[R] (1:F) ∈ (TensorProduct.mapIncl S S).range := by
    rw [← heq]
    exact ⟨⟨v ⊗ₜ[R] e,rfl⟩,⟨e ⊗ₜ[R] v,by
      change (1:F) ⊗ₜ[R] v = _
      simpa only [hx] using TensorProduct.smul_tmul (R:=R) (PowerSeries.X:R) v v⟩⟩
  have hmul : (TensorProduct.mapIncl S S).range ≤
      S.comap (LinearMap.mul' R F) := by
    rw [TensorProduct.range_mapIncl, Submodule.map₂_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, by simp⟩
  obtain ⟨a, ha⟩ := hmul hmem
  change (a : F) = v * 1 at ha
  have hc := congrArg (·.coeff (-1)) ha
  simp [PowerSeries.coeff_coe, v] at hc

