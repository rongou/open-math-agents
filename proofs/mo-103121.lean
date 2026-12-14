import OMAStatements.S_mo_103121

open OMA.S_mo_103121

open scoped Topology Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT
  show ((∀ v w, T (v * w) = v * T w) ↔
      ∃ c : A, (fun h ↦ f (x + h) - f x - h * c) =o[𝓝 0] (fun h ↦ h)) ∧
    ((∀ v w, T (v * w) = v * T w) ↔ ∀ i j, (b.repr (T (b i))) j = (b.repr (b i * T 1)) j)
  have key : (∀ v w, T (v * w) = v * T w) ↔ ∀ h, T h = h * T 1 := by
    constructor
    · intro hL h
      simpa using hL h 1
    · intro hM v w
      rw [hM (v * w), hM w, mul_assoc]
  rw [key]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hM
    refine ⟨T 1, ?_⟩
    refine (hasFDerivAt_iff_isLittleO_nhds_zero.mp hT).congr_left (fun h => ?_)
    rw [hM h]
  · rintro ⟨c, hc⟩
    have h2 : HasFDerivAt f ((ContinuousLinearMap.mul ℝ A).flip c) x :=
      hasFDerivAt_iff_isLittleO_nhds_zero.mpr (by simpa using hc)
    have hTe := hT.unique h2
    intro h
    have e1 : T h = h * c := by rw [hTe]; simp
    have e2 : T 1 = c := by rw [hTe]; simp
    rw [e1, e2]
  · intro hM i j
    rw [← hM]
  · intro hC
    have hb : ∀ i, T (b i) = b i * T 1 := fun i => b.repr.injective (Finsupp.ext (hC i))
    have hE : T.toLinearMap = LinearMap.mulRight ℝ (T 1) := b.ext (fun i => by simp [hb i])
    intro h
    simpa using LinearMap.congr_fun hE h
