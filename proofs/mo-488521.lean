import OMAStatements.S_mo_488521

open AlgebraicGeometry OMA.S_mo_488521

theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  have closedPoint (a : ℂ) : IsClosed ({point a} : Set line) := by
    change IsClosed ({point a} : Set (PrimeSpectrum (Polynomial ℂ)))
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    change (RingHom.ker (Polynomial.evalRingHom a)).IsMaximal
    apply RingHom.ker_isMaximal_of_surjective
    intro b
    exact ⟨Polynomial.C b, by simp⟩
  refine ⟨inferInstance, ?_, closedPoint 0, closedPoint 1, by simp, by simp, ?_⟩
  · intro h
    have hx : (Polynomial.X : Polynomial ℂ) ∈ (point 0).asIdeal := by
      change Polynomial.X ∈ RingHom.ker (Polynomial.evalRingHom (0 : ℂ))
      simp
    rw [h] at hx
    change Polynomial.X ∈ RingHom.ker (Polynomial.evalRingHom (1 : ℂ)) at hx
    simp at hx
  · rintro ⟨U, p, _, hconnected, u₀, u₁, _, _, t, ht, hzero, hone⟩
    let _ : ConnectedSpace U := hconnected
    have h₀ : u₀ ∈ U.basicOpen (1 - t) := by
      apply (U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) u₀ trivial (1 - t)).mp
      change U.Γevaluation u₀ (1 - t) ≠ 0
      rw [map_sub, map_one, hzero, sub_zero]
      exact one_ne_zero
    have h₁ : u₁ ∈ U.basicOpen t := by
      apply (U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) u₁ trivial t).mp
      change U.Γevaluation u₁ t ≠ 0
      rw [hone]
      exact one_ne_zero
    have hcover : (U.basicOpen t : Set U) ∪ (U.basicOpen (1 - t) : Set U) = Set.univ := by
      have h := U.basicOpen_add_le t (1 - t)
      have hadd : t + (1 - t) = 1 := by rw [add_comm, sub_add_cancel]
      rw [hadd, U.basicOpen_one] at h
      exact congrArg (fun V : U.Opens => (V : Set U)) (top_unique h)
    obtain ⟨x, hxt, hxother⟩ := nonempty_inter (U.basicOpen t).isOpen
      (U.basicOpen (1 - t)).isOpen hcover ⟨u₁, h₁⟩ ⟨u₀, h₀⟩
    have hx : x ∈ U.basicOpen (t * (1 - t)) := by
      rw [U.basicOpen_mul]
      exact ⟨hxt, hxother⟩
    have hmul : t * (1 - t) = 0 := by rw [mul_sub, mul_one, ← pow_two, ht, sub_self]
    rw [hmul, U.basicOpen_zero] at hx
    exact hx
