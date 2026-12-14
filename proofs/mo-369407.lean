import OMAStatements.S_mo_369407

open OMA.S_mo_369407

theorem OMA.solution : type_of% @OMA.S_mo_369407.main := by
  intro R _ p q _ _
  constructor
  · rintro ⟨γ⟩
    refine ⟨fun r => {t | r ∈ (γ t).asIdeal}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      have hEq : {t | r ∈ (γ t).asIdeal} = γ ⁻¹' PrimeSpectrum.zeroLocus {r} := by
        ext t
        simp [PrimeSpectrum.mem_zeroLocus]
      show IsClosed {t | r ∈ (γ t).asIdeal}
      rw [hEq]
      exact (PrimeSpectrum.isClosed_zeroLocus _).preimage γ.continuous
    · ext t
      simp
    · ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => (γ t).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
    · intro r s
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      exact (γ t).isPrime.mul_mem_iff_mem_or_mem
    · rintro r s t ⟨h1, h2⟩
      exact Ideal.add_mem _ h1 h2
    · intro r
      simp only [Set.mem_ofPred_eq, Path.source]
    · intro r
      simp only [Set.mem_ofPred_eq, Path.target]
  · rintro ⟨Z, hc, h0, h1, hm, ha, hp, hq⟩
    let I : unitInterval → Ideal R := fun t =>
      { carrier := {r | t ∈ Z r}
        add_mem' := fun {a b} ha' hb' => ha a b ⟨ha', hb'⟩
        zero_mem' := by
          change t ∈ Z 0
          rw [h0]
          trivial
        smul_mem' := fun c x hx => by
          change t ∈ Z (c * x)
          rw [hm]
          exact Or.inr hx }
    have hI : ∀ t, (I t).IsPrime := by
      intro t
      refine ⟨?_, ?_⟩
      · refine (Ideal.ne_top_iff_one _).2 ?_
        change t ∉ Z 1
        rw [h1]
        exact fun h => h
      · intro x y hxy
        change t ∈ Z (x * y) at hxy
        rw [hm] at hxy
        exact hxy
    let f : unitInterval → PrimeSpectrum R := fun t => ⟨I t, hI t⟩
    have hf : Continuous f := by
      rw [continuous_iff_isClosed]
      intro s hs
      obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).1 hs
      have hEq : f ⁻¹' PrimeSpectrum.zeroLocus S = ⋂ r ∈ S, Z r := by
        ext t
        simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.mem_iInter]
        exact Iff.rfl
      rw [hEq]
      exact isClosed_biInter fun r _ => hc r
    exact ⟨{ toFun := f
             continuous_toFun := hf
             source' := PrimeSpectrum.ext (Ideal.ext fun r => hp r)
             target' := PrimeSpectrum.ext (Ideal.ext fun r => hq r) }⟩
