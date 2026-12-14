import OMAStatements.S_mo_322164
import Mathlib

open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_322164.main := by
  intro K _ x
  constructor
  · intro hmax
    haveI := x.isPrime
    obtain ⟨B, hLB⟩ := (LocalSubring.ofPrime x.R x.p).exists_le_valuationSubring
    obtain ⟨hle, hloc⟩ := hLB
    have h : x.R ≤ B.toLocalSubring.toSubring := (LocalSubring.le_ofPrime x.R x.p).trans hle
    have hcm := ((local_hom_TFAE (Subring.inclusion hle)).out 0 4).mp hloc
    have key : ∀ r : x.R, r ∈ x.p ↔
        Subring.inclusion h r ∈ maximalIdeal B.toLocalSubring.toSubring := by
      intro r
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff
        (LocalSubring.ofPrime x.R x.p).toSubring x.p r, ← hcm, Ideal.mem_comap]
      rfl
    let y : OMA.S_mo_322164.Pair K :=
      ⟨B.toLocalSubring.toSubring, maximalIdeal _, (maximalIdeal.isMaximal _).isPrime⟩
    have hxy : x.le y := ⟨h, by ext r; rw [Ideal.mem_comap]; exact (key r).symm⟩
    obtain ⟨h', _⟩ := hmax y hxy
    refine ⟨B, le_antisymm h' h, fun r => ?_⟩
    rw [key r]
    exact (B.coe_mem_nonunits_iff (a := ⟨(r : K), h r.2⟩)).symm
  · rintro ⟨A, hA, hp⟩ y ⟨h, hc⟩
    have h' : y.R ≤ x.R := by
      intro t ht
      by_contra htx
      have htA : t ∉ A := by
        intro hh; apply htx; rw [← hA]; exact hh
      have ht0 : t ≠ 0 := by rintro rfl; exact htA A.zero_mem
      have hinv : t⁻¹ ∈ A := (A.mem_or_inv_mem t).resolve_left htA
      have hinvx : t⁻¹ ∈ x.R := by rw [← hA]; exact hinv
      have hnu : t⁻¹ ∈ A.nonunits := (A.inv_mem_nonunits_iff).mpr (Or.inr htA)
      have hmem : (⟨t⁻¹, hinvx⟩ : x.R) ∈ x.p := (hp _).mpr hnu
      rw [← hc, Ideal.mem_comap] at hmem
      have h1 : (⟨t, ht⟩ : y.R) * Subring.inclusion h ⟨t⁻¹, hinvx⟩ = 1 := by
        apply Subtype.ext
        simp [ht0]
      have := y.p.mul_mem_left (⟨t, ht⟩ : y.R) hmem
      rw [h1] at this
      exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
    refine ⟨h', ?_⟩
    ext r
    rw [← hc, Ideal.mem_comap, Ideal.mem_comap]
    rfl
