import OMAStatements.S_mo_334336

open OMA.S_mo_334336
open Polynomial Cardinal

namespace OMA.P_mo_334336

universe w

lemma pt_ne {K : Type w} [Field K] (a : K) : Ideal.span {X - C a} ≠ (⊤ : Ideal K[X]) := by
  rw [← ker_evalRingHom]
  exact (RingHom.ker_isMaximal_of_surjective (evalRingHom a)
    (fun b => ⟨C b, by simp⟩)).ne_top

lemma pt_max {K : Type w} [Field K] (a : K) : (Ideal.span {X - C a} : Ideal K[X]).IsMaximal := by
  rw [← ker_evalRingHom]
  exact RingHom.ker_isMaximal_of_surjective (evalRingHom a) (fun b => ⟨C b, by simp⟩)

noncomputable def pt {K : Type w} [Field K] (a : K) : PrimeSpectrum K[X] :=
  ⟨Ideal.span {X - C a}, (pt_max a).isPrime⟩

lemma mem_pt {K : Type w} [Field K] (a : K) (p : K[X]) : p ∈ (pt a).asIdeal ↔ p.eval a = 0 := by
  show p ∈ Ideal.span {X - C a} ↔ _
  rw [← ker_evalRingHom, RingHom.mem_ker]
  rfl

lemma pt_inj {K : Type w} [Field K] : Function.Injective (pt (K := K)) := by
  intro a b h
  have : (X - C a) ∈ (pt b).asIdeal := by
    rw [← h, mem_pt]; simp
  rw [mem_pt] at this
  simp [sub_eq_zero] at this
  exact this.symm

lemma card_spec : #(PrimeSpectrum ℂ[X]) ≤ 𝔠 := by
  have h1 : #(PrimeSpectrum ℂ[X]) ≤ #(ℂ[X]) := by
    refine Cardinal.mk_le_of_injective (f := fun x => Submodule.IsPrincipal.generator x.asIdeal) ?_
    intro x y hxy
    ext1
    have hx := Ideal.span_singleton_generator x.asIdeal
    have hy := Ideal.span_singleton_generator y.asIdeal
    simp only at hxy
    rw [← hx, ← hy, hxy]
  refine h1.trans ((Polynomial.cardinalMk_le_max).trans ?_)
  rw [Cardinal.mk_complex]
  exact max_le le_rfl Cardinal.aleph0_le_continuum

end OMA.P_mo_334336

open OMA.P_mo_334336 in
theorem OMA.solution : type_of% @OMA.S_mo_334336.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ _ hK
    refine ⟨K, ⟨pt, pt_inj⟩, hK, ?_, ?_⟩
    · rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      have : PrimeSpectrum.vanishingIdeal (Set.range (⟨pt, pt_inj⟩ : K ↪ PrimeSpectrum K[X]))
          = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [PrimeSpectrum.mem_vanishingIdeal] at hp
        rw [Ideal.mem_bot]
        apply Polynomial.funext
        intro r
        have := hp (pt r) ⟨r, rfl⟩
        rw [mem_pt] at this
        simpa using this
      rw [this, PrimeSpectrum.zeroLocus_bot]
    · intro i
      rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      exact pt_max i
  · rintro ⟨I, f, hI, -, -⟩
    have h := Cardinal.lift_mk_le'.mpr ⟨f⟩
    have h2 : Cardinal.lift.{0} #I ≤ 𝔠 :=
      h.trans (Cardinal.lift_le_continuum.mpr card_spec)
    have h3 : 𝔠 < Cardinal.lift.{0} #I := Cardinal.continuum_lt_lift.mpr hI
    exact absurd (h3.trans_le h2) (lt_irrefl _)
