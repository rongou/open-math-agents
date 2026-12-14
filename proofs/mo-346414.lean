import OMAStatements.S_mo_346414
import Mathlib

/-!
Both directions follow from the Nullstellensatz over `ℂ`. Write `V` for the zero set and
`I` for the ideal of the equations; `eval x (φ q) = eval (Z x) q` with `Z i = φ (X i)`.
If `V` is the image of `Z`, then `φ = aeval Z` has kernel the polynomials vanishing on `V`,
which is `√I`, and a proper ideal `J ⊇ I` lies in the maximal ideal of a point `z = Z x` of
`V`, so `φ(J)` vanishes at `x`. Conversely `Z x ∈ V` since `p k ∈ ker φ`, and for `z ∈ V` the
maximal ideal of `z` contains `I`; its image lies in the maximal ideal of some point `x`,
which forces `Z x = z` (apply `φ` to `X i - z i`).
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  have hzl : ∀ z : Fin N → ℂ, z ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range p)) ↔
      ∀ k, eval z (p k) = 0 := by
    intro z
    rw [MvPolynomial.zeroLocus_span]
    exact ⟨fun h k => h _ ⟨k, rfl⟩, fun h _ ⟨k, hk⟩ => hk ▸ h k⟩
  have hrad : ∀ q, q ∈ (Ideal.span (Set.range p)).radical ↔
      ∀ z : Fin N → ℂ, (∀ k, eval z (p k) = 0) → eval z q = 0 := by
    intro q
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    exact forall_congr' fun z => imp_congr_left (hzl z)
  have hcomp : ∀ (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) q,
      eval x (φ q) = eval (fun i => eval x (φ (X i))) q := by
    intro φ x q
    have h : (aeval x).comp φ = aeval (fun i => eval x (φ (X i))) :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X]
        rfl
    exact AlgHom.congr_fun h q
  have hmax : ∀ (m : ℕ) (M : Ideal (MvPolynomial (Fin m) ℂ)), M.IsMaximal →
      ∃ x : Fin m → ℂ, M = MvPolynomial.vanishingIdeal ℂ {x} :=
    fun m M hM => MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  have hvne : ∀ (m : ℕ) (x : Fin m → ℂ),
      (MvPolynomial.vanishingIdeal ℂ {x} : Ideal (MvPolynomial (Fin m) ℂ)) ≠ ⊤ :=
    fun m x => Ideal.IsMaximal.ne_top inferInstance
  constructor
  · rintro ⟨Z, hZ⟩
    have hev : ∀ x q, eval x (aeval Z q) = eval (fun i => eval x (Z i)) q := by
      intro x q
      rw [hcomp (aeval Z) x q]
      simp only [aeval_X]
    have hV : ∀ z, (∀ k, eval z (p k) = 0) ↔ ∃ x : Fin n → ℂ, (fun i => eval x (Z i)) = z := by
      intro z
      have := congrArg (fun S : Set (Fin N → ℂ) => z ∈ S) hZ
      exact Iff.of_eq this
    refine ⟨aeval Z, ?_, ?_⟩
    · ext q
      rw [RingHom.mem_ker, hrad]
      constructor
      · intro hq z hz
        obtain ⟨x, rfl⟩ := (hV z).1 hz
        rw [← hev, hq, map_zero]
      · intro h
        apply MvPolynomial.funext
        intro x
        rw [hev, map_zero]
        exact h _ ((hV _).2 ⟨x, rfl⟩)
    · intro J hIJ hJ
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
      obtain ⟨z, rfl⟩ := hmax N M hM
      have hzV : ∀ k, eval z (p k) = 0 := fun k =>
        (MvPolynomial.mem_vanishingIdeal_singleton_iff z (p k)).1
          (hJM (hIJ (Ideal.subset_span ⟨k, rfl⟩)))
      obtain ⟨x, hx⟩ := (hV z).1 hzV
      refine ne_top_of_le_ne_top (hvne n x) ?_
      rw [Ideal.map_le_iff_le_comap]
      intro q hq
      rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      change eval x (aeval Z q) = 0
      rw [hev, hx]
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z q).1 (hJM hq)
  · rintro ⟨φ, hker, hprop⟩
    refine ⟨fun i => φ (X i), ?_⟩
    ext z
    constructor
    · intro hz
      have hz' : ∀ k, eval z (p k) = 0 := hz
      have hIJ : Ideal.span (Set.range p) ≤ MvPolynomial.vanishingIdeal ℂ {z} := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact (MvPolynomial.mem_vanishingIdeal_singleton_iff z _).2 (hz' k)
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (hprop _ hIJ (hvne N z))
      obtain ⟨x, rfl⟩ := hmax n M hM
      refine ⟨x, funext fun i => ?_⟩
      have h1 : X i - C (z i) ∈ (MvPolynomial.vanishingIdeal ℂ {z} :
          Ideal (MvPolynomial (Fin N) ℂ)) := by
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        show eval z (X i - C (z i)) = 0
        rw [map_sub, eval_X, eval_C, sub_self]
      have h2 := (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).1
        (hle (Ideal.mem_map_of_mem φ h1))
      change eval x (φ (X i - C (z i))) = 0 at h2
      rw [map_sub φ, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_sub, eval_C,
        sub_eq_zero] at h2
      exact h2
    · rintro ⟨x, rfl⟩
      show ∀ k, eval _ (p k) = 0
      intro k
      have hk : p k ∈ RingHom.ker φ :=
        hker ▸ Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)
      rw [RingHom.mem_ker] at hk
      rw [← hcomp, hk, map_zero]
